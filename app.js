import { initializeApp, getApps } from "https://www.gstatic.com/firebasejs/10.14.1/firebase-app.js";
import {
  getAuth, onAuthStateChanged, signInWithEmailAndPassword, signOut,
  createUserWithEmailAndPassword, updatePassword
} from "https://www.gstatic.com/firebasejs/10.14.1/firebase-auth.js";
import {
  getFirestore, collection, doc, getDoc, setDoc, updateDoc, onSnapshot, query, where,
  orderBy, limit, runTransaction, writeBatch, arrayUnion, deleteField
} from "https://www.gstatic.com/firebasejs/10.14.1/firebase-firestore.js";
import { firebaseConfig } from "./firebase-config.js?v=2";

window.__appLoaded = true;

/* ============================== קבועים ============================== */
const ROLE = { rep: "נציג", shift: "אחמ״ש", head: "ראש מוקד", admin: "מנהל מערכת" };
const TEAM = { phone: "מוקד טלפוני", tech: "מוקד תמיכה טכנית" };
const STATUS = { unassigned: "ממתינה לשיבוץ", open: "פתוחה", frozen: "מוקפאת", closed: "סגורה" };
const PRIO = { low: "נמוכה", normal: "רגילה", urgent: "דחופה" };
const CATS = ["מחשב", "מדפסת", "תצוגה / מטריצה", "טלפוניה", "רשת / אינטרנט", "משתמש / הרשאות", "אחר"];
const REMIND_MS = 15 * 60 * 1000;
const TICK_MS = 20 * 1000;

// Firebase Auth דורש כתובת אימייל, אז שם המשתמש הופך בשקט לכתובת פנימית.
// אף מייל אמיתי לא נשלח ולא נדרש.
const USER_DOMAIN = "helpdesk.app";
const normUser = (s) => String(s || "").trim().toLowerCase();
const toEmail = (username) => `${normUser(username)}@${USER_DOMAIN}`;
const validUsername = (s) => /^[a-z0-9._-]{2,30}$/.test(normUser(s));

/* ============================== עזרים ============================== */
const $ = (s, r = document) => r.querySelector(s);
const esc = (s) => String(s ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const pad = (n) => String(n).padStart(2, "0");
const todayStr = () => { const d = new Date(); return `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}`; };
const nowHM = () => { const d = new Date(); return `${pad(d.getHours())}:${pad(d.getMinutes())}`; };
const fmtDT = (ts) => new Date(ts).toLocaleString("he-IL", { day: "2-digit", month: "2-digit", hour: "2-digit", minute: "2-digit" });
const fmtAge = (ms) => {
  const m = Math.floor(ms / 60000);
  if (m < 1) return "פחות מדקה";
  if (m < 60) return `${m} דק׳`;
  const h = Math.floor(m / 60);
  if (h < 24) return `${h} שע׳ ${m % 60} דק׳`;
  return `${Math.floor(h / 24)} ימים`;
};

/* ============================== מצב ============================== */
const S = {
  user: null, profile: null,
  users: [], open: [], closed: [],
  tab: "tickets",
  f: { status: "active", who: "all", q: "", mine: false },
  modal: null,            // { type }
  openTicketId: null,
  tmode: null,            // close | freeze | transfer | null
  ready: false,           // האם הגיע snapshot ראשון של תקלות
  seen: new Set(),
  sig: ""
};
let unsubs = [];
let timer = null;
let pendingBusy = false;

const userById = (id) => S.users.find((u) => u.id === id);
const tref = (id) => doc(db, "tickets", id);

/* ============================== Firebase ============================== */
const CONFIG_OK = !String(firebaseConfig.apiKey || "").startsWith("PASTE");
let app, auth, db;
if (CONFIG_OK) {
  app = initializeApp(firebaseConfig);
  auth = getAuth(app);
  db = getFirestore(app);
}

/* ============================== הרשאות ============================== */
const isMgr = (u) => !!u && ["shift", "head", "admin"].includes(u.role);
const canReceive = (u) => u.active && u.team === "tech" && (u.role === "rep" || u.role === "shift");
const canOpenTicket = () => S.profile.team === "phone" || S.profile.role === "admin";
const canTransfer = () => isMgr(S.profile);
const canWork = (t) => {
  const m = S.profile;
  return m.role === "admin" || t.assignedTo === S.user.uid || (m.team === "tech" && ["shift", "head"].includes(m.role));
};
const canEditPresence = (u) => {
  const m = S.profile;
  if (!u.active || !(u.role === "rep" || u.role === "shift")) return false;
  return m.role === "admin" || (["shift", "head"].includes(m.role) && m.team === u.team);
};

/* ============================== נוכחות ============================== */
const presenceOf = (u) => (u.presence && u.presence.date === todayStr() ? u.presence : null);
function isPresent(u) {
  const p = presenceOf(u);
  if (!p) return false;
  const n = nowHM();
  return n >= p.from && n <= p.to;
}
function presenceLabel(u) {
  const p = presenceOf(u);
  if (!p) return "לא נמצא";
  const n = nowHM();
  if (n < p.from) return `יגיע ב־${p.from}`;
  if (n > p.to) return `סיים ב־${p.to}`;
  return `נמצא עד ${p.to}`;
}
const presencePill = (u) =>
  `<span class="pill ${isPresent(u) ? "in" : "out"}"><span class="dot"></span>${esc(presenceLabel(u))}</span>`;

/* ============================== שיבוץ ============================== */
const openLoad = (uid) => S.open.filter((t) => t.assignedTo === uid && t.status === "open").length;
const lastAssigned = (uid) =>
  Math.max(0, ...[...S.open, ...S.closed].filter((t) => t.assignedTo === uid).map((t) => t.assignedAt || 0));

function pickAssignee() {
  const c = S.users.filter((u) => canReceive(u) && isPresent(u));
  if (!c.length) return null;
  c.sort((a, b) => openLoad(a.id) - openLoad(b.id) || lastAssigned(a.id) - lastAssigned(b.id));
  return c[0];
}

const actor = () => ({ by: S.user.uid, byName: S.profile.name });
const entry = (kind, text) => ({ kind, text, ...actor(), at: Date.now() });
const sysEntry = (text) => ({ kind: "event", text, by: "system", byName: "המערכת", at: Date.now() });

async function createTicket(data) {
  const cref = doc(db, "meta", "counter");
  const ref = doc(collection(db, "tickets"));
  const a = pickAssignee();
  let number = 0;
  await runTransaction(db, async (tx) => {
    const c = await tx.get(cref);
    number = (c.exists() ? c.data().n : 0) + 1;
    tx.set(cref, { n: number });
    const now = Date.now();
    const timeline = [entry("event", `נפתחה על ידי ${S.profile.name}`)];
    if (a) timeline.push(sysEntry(`שובצה אוטומטית ל${a.name}`));
    else timeline.push(sysEntry("אין נציג זמין — ממתינה לשיבוץ"));
    tx.set(ref, {
      number, ...data,
      status: a ? "open" : "unassigned",
      assignedTo: a ? a.id : null,
      assignedName: a ? a.name : null,
      assignedAt: a ? now : null,
      openedBy: S.user.uid, openedByName: S.profile.name,
      createdAt: now, updatedAt: now, timeline
    });
  });
  return { number, assignee: a };
}

async function assignTx(id, assignee, { onlyIfUnassigned = false, auto = false, reason = "" } = {}) {
  return runTransaction(db, async (tx) => {
    const ref = tref(id);
    const s = await tx.get(ref);
    if (!s.exists()) return false;
    const t = s.data();
    if (t.status === "closed") throw new Error("התקלה כבר סגורה");
    if (onlyIfUnassigned && t.status !== "unassigned") return false;
    const now = Date.now();
    let text = t.assignedTo
      ? `הועברה מ־${t.assignedName} אל ${assignee.name}`
      : auto ? `שובצה אוטומטית ל${assignee.name}` : `שובצה ל${assignee.name}`;
    if (reason) text += ` (${reason})`;
    tx.update(ref, {
      assignedTo: assignee.id, assignedName: assignee.name, assignedAt: now, updatedAt: now,
      status: t.status === "frozen" ? "frozen" : "open",
      timeline: [...(t.timeline || []), auto ? sysEntry(text) : entry("event", text)]
    });
    return true;
  });
}

async function autoAssignPending() {
  if (pendingBusy || !S.profile || !S.ready) return;
  const pend = S.open.filter((t) => t.status === "unassigned").sort((a, b) => a.number - b.number);
  if (!pend.length) return;
  pendingBusy = true;
  try {
    for (const t of pend) {
      const a = pickAssignee();
      if (!a) break;
      const done = await assignTx(t.id, a, { onlyIfUnassigned: true, auto: true });
      if (done) Object.assign(t, { status: "open", assignedTo: a.id, assignedName: a.name, assignedAt: Date.now() });
    }
  } catch (e) {
    console.warn("auto-assign", e);
  } finally {
    pendingBusy = false;
  }
}

/* ============================== פעולות על תקלה ============================== */
async function addNote(id, text) {
  await updateDoc(tref(id), { timeline: arrayUnion(entry("note", text)), updatedAt: Date.now() });
}
async function freezeTicket(id, reason) {
  const now = Date.now();
  await updateDoc(tref(id), {
    status: "frozen", frozenAt: now, frozenReason: reason, updatedAt: now,
    timeline: arrayUnion(entry("event", `הוקפאה: ${reason}`))
  });
}
async function unfreezeTicket(id) {
  const t = getTicket(id);
  const now = Date.now();
  await updateDoc(tref(id), {
    status: t.assignedTo ? "open" : "unassigned", assignedAt: t.assignedTo ? now : null, updatedAt: now,
    frozenAt: deleteField(), frozenReason: deleteField(),
    timeline: arrayUnion(entry("event", "הופשרה"))
  });
}
async function closeTicket(id, resolution) {
  const now = Date.now();
  await updateDoc(tref(id), {
    status: "closed", closedAt: now, closedBy: S.user.uid, closedByName: S.profile.name,
    resolution, updatedAt: now,
    timeline: arrayUnion(entry("event", `נסגרה: ${resolution}`))
  });
}
async function reopenTicket(id) {
  const t = getTicket(id);
  const now = Date.now();
  await updateDoc(tref(id), {
    status: t.assignedTo ? "open" : "unassigned", assignedAt: t.assignedTo ? now : null, updatedAt: now,
    closedAt: deleteField(), closedBy: deleteField(), closedByName: deleteField(), resolution: deleteField(),
    timeline: arrayUnion(entry("event", "נפתחה מחדש"))
  });
}

function getTicket(id) {
  return S.open.find((t) => t.id === id) || S.closed.find((t) => t.id === id) || null;
}

/* ============================== הודעות, צליל ============================== */
function toast(msg, kind = "") {
  const el = document.createElement("div");
  el.className = `toast ${kind}`;
  el.textContent = msg;
  $("#toasts").appendChild(el);
  setTimeout(() => el.remove(), 4500);
}
let audioCtx;
function beep(times = 2) {
  try {
    audioCtx = audioCtx || new (window.AudioContext || window.webkitAudioContext)();
    for (let i = 0; i < times; i++) {
      const o = audioCtx.createOscillator(), g = audioCtx.createGain();
      o.connect(g); g.connect(audioCtx.destination);
      o.type = "sine"; o.frequency.value = 880;
      const t0 = audioCtx.currentTime + i * 0.5;
      g.gain.setValueAtTime(0.0001, t0);
      g.gain.exponentialRampToValueAtTime(0.25, t0 + 0.03);
      g.gain.exponentialRampToValueAtTime(0.0001, t0 + 0.4);
      o.start(t0); o.stop(t0 + 0.45);
    }
  } catch { /* ignore */ }
}
function sysNotify(title, body) {
  if ("Notification" in window && Notification.permission === "granted") {
    try { new Notification(title, { body, tag: "helpdesk" }); } catch { /* ignore */ }
  }
}
function errMsg(e) {
  const map = {
    "auth/invalid-credential": "שם משתמש או סיסמה שגויים",
    "auth/wrong-password": "שם משתמש או סיסמה שגויים",
    "auth/user-not-found": "שם משתמש או סיסמה שגויים",
    "auth/invalid-email": "שם משתמש לא תקין",
    "auth/email-already-in-use": "שם המשתמש כבר קיים במערכת",
    "auth/weak-password": "הסיסמה חלשה מדי (לפחות 6 תווים)",
    "auth/too-many-requests": "יותר מדי ניסיונות, נסה שוב מאוחר יותר",
    "auth/requires-recent-login": "יש להתחבר מחדש ואז לנסות שוב",
    "auth/network-request-failed": "בעיית רשת",
    "permission-denied": "אין הרשאה לפעולה (בדוק שחוקי Firestore הודבקו ופורסמו)"
  };
  return map[e?.code] || e?.message || "שגיאה";
}

/* ============================== תזכורות ============================== */
let reminded = {};
try { reminded = JSON.parse(localStorage.getItem("hd_reminded") || "{}"); } catch { reminded = {}; }
const saveReminded = () => { try { localStorage.setItem("hd_reminded", JSON.stringify(reminded)); } catch { /* ignore */ } };
let titleFlash = null;

function checkReminders() {
  if (!S.profile || !S.ready) return;
  const now = Date.now();
  const mine = S.open.filter((t) => t.status === "open" && t.assignedTo === S.user.uid);
  const waiting = isMgr(S.profile) && (S.profile.team === "tech" || S.profile.role === "admin")
    ? S.open.filter((t) => t.status === "unassigned") : [];
  const all = [...mine, ...waiting];
  // ניקוי מפתחות ישנים
  const live = new Set(all.map((t) => `${t.id}:${t.assignedAt || t.createdAt}`));
  Object.keys(reminded).forEach((k) => { if (!live.has(k)) delete reminded[k]; });
  const due = all.filter((t) => {
    const key = `${t.id}:${t.assignedAt || t.createdAt}`;
    return now - (reminded[key] ?? (t.assignedAt || t.createdAt)) >= REMIND_MS;
  });
  if (!due.length) { saveReminded(); return; }
  due.forEach((t) => { reminded[`${t.id}:${t.assignedAt || t.createdAt}`] = now; });
  saveReminded();
  showReminder(due);
}

function showReminder(list) {
  const box = $("#reminder");
  box.innerHTML = `
    <div class="reminder-box">
      <h2>🔔 תזכורת — תקלות פתוחות</h2>
      <p>התקלות הבאות עדיין פתוחות. אם סיימת לטפל — סגור אותן באתר.</p>
      ${list.map((t) => `
        <div class="rem-item">
          <div><b>#${t.number}</b> ${esc(t.subject)}<br>
            <small>${esc(t.customer)} · ${esc(t.location)} · ${t.status === "unassigned" ? "ממתינה לשיבוץ" : "פתוחה"} ${fmtAge(Date.now() - t.createdAt)}</small></div>
          <button class="btn small primary" data-act="openTicketFromReminder" data-id="${t.id}">פתח</button>
        </div>`).join("")}
      <button class="btn block" data-act="dismissReminder">הבנתי</button>
    </div>`;
  box.classList.remove("hidden");
  beep(3);
  sysNotify("תזכורת: תקלות פתוחות", list.map((t) => `#${t.number} ${t.subject}`).join("\n"));
  if (!titleFlash) {
    let on = false;
    titleFlash = setInterval(() => { document.title = on ? "מוקד תקלות" : "🔔 תזכורת — מוקד תקלות"; on = !on; }, 1000);
  }
}
function dismissReminder() {
  $("#reminder").classList.add("hidden");
  $("#reminder").innerHTML = "";
  if (titleFlash) { clearInterval(titleFlash); titleFlash = null; }
  document.title = "מוקד תקלות";
}

/* ============================== תצוגות ============================== */
function show(id) {
  $("#boot")?.classList.add("hidden");
  ["loginView", "setupView", "blockedView", "appView"].forEach((v) => $("#" + v).classList.toggle("hidden", v !== id));
}
function blocked(msg) { $("#blockedMsg").textContent = msg; show("blockedView"); }

function roleLabel(u) {
  if (u.role === "admin") return ROLE.admin;
  return `${ROLE[u.role] || u.role} · ${TEAM[u.team] || ""}`;
}

function renderAll({ skipModal = false } = {}) {
  if (!S.profile) return;
  $("#userChip").textContent = `${S.profile.name} · ${roleLabel(S.profile)}`;
  const granted = "Notification" in window && Notification.permission === "granted";
  $("#notifBtn").textContent = granted ? "🔔 התראות פעילות" : "🔕 הפעל התראות";
  renderTabs();
  if (S.tab === "tickets") renderTickets();
  else if (S.tab === "presence") renderPresence();
  else if (S.tab === "users") renderUsers();
  if (!skipModal && S.modal?.type === "ticket") rerenderTicketModal();
}

function renderTabs() {
  const tabs = [["tickets", "תקלות"], ["presence", "נוכחות"]];
  if (S.profile.role === "admin") tabs.push(["users", "משתמשים"]);
  $("#tabs").innerHTML = tabs.map(([k, l]) =>
    `<button class="tab ${S.tab === k ? "active" : ""}" data-act="tab" data-tab="${k}">${l}</button>`).join("");
}

/* ---------- תקלות ---------- */
function visibleTickets() {
  const f = S.f;
  const map = new Map();
  const add = (t) => map.set(t.id, t);
  if (f.status === "closed") S.closed.forEach(add);
  else if (f.status === "all") { S.open.forEach(add); S.closed.forEach(add); }
  else S.open.filter((t) => f.status === "active" ? (t.status === "unassigned" || t.status === "open") : t.status === f.status).forEach(add);
  let list = [...map.values()];
  if (f.mine) list = list.filter((t) => t.assignedTo === S.user.uid || t.openedBy === S.user.uid);
  if (f.who !== "all") list = list.filter((t) => t.assignedTo === f.who);
  const q = f.q.trim().toLowerCase();
  if (q) {
    list = list.filter((t) => [t.number, t.customer, t.phone, t.subject, t.location, t.description, t.assignedName, t.openedByName]
      .some((x) => String(x ?? "").toLowerCase().includes(q)));
  }
  const rank = { unassigned: 0, open: 1, frozen: 2, closed: 3 };
  const pr = { urgent: 0, normal: 1, low: 2 };
  list.sort((a, b) =>
    rank[a.status] - rank[b.status] ||
    (a.status === "closed" ? (b.closedAt || 0) - (a.closedAt || 0) : (pr[a.priority] - pr[b.priority]) || a.createdAt - b.createdAt));
  return list;
}

function renderTickets() {
  const v = $("#view");
  if (v.dataset.tab !== "tickets") {
    v.dataset.tab = "tickets";
    v.innerHTML = `
      <div id="stats" class="stats"></div>
      <div id="load" class="load"></div>
      <div class="toolbar">
        <select id="fStatus">
          <option value="active">פעילות (פתוחות + ממתינות)</option>
          <option value="open">פתוחות</option>
          <option value="unassigned">ממתינות לשיבוץ</option>
          <option value="frozen">מוקפאות</option>
          <option value="closed">סגורות (100 אחרונות)</option>
          <option value="all">הכול</option>
        </select>
        <select id="fWho"></select>
        <input id="fQ" type="search" placeholder="חיפוש: מספר, לקוח, טלפון, נושא…">
        <label class="chk"><input type="checkbox" id="fMine">רק שלי</label>
        <span class="spacer"></span>
        ${canOpenTicket() ? `<button class="btn primary" data-act="newTicket">＋ תקלה חדשה</button>` : ""}
      </div>
      <div id="ticketList" class="list"></div>`;
    $("#fStatus").value = S.f.status;
    $("#fQ").value = S.f.q;
    $("#fMine").checked = S.f.mine;
    $("#fStatus").onchange = (e) => { S.f.status = e.target.value; renderTickets(); };
    $("#fWho").onchange = (e) => { S.f.who = e.target.value; renderTickets(); };
    $("#fQ").oninput = (e) => { S.f.q = e.target.value; renderTicketList(); };
    $("#fMine").onchange = (e) => { S.f.mine = e.target.checked; renderTickets(); };
  }
  // סטטיסטיקות
  const cnt = (s) => S.open.filter((t) => t.status === s).length;
  const mineOpen = S.open.filter((t) => t.status === "open" && t.assignedTo === S.user.uid).length;
  $("#stats").innerHTML = `
    <div class="stat red"><b>${cnt("unassigned")}</b><span>ממתינות לשיבוץ</span></div>
    <div class="stat blue"><b>${cnt("open")}</b><span>פתוחות</span></div>
    <div class="stat purple"><b>${cnt("frozen")}</b><span>מוקפאות</span></div>
    ${S.profile.team === "tech" ? `<div class="stat amber"><b>${mineOpen}</b><span>פתוחות אצלי</span></div>` : ""}`;
  // עומס נציגים
  const recv = S.users.filter(canReceive);
  $("#load").innerHTML = recv.map((u) =>
    `<span class="pill ${isPresent(u) ? "in" : "out"}" title="${esc(presenceLabel(u))}"><span class="dot"></span>${esc(u.name)} · ${openLoad(u.id)}</span>`).join("");
  // בחירת נציג
  const sel = $("#fWho");
  sel.innerHTML = `<option value="all">כל הנציגים</option>` +
    recv.map((u) => `<option value="${u.id}">${esc(u.name)}</option>`).join("");
  sel.value = recv.some((u) => u.id === S.f.who) ? S.f.who : "all";
  if (sel.value === "all") S.f.who = "all";
  renderTicketList();
}

function renderTicketList() {
  const list = visibleTickets();
  $("#ticketList").innerHTML = list.length
    ? list.map(cardHtml).join("")
    : `<div class="empty">אין תקלות להצגה 🎉</div>`;
}

function cardHtml(t) {
  const asg = t.assignedTo ? userById(t.assignedTo) : null;
  const away = t.status === "open" && asg && !isPresent(asg);
  const age = Date.now() - t.createdAt;
  const ageCls = t.status === "open" || t.status === "unassigned" ? (age > 60 * 60000 ? "age-bad" : age > 15 * 60000 ? "age-warn" : "") : "";
  return `
  <div class="ticket s-${t.status}" data-act="openTicket" data-id="${t.id}">
    <div class="row">
      <span class="num">#${t.number}</span>
      <span class="title">${esc(t.subject)}</span>
      <span class="badge ${t.status}">${STATUS[t.status]}</span>
      ${t.priority !== "normal" ? `<span class="badge ${t.priority}">${PRIO[t.priority]}</span>` : ""}
      ${away ? `<span class="badge warn">⚠ הנציג לא נמצא כרגע</span>` : ""}
    </div>
    <div class="meta">
      <span>👤 ${esc(t.customer)}${t.phone ? " · " + esc(t.phone) : ""}</span>
      <span>📍 ${esc(t.location)}</span>
      <span>🔧 ${esc(t.category || "")}</span>
    </div>
    <div class="meta">
      <span>מטפל: <b>${esc(t.assignedName || "—")}</b></span>
      <span>נפתחה ע״י ${esc(t.openedByName)} · ${fmtDT(t.createdAt)}</span>
      <span class="${ageCls}">${t.status === "closed" ? "נסגרה " + fmtDT(t.closedAt) : "פתוחה " + fmtAge(age)}</span>
      ${(t.timeline || []).filter((x) => x.kind === "note").length ? `<span>💬 ${(t.timeline || []).filter((x) => x.kind === "note").length}</span>` : ""}
    </div>
  </div>`;
}

/* ---------- חלון תקלה ---------- */
function openTicketModal(id) {
  S.modal = { type: "ticket" };
  S.openTicketId = id;
  S.tmode = null;
  S.sig = "";
  $("#modal").classList.remove("hidden");
  rerenderTicketModal(true);
}
function ticketSig(t) {
  return JSON.stringify([t.updatedAt, t.status, t.assignedTo, S.tmode, S.users.map((u) => (isPresent(u) ? 1 : 0)).join("")]);
}
function rerenderTicketModal(force = false) {
  const t = getTicket(S.openTicketId);
  if (!t) { closeModal(); return; }
  const sig = ticketSig(t);
  if (!force && sig === S.sig) return;
  S.sig = sig;
  const body = $("#modalBody");
  const keep = {};
  body.querySelectorAll("[data-keep]").forEach((el) => { keep[el.name] = el.value; });
  const ae = document.activeElement;
  const focusName = ae && body.contains(ae) ? ae.name : null;
  body.innerHTML = ticketModalHtml(t);
  body.querySelectorAll("[data-keep]").forEach((el) => { if (keep[el.name] !== undefined) el.value = keep[el.name]; });
  if (focusName) { const el = body.querySelector(`[name="${focusName}"]`); if (el) el.focus(); }
  const tl = $(".timeline", body);
  if (tl) tl.scrollTop = tl.scrollHeight;
}

function ticketModalHtml(t) {
  const asg = t.assignedTo ? userById(t.assignedTo) : null;
  const kv = [
    ["לקוח", esc(t.customer)],
    ["טלפון", t.phone ? `<a href="tel:${esc(t.phone)}">${esc(t.phone)}</a>` : "—"],
    ["מיקום", esc(t.location)],
    ["קטגוריה", esc(t.category || "—")],
    ["עדיפות", esc(PRIO[t.priority] || "")],
    ["נפתחה", `${esc(t.openedByName)} · ${fmtDT(t.createdAt)}`],
    ["מטפל", asg ? `${esc(t.assignedName)} ${presencePill(asg)}` : esc(t.assignedName || "—")]
  ];
  if (t.status === "frozen") kv.push(["סיבת הקפאה", esc(t.frozenReason || "")]);
  if (t.status === "closed") kv.push(["נסגרה", `${esc(t.closedByName)} · ${fmtDT(t.closedAt)}`], ["מה בוצע", esc(t.resolution || "")]);

  // כפתורי פעולה
  const btns = [];
  if (t.status !== "closed") {
    if (canWork(t)) {
      if (t.status === "frozen") btns.push(`<button class="btn" data-act="unfreeze">▶ הפשרה</button>`);
      else btns.push(`<button class="btn" data-act="tmode" data-mode="freeze">❄ הקפאה</button>`);
      btns.push(`<button class="btn primary" data-act="tmode" data-mode="close">✔ סגירת תקלה</button>`);
    }
    if (canTransfer()) btns.push(`<button class="btn warn" data-act="tmode" data-mode="transfer">${t.assignedTo ? "↪ העברה לנציג אחר" : "שיבוץ ידני"}</button>`);
  } else if (canTransfer()) {
    btns.push(`<button class="btn" data-act="reopen">↺ פתיחה מחדש</button>`);
  }

  // טפסי משנה
  let sub = "";
  if (S.tmode === "close" && t.status !== "closed") {
    sub = `<form class="subform" data-form="close">
      <label>מה בוצע? (חובה — כך סוגרים את התקלה גם באתר)
        <textarea name="text" required data-keep></textarea></label>
      <div class="btns"><button class="btn primary" type="submit">סגור תקלה</button><button class="btn" type="button" data-act="tmode" data-mode="">ביטול</button></div></form>`;
  } else if (S.tmode === "freeze" && t.status === "open") {
    sub = `<form class="subform" data-form="freeze">
      <label>סיבת ההקפאה (חובה)
        <textarea name="text" required data-keep></textarea></label>
      <div class="btns"><button class="btn primary" type="submit">הקפא</button><button class="btn" type="button" data-act="tmode" data-mode="">ביטול</button></div></form>`;
  } else if (S.tmode === "transfer" && t.status !== "closed") {
    const opts = S.users.filter(canReceive).filter((u) => u.id !== t.assignedTo)
      .sort((a, b) => (isPresent(b) ? 1 : 0) - (isPresent(a) ? 1 : 0) || a.name.localeCompare(b.name, "he"))
      .map((u) => `<option value="${u.id}">${esc(u.name)} — ${esc(presenceLabel(u))} (${openLoad(u.id)} פתוחות)</option>`).join("");
    sub = `<form class="subform" data-form="transfer">
      <label>העבר אל<select name="to" required>${opts || `<option value="">אין נציגים</option>`}</select></label>
      <label>סיבה (לא חובה)<input name="reason" data-keep></label>
      <div class="btns"><button class="btn primary" type="submit">אישור</button><button class="btn" type="button" data-act="tmode" data-mode="">ביטול</button></div></form>`;
  }

  const tl = (t.timeline || []).map((x) =>
    `<div class="tl ${x.kind}">${esc(x.text)}<small>${esc(x.byName)} · ${fmtDT(x.at)}</small></div>`).join("");

  return `
    <h2><span class="num">#${t.number}</span> ${esc(t.subject)}
      <span class="badge ${t.status}">${STATUS[t.status]}</span></h2>
    <dl class="kv">${kv.map(([k, v]) => `<dt>${k}</dt><dd>${v}</dd>`).join("")}</dl>
    ${t.description ? `<div class="desc">${esc(t.description)}</div>` : ""}
    <div class="actions">${btns.join("")}</div>
    ${sub}
    <h3>היסטוריה והערות</h3>
    <div class="timeline">${tl}</div>
    <form class="note-form" data-form="note">
      <textarea name="text" placeholder="הוסף הערה…" required data-keep></textarea>
      <button class="btn primary" type="submit">שלח</button>
    </form>`;
}

function closeModal() {
  $("#modal").classList.add("hidden");
  $("#modalBody").innerHTML = "";
  S.modal = null; S.openTicketId = null; S.tmode = null; S.sig = "";
}
function openModal(html, type) {
  S.modal = { type };
  $("#modalBody").innerHTML = html;
  $("#modal").classList.remove("hidden");
}

/* ---------- תקלה חדשה ---------- */
function openNewTicket() {
  openModal(`
    <h2>תקלה חדשה</h2>
    <form data-form="newTicket">
      <label>נושא התקלה *<input name="subject" required maxlength="120"></label>
      <div class="grid2">
        <label>שם הלקוח *<input name="customer" required></label>
        <label>טלפון *<input name="phone" required dir="ltr" inputmode="tel"></label>
      </div>
      <label>מיקום / משרד *<input name="location" required></label>
      <div class="grid2">
        <label>קטגוריה<select name="category">${CATS.map((c) => `<option>${c}</option>`).join("")}</select></label>
        <label>עדיפות<select name="priority">
          <option value="normal">רגילה</option><option value="urgent">דחופה</option><option value="low">נמוכה</option></select></label>
      </div>
      <label>תיאור<textarea name="description"></textarea></label>
      <button class="btn primary block" type="submit">פתח תקלה</button>
    </form>`, "new");
}

/* ---------- נוכחות ---------- */
function renderPresence() {
  const v = $("#view");
  v.dataset.tab = "presence";
  const canEdit = S.users.some(canEditPresence);
  const section = (team) => {
    const members = S.users.filter((u) => u.active && u.team === team)
      .sort((a, b) => ["head", "shift", "rep"].indexOf(a.role) - ["head", "shift", "rep"].indexOf(b.role) || a.name.localeCompare(b.name, "he"));
    return `<div class="card section">
      <div class="section-head"><h3>${TEAM[team]}</h3></div>
      <div class="table-wrap"><table>
        <thead><tr><th>שם</th><th>תפקיד</th><th>היום</th>${team === "tech" ? "<th>תקלות פתוחות</th>" : ""}</tr></thead>
        <tbody>${members.map((u) => `<tr>
          <td>${esc(u.name)}</td><td>${ROLE[u.role]}</td>
          <td>${u.role === "head" ? `<span class="badge">לא מקבל תקלות</span>` : presencePill(u)}</td>
          ${team === "tech" ? `<td>${canReceive(u) ? openLoad(u.id) : "—"}</td>` : ""}</tr>`).join("") ||
          `<tr><td colspan="4" class="empty">אין אנשי צוות</td></tr>`}</tbody>
      </table></div></div>`;
  };
  v.innerHTML = `
    <div class="section-head">
      <h2>נוכחות להיום</h2>
      ${canEdit ? `<button class="btn primary" data-act="presenceModal">עדכון נוכחות להיום</button>` : ""}
    </div>
    <p style="color:var(--muted)">ברירת המחדל היא "לא נמצא". תקלות משובצות רק למי שמסומן כנמצא, ורק בתוך השעות שהוזנו.</p>
    ${section("tech")}${section("phone")}`;
}

function openPresenceModal() {
  const list = S.users.filter(canEditPresence)
    .sort((a, b) => a.team.localeCompare(b.team) || a.name.localeCompare(b.name, "he"));
  let html = `<h2>נוכחות להיום — ${new Date().toLocaleDateString("he-IL")}</h2>
    <p style="color:var(--muted);margin-top:0">סמן מי נמצא היום והזן שעות. מי שלא מסומן — "לא נמצא".</p>
    <form data-form="presence">`;
  let lastTeam = "";
  for (const u of list) {
    if (u.team !== lastTeam) { html += `<div class="team-title">${TEAM[u.team]}</div>`; lastTeam = u.team; }
    const p = presenceOf(u);
    html += `<div class="presence-row">
      <label><input type="checkbox" name="on_${u.id}" ${p ? "checked" : ""}>${esc(u.name)} <small style="color:var(--muted)">&nbsp;(${ROLE[u.role]})</small></label>
      <input type="time" name="from_${u.id}" value="${p ? p.from : "08:00"}">
      <input type="time" name="to_${u.id}" value="${p ? p.to : "17:00"}">
    </div>`;
  }
  html += `<div class="actions"><button class="btn primary" type="submit">שמור</button>
    <button class="btn" type="button" data-act="presenceAll">סמן את כולם</button></div></form>`;
  openModal(html, "presence");
}

/* ---------- משתמשים ---------- */
function renderUsers() {
  const v = $("#view");
  v.dataset.tab = "users";
  const users = [...S.users].sort((a, b) => (b.active - a.active) || String(a.team).localeCompare(String(b.team)) || a.name.localeCompare(b.name, "he"));
  v.innerHTML = `
    <div class="section-head"><h2>משתמשים</h2><button class="btn primary" data-act="addUserModal">＋ משתמש חדש</button></div>
    <div class="card"><div class="table-wrap"><table>
      <thead><tr><th>שם</th><th>שם משתמש</th><th>צוות</th><th>תפקיד</th><th>סטטוס</th><th></th></tr></thead>
      <tbody>${users.map((u) => `<tr class="${u.active ? "" : "inactive"}">
        <td>${esc(u.name)}</td><td dir="ltr" style="text-align:right">${esc(u.username || "")}</td>
        <td>${TEAM[u.team] || "—"}</td><td>${ROLE[u.role] || u.role}</td>
        <td>${u.active ? "פעיל" : "מושבת"}</td>
        <td><button class="btn small" data-act="editUser" data-id="${u.id}">עריכה</button></td></tr>`).join("")}</tbody>
    </table></div></div>`;
}

function userFormHtml(u) {
  const isNew = !u;
  const role = u?.role || "rep";
  return `
    <h2>${isNew ? "משתמש חדש" : "עריכת משתמש"}</h2>
    <form data-form="${isNew ? "addUser" : "editUser"}">
      ${isNew ? "" : `<input type="hidden" name="id" value="${u.id}">`}
      <label>שם מלא *<input name="name" required value="${esc(u?.name || "")}"></label>
      ${isNew ? `
        <label>שם משתמש (לכניסה) * — אנגלית וספרות בלבד<input name="username" required pattern="[A-Za-z0-9._\\-]{2,30}" autocapitalize="none" dir="ltr"></label>
        <label>סיסמה * (לפחות 6 תווים)<input type="text" name="password" required minlength="6" dir="ltr"></label>` :
        `<label>שם משתמש<input value="${esc(u.username || "")}" disabled dir="ltr"></label>`}
      <div class="grid2">
        <label>תפקיד<select name="role" id="roleSel">
          ${Object.entries(ROLE).map(([k, l]) => `<option value="${k}" ${k === role ? "selected" : ""}>${l}</option>`).join("")}</select></label>
        <label>צוות<select name="team" id="teamSel" ${role === "admin" ? "disabled" : ""}>
          ${Object.entries(TEAM).map(([k, l]) => `<option value="${k}" ${k === (u?.team || "tech") ? "selected" : ""}>${l}</option>`).join("")}</select></label>
      </div>
      ${isNew ? "" : `<label style="color:var(--text)"><input type="checkbox" name="active" ${u.active ? "checked" : ""} ${u.id === S.user.uid ? "disabled" : ""}>פעיל</label>`}
      <button class="btn primary block" type="submit">שמור</button>
    </form>`;
}

/* ============================== טפסים ============================== */
const forms = {
  async login(fd) {
    $("#loginErr").textContent = "";
    try { await signInWithEmailAndPassword(auth, toEmail(fd.username), fd.password); }
    catch (e) { $("#loginErr").textContent = errMsg(e); }
  },

  async setup(fd) {
    const batch = writeBatch(db);
    batch.set(doc(db, "users", S.user.uid), {
      name: fd.name.trim(), username: normUser(S.user.email.split("@")[0]), email: S.user.email,
      role: "admin", team: null, active: true, createdAt: Date.now()
    });
    batch.set(doc(db, "meta", "init"), { at: Date.now(), by: S.user.uid });
    await batch.commit();
    await boot(auth.currentUser);
  },

  async newTicket(fd) {
    const data = {
      subject: fd.subject.trim(), customer: fd.customer.trim(), phone: fd.phone.trim(),
      location: fd.location.trim(), category: fd.category, priority: fd.priority,
      description: (fd.description || "").trim()
    };
    const { number, assignee } = await createTicket(data);
    closeModal();
    toast(assignee ? `תקלה #${number} נפתחה ושובצה ל${assignee.name}` : `תקלה #${number} נפתחה — אין נציג זמין, תשובץ ברגע שמישהו יסומן כנמצא`, "ok");
  },

  async note(fd, form) {
    const text = fd.text.trim();
    if (!text) return;
    form.reset();
    await addNote(S.openTicketId, text);
  },
  async close(fd) {
    await closeTicket(S.openTicketId, fd.text.trim());
    toast("התקלה נסגרה", "ok");
    closeModal();
  },
  async freeze(fd) {
    await freezeTicket(S.openTicketId, fd.text.trim());
    S.tmode = null; rerenderTicketModal(true);
    toast("התקלה הוקפאה — לא יישלחו תזכורות");
  },
  async transfer(fd) {
    const u = userById(fd.to);
    if (!u) throw new Error("בחר נציג");
    await assignTx(S.openTicketId, u, { reason: (fd.reason || "").trim() });
    S.tmode = null; rerenderTicketModal(true);
    toast(`התקלה הועברה אל ${u.name}`, "ok");
  },

  async presence(fd) {
    const batch = writeBatch(db);
    const list = S.users.filter(canEditPresence);
    for (const u of list) {
      const on = fd["on_" + u.id];
      const from = fd["from_" + u.id], to = fd["to_" + u.id];
      if (on) {
        if (!from || !to || from >= to) throw new Error(`שעות לא תקינות עבור ${u.name}`);
        batch.update(doc(db, "users", u.id), { presence: { date: todayStr(), from, to, by: S.user.uid } });
      } else {
        batch.update(doc(db, "users", u.id), { presence: deleteField() });
      }
    }
    await batch.commit();
    closeModal();
    toast("הנוכחות עודכנה", "ok");
    setTimeout(autoAssignPending, 600);
  },

  async addUser(fd) {
    const username = normUser(fd.username);
    if (!validUsername(username)) throw new Error("שם משתמש: 2–30 תווים באנגלית, ספרות, נקודה, מקף או קו תחתון");
    if (S.users.some((u) => u.username === username)) throw new Error("שם המשתמש כבר קיים במערכת");
    const email = toEmail(username);
    const sec =getApps().find((a) => a.name === "sec") || initializeApp(firebaseConfig, "sec");
    const sAuth = getAuth(sec);
    const cred = await createUserWithEmailAndPassword(sAuth, email, fd.password);
    const uid = cred.user.uid;
    await signOut(sAuth);
    await setDoc(doc(db, "users", uid), {
      name: fd.name.trim(), username, email, role: fd.role, team: fd.role === "admin" ? null : fd.team,
      active: true, createdAt: Date.now()
    });
    closeModal();
    toast(`המשתמש ${fd.name.trim()} נוצר`, "ok");
  },
  async editUser(fd) {
    const self = fd.id === S.user.uid;
    const upd = { name: fd.name.trim() };
    if (!self) {
      upd.role = fd.role;
      upd.team = fd.role === "admin" ? null : fd.team;
      upd.active = !!fd.active;
    }
    await updateDoc(doc(db, "users", fd.id), upd);
    closeModal();
    toast("המשתמש עודכן", "ok");
  },

  async password(fd) {
    if (fd.pw1 !== fd.pw2) throw new Error("הסיסמאות אינן זהות");
    await updatePassword(auth.currentUser, fd.pw1);
    closeModal();
    toast("הסיסמה שונתה", "ok");
  }
};

document.addEventListener("submit", async (e) => {
  const f = e.target.closest("form[data-form]");
  if (!f) return;
  e.preventDefault();
  const fd = Object.fromEntries(new FormData(f));
  const btn = f.querySelector("button[type=submit]");
  if (btn) btn.disabled = true;
  try { await forms[f.dataset.form](fd, f); }
  catch (err) { console.error(err); toast(errMsg(err), "err"); }
  finally { if (btn && document.body.contains(btn)) btn.disabled = false; }
});

document.addEventListener("change", (e) => {
  if (e.target.id === "roleSel") $("#teamSel").disabled = e.target.value === "admin";
});

/* ============================== פעולות לחיצה ============================== */
async function run(fn, okMsg) {
  try { await fn(); if (okMsg) toast(okMsg, "ok"); }
  catch (e) { console.error(e); toast(errMsg(e), "err"); }
}

const handlers = {
  tab(el) { S.tab = el.dataset.tab; $("#view").dataset.tab = ""; renderAll({ skipModal: true }); },
  openTicket(el) { openTicketModal(el.dataset.id); },
  openTicketFromReminder(el) { dismissReminder(); S.tab = "tickets"; renderAll({ skipModal: true }); openTicketModal(el.dataset.id); },
  dismissReminder,
  closeModal,
  newTicket: openNewTicket,
  presenceModal: openPresenceModal,
  presenceAll() { document.querySelectorAll('#modalBody input[type=checkbox]').forEach((c) => { c.checked = true; }); },
  addUserModal() { openModal(userFormHtml(null), "user"); },
  editUser(el) { openModal(userFormHtml(userById(el.dataset.id)), "user"); },
  tmode(el) { S.tmode = el.dataset.mode || null; rerenderTicketModal(true); },
  unfreeze() { run(() => unfreezeTicket(S.openTicketId), "התקלה הופשרה"); },
  reopen() { run(() => reopenTicket(S.openTicketId), "התקלה נפתחה מחדש"); },
  logout() { signOut(auth); },
  changePw() {
    openModal(`<h2>שינוי סיסמה</h2><form data-form="password">
      <label>סיסמה חדשה<input type="password" name="pw1" required minlength="6" dir="ltr"></label>
      <label>אימות סיסמה<input type="password" name="pw2" required minlength="6" dir="ltr"></label>
      <button class="btn primary block" type="submit">שמור</button></form>`, "pw");
  },
  async notif() {
    if (!("Notification" in window)) return toast("הדפדפן לא תומך בהתראות");
    const r = await Notification.requestPermission();
    toast(r === "granted" ? "התראות הופעלו" : "ההתראות לא אושרו בדפדפן");
    renderAll({ skipModal: true });
  },
};

document.addEventListener("click", (e) => {
  const el = e.target.closest("[data-act]");
  if (!el) return;
  // לחיצה על רקע החלון סוגרת אותו
  const h = handlers[el.dataset.act];
  if (h) h(el, e);
});
$("#modal").addEventListener("mousedown", (e) => { if (e.target.id === "modal") closeModal(); });

/* ============================== כניסה והאזנה לנתונים ============================== */
function stopListeners() {
  unsubs.forEach((u) => u());
  unsubs = [];
  if (timer) { clearInterval(timer); timer = null; }
  S.users = []; S.open = []; S.closed = []; S.ready = false; S.seen = new Set();
  closeModal(); dismissReminder();
}

let authSeen = false;
async function boot(user) {
  authSeen = true;
  stopListeners();
  S.user = user; S.profile = null;
  if (!user) { show("loginView"); return; }
  try {
    const snap = await getDoc(doc(db, "users", user.uid));
    if (!snap.exists()) {
      const init = await getDoc(doc(db, "meta", "init"));
      if (!init.exists()) show("setupView");
      else blocked("החשבון שלך עדיין לא הוגדר במערכת. פנה למנהל המערכת.");
      return;
    }
    const prof = { id: snap.id, ...snap.data() };
    if (!prof.active) { blocked("החשבון שלך מושבת. פנה למנהל המערכת."); return; }
    S.profile = prof;
    startApp();
  } catch (e) {
    console.error(e);
    blocked(errMsg(e));
  }
}

function startApp() {
  show("appView");
  S.tab = "tickets";
  $("#view").dataset.tab = "";
  const onErr = (e) => { console.error(e); toast(errMsg(e), "err"); };

  unsubs.push(onSnapshot(collection(db, "users"), (snap) => {
    S.users = snap.docs.map((d) => ({ id: d.id, ...d.data() }));
    const mine = userById(S.user.uid);
    if (!mine || !mine.active) { blocked("החשבון שלך מושבת."); signOut(auth); return; }
    S.profile = mine;
    renderAll();
    autoAssignPending();
  }, onErr));

  unsubs.push(onSnapshot(
    query(collection(db, "tickets"), where("status", "in", ["unassigned", "open", "frozen"])),
    (snap) => {
      snap.docChanges().forEach((ch) => {
        if (ch.type === "removed") return;
        const t = ch.doc.data();
        const key = `${ch.doc.id}:${t.assignedAt}`;
        if (t.assignedTo === S.user.uid && t.status === "open" && !S.seen.has(key)) {
          S.seen.add(key);
          const last = (t.timeline || [])[(t.timeline || []).length - 1];
          if (S.ready && last && last.by !== S.user.uid) {
            toast(`תקלה #${t.number} שובצה אליך: ${t.subject}`, "ok");
            beep(2);
            sysNotify("תקלה חדשה שובצה אליך", `#${t.number} ${t.subject}\n${t.customer} · ${t.location}`);
          }
        }
      });
      S.open = snap.docs.map((d) => ({ id: d.id, ...d.data() }));
      S.ready = true;
      renderAll();
      autoAssignPending();
    }, onErr));

  unsubs.push(onSnapshot(
    query(collection(db, "tickets"), orderBy("closedAt", "desc"), limit(100)),
    (snap) => {
      S.closed = snap.docs.map((d) => ({ id: d.id, ...d.data() }));
      renderAll();
    }, onErr));

  timer = setInterval(() => {
    renderAll({ skipModal: true });
    checkReminders();
    autoAssignPending();
  }, TICK_MS);
}

/* ============================== התחלה ============================== */
if (!CONFIG_OK) {
  show("loginView");
  $("#configWarn").classList.remove("hidden");
} else {
  onAuthStateChanged(auth, boot, (e) => window.showBootErr?.(errMsg(e)));
  setTimeout(() => {
    if (!authSeen) window.showBootErr?.("אין תגובה מ-Firebase. בדוק את הערכים ב-firebase-config.js ואת החיבור לאינטרנט.");
  }, 8000);
}
