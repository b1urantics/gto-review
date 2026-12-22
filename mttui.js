/* GTO Hand Review: tournament screen. Uses window.MTT (mtt.js) for every decision; this file only collects the table and shows the answer.
   Chips are whole numbers. The set-up stays on this phone in localStorage ("gto-mtt"). */
(function () {
"use strict";
const PE = window.PE; if (!PE) return;
const KEY = "gto-mtt", SYM = ["♠", "♥", "♦", "♣"], SCLS = ["sp", "he", "di", "cl"], R = "23456789TJQKA";
const esc = s => String(s).replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const num = x => Number(x).toLocaleString("en-US"), pct = x => Math.round(x * 100) + "%";
const seats = n => PE.seatsFor(n);
const PRE = { "50/30/20": [50, 30, 20], "Top 5": [40, 25, 16, 11, 8], "Top 9": [28, 19, 14, 10.5, 8, 6.5, 5.5, 4.5, 4], "Winner takes all": [100] };
const blank = () => ({ n: 9, sb: 500, bb: 1000, ante: 1000, anteType: "bb", hero: "BTN", st: Array(9).fill(25000), left: 27, avg: 25000, pay: "Top 9", custom: "", mode: "icm" });
let S = blank(), V = { cards: [null, null], acts: [], edit: null, raise: null, setup: true, msg: "" };
const okCfg = o => o && Number.isInteger(o.n) && o.n >= 2 && o.n <= 9 && Array.isArray(o.st) && o.st.length === 9 && o.st.every(x => x > 0 && isFinite(x)) && o.bb > 0 && o.sb >= 0 && o.ante >= 0 && seats(o.n).includes(o.hero) && ["bb", "each", "none"].includes(o.anteType) && ["icm", "chip"].includes(o.mode);
try { const o = JSON.parse(localStorage.getItem(KEY) || "null"); if (okCfg(o)) S = Object.assign(blank(), o); } catch (e) { /* first use */ }
const save = () => { try { localStorage.setItem(KEY, JSON.stringify(S)); } catch (e) { /* storage full or blocked */ } };
const stackOf = p => S.st[seats(S.n).indexOf(p)];
function payouts() {
  if (S.pay === "Custom") { const a = S.custom.split(/[\s,\/]+/).map(Number).filter(x => x > 0 && isFinite(x)); return a.length ? a : null; }
  return PRE[S.pay] || PRE["Top 9"];
}
function input() {
  const pay = payouts();
  return { players: S.n, seats: seats(S.n).map(p => ({ pos: p, stack: stackOf(p) })), heroPos: S.hero, cards: V.cards.slice(), sb: S.sb, bb: S.bb, ante: S.anteType === "none" ? 0 : S.ante, anteType: S.anteType, acts: V.acts.slice(),
    tourney: { playersLeft: Math.max(S.n, S.left), paid: pay ? pay.length : 0, payouts: pay, avgStack: S.avg, mode: S.mode } };
}
let memoK = "", memoV = null;
function advise() {
  const q = input(), k = JSON.stringify(q); if (k === memoK) return memoV;
  let r; try { r = window.MTT.advise(q); } catch (e) { r = { error: String(e && e.message || e) }; }
  memoK = k; memoV = r; return r;
}
const card = c => c == null ? '<span class="pc empty">?</span>' : '<span class="pc static ' + SCLS[c & 3] + '">' + (R[c >> 2] === "T" ? "10" : R[c >> 2]) + "<i>" + SYM[c & 3] + "</i></span>";
const chips = (list, cur, act) => list.map(([v, l]) => '<button class="chip' + (v === cur ? " sel" : "") + '" data-a="' + act + '" data-v="' + v + '" aria-pressed="' + (v === cur) + '">' + l + "</button>").join("");
const field = (id, label, val) => '<label class="tm-f"><span>' + label + '</span><input id="tm-' + id + '" data-tm="' + id + '" inputmode="numeric" value="' + esc(val) + '"></label>';
function setupHTML() {
  const pay = payouts();
  let h = '<section class="card"><h2>Tournament<small>Blinds, stacks and payouts</small></h2><p class="lbl">Players at your table</p><div class="chips">' + chips([2, 3, 4, 5, 6, 7, 8, 9].map(k => [k, k]), S.n, "tm-n") + "</div>";
  h += '<p class="lbl">Blinds and ante, in chips</p><div class="tm-3">' + field("sb", "Small", S.sb) + field("bb", "Big", S.bb) + field("ante", "Ante", S.ante) + '</div><div class="chips">' + chips([["bb", "Big blind pays it"], ["each", "Everyone pays"], ["none", "No ante"]], S.anteType, "tm-at") + "</div>";
  h += '<p class="lbl">Your seat</p><div class="chips">' + chips(seats(S.n).map(p => [p, p]), S.hero, "tm-hero") + "</div>";
  h += '<p class="lbl">Stacks before blinds</p><div class="tm-3">' + seats(S.n).map((p, i) => field("s" + i, p + (p === S.hero ? " (you)" : ""), S.st[i])).join("") + "</div>";
  h += '<p class="lbl">Field</p><div class="tm-3">' + field("left", "Players left", S.left) + field("avg", "Average stack", S.avg) + '</div><p class="lbl">Payouts</p><div class="chips">' + chips(Object.keys(PRE).concat(["Custom"]).map(k => [k, k]), S.pay, "tm-pay") + "</div>";
  if (S.pay === "Custom") h += '<label class="tm-f"><span>Prizes from 1st down, separated by spaces</span><input id="tm-custom" data-tm="custom" value="' + esc(S.custom) + '" placeholder="100 60 40"></label>';
  h += '<p class="note">' + (pay ? pay.length + " places paid" + (S.left > pay.length ? ", " + (S.left - pay.length) + " to go before the money." : ". Everyone left is in the money.") : "Enter at least one prize.") + '</p><p class="lbl">Play for</p><div class="chips">' + chips([["icm", "Prize money (ICM)"], ["chip", "Chips only"]], S.mode, "tm-mode") + '</div><button class="btn" data-a="tm-go">Start hand</button></section>';
  return h;
}
function pickHTML() {
  const i = V.cards.indexOf(null); if (i < 0) return "";
  let h = '<p class="lbl">Tap your ' + (i ? "second" : "first") + ' card</p><div class="tm-deck">';
  for (let r = 12; r >= 0; r--) for (const s of [3, 2, 1, 0]) { const c = r * 4 + s; h += '<button class="' + SCLS[s] + '" data-a="tm-card" data-v="' + c + '"' + (V.cards.includes(c) ? " disabled" : "") + ' aria-label="' + R[r] + " of " + ["spades", "hearts", "diamonds", "clubs"][s] + '">' + (R[r] === "T" ? "10" : R[r]) + SYM[s] + "</button>"; }
  return h + "</div>";
}
function handHTML() {
  if (!window.MTT) return '<section class="card"><p class="note">The tournament engine did not load. Open the app once with a signal to get it.</p></section>';
  let h = '<section class="card"><h2>' + num(S.sb) + " / " + num(S.bb) + "<small>" + (S.anteType === "none" ? "No ante" : num(S.ante) + " ante") + " · you: " + S.hero + " with " + (stackOf(S.hero) / S.bb).toFixed(1) + ' bb</small></h2><div class="tm-cards">' + V.cards.map(card).join("") + "</div>" + pickHTML();
  if (V.acts.length) h += '<ol class="tm-log">' + V.acts.map(a => "<li><b>" + a.seat + (a.seat === S.hero ? " (you)" : "") + "</b> " + (a.type === "raise" ? (a.amt >= (stackOf(a.seat)) ? "all-in " : "raise to ") + num(a.amt) : a.type) + "</li>").join("") + "</ol>";
  if (V.cards.includes(null)) return h + '<button class="btn alt" data-a="tm-setup">Change table</button></section>';
  const r = advise(), nx = r && r.next;
  if (!r || r.error) return h + '<p class="note" role="alert">' + esc((r && r.error) || "No answer for this spot.") + '</p><div class="rowbtns"><button class="btn alt" data-a="tm-undo">Undo</button><button class="btn alt" data-a="tm-setup">Change table</button></div></section>';
  if (!nx && V.acts.some(a => a.type === "raise" && a.amt >= stackOf(a.seat) * 0.98)) h += '<p class="note">All-in before the flop. Deal the board, update the stacks, then tap Next hand.</p>';
  else if (!nx) h += '<p class="note">Preflop is finished. This screen covers preflop play. After the flop, treat the risk premium shown here as the extra equity you need before risking your stack.</p>';
  else if (nx.seat === S.hero && r.d) {
    const d = r.d, f = d.freqs || {};
    h += '<div class="vd fresh"><div class="vh"><span class="lbl">Your best play</span><span class="tag">' + (d.method === "solved" ? "Solved" : "Estimate") + '</span></div><p class="best">' + esc(d.bestLabel) + '</p><div class="fbar">';
    h += [["raise", "Raise", "r"], ["call", nx.toCall > 0 ? "Call" : "Check", "c"], ["fold", "Fold", "f"]].filter(x => f[x[0]] > 0.004).map(x => '<span class="tm-' + x[2] + '" style="flex:' + f[x[0]].toFixed(3) + '">' + x[1] + " " + pct(f[x[0]]) + "</span>").join("") + "</div>";
    if (d.metrics && d.metrics.length) h += '<dl class="mx">' + d.metrics.map(m => "<div><dt>" + esc(m[0]) + "</dt><dd>" + esc(m[1]) + "</dd></div>").join("") + "</dl>";
    h += '<p class="why">' + esc(d.why || "") + '</p><button class="btn" data-a="tm-do">I did this</button></div>';
  }
  if (nx) {
    h += '<p class="lbl">' + esc(nx.seat) + (nx.seat === S.hero ? " (you)" : "") + " to act" + (nx.toCall > 0 ? " · " + num(nx.toCall) + " to call" : "") + '</p><div class="chips">' + (nx.toCall > 0 ? '<button class="chip" data-a="tm-act" data-v="fold">Fold</button>' : "") + '<button class="chip" data-a="tm-act" data-v="call">' + (nx.toCall > 0 ? "Call" : "Check") + '</button><button class="chip" data-a="tm-act" data-v="raise">Raise…</button><button class="chip" data-a="tm-act" data-v="allin">All-in</button>' + (nx.seat !== S.hero && nx.toCall > 0 && !V.acts.some(a => a.seat === S.hero) ? '<button class="chip" data-a="tm-act" data-v="tome">Fold to me</button>' : "") + "</div>";
    if (V.raise != null) h += '<div class="tm-3"><label class="tm-f"><span>Raise to, in chips</span><input id="tm-raise" data-tm="raise" inputmode="numeric" value="' + esc(V.raise) + '"></label><button class="btn" data-a="tm-rok">Raise</button></div>';
  }
  if (V.msg) h += '<p class="note" role="alert">' + esc(V.msg) + "</p>";
  return h + '<div class="rowbtns"><button class="btn alt" data-a="tm-undo">Undo</button><button class="btn alt" data-a="tm-next">Next hand</button><button class="btn alt" data-a="tm-setup">Table</button></div></section>';
}
const foot = () => '<p class="foot">Preflop only. Casinos and online sites do not allow this kind of help while you play. Use it to study, or where everyone at the table has agreed.</p>';
const html = () => (V.setup ? setupHTML() : handHTML()) + foot();
function resetHand() { V.cards = [null, null]; V.acts = []; V.raise = null; V.msg = ""; }
function next() { const r = advise(); return r && !r.error ? r.next : null; }
function push(type, amt) { const n = next(); if (!n) return; V.msg = ""; const a = { seat: n.seat, type }; if (amt != null) a.amt = amt; V.acts.push(a); const r = advise(); if (r && r.error) { V.acts.pop(); V.msg = r.error; } else V.raise = null; }
const H = {
  "tm-n"(v) { S.n = +v; if (!seats(S.n).includes(S.hero)) S.hero = seats(S.n)[0]; resetHand(); save(); },
  "tm-at"(v) { S.anteType = v; save(); }, "tm-hero"(v) { S.hero = v; resetHand(); save(); }, "tm-pay"(v) { S.pay = v; save(); }, "tm-mode"(v) { S.mode = v; save(); },
  "tm-go"() { if (!payouts()) return; V.setup = false; save(); }, "tm-setup"() { V.setup = true; },
  "tm-card"(v) { const i = V.cards.indexOf(null); if (i >= 0 && !V.cards.includes(+v)) V.cards[i] = +v; },
  "tm-act"(v) {
    const n = next(); if (!n) return;
    if (v === "raise") { V.raise = String(n.minRaise || Math.round(2.2 * S.bb)); return; }
    if (v === "allin") return push("raise", stackOf(n.seat) - (S.anteType === "each" ? S.ante : S.anteType === "bb" && n.seat === "BB" ? S.ante : 0));
    if (v === "tome") { let g = 0; while (g++ < 9) { const k = next(); if (!k || k.seat === S.hero || !(k.toCall > 0)) break; push("fold"); } return; }
    push(v);
  },
  "tm-rok"() { const x = Math.round(+String(V.raise).replace(/[^0-9.]/g, "")); if (x > 0) push("raise", x); },
  "tm-do"() { const r = advise(), d = r && r.d; if (!d) return; const t = d.rec.type; push(t === "check" ? "call" : t, t === "raise" ? d.rec.amt : undefined); },
  "tm-undo"() { V.msg = ""; if (V.acts.length) V.acts.pop(); else V.cards = [null, null]; },
  "tm-next"() { const o = seats(S.n), i = o.indexOf(S.hero), st = S.st.slice(0, S.n); S.hero = o[(i - 1 + S.n) % S.n]; for (let k = 0; k < S.n; k++) S.st[(k - 1 + S.n) % S.n] = st[k]; resetHand(); save(); }
};
function onInput(el) {
  const k = el.dataset.tm, x = Math.round(+el.value.replace(/[^0-9.]/g, "")); if (!k) return;
  if (k === "raise") { V.raise = el.value; return; }
  if (k === "custom") S.custom = el.value.slice(0, 200);
  else if (/^s\d$/.test(k)) { if (x > 0) S.st[+k[1]] = x; }
  else if (["sb", "ante"].includes(k)) { if (x >= 0) S[k] = x; } else if (x > 0) S[k] = x;
  save();
}
document.addEventListener("input", e => { if (e.target && e.target.dataset && e.target.dataset.tm) onInput(e.target); });
try { const st = document.createElement("style"); st.textContent = `
.tm-3{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:8px;align-items:end}
.tm-f{display:flex;flex-direction:column;gap:4px;font-size:12.5px;color:var(--muted)}
.tm-f input{width:100%;min-height:46px;box-sizing:border-box;font:600 16px var(--font-mono);background:var(--sunk);color:var(--ink);border:1px solid var(--line);border-radius:12px;padding:8px 10px}
.tm-cards{display:flex;gap:10px;justify-content:center;padding:8px 0}
.tm-cards .empty{display:inline-flex;align-items:center;justify-content:center;border:1px dashed var(--line);border-radius:10px;color:var(--muted)}
.tm-deck{display:grid;grid-template-columns:repeat(4,1fr);gap:5px}
.tm-deck button{min-height:44px;border-radius:9px;border:1px solid var(--line);background:#f5f3ec;font:700 17px var(--font-body);color:#16181d}
.tm-deck button.he{color:#c22b2b}.tm-deck button.di{color:#1f5fc4}.tm-deck button.cl{color:#1c7a3d}.tm-deck button:disabled{opacity:.25}
.tm-log{margin:0;padding:0;list-style:none;display:flex;flex-wrap:wrap;gap:6px;font-size:13.5px;color:var(--muted)}
.tm-log li{background:var(--sunk);border:1px solid var(--line);border-radius:9px;padding:5px 9px}.tm-log b{color:var(--ink)}
.vd .fbar .tm-r,.vd .fbar .tm-c,.vd .fbar .tm-f{display:block;min-width:0;overflow:hidden;text-align:center;font:700 12.5px/30px var(--font-body);color:#07120d;white-space:nowrap}
.tm-r{background:var(--raise)}.tm-c{background:var(--call)}.fbar span.tm-f{background:#8d9aa8}
`; document.head.appendChild(st); } catch (e) { /* no DOM */ }
const ICON = '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M7 4h10v5a5 5 0 0 1-10 0z"/><path d="M7 5.5H4a3 3 0 0 0 3 4M17 5.5h3a3 3 0 0 1-3 4M12 14v4M8.5 20h7"/></svg>';
window.Tourney = { html, H, ICON, valid: okCfg, snapshot: () => JSON.parse(JSON.stringify(S)), restore: o => { if (okCfg(o)) { S = Object.assign(blank(), o); save(); } }, _test: { get S() { return S; }, V, advise, input } };
})();
