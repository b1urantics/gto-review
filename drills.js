/* GTO Hand Review: preflop drills.
   Deals a preflop spot, you pick an action, it grades you against the app's own preflop charts (window.PE.chart):
   5–9 player cash, $0.25/$0.50 with $25 stacks (50 big blinds), no rake, the same charts as the Charts tab.
   Stats stay on this phone in localStorage ("gto-drills"); nothing is sent anywhere. */
(function () {
"use strict";
const PE = window.PE; if (!PE) return;
let POS=PE.POS, ORDER=POS, POST={}, size=6, straddle="";
const KEY = "gto-drills";
const SYM = ["♠", "♥", "♦", "♣"], SCLS = ["sp", "he", "di", "cl"];
const MODES = [["mix", "Mixed"], ["open", "Opening"], ["vsopen", "Facing an open"], ["vs3bet", "Facing a 3-bet"], ["vs4bet", "Facing a shove"], ["miss", "My misses"]];
const MIXW = { open: 35, vsopen: 35, vs3bet: 18, vs4bet: 12 };
const SCN = { open: "Opening", vsopen: "Facing an open", vs3bet: "Facing a 3-bet", vs4bet: "Facing a shove" };
const SEATN = { LJ:"the lojack (LJ)", UTG1:"UTG+1", UTG2:"UTG+2", UTG: "UTG", HJ: "the hijack (HJ)", CO: "the cutoff (CO)", BTN: "the button (BTN)", SB: "the small blind (SB)", BB: "the big blind (BB)" };
const esc = s => String(s).replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const pct = x => Math.round(x * 100) + "%";
const idx = p => ORDER.indexOf(p);
const dollars = bb=>"$"+(bb/2).toFixed(2);
const openTo = p=>dollars((straddle?2:1)*(idx(p)===size-2?3:2.5));
const policy = (a,b)=>PE.fromBook(ORDER,straddle?2:1,POST,a,b);
const threeTo = (p,a)=>dollars(policy(a,p).b);

/* ---------- saved stats (this phone only) ---------- */
function blank() { return { v: 1, n: 0, ok: 0, streak: 0, best: 0, seat: {}, kind: {}, miss: {}, recent: [] }; }
function valid(s){
  const num=x=>Number.isSafeInteger(x)&&x>=0, result=x=>x&&num(x.n)&&num(x.ok)&&x.ok<=x.n;
  if(!s || s.v!==1 || !result(s) || !num(s.streak) || !num(s.best) || !Array.isArray(s.recent) || !s.recent.every(x=>x===0||x===1))return false;
  for(const k of ["seat","kind","miss"])if(!s[k]||typeof s[k]!=="object"||Array.isArray(s[k]))return false;
  return [s.seat,s.kind].every(g=>Object.values(g).every(result)) && Object.entries(s.miss).every(([k,x])=>num(x)&&/#\d{1,3}$/.test(k)&&+k.split("#")[1]<169);
}
function load() { try { const s = JSON.parse(localStorage.getItem(KEY) || "null"); if(valid(s)) return Object.assign(blank(), s); } catch (e) { /* fresh start */ } return blank(); }
function save() { try { localStorage.setItem(KEY, JSON.stringify(S)); } catch (e) { window.dispatchEvent(new Event("storagewarning")); } }
let S = load();
const D = { filters:false,mode: "mix", seat: "any", q: null, ans: null, reset: false, last: "" };

/* ---------- spots ---------- */
let SPOTS=[];
function setTable(n,sd){
  if(!Number.isInteger(n)||n<5||n>9||!["","UTG","BTN"].includes(sd))return;
  POS=PE.seatsFor(n);size=n;straddle=sd;
  const cut=sd==="BTN"?POS.indexOf("BTN")+1:sd?1:0;
  ORDER=POS.slice(cut).concat(POS.slice(0,cut));
  POST=Object.fromEntries(["SB","BB",...POS.slice(0,-2)].map((p,i)=>[p,i]));
  SPOTS=[];
  for(const a of ORDER.slice(0,-1)){
    SPOTS.push({sc:"open",hero:a,a});
    for(const b of ORDER.slice(idx(a)+1)){
      const t=policy(a,b);
      if(!t)continue;
      SPOTS.push({sc:"vsopen",hero:b,a:b,b:a,all:t.b===50});
      SPOTS.push({sc:"vs3bet",hero:a,a,b,all:t.b===50});
      if(t.b<50)SPOTS.push({sc:"vs4bet",hero:b,a});
    }
  }
  D.q=D.ans=null;D.seat="any";D.last="";
  if(D.mode==="miss"&&!missList().length)D.mode="mix";
}
const prefix=()=>size===6&&!straddle?"":size+straddle+"/";
const spotKey = p => prefix()+p.sc + "|" + p.hero + "|" + (p.a || "") + "|" + (p.b || "");
function spotsFor(mode, seat) { return SPOTS.filter(p => (mode === "mix" || p.sc === mode) && (seat === "any" || p.hero === seat)); }
function table(p) {
  const o=p.sc==="vsopen"?p.b:p.a,d=p.sc==="open"?null:p.sc==="vsopen"?p.a:p.sc==="vs4bet"?p.hero:p.b;
  const t=policy(o,d);
  if(p.sc==="open")return {r:t.open};
  if(p.sc==="vsopen")return {r:t.three,c:t.flat};
  if(p.sc==="vs3bet"&&p.all){
    const paid=x=>x==="SB"?.5:x==="BB"?1:straddle&&x===ORDER.at(-1)?2:0;
    const dead=(straddle?3.5:1.5)-paid(o)-paid(d);
    return {c:(p.response??=PE.brCall(t.three,t.o+t.b+dead,t.b-t.o,0))};
  }
  if(p.sc==="vs3bet")return {r:t.jam,c:t.call};
  return {c:t.vsJam};
}
setTable(6,"");
function mix(t, i) { const r = t.r ? t.r[i] : 0, c = t.c ? t.c[i] : 0; return { r, c, f: Math.max(0, 1 - r - c) }; }
function top(m) { return m.r >= m.c && m.r >= m.f ? "r" : m.c >= m.f ? "c" : "f"; }

/* Hands you play and hands just outside the range come up far more often than clear folds, so the drill isn't mostly 72o. */
function weights(t) {
  const w = new Float64Array(169);
  for (let i = 0; i < 169; i++) {
    const row = Math.floor(i / 13), col = i % 13, m = mix(t, i), tp = top(m);
    const combos = row === col ? 6 : row < col ? 4 : 12;
    let edge = Math.max(m.r, m.c, m.f) < 0.85;
    for (const [dr, dc] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      const r2 = row + dr, c2 = col + dc; if (edge || r2 < 0 || r2 > 12 || c2 < 0 || c2 > 12) continue;
      if (top(mix(t, r2 * 13 + c2)) !== tp) edge = true;
    }
    w[i] = combos * (m.f < 0.85 ? 8 : edge ? 6 : 0.5);
  }
  return w;
}
function pickW(w) { let tot = 0; for (const x of w) tot += x; let r = Math.random() * tot; for (let i = 0; i < w.length; i++) { r -= w[i]; if (r <= 0) return i; } return w.length - 1; }
function suits(name) {
  const s1 = Math.floor(Math.random() * 4); let s2 = s1;
  if (name.length === 2 || name[2] === "o") while (s2 === s1) s2 = Math.floor(Math.random() * 4);
  return [[name[0], s1], [name[1], s2]];
}
function deal() {
  D.ans = null; D.reset = false;
  let p, i;
  if (D.mode === "miss") {
    const list = missList().filter(x => D.seat === "any" || x.p.hero === D.seat);
    if (!list.length) { D.q = null; return; }
    let w = list.map(x => x.n), k = pickW(w);
    if (list.length > 1 && list[k].id === D.last) k = (k + 1) % list.length;
    p = list[k].p; i = list[k].i;
  } else {
    let sp = spotsFor(D.mode, D.seat); if (!sp.length) { D.q = null; return; }
    if (D.mode === "mix") {   // in mixed drills, openings and facing an open come up most
      const kinds = Object.keys(MIXW).filter(k => sp.some(x => x.sc === k)), kk = kinds[pickW(kinds.map(k => MIXW[k]))];
      sp = sp.filter(x => x.sc === kk);
    }
    for (let tries = 0; tries < 4; tries++) { p = sp[Math.floor(Math.random() * sp.length)]; i = pickW(weights(table(p))); if (spotKey(p) + "#" + i !== D.last) break; }
  }
  D.last = spotKey(p) + "#" + i;
  D.q = { p, i, cards: suits(PE.className(i)) };
}

/* ---------- misses ---------- */
function missList() {
  const out = [];
  for (const id in S.miss) {
    const [k, ci] = id.split("#"), p = SPOTS.find(x => spotKey(x) === k);
    if (p && S.miss[id] > 0) out.push({ id, p, i: +ci, n: S.miss[id] });
  }
  return out.sort((x, y) => y.n - x.n);
}

/* ---------- answering ---------- */
function actions(p) {
  if (p.sc === "open") return [["f", "Fold"], ["r", "Raise to " + openTo(p.hero)]];
  if (p.sc === "vsopen") return [["f", "Fold"], ["c", "Call"], ["r", p.all?"Shove $25":"3-bet to " + threeTo(p.hero,p.sc==="vsopen"?p.b:p.a)]];
  if (p.sc === "vs3bet"&&p.all)return [["f","Fold"],["c","Call all-in"]];
  if (p.sc === "vs3bet") return [["f", "Fold"], ["c", "Call"], ["r", "4-bet all-in"]];
  return [["f", "Fold"], ["c", "Call all-in"]];
}
const ACTN = { open: { r: "raise", c: "call", f: "fold" }, vsopen: { r: "3-bet", c: "call", f: "fold" }, vs3bet: { r: "4-bet all-in", c: "call", f: "fold" }, vs4bet: { r: "raise", c: "call", f: "fold" } };
function mixText(p, m) {
  const n = ACTN[p.sc], parts = [];
  for (const k of ["r", "c", "f"]) if (m[k] > 0.005) parts.push(n[k] + " " + pct(m[k]));
  return parts.join(", ");
}
function grade(m, k) {
  const x = m[k], best = Math.max(m.r, m.c, m.f);
  if (x >= best - 0.001 || x >= 0.4) return "right";
  if (x >= 0.15) return "mixed";
  return "wrong";
}
function answer(k) {
  const q = D.q; if (!q || D.ans) return;
  const m = mix(table(q.p), q.i), g = grade(m, k), ok = g !== "wrong", id = spotKey(q.p) + "#" + q.i;
  D.ans = { k, g, m };
  S.n++; if (ok) S.ok++;
  S.streak = ok ? S.streak + 1 : 0; if (S.streak > S.best) S.best = S.streak;
  const bump = (o, key) => { const e = o[key] || (o[key] = { n: 0, ok: 0 }); e.n++; if (ok) e.ok++; };
  bump(S.seat, prefix()+q.p.hero); bump(S.kind, q.p.sc); bump(S.seat, prefix()+q.p.sc + ":" + q.p.hero);
  if (!ok) S.miss[id] = (S.miss[id] || 0) + 1;
  else if (S.miss[id]) { S.miss[id] -= 1; if (S.miss[id] <= 0) delete S.miss[id]; }
  const ids = Object.keys(S.miss); if (ids.length > 60) { ids.sort((x, y) => S.miss[x] - S.miss[y]); for (const x of ids.slice(0, ids.length - 60)) delete S.miss[x]; }
  S.recent.push(ok ? 1 : 0); if (S.recent.length > 50) S.recent.shift();
  save();
}

/* ---------- drawing ---------- */
function situation(p) {
  if (p.sc === "open") return "Action is on you in " + SEATN[p.hero] + ". Do you open?";
  if (p.sc === "vsopen") return p.b + " opens to " + openTo(p.b) + (idx(p.a) - idx(p.b) > 1 ? " and it folds to you" : "") + ". You're in " + SEATN[p.a] + ".";
  if(p.sc==="vs3bet"&&p.all)return "You open "+p.a+" to "+openTo(p.a)+". "+p.b+" shoves for $25. Action is back on you.";
  if (p.sc === "vs3bet") return "You open " + p.a + " to " + openTo(p.a) + ". " + p.b + " 3-bets to " + threeTo(p.b,p.a) + " and it folds back to you.";
  return p.a + " opens to " + openTo(p.a) + ", you 3-bet to " + threeTo(p.hero,p.sc==="vsopen"?p.b:p.a) + " from " + p.hero + ", and " + p.a + " goes all-in for $25.";
}
function cardsHTML(cards) { return '<div class="dr-cards">' + cards.map(([r, s]) => '<span class="pc ' + SCLS[s] + '">' + r + "<i>" + SYM[s] + "</i></span>").join("") + "</div>"; }
function gridHTML(t, hero) {
  let h = '<div class="grid">';
  for (let i = 0; i < 169; i++) {
    const m = mix(t, i), A = Math.round(m.r * 100), B = Math.round((m.r + m.c) * 100);
    const bg = A + B === 0 ? "" : ' style="background:linear-gradient(90deg,var(--raise) 0 ' + A + "%,var(--call) " + A + "% " + B + "%,var(--fold) " + B + '% 100%)"';
    h += '<span class="' + (m.r + m.c >= 0.5 ? "on" : "") + (i === hero ? " hero" : "") + '"' + bg + ">" + PE.className(i) + "</span>";
  }
  return h + "</div>";
}
function legendHTML(p, t) {
  const n = ACTN[p.sc], cap = s => s[0].toUpperCase() + s.slice(1);
  return '<div class="legend">' + (t.r ? '<span><i style="background:var(--raise)"></i>' + cap(n.r) + "</span>" : "") + (t.c ? '<span><i style="background:var(--call)"></i>' + cap(n.c) + "</span>" : "") + '<span><i style="background:var(--fold)"></i>Fold</span></div>';
}
const rate = e => (e && e.n ? pct(e.ok / e.n) : "–");
function statsHTML() {
  const rec = S.recent.length ? S.recent.reduce((a, b) => a + b, 0) / S.recent.length : null;
  let s = '<div class="dr-score"><div><b>' + S.streak + "</b><span>Streak</span></div><div><b>" + S.best + "</b><span>Best streak</span></div><div><b>" + (S.n ? pct(S.ok / S.n) : "–") + "</b><span>" + S.n + " answered</span></div></div>";
  if (rec != null && S.recent.length >= 10) s += '<p class="note">Last ' + S.recent.length + " hands: " + pct(rec) + " right.</p>";
  return s;
}
function bySeatHTML() {
  const kind = D.mode === "mix" || D.mode === "miss" ? null : D.mode;
  let s = '<section class="card"><h2>By seat<small>' + esc(kind ? SCN[kind] : "All drills") + "</small></h2>";
  if (!S.n) return s + '<p class="note">Answer a few hands and your accuracy by seat shows up here.</p></section>';
  s += '<div class="dr-seats">';
  for (const p of POS) {
    const e = kind ? S.seat[prefix()+kind + ":" + p] : S.seat[prefix()+p], v = e && e.n ? e.ok / e.n : 0;
    s += '<div class="dr-row"><span>' + p + '</span><i><em style="width:' + (e && e.n ? Math.round(v * 100) : 0) + '%"></em></i><b>' + rate(e) + "</b><small>" + (e ? e.n : 0) + "</small></div>";
  }
  s += "</div>";
  if (!kind) {
    s += '<div class="dr-seats">';
    for (const k in SCN) { const e = S.kind[k], v = e && e.n ? e.ok / e.n : 0; s += '<div class="dr-row wide"><span>' + SCN[k] + '</span><i><em style="width:' + Math.round(v * 100) + '%"></em></i><b>' + rate(e) + "</b><small>" + (e ? e.n : 0) + "</small></div>"; }
    s += "</div>";
  }
  const ml = missList().slice(0, 5);
  if (ml.length) {
    s += '<div><p class="lbl">Most missed</p>';
    for (const x of ml) s += '<p class="dr-miss"><b>' + PE.className(x.i) + "</b> " + esc(spotName(x.p)) + "<small>" + x.n + "×</small></p>";
    s += '<p class="note">Get one right and it drops down the list. Pick "My misses" to drill only these.</p></div>';
  }
  s += D.reset
    ? '<div class="chips"><button class="chip" data-a="dr-reset" data-v="yes">Yes, clear my drill stats</button><button class="chip ghost" data-a="dr-reset" data-v="no">Keep them</button></div>'
    : '<div class="chips"><button class="chip ghost" data-a="dr-reset" data-v="ask">Reset drill stats</button></div>';
  return s + "</section>";
}
function spotName(p) {
  if (p.sc === "open") return p.hero + " open";
  if (p.sc === "vsopen") return p.a + " vs " + p.b + " open";
  if (p.sc === "vs3bet") return p.a + " open vs " + p.b + " 3-bet";
  return p.hero + " 3-bet vs " + p.a + " shove";
}
function html() {
  if (!D.q || (D.mode !== "miss" && !spotsFor(D.mode, D.seat).some(p => p === D.q.p))) deal();
  let s = '<section class="card"><h2>Preflop drills<small>'+size+' players · $25</small></h2>';
  const group=(action,pairs,current)=>'<div class="dr-group">'+pairs.map(([k,l])=>'<button class="chip'+(k===current?" sel":"")+'" data-a="'+action+'" data-v="'+k+'" aria-pressed="'+(k===current)+'">'+l+'</button>').join("")+'</div>';
  s+=group("dr-size",[5,6,7,8,9].map(n=>[n,n]),size);
  s+=group("dr-straddle",[["","No straddle"],["UTG","UTG $1"],["BTN","BTN $1"]],straddle);

  const filter=(MODES.find(x=>x[0]===D.mode)||MODES[0])[1]+" · "+(D.seat==="any"?"Any seat":D.seat);
  s+='<button class="dr-filter" data-a="dr-filters" aria-expanded="'+D.filters+'"><b>'+filter+'</b><span>'+(D.filters?'Done':'Filters')+'</span></button>';
  if(D.filters){
  s += '<div><p class="lbl">Drill</p><div class="chips">';
  const nMiss = missList().length;
  for (const [k, l] of MODES) s += '<button class="chip' + (D.mode === k ? " sel" : "") + '" data-a="dr-mode" data-v="' + k + '"' + (k === "miss" && !nMiss ? " disabled" : "") + ">" + l + (k === "miss" && nMiss ? " · " + nMiss : "") + "</button>";
  s += '</div></div><div><p class="lbl">Your seat</p><div class="chips">';
  const avail = seat => (D.mode === "miss" ? missList().some(x => seat === "any" || x.p.hero === seat) : spotsFor(D.mode, seat).length > 0);
  for (const p of ["any"].concat(POS)) s += '<button class="chip' + (D.seat === p ? " sel" : "") + '" data-a="dr-seat" data-v="' + p + '"' + (avail(p) ? "" : " disabled") + ">" + (p === "any" ? "Any" : p) + "</button>";
  s += "</div></div>";
  }
  s+="</section>";

  const q = D.q;
  if (!q) return s + '<section class="card"><p class="note">' + (D.mode === "miss" ? "No misses left for this seat. Nice work." : "There is no " + esc((SCN[D.mode] || "").toLowerCase()) + " spot from that seat. Pick another seat.") + "</p></section>" + foot();
  const t = table(q.p), name = PE.className(q.i);
  s += '<section class="card dr-spot"><h2>' + esc(q.p.hero) + "<small>" + esc(SCN[q.p.sc]) + "</small></h2>";
  s += '<p class="ctx">' + esc((straddle?ORDER.at(-1)+" straddles $1. ":"")+situation(q.p)) + "</p>" + cardsHTML(q.cards);
  if (!D.ans) {
    s += '<div class="dr-acts">' + actions(q.p).map(([k, l]) => '<button class="btn' + (k === "f" ? " alt" : "") + '" data-a="dr-ans" data-v="' + k + '">' + esc(l) + "</button>").join("") + "</div>";
  } else {
    const a = D.ans, mine = actions(q.p).find(x => x[0] === a.k)[1];
    const head = a.g === "right" ? "✓ Right" : a.g === "mixed" ? "≈ Fine, it's a mix" : "✕ Not this one";
    s += '<div class="dr-verdict ' + a.g + '"><b>' + head + "</b><span>You chose " + esc(mine.toLowerCase()) + ". The chart plays " + name + " here: " + esc(mixText(q.p, a.m)) + ".</span></div>";
    s += '<button class="btn" data-a="dr-next">Next hand</button>';
    s += "<details" + (a.g === "right" ? "" : " open") + '><summary>' + esc(spotName(q.p)) + " chart</summary>" + gridHTML(t, q.i) + legendHTML(q.p, t) + "</details>";
  }
  return s + "</section>" + statsHTML() + bySeatHTML() + foot();
}
function foot() {
  return '<p class="foot">50bb cash · No rake · $0.25 chips. Grades use the 50bb preflop model and estimated call values. Misses and seat accuracy follow this table setting. The streak covers all tables.</p>';
}

/* ---------- styles ---------- */
const css = `
.dr-filter{background:var(--sunk);border:1px solid var(--line);border-radius:13px;display:flex;align-items:center;justify-content:space-between;gap:10px;padding:9px 12px;min-height:44px;text-align:left;font-size:14px}
.dr-filter span{color:var(--call);font-weight:650}
.dr-group{display:grid;grid-auto-flow:column;grid-auto-columns:minmax(0,1fr);gap:5px}
.dr-group .chip{font-size:14px;padding:6px 2px;min-height:44px}
.dr-cards{padding:18px 0 24px;background:radial-gradient(ellipse,#0c5157a1,transparent 70%)}
.dr-cards .pc{width:68px;height:94px}.dr-cards .pc:first-child{transform:rotate(-7deg)}.dr-cards .pc+ .pc{transform:rotate(7deg)}

.dr-cards{display:flex;gap:10px;justify-content:center;padding:4px 0}
.dr-acts{display:grid;grid-auto-flow:column;grid-auto-columns:1fr;gap:8px}
.dr-acts .btn{padding:10px 6px;font-size:15px}
.dr-score{display:grid;grid-template-columns:repeat(3,1fr);gap:8px}
.dr-score div{background:var(--sunk);border:1px solid var(--line);border-radius:14px;padding:10px 6px;text-align:center;display:flex;flex-direction:column;gap:5px}
.dr-score b{font:800 28px/1 var(--font-display);color:var(--gold2);font-variant-numeric:tabular-nums}
.dr-score span{font-size:12px;color:var(--muted)}
.dr-verdict{border-radius:14px;padding:12px 14px;display:flex;flex-direction:column;gap:4px;border:1px solid var(--line);background:var(--sunk);font-size:15px}
.dr-verdict b{font:800 22px/1.1 var(--font-display);text-transform:uppercase;letter-spacing:.04em}
.dr-verdict.right{border-color:rgba(53,197,146,.55)}.dr-verdict.right b{color:var(--call)}
.dr-verdict.mixed{border-color:rgba(233,196,106,.55)}.dr-verdict.mixed b{color:var(--gold2)}
.dr-verdict.wrong{border-color:rgba(255,107,74,.55)}.dr-verdict.wrong b{color:var(--raise)}
.dr-spot details summary{cursor:pointer;color:var(--muted);font-size:14px;margin-bottom:10px}
.dr-spot details[open] summary{margin-bottom:10px}
.dr-spot details .legend{margin-top:10px}
.dr-seats{display:flex;flex-direction:column;gap:8px}
.dr-row{display:grid;grid-template-columns:44px 1fr 48px 34px;align-items:center;gap:10px;font:500 14px var(--font-mono)}
.dr-row.wide{grid-template-columns:120px 1fr 48px 34px;font-family:var(--font-body)}
.dr-row i{height:10px;border-radius:5px;background:var(--sunk);border:1px solid var(--line);overflow:hidden}
.dr-row em{display:block;height:100%;background:linear-gradient(90deg,var(--gold),var(--gold2))}
.dr-row b{text-align:right;font-variant-numeric:tabular-nums}
.dr-row small{text-align:right;color:var(--muted)}
.dr-miss{margin:0 0 6px;font-size:14.5px;display:flex;gap:8px;align-items:baseline}
.dr-miss b{font-family:var(--font-mono);color:var(--gold2);min-width:40px}
.dr-miss small{margin-left:auto;color:var(--muted);font-family:var(--font-mono)}
`;
try { const st = document.createElement("style"); st.textContent = css; document.head.appendChild(st); } catch (e) { /* no DOM */ }

const ICON = '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="8.5"/><circle cx="12" cy="12" r="4.5"/><circle cx="12" cy="12" r="0.8"/></svg>';
const H = {
  "dr-filters"(){D.filters=!D.filters},
  "dr-size"(v){setTable(+v,straddle)},
  "dr-straddle"(v){setTable(size,v||"")},
  "dr-mode"(v) { if (D.mode !== v) { D.mode = v; D.q = null; } },
  "dr-seat"(v) { if (D.seat !== v) { D.seat = v; D.q = null; } },
  "dr-ans"(v) {D.filters=false;answer(v);},
  "dr-next"() { deal(); },
  "dr-reset"(v) { if (v === "ask") D.reset = true; else if (v === "yes") { S = blank(); save(); D.reset = false; if (D.mode === "miss") { D.mode = "mix"; D.q = null; } } else D.reset = false; }
};
window.Drills = {valid, snapshot:()=>JSON.parse(JSON.stringify(S)),restore:s=>{if(valid(s)){S=s;D.q=D.ans=null;D.mode="mix";D.seat="any"}}, html, H, ICON, _test: { D, get S() { return S; }, get SPOTS(){return SPOTS}, setTable, actions, situation, deal, answer, mix, table, grade } };
})();
