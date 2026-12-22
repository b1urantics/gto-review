/* Native postflop solver: JS wrapper around core.wasm.
   createNativeSolver(spot, opts, wasmBytes) -> same object as PE.deepSolverCreate, or null when it cannot run here (caller falls back to JS).
   solveRiverNative(spot, iters, tick, preview, wasmBytes) -> same object as PE.solveRiver (without _root/_hands), or null.
   Self-contained: works in a Worker, on the main thread and in Node. */
(function (root) {
"use strict";
const BB = 0.5, CHIP = 0.25;                                   // same chip grid as the engine
const chipTo = (x, cap) => x >= cap - 0.01 ? cap : Math.min(cap, Math.round(x * BB / CHIP) * CHIP / BB);
const SWAPS = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
const swapCard = (c, g) => { const s = c & 3, [x, y] = SWAPS[g]; return s === x ? (c & ~3) | y : s === y ? (c & ~3) | x : c; };

/* ---------- module ---------- */
let lastBytes = null, lastMod = null;
function toBytes(b) {
  if (typeof b !== "string") return b;
  if (typeof atob === "function") { const s = atob(b), u = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) u[i] = s.charCodeAt(i); return u; }
  return Uint8Array.from(Buffer.from(b, "base64"));
}
function moduleOf(bytes) {
  if (bytes && bytes === lastBytes) return lastMod;
  if (typeof WebAssembly === "undefined" || !bytes) return null;
  try { const m = bytes instanceof WebAssembly.Module ? bytes : new WebAssembly.Module(toBytes(bytes)); lastBytes = bytes; lastMod = m; return m; } catch (e) { return null; }   // no SIMD -> compile error -> null
}

/* ---------- hands ---------- */
function rawHands(R, board, must, floor) {
  const used = new Uint8Array(52); board.forEach(c => (used[c] = 1));
  let mx = 0; for (let i = 0; i < R.n; i++) if (R.w[i] > mx && !used[R.c1[i]] && !used[R.c2[i]]) mx = R.w[i];
  const m0 = must ? Math.min(must[0], must[1]) : -1, m1 = must ? Math.max(must[0], must[1]) : -1, items = []; let mine = null;
  let mxAll = 0; for (let i = 0; i < R.n; i++) if (R.w[i] > mxAll) mxAll = R.w[i]; mx = mxAll;   // the engine measures against the whole range
  for (let i = 0; i < R.n; i++) {
    const a = Math.min(R.c1[i], R.c2[i]), b = Math.max(R.c1[i], R.c2[i]); if (used[a] || used[b]) continue;
    if (a === m0 && b === m1) { mine = { a, b, w: Math.max(R.w[i], 0.015 * mx), e: R.eq ? R.eq[i] : 0, mine: true }; continue; }
    if (!(R.w[i] >= floor * mx) || !(R.w[i] > 0)) continue;
    items.push({ a, b, w: R.w[i], e: R.eq ? R.eq[i] : 0 });
  }
  if (must && !mine) mine = { a: m0, b: m1, w: 0.015 * (mx || 1), e: 0, mine: true };
  return { items, mine, mx };
}
const handKey = (a, b) => Math.min(a, b) * 52 + Math.max(a, b);
const symmetric = (items, g) => { const m = new Map(items.map(x => [handKey(x.a, x.b), x.w])); return items.every(x => { const y = m.get(handKey(swapCard(x.a, g), swapCard(x.b, g))); return y !== undefined && Math.abs(y - x.w) <= 1e-5 * Math.max(x.w, y); }); };
/* hands sorted by strength, an evenly spaced sample when there are more than `cap`. With suit swaps, whole orbits are kept together. */
function pickHands(R, board, must, cap, swaps, floor, thin) {
  const r = rawHands(R, board, must, floor); let items = r.items; const mine = r.mine;
  if (swaps.length) {
    const byKey = new Map(items.concat(mine ? [mine] : []).map(x => [handKey(x.a, x.b), x])), done = new Set(), orbits = [];
    for (const x of byKey.values()) { if (done.has(x)) continue;
      const o = [x]; done.add(x);
      for (let q = 0; q < o.length; q++) for (const g of swaps) { const a = swapCard(o[q].a, g), b = swapCard(o[q].b, g); let y = byKey.get(handKey(a, b)); if (!y) { y = { a: Math.min(a, b), b: Math.max(a, b), w: o[q].w, e: o[q].e }; byKey.set(handKey(a, b), y); } if (!done.has(y)) { done.add(y); o.push(y); } }
      const has = o.some(y => y.mine), w = Math.max(...o.map(y => y.w)), e = o.reduce((s, y) => s + y.e, 0) / o.length; o.forEach(y => { y.w = w; }); orbits.push({ o, w: w * o.length, e, has }); }
    let kept = orbits; const count = orbits.reduce((s, x) => s + x.o.length, 0);
    if (count > cap) {
      const keep = orbits.filter(x => x.has), rest = orbits.filter(x => !x.has).sort((x, y) => y.e - x.e), room = Math.max(8, Math.floor((cap - keep.reduce((s, x) => s + x.o.length, 0)) / (count / orbits.length)));
      const tot = rest.reduce((s, x) => s + x.w, 0), step = tot / room; let cum = 0, next = step / 2; kept = keep;
      for (const x of rest) { cum += x.w; let k = 0; while (cum > next) { k++; next += step; } if (k) { x.o.forEach(y => { y.w = k * step / x.o.length; }); kept.push(x); } }
    }
    items = kept.flatMap(x => x.o);
  } else {
    const room = cap - (mine ? 1 : 0);
    if (items.length > room) {
      if (R.eq && thin) {
        items.sort((x, y) => y.e - x.e); let tot = 0; for (const x of items) tot += x.w;
        const step = tot / room, kept = []; let cum = 0, next = step / 2;
        for (const x of items) { cum += x.w; let k = 0; while (cum > next) { k++; next += step; } if (k) kept.push({ a: x.a, b: x.b, w: k * step }); }
        items = kept;
      } else { items.sort((x, y) => y.w - x.w); items = items.slice(0, room); }
    }
    if (mine) items.push(mine);
  }
  return { n: items.length, c1: Uint8Array.from(items, x => x.a), c2: Uint8Array.from(items, x => x.b), w: Float32Array.from(items, x => x.w / (r.mx || 1)) };
}

/* ---------- betting trees (same rules as the engine's buildStreetTree) ---------- */
function streetTree(P0, S, base, sizes, maxRaise, path, onClose, counter) {
  const same = (x, y) => Math.abs(x - y) < 0.011;
  function node(p, c, nRaise, checked, pi) {
    const opp = 1 - p, toCall = c[opp] - c[p], pot = P0 + c[0] + c[1], N = { p, acts: [], kids: [], c: c.slice() }; counter.nodes++;
    const actual = path && pi >= 0 && pi < path.length ? path[pi] : null, room = S - c[p];
    if (toCall <= 0) {
      N.acts.push({ type: "check" }); N.kids.push(checked ? onClose(c.slice(), false) : node(opp, c, nRaise, true, actual && actual.type === "check" ? pi + 1 : -1));
      if (room > 0.01) {
        let tots = sizes.map(f => Math.min(room, f * pot)).map(x => c[p] + (x >= 0.8 * room ? room : chipTo(Math.max(1, x), room)));
        if (actual && actual.type === "bet") { const a = base + Math.min(S - base, actual.amt); let k = -1; tots.forEach((x, i) => { if (Math.abs(x - a) / Math.max(0.01, a - base) < 0.15) k = i; }); if (k >= 0) tots[k] = a; else tots.push(a); }
        tots = tots.filter((x, i, arr) => x > c[p] && arr.findIndex(y => same(x, y)) === i).sort((x, y) => x - y);
        for (const T of tots) { const cc = c.slice(); cc[p] = T; N.acts.push({ type: "bet", amt: T - base }); N.kids.push(node(opp, cc, 0, false, actual && actual.type === "bet" && same(base + Math.min(S - base, actual.amt), T) ? pi + 1 : -1)); }
      }
    } else {
      N.acts.push({ type: "fold" }); N.kids.push({ term: "fold", c: c.slice(), folder: p });
      const cc = c.slice(); cc[p] = c[opp]; N.acts.push({ type: "call" }); N.kids.push(onClose(cc, cc[p] >= S - 0.01));
      const isRaise = actual && actual.type === "raise";
      if (c[opp] < S - 0.01 && (nRaise < maxRaise || isRaise)) {
        let T = nRaise === 0 ? base + chipTo(Math.max(3 * (c[opp] - base), c[opp] - base + 0.4 * (P0 + 2 * c[opp])), S - base) : S; if (T - base >= 0.78 * (S - base)) T = S; if (isRaise) T = base + Math.min(S - base, actual.amt);
        const c2 = c.slice(); c2[p] = T; N.acts.push({ type: "raise", amt: T - base }); N.kids.push(node(opp, c2, nRaise + 1, false, isRaise ? pi + 1 : -1));
      }
    }
    return N;
  }
  return node(0, [base, base], 0, false, path ? 0 : -1);
}
function riverRootTree(P0, S, path, sizes) {   // the engine's buildRiverTree
  let count = 0; const same = (x, y) => Math.abs(x - y) < 0.011;
  function node(p, c, nRaise, checked, pi) {
    const opp = 1 - p, toCall = c[opp] - c[p], pot = P0 + c[0] + c[1], N = { p, acts: [], kids: [], c: c.slice(), id: count++ };
    const actual = pi >= 0 && pi < path.length ? path[pi] : null;
    if (toCall <= 0) {
      N.acts.push({ type: "check" }); N.kids.push(checked ? { term: "show", c: c.slice() } : node(opp, c, nRaise, true, actual && actual.type === "check" ? pi + 1 : -1));
      let z = sizes.map(f => Math.min(S, f * pot)).map(x => (x >= 0.8 * S ? S : chipTo(Math.max(1, x), S)));
      if (actual && actual.type === "bet") { const a = Math.min(S, actual.amt); let k = -1; z.forEach((x, i) => { if (Math.abs(x - a) / a < 0.15) k = i; }); if (k >= 0) z[k] = a; else z.push(a); }
      z = z.filter((x, i, arr) => x > 0 && arr.findIndex(y => same(x, y)) === i).sort((x, y) => x - y);
      for (const b of z) { const cc = c.slice(); cc[p] = b; N.acts.push({ type: "bet", amt: b }); N.kids.push(node(opp, cc, 0, false, actual && actual.type === "bet" && same(Math.min(S, actual.amt), b) ? pi + 1 : -1)); }
    } else {
      N.acts.push({ type: "fold" }); N.kids.push({ term: "fold", c: c.slice(), folder: p });
      const cc = c.slice(); cc[p] = c[opp]; N.acts.push({ type: "call" }); N.kids.push({ term: "show", c: cc });
      const isRaise = actual && actual.type === "raise";
      if (c[opp] < S - 0.01 && (nRaise < 2 || isRaise)) {
        let T = nRaise === 0 ? chipTo(Math.max(3 * c[opp], c[opp] + 0.4 * (P0 + 2 * c[opp])), S) : S; if (T >= 0.78 * S) T = S; if (isRaise) T = Math.min(S, actual.amt);
        const c2 = c.slice(); c2[p] = T; N.acts.push({ type: "raise", amt: T }); N.kids.push(node(opp, c2, nRaise + 1, false, isRaise ? pi + 1 : -1));
      }
    }
    return N;
  }
  const r = node(0, [0, 0], 0, false, 0); r.count = count; return r;
}

/* share of the opponent's range that arrives after the last play, according to the solution; tiny values mean "this never happens in theory" */
function childReach(N, k, heroIdx, r, strat) {
  if (N.p === heroIdx) return r; const f = strat(N), n = r.w.length, w = new Float64Array(n); let t = 0, b = 0;
  for (let i = 0; i < n; i++) { w[i] = r.w[i] * f[k * n + i]; t += w[i]; b += r.w[i]; } return { w, x: r.x * (b > 0 ? t / b : 0) };
}
/* ---------- build the problem in wasm memory ---------- */
const TYPE = { fold: 1, show: 2 };
function build(o, mod) {
  /* o: {board, hands[2], P0, S, tree, heroIdx, hi, total, measure, tbatch, rbatch, base, buckets, swaps, turns, rivers, maxMB, onTick} */
  const { board, hands, tree } = o, nb = board.length;
  let maxA = 2; const L = [{ nodes: [], kids: [] }, { nodes: [], kids: [] }], fcs = [], rcs = [];
  const flat = (N, lv) => {   // preorder; children after parents
    const q = L[lv], id = q.nodes.length, e = { N, kid0: 0, type: N.term ? TYPE[N.term] : N.chance ? 3 : 0, ref: 0 }; q.nodes.push(e); N._id = id; N._lv = lv;
    if (e.type === 3) {
      if (N.chance === "turn") { const f = { allin: N.allin ? 1 : 0, root: -1, c: N.c[0], node: id }; e.ref = fcs.length; fcs.push(f); if (!N.allin) f.sub = N.sub; }
      else { e.ref = rcs.length; rcs.push({ allin: N.allin ? 1 : 0, group: -1, lane: 0, c: N.c[0], node: id, sub: N.sub }); }
    } else if (e.type === 0) { maxA = Math.max(maxA, N.acts.length); const ks = N.kids.map(k => flat(k, lv)); e.kid0 = q.kids.length; q.kids.push(...ks); }
    return id;
  };
  flat(tree, 0); for (const f of fcs) if (f.sub) f.root = flat(f.sub, 1);
  // river trees of the same shape are solved four at a time
  const shape = N => N.term ? N.term[0] + (N.term === "fold" ? N.folder : "") : "(" + N.p + N.kids.map(shape).join("") + ")", bins = new Map();
  rcs.forEach((r, i) => { if (r.allin) return; const s = shape(r.sub); if (!bins.has(s)) bins.set(s, []); bins.get(s).push(i); });
  const ln = [], kn = [], groups = [];
  for (const list of bins.values()) for (let i = 0; i < list.length; i += 4) {
    const rc = [0, 1, 2, 3].map(k => i + k < list.length ? list[i + k] : -1), g = { rc, size: 0, root: 0 };
    const go = Ns => { const N = Ns[0], id = ln.length, e = { type: N.term ? TYPE[N.term] : 0, p: N.p || 0, na: 0, kid0: 0, off: 0, folder: N.folder || 0, c0: Ns.map(x => x.c[0]), c1: Ns.map(x => x.c[1]) }; ln.push(e); if (nb === 5) N._ln = id;
      if (!e.type) { e.na = N.acts.length; maxA = Math.max(maxA, e.na); e.off = g.size; if (nb === 5) N._off = g.size; g.size += e.na; const ks = N.kids.map((_, k) => go(Ns.map(x => x.kids[k]))); e.kid0 = kn.length; kn.push(...ks); }
      return id; };
    g.root = go(rc.map(k => rcs[k < 0 ? rc[0] : k].sub)); rc.forEach((k, l) => { if (k >= 0) { rcs[k].group = groups.length; rcs[k].lane = l; } }); groups.push(g);
  }
  // memory check before anything is allocated
  const NP = (Math.max(hands[0].n, hands[1].n) + 8) & ~3, NB = o.buckets && o.buckets < NP ? o.buckets : 0, nRun = o.rivers.reduce((s, d) => s + d.c.length, 0), m2 = o.measure ? 2 : 1, KC = NB && o.classes ? o.classes : 0, slots = KC ? KC * o.turns.c.length : nRun;
  const gs = groups.reduce((s, g) => s + g.size, 0), l1a = L[1].nodes.reduce((s, e) => s + (e.type ? 0 : e.N.acts.length), 0);
  const anyAllin = rcs.some(r => r.allin), est = gs * (NB || NP) * 16 * slots * m2 + l1a * NP * 4 * o.turns.c.length * m2 + (o.base ? 2 * fcs.length * o.turns.c.length * NP * 4 : 0) + (anyAllin ? o.turns.c.length * (hands[0].n + hands[1].n) * (NP + 8) : 0) + Math.min(nRun, 1176) * NP * 20 + L[1].nodes.length * NP * 24 + 4e6;
  if (est > (o.maxMB || 3500) * 1048576) { const e = new Error("too big: " + Math.round(est / 1048576) + " MB"); e.mb = est / 1048576; throw e; }
  let onTick = null; const X = new WebAssembly.Instance(mod, { env: { tick: () => { if (onTick) onTick(); } } }).exports;
  const put = (T, arr) => { const a = T.from(arr), p = X.alloc(a.byteLength + 16); new T(X.memory.buffer, p, a.length).set(a); return p; };
  const mix = (n, w, f) => { const p = X.alloc(n * w * 4 + 16), I = new Int32Array(X.memory.buffer, p, n * w), F = new Float32Array(X.memory.buffer, p, n * w); for (let i = 0; i < n; i++) f(i, (k, v) => { I[i * w + k] = v; }, (k, v) => { F[i * w + k] = v; }); return p; };
  const nodes = q => mix(q.nodes.length, 8, (i, I, F) => { const e = q.nodes[i]; I(0, e.type); I(1, e.N.p || 0); I(2, e.type ? 0 : e.N.acts.length); I(3, e.kid0); I(4, e.ref); I(5, e.N.folder || 0); F(6, e.N.c[0]); F(7, e.N.c[1]); });
  const pL0 = nodes(L[0]), pL1 = nodes(L[1]), pLN = mix(ln.length, 14, (i, I, F) => { const e = ln[i]; I(0, e.type); I(1, e.p); I(2, e.na); I(3, e.kid0); I(4, e.off); I(5, e.folder); for (let l = 0; l < 4; l++) { F(6 + l, e.c0[l]); F(10 + l, e.c1[l]); } });
  const pF = mix(fcs.length, 4, (i, I, F) => { I(0, fcs[i].allin); I(1, fcs[i].root); F(2, fcs[i].c); I(3, fcs[i].node); }), pR = mix(rcs.length, 5, (i, I, F) => { const r = rcs[i]; I(0, r.allin); I(1, r.group); I(2, r.lane); F(3, r.c); I(4, r.node); });
  const pG = mix(groups.length, 7, (i, I) => { const g = groups[i]; I(0, g.root); I(1, g.size); g.rc.forEach((k, l) => I(3 + l, k)); });
  const q = [nb, ...board, ...new Array(5 - nb).fill(0), hands[0].n, hands[1].n, NB, o.heroIdx, o.hi, o.total, o.measure ? 1 : 0, o.tbatch || 0, o.rbatch || 0, o.base ? 1 : 0, maxA, L[0].nodes.length, L[1].nodes.length, ln.length, fcs.length, rcs.length, groups.length,
    pL0, pL1, pLN, put(Int32Array, L[0].kids), put(Int32Array, L[1].kids), put(Int32Array, kn), pF, pR, pG];
  for (const f of ["c1", "c2"]) for (const p of [0, 1]) q.push(put(Uint8Array, hands[p][f]));
  for (const p of [0, 1]) { const a = new Float32Array(NP); a.set(hands[p].w); q.push(put(Float32Array, a)); }
  for (const p of [0, 1]) { const h = hands[p], at = new Map(); for (let i = 0; i < h.n; i++) at.set(handKey(h.c1[i], h.c2[i]), i);
    for (let g = 0; g < 6; g++) q.push(o.swaps.includes(g) ? put(Uint16Array, Array.from({ length: h.n }, (_, i) => at.get(handKey(swapCard(h.c1[i], g), swapCard(h.c2[i], g))))) : 0); }
  const deals = []; for (const d of [o.turns, ...o.rivers]) { const m0 = [0], m = []; d.m.forEach(x => { m.push(...x); m0.push(m.length); }); deals.push(d.c.length, d.D, put(Int32Array, d.c), put(Float32Array, d.w), put(Int32Array, m0), put(Int32Array, m)); }
  q.push(put(Int32Array, deals)); q.push(KC); X.setup(put(Int32Array, q), put(Float32Array, [o.P0, o.S, o.gamma || 2])); X.init2();
  return { X, NP, nRun, L, setTick: f => { onTick = f; }, est, lnodes: ln.length, allins: rcs.filter(r => r.allin).length, unit: 0, groups: groups.length, live: rcs.filter(r => !r.allin).length };
}
/* chance cards; with suit symmetry one card stands for its whole orbit */
function dealAll(deck, swaps) {
  const seen = new Set(), c = [], m = [];
  for (const x of deck) { if (seen.has(x)) continue; const mem = [-1]; seen.add(x); for (const g of swaps) { const y = swapCard(x, g); if (y !== x && !seen.has(y)) { seen.add(y); mem.push(g); } } c.push(x); m.push(mem); }
  return { c, m, w: c.map(() => 1), D: deck.length };
}
function dealSample(deck, K, salt) { const s = root.PE.sampleCards(deck, K, salt); return { c: s.c, w: Array.from(s.w), m: s.c.map(() => [-1]), D: deck.length }; }

function createNativeSolver(spot, opts, wasmBytes) {
  opts = opts || {}; const mod = moduleOf(wasmBytes); if (!mod) return null;
  const t00 = Date.now(), heroIdx = spot.heroFirst ? 0 : 1, P0 = spot.pot, S = spot.stack, board = spot.board, nb = board.length, flop = nb === 3, cap = opts.cap || 1326;
  if (nb !== 3 && nb !== 4) return null;
  const floor = opts.floor || (opts.thin === false ? 0.04 : 0.01), R = []; R[heroIdx] = spot.H; R[1 - heroIdx] = spot.V;
  // suits that look the same on the board and in both ranges are interchangeable
  const ranksIn = s => board.filter(c => (c & 3) === s).map(c => c >> 2).sort().join();
  let swaps = []; if (opts.iso !== false) { const raw = R.map(x => { const r = rawHands(x, board, null, floor); return r.items; });
    swaps = [0, 1, 2, 3, 4, 5].filter(g => ranksIn(SWAPS[g][0]) === ranksIn(SWAPS[g][1]) && symmetric(raw[0], g) && symmetric(raw[1], g)); }
  const hands = [0, 1].map(p => pickHands(R[p], board, p === heroIdx ? spot.hero : null, cap, swaps, floor, opts.thin !== false));
  if (hands[0].n < 2 || hands[1].n < 2) return null;
  const used = new Uint8Array(52); board.forEach(c => (used[c] = 1)); const deck = []; for (let c = 0; c < 52; c++) if (!used[c]) deck.push(c);
  const sampled = flop && (opts.turns && opts.turns < deck.length), rsamp = opts.rivers && opts.rivers < deck.length - (flop ? 1 : 0);
  if (sampled || rsamp) swaps = [];
  const turns = !flop ? { c: [-1], w: [1], m: [[-1]], D: 1 } : sampled ? dealSample(deck, opts.turns, 0) : dealAll(deck, swaps);
  const rivers = turns.c.map((t, ti) => { const d = deck.filter(c => c !== t); return rsamp ? dealSample(d, opts.rivers, ti * 5 + 1) : dealAll(d, t < 0 ? swaps : swaps.filter(g => !SWAPS[g].includes(t & 3))); });
  const counter = { nodes: 0 }, sz = opts.sizes || {}, rz = opts.raises || {}, mr = { flop: rz.flop || 1, turn: rz.turn !== undefined ? rz.turn : flop && opts.turnRaise === false ? 0 : 1, river: rz.river !== undefined ? rz.river : opts.riverRaise === false ? 0 : 1 };
  const sF = sz.flop || [0.33, 0.75], sT = sz.turn || [0.66], sR = sz.river || [0.75];
  const closeTurn = (c, allin) => ({ chance: "river", c, allin, sub: allin ? null : streetTree(P0, S, c[0], sR, mr.river, null, c2 => ({ term: "show", c: c2 }), counter) });
  const closeFlop = (c, allin) => ({ chance: "turn", c, allin, sub: allin ? null : streetTree(P0, S, c[0], sT, mr.turn, null, closeTurn, counter) });
  const tree = streetTree(P0, S, 0, flop ? sF : sT, flop ? mr.flop : mr.turn || 1, spot.path, flop ? closeFlop : closeTurn, counter);
  const H = hands[heroIdx], a0 = Math.min(...spot.hero), b0 = Math.max(...spot.hero); let hi = -1; for (let i = 0; i < H.n; i++) if (H.c1[i] === a0 && H.c2[i] === b0) hi = i;
  let B; try { B = build({ board, hands, tree, P0, S, heroIdx, hi, total: 1e9, measure: !!opts.measure, tbatch: opts.turnBatch, rbatch: opts.batch, base: opts.baseline, buckets: flop ? opts.buckets : opts.turnBuckets, classes: flop ? opts.classes : 0, gamma: opts.gamma, swaps, turns, rivers, maxMB: opts.maxMB }, mod); }
  catch (e) { if (opts.strict) throw e; return null; }   // out of memory, or over opts.maxMB: use the JS solver
  // opts.work: a fixed amount of computing (about sandbox milliseconds) instead of a fixed count, so small games iterate more and big ones do not stall
  const tbN = opts.turnBatch && opts.turnBatch < turns.c.length ? opts.turnBatch : turns.c.length, rbN = Math.min(opts.batch || 99, rivers[0].c.length);
  const unit = tbN * ((hands[0].n + hands[1].n) * (B.lnodes * rbN + B.L[1].nodes.length * 0.6 + 12) + B.allins * hands[0].n * hands[1].n * 0.05) * 4.6e-6 + 0.04;
  const total = opts.iters || (opts.work ? Math.max(opts.minIters || 200, Math.min(opts.maxIters || 1500, Math.round(opts.work / unit))) : 100); B.X.setTotal(total);
  const X = B.X, NP = B.NP, tb = opts.turnBatch && opts.turnBatch < turns.c.length ? opts.turnBatch : turns.c.length, perIter = flop ? 2 * tb : 1; let ticks = 0, onTick = null, busy = false;
  B.setTick(() => { ticks++; if (onTick) onTick(); });
  let priors = 0; try { priors = applyPrior(spot, opts, X, tree, hands, heroIdx, NP, S, swaps, N => N._id); } catch (e) { if (opts.strict) throw e; return null; }
  const F32 = (p, n) => new Float32Array(X.memory.buffer, p, n);
  const row = (N, i) => { const s = F32(X.nodeSum(N._id), N.acts.length * NP), f = N.acts.map((_, k) => s[k * NP + i]); let t = 0; for (const x of f) t += x; return f.map(x => t > 0 ? x / t : 1 / f.length); };
  const strategy = N => { const n = hands[N.p].n, a = N.acts.length, out = new Float32Array(a * n); for (let i = 0; i < n; i++) row(N, i).forEach((x, k) => { out[k * n + i] = x; }); return out; };
  function lateValue(N, k) {
    const m = X.nodeMass(N._id); if (X.nodeVisits(N._id) < Math.max(3, api.total * 0.125) || m < 1e-6) return;
    if (N.acts[k].type === "fold") return 0; const v = F32(X.nodeCf(N._id), N.acts.length)[k] / m + N.c[heroIdx]; if (Number.isFinite(v)) return v;
  }
  const acts = N => { const f = row(N, hi); return N.acts.map((x, k) => ({ type: x.type, amt: x.amt, allin: x.amt !== undefined && x.amt >= S - 0.01, toCall: N.c[1 - heroIdx] - N.c[heroIdx], pot: P0 + N.c[0] + N.c[1], lateEV: lateValue(N, k), freq: f[k], own: f[k] })); };
  const all = flop ? deck.length * (deck.length - 1) : deck.length, orb = d => d.m.reduce((s, x) => s + x.length, 0);
  const covered = flop ? turns.c.reduce((s, _, i) => s + turns.m[i].length * orb(rivers[i]), 0) : orb(rivers[0]);
  const api = { iter: 0, total, hands: [hands[0].n, hands[1].n], runouts: covered, allRunouts: all, nodes: counter.nodes, ms: 0, street: flop ? "flop" : "turn", native: true, stored: B.nRun, iso: swaps.length, lines: B.live, setupMs: 0, unit,
    get mb() { return X.memory.buffer.byteLength / 1048576; },
    progress() { return Math.min(1, (api.iter + (busy ? Math.min(0.999, ticks / perIter) : 0)) / api.total); },
    set tick(f) { onTick = f; }, _root: tree, _hands: hands, _hero: heroIdx, _x: X, strategy,
    step(k) { const t0 = Date.now(); for (let q = 0; q < k && api.iter < api.total; q++) { ticks = 0; busy = true; X.iterate(api.iter + 1); busy = false; api.iter++; } api.ms += Date.now() - t0; return api.iter >= api.total; },
    /* needs opts.measure: best response of each seat to the other's average strategy, as % of the pot (0 = exact equilibrium of this tree) */
    exploitability() { if (!opts.measure) return null; const br = [0, 1].map(p => X.evaluate(p, 1, 0)), ev = [0, 1].map(p => X.evaluate(p, 2, 0)); return { pct: 50 * (br[0] + br[1] - P0) / P0, br, ev, sum: ev[0] + ev[1], pot: P0 }; },
    /* fix one seat's root-street strategy (for testing how much a strategy loses when everything after it is played well) */
    lock(p, get) { const go = N => { if (!N || N.term || N.chance) return; if (N.p === p) { const a = N.acts.length, n = hands[p].n, f = get(N, hands[p]), ptr = X.lockNode(p, N._id), A = F32(ptr, a * NP); for (let k = 0; k < a; k++) for (let i = 0; i < n; i++) A[k * NP + i] = f[k * n + i]; } N.kids.forEach(go); }; go(tree); },
    result() {
      const list = []; let N = tree, pi = 0;
      while (N && !N.term && !N.chance) {
        if (N.p === heroIdx && hi >= 0) list.push({ acts: acts(N) });
        if (pi >= spot.path.length) break;
        const act = spot.path[pi]; let k = -1; N.acts.forEach((x, q) => { if (x.type === act.type && (x.amt === undefined || Math.abs(x.amt - Math.min(S, act.amt)) < 0.011)) k = q; });
        if (k < 0) break; N = N.kids[k]; pi++;
      }
      const map = [], path = [], start = { w: hands[1 - heroIdx].w, x: 1 }; const walk = (M, r) => { if (!M || M.term || M.chance) return; if (M.p === heroIdx && hi >= 0) map.push({ path: path.slice(), acts: acts(M), reach: r.x }); M.acts.forEach((x, k) => { path.push(x.amt === undefined ? { type: x.type } : { type: x.type, amt: x.amt }); walk(M.kids[k], childReach(M, k, heroIdx, r, strategy)); path.pop(); }); }; walk(tree, start);
      return { list, map, ms: api.ms, iters: api.iter, hands: api.hands, batch: opts.batch, runouts: api.runouts, allRunouts: api.allRunouts, street: api.street, native: true, priors };
    } };
  api.setupMs = Date.now() - t00; return api;
}

/* Mix a realistic betting range (spot.prior: [{n: index in the played line, r: chance each villain combo makes that play}]) into the villain's plays on the
   line that was actually taken. Without it, a bet the equilibrium never makes reaches the hero with an arbitrary range. */
function applyPrior(spot, opts, X, tree, hands, heroIdx, NP, S, swaps, idOf) {
  if (!spot.prior || !spot.prior.length || opts.prior === 0) return 0;
  const lam = opts.prior || 0.2, v = 1 - heroIdx, h = hands[v], V = spot.V; let N = tree, used = 0;
  for (let pi = 0; pi < spot.path.length && N && !N.term && !N.chance; pi++) {
    const act = spot.path[pi]; let k = -1; N.acts.forEach((x, q) => { if (x.type === act.type && (x.amt === undefined || Math.abs(x.amt - Math.min(S, act.amt)) < 0.011)) k = q; }); if (k < 0) break;
    const P = spot.prior.find(z => z.n === pi);
    if (N.p === v && P) {
      const m = new Map(); for (let i = 0; i < V.n; i++) m.set(Math.min(V.c1[i], V.c2[i]) * 64 + Math.max(V.c1[i], V.c2[i]), P.r[i]);
      const get = (a, b) => m.get(Math.min(a, b) * 64 + Math.max(a, b)), val = new Float64Array(h.n);
      for (let i = 0; i < h.n; i++) {   // hands that are the same up to suits must get the same number
        const seen = new Set([Math.min(h.c1[i], h.c2[i]) * 64 + Math.max(h.c1[i], h.c2[i])]), q = [[h.c1[i], h.c2[i]]]; let s = 0, c = 0;
        for (let z = 0; z < q.length; z++) { const g0 = get(q[z][0], q[z][1]); if (g0 !== undefined) { s += g0; c++; } for (const g of swaps) { const a = swapCard(q[z][0], g), b = swapCard(q[z][1], g), key = Math.min(a, b) * 64 + Math.max(a, b); if (!seen.has(key)) { seen.add(key); q.push([a, b]); } } }
        val[i] = c ? Math.max(0, Math.min(1, s / c)) : 0;
      }
      const a = N.acts.length, A = new Float32Array(X.memory.buffer, X.setPrior(idOf(N), a, lam), a * NP); for (let i = 0; i < h.n; i++) for (let q = 0; q < a; q++) A[q * NP + i] = q === k ? val[i] : (1 - val[i]) / Math.max(1, a - 1); used++;
    }
    N = N.kids[k];
  }
  return used;
}

function solveRiverNative(spot, iters, tick, preview, wasmBytes, opts) {
  opts = opts || {}; const mod = moduleOf(wasmBytes); if (!mod || spot.board.length !== 5) return null;
  const t0 = Date.now(), heroIdx = spot.heroFirst ? 0 : 1, P0 = spot.pot, S = spot.stack, R = []; R[heroIdx] = spot.H; R[1 - heroIdx] = spot.V;
  const hands = [0, 1].map(p => pickHands(R[p], spot.board, p === heroIdx ? spot.hero : null, 1326, [], 0.01, false)); if (hands[0].n < 2 || hands[1].n < 2) return null;
  const sub = riverRootTree(P0, S, spot.path, opts.sizes || [0.33, 0.75, 1, 1.5]), tree = { chance: "river", c: [0, 0], allin: false, sub };
  const H = hands[heroIdx], a0 = Math.min(...spot.hero), b0 = Math.max(...spot.hero); let hi = -1; for (let i = 0; i < H.n; i++) if (H.c1[i] === a0 && H.c2[i] === b0) hi = i;
  const one = { c: [-1], w: [1], m: [[-1]], D: 1 }; let B; try { B = build({ board: spot.board, hands, tree, P0, S, heroIdx, hi, total: 1e9, gamma: 3, measure: true, swaps: [], turns: one, rivers: [one], maxMB: 600 }, mod); } catch (e) { if (opts.strict) throw e; return null; }
  const X = B.X, NP = B.NP, adaptive = iters === 0, T = adaptive ? 896 : (iters || 250); let gap = null, done = 0, hasVal = false;
  const priors = applyPrior(spot, opts, X, sub, hands, heroIdx, NP, S, [], N => N._ln);
  const audit = () => { const v = priors ? X.evaluate(0, 1, 0) + X.evaluate(1, 1, 0) : X.evaluate(0, 1, 1) + X.evaluate(1, 1, 1); if (priors) X.evaluate(heroIdx, 1, 1); hasVal = true; return Math.max(0, 50 * (v - P0) / P0); };
  const maxA = (() => { let m = 2; (function w(N) { if (N.term) return; m = Math.max(m, N.acts.length); N.kids.forEach(w); })(sub); return m; })();
  const table = N => { const s = new Float32Array(X.memory.buffer, X.riverSum(), 0), base = X.riverSum() / 4 + N._off * NP * 4, F = new Float32Array(X.memory.buffer); return (k, r) => F[base + (k * NP + r) * 4]; };
  const rowS = (p, i) => X.rowOf(p, i);
  function read(it) {
    const hr = hi < 0 ? -1 : rowS(heroIdx, hi);
    const acts = N => { const g = table(N), f = N.acts.map((_, k) => g(k, hr)); let t = 0; for (const x of f) t += x; const m = hasVal ? new Float64Array(X.memory.buffer, X.riverMass(), N._ln + 1)[N._ln] : 0, cf = m > 1e-8 ? new Float32Array(X.memory.buffer, X.riverCf() + N._ln * maxA * 4, N.acts.length) : null;
      return N.acts.map((x, k) => ({ type: x.type, amt: x.amt, allin: x.amt !== undefined && x.amt >= S - 0.01, toCall: N.c[1 - heroIdx] - N.c[heroIdx], pot: P0 + N.c[0] + N.c[1], value: cf ? cf[k] / m + N.c[heroIdx] : undefined, freq: t > 0 ? f[k] / t : 1 / f.length })); };
    const list = []; let N = sub, pi = 0;
    while (N && !N.term) { if (N.p === heroIdx && hr >= 0) list.push({ acts: acts(N) }); if (pi >= spot.path.length) break; const act = spot.path[pi]; let k = -1; N.acts.forEach((x, q) => { if (x.type === act.type && (x.amt === undefined || Math.abs(x.amt - Math.min(S, act.amt)) < 0.011)) k = q; }); if (k < 0) break; N = N.kids[k]; pi++; }
    const strat = M => { const nn = hands[M.p].n, a = M.acts.length, g = table(M), o = new Float32Array(a * nn); for (let i = 0; i < nn; i++) { const q = rowS(M.p, i); let t = 0; for (let k = 0; k < a; k++) t += g(k, q); for (let k = 0; k < a; k++) o[k * nn + i] = t > 0 ? g(k, q) / t : 1 / a; } return o; };
    const map = [], path = []; const walk = (M, r) => { if (M.term) return; if (M.p === heroIdx && hr >= 0) map.push({ path: path.slice(), acts: acts(M), reach: r.x }); M.acts.forEach((x, k) => { path.push(x.amt === undefined ? { type: x.type } : { type: x.type, amt: x.amt }); walk(M.kids[k], childReach(M, k, heroIdx, r, strat)); path.pop(); }); }; walk(sub, { w: hands[1 - heroIdx].w, x: 1 });
    const r = { list, map, gap: priors ? null : gap, ms: Date.now() - t0, hands: [hands[0].n, hands[1].n], nodes: sub.count, iters: it, native: true, priors };
    if (opts.debug) { r._root = sub; r._hands = hands; r.ev = [0, 1].map(p => X.evaluate(p, 2, 0)); r._strategy = M => { const n = hands[M.p].n, a = M.acts.length, g = table(M), o = new Float32Array(a * n); for (let i = 0; i < n; i++) { const q = rowS(M.p, i); let t = 0; for (let k = 0; k < a; k++) t += g(k, q); for (let k = 0; k < a; k++) o[k * n + i] = t > 0 ? g(k, q) / t : 1 / a; } return o; }; }
    return r;
  }
  for (let t = 1; t <= T; t++) { X.iterate(t); done = t; if (tick) tick(t / T); if (preview && t === 128 && T > 128) preview(read(t)); if (adaptive && t >= 384 && t % 128 === 0) { gap = audit(); if (gap <= 0.025) break; } }
  if (!adaptive && T >= 128) gap = audit(); if (tick && done < T) tick(1);
  return read(done);
}
root.createNativeSolver = createNativeSolver; root.solveRiverNative = solveRiverNative;
if (typeof module !== "undefined" && module.exports) module.exports = { createNativeSolver, solveRiverNative };
})(typeof globalThis !== "undefined" ? globalThis : self);
