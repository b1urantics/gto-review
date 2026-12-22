/* Heads-up postflop solver core: discounted CFR over public trees, vectorised two ways.
   Root street and turn trees: SIMD across hands. River trees: SIMD across four betting lines that share a run-out,
   so card removal and showdown sweeps vectorise too. Freestanding: own bump allocator over growable memory. */
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned int u32; typedef short i16;
typedef float v4 __attribute__((vector_size(16))); typedef int i4 __attribute__((vector_size(16)));
typedef short s8v __attribute__((vector_size(16)));
#define EX(n) __attribute__((export_name(#n)))
#define INL static inline __attribute__((always_inline))
__attribute__((import_module("env"), import_name("tick"))) void js_tick(void);
extern u8 __heap_base;
static u32 brk_; static int oom;
EX(alloc) void *alloc(u32 n) {
  if (!brk_) brk_ = ((u32)&__heap_base + 63) & ~63u;
  unsigned long long e = (unsigned long long)brk_ + ((n + 63ull) & ~63ull); u32 have = __builtin_wasm_memory_size(0);
  if (e > 0xFFFF0000ull) { oom = 1; __builtin_trap(); }
  u32 need = (u32)((e + 65535) >> 16);
  if (need > have && __builtin_wasm_memory_grow(0, need - have > 128 ? need - have : 128) == (u32)-1 && __builtin_wasm_memory_grow(0, need - have) == (u32)-1) { oom = 1; __builtin_trap(); }
  u32 p = brk_; brk_ = (u32)e; return (void *)p;   /* fresh wasm pages are zero */
}
EX(used) u32 used(void) { return brk_; }
#define NEW(T, n) ((T *)alloc((u32)((n) * sizeof(T))))
INL v4 sp(float x) { return (v4){x, x, x, x}; }
INL v4 pos(v4 a) { return (v4)((i4)a & (a > sp(0))); }
INL v4 sel(i4 m, v4 a, v4 b) { return (v4)((m & (i4)a) | (~m & (i4)b)); }
INL v4 vmax(v4 a, v4 b) { return sel(a > b, a, b); }
INL float hsum(v4 a) { return a[0] + a[1] + a[2] + a[3]; }
INL int any4(v4 a) { return a[0] != 0 || a[1] != 0 || a[2] != 0 || a[3] != 0; }

enum { DEC, FOLD, SHOW, CHANCE };
typedef struct { int type, p, na, kid0, ref, folder; float c0, c1; } Node;            /* from JS; ref: chance index / river group-relative */
typedef struct { int allin, root; float c; int node; } FC;                              /* flop -> turn */
typedef struct { int allin, group, lane; float c; int node; } RC;                       /* turn -> river */
typedef struct { int type, p, na, kid0, off, folder; float c0[4], c1[4]; } LNode;       /* four lines at once */
typedef struct { int root, size, off, rc[4]; } Group;
typedef struct { int n, D; int *card, *mem0; float *w; int *mem; } Deal;                /* chance list; mem: suit-swap ids per orbit member (-1 identity) */
typedef struct { int n[2], ng; u16 *idx[2], *same[2], *g[2], *bs[2], *bk[2]; u8 *a[2], *b[2]; } Run;

/* ---- problem ---- */
static int nb, board[5], n[2], NP, NB, hero, hi, total, measure, tbatch, rbatch, useBase, L0n, L1n, LNn, nFC, nRC, nG, gsize, lockP = -1, maxA, ident, street0;
static u8 *c1[2], *c2[2]; static float *w[2]; static u16 *sameI[2]; static u16 *perm[2][6];
static float P0, S0; static Node *L0, *L1; static LNode *LN; static int *K0, *K1, *KN; static FC *fc; static RC *rc; static Group *grp;
static Deal td, *rd; static int *rbase, nRun, nSlot, *slot, KC; static float gam = 2; static float **lockS;
/* prior[node]: how a real player bets (a*NP matrix). Mixed into the opponent's play only as the hero sees it, so bets the equilibrium never makes still get a sane range. */
static float **pr0, **prL, lam; static int usePr;
/* per node working state */
typedef struct { float *ro, *rs, *u, *s, *reg, *sum, *cf; float *rob, *rsb; double mass; int visits, size; } St;
static St *st0, *st1; static int l1size;
static float *reg1, *sum1, *base1, *baseAvg; static v4 *regR, *sumR; static int *visT, *visR;
static Run **runs; static signed char **mat; static i16 *matF;
static v4 *roL, *rsL, *accL; static float *tmpA, *one;
typedef struct { v4 *s, *ua, *r2, *x; } Scr; static Scr scr[24]; static v4 *sumTmp;

EX(setup) void setup(int *q, float *f) {
  nb = q[0]; for (int i = 0; i < 5; i++) board[i] = q[1 + i];
  n[0] = q[6]; n[1] = q[7]; NB = q[8]; hero = q[9]; hi = q[10]; total = q[11]; measure = q[12]; tbatch = q[13]; rbatch = q[14]; useBase = q[15]; maxA = q[16];
  L0n = q[17]; L1n = q[18]; LNn = q[19]; nFC = q[20]; nRC = q[21]; nG = q[22];
  int *p = q + 23; KC = q[23 + 28]; gam = f[2];
  L0 = (Node *)p[0]; L1 = (Node *)p[1]; LN = (LNode *)p[2]; K0 = (int *)p[3]; K1 = (int *)p[4]; KN = (int *)p[5]; fc = (FC *)p[6]; rc = (RC *)p[7]; grp = (Group *)p[8];
  for (int k = 0; k < 2; k++) { c1[k] = (u8 *)p[9 + k]; c2[k] = (u8 *)p[11 + k]; w[k] = (float *)p[13 + k]; }
  for (int k = 0; k < 2; k++) for (int g = 0; g < 6; g++) perm[k][g] = (u16 *)p[15 + k * 6 + g];
  int *dl = (int *)p[27];   /* deals: [n,D,card*,w*,mem0*,mem*] turn first, then one river deal per turn class */
  P0 = f[0]; S0 = f[1]; street0 = nb;
  int mx = n[0] > n[1] ? n[0] : n[1]; NP = (mx + 8) & ~3; ident = NB == 0; int BN = ident ? NP : NB;
  #define RD(d, o) d.n = dl[o]; d.D = dl[o + 1]; d.card = (int *)dl[o + 2]; d.w = (float *)dl[o + 3]; d.mem0 = (int *)dl[o + 4]; d.mem = (int *)dl[o + 5];
  RD(td, 0); rd = NEW(Deal, td.n); rbase = NEW(int, td.n + 1);
  for (int i = 0; i < td.n; i++) { RD(rd[i], 6 + 6 * i); rbase[i + 1] = rbase[i] + rd[i].n; } nRun = rbase[td.n]; slot = NEW(int, nRun); for (int i = 0; i < nRun; i++) slot[i] = i; nSlot = KC ? KC * td.n : nRun;
  for (int k = 0; k < 2; k++) { sameI[k] = NEW(u16, NP); int o = 1 - k; for (int i = 0; i < NP; i++) sameI[k][i] = n[o];
    for (int i = 0; i < n[k]; i++) for (int j = 0; j < n[o]; j++) if (c1[k][i] == c1[o][j] && c2[k][i] == c2[o][j]) sameI[k][i] = j; }
  st0 = NEW(St, L0n); st1 = NEW(St, L1n); lockS = NEW(float *, L0n); pr0 = NEW(float *, L0n + 1); prL = NEW(float *, LNn + 1);
  l1size = 0;
  for (int L = 0; L < 2; L++) { int c = L ? L1n : L0n; Node *N = L ? L1 : L0; St *s = L ? st1 : st0;
    for (int i = 0; i < c; i++) { s[i].rob = NEW(float, NP); s[i].rsb = NEW(float, NP); s[i].u = NEW(float, NP);
      if (N[i].type == DEC) { int k = N[i].na * NP; s[i].size = k; s[i].s = NEW(float, k); if (L) { N[i].ref = l1size; l1size += k; } else { s[i].reg = NEW(float, k); s[i].sum = NEW(float, k); s[i].cf = NEW(float, N[i].na); } } } }
  if (L1n) { reg1 = NEW(float, (unsigned long long)l1size * td.n); if (measure) sum1 = NEW(float, (unsigned long long)l1size * td.n); visT = NEW(int, td.n);
    if (useBase) { base1 = NEW(float, 2ull * nFC * td.n * NP); baseAvg = NEW(float, nFC * NP); } }
  gsize = 0; for (int g = 0; g < nG; g++) { grp[g].off = gsize; gsize += grp[g].size * BN; }
  if (nG) { unsigned long long k = (unsigned long long)gsize * nSlot * 16; if (k > 0xF0000000ull) __builtin_trap();
    regR = (v4 *)alloc((u32)k); if (measure) sumR = (v4 *)alloc((u32)k); visR = NEW(int, nSlot); }
  runs = NEW(Run *, 52 * 52); mat = NEW(signed char *, td.n);
  roL = NEW(v4, (unsigned long long)NP * (nG + 1)); accL = NEW(v4, (unsigned long long)NP * (nG + 1)); if (measure) rsL = NEW(v4, (unsigned long long)NP * (nG + 1));
  tmpA = NEW(float, NP * 4); one = NEW(float, NP);
}
EX(lockNode) float *lockNode(int p, int node) { lockP = p; return lockS[node] = NEW(float, L0[node].na * NP); }
EX(setPrior) float *setPrior(int node, int na, float l) { lam = l; usePr = 1; return nb == 5 ? (prL[node] = NEW(float, na * NP)) : (pr0[node] = NEW(float, na * NP)); }
EX(nodeSum) float *nodeSum(int i) { return st0[i].sum; }
EX(nodeCf) float *nodeCf(int i) { return st0[i].cf; }
EX(nodeMass) double nodeMass(int i) { return st0[i].mass; }
EX(nodeVisits) int nodeVisits(int i) { return st0[i].visits; }
EX(nodeU) float *nodeU(int i) { return st0[i].u; }
EX(setTotal) void setTotal(int t) { total = t; }
EX(stride) int stride(void) { return NP; }

/* ---- seven-card evaluator (order-preserving value) ---- */
INL int top(u32 m) { return 31 - __builtin_clz(m); }
INL u32 keep(u32 m, int k) { u32 r = 0; while (k-- && m) { u32 b = 1u << top(m); r |= b; m ^= b; } return r; }
INL int straight(u32 m) { u32 x = (m << 1) | (m >> 12 & 1), y = x & x >> 1 & x >> 2 & x >> 3 & x >> 4; return y ? top(y) + 1 : 0; }
static u32 eval7(const u32 *sm) {
  u32 a = 0, b = 0, c = 0, d = 0; int fl = -1;
  for (int s = 0; s < 4; s++) { u32 m = sm[s]; d |= c & m; c |= b & m; b |= a & m; a |= m; if (__builtin_popcount(m) >= 5) fl = s; }
  if (fl >= 0) { int s = straight(sm[fl]); return s ? 8u << 26 | s : 5u << 26 | keep(sm[fl], 5); }
  if (d) { u32 q = 1u << top(d); return 7u << 26 | q << 13 | keep(a & ~q, 1); }
  if (c && __builtin_popcount(b) >= 2) { u32 q = 1u << top(c); return 6u << 26 | (u32)top(c) << 13 | keep(b & ~q, 1); }
  int s = straight(a); if (s) return 4u << 26 | s;
  if (c) { return 3u << 26 | c << 13 | keep(a & ~c, 2); }
  if (__builtin_popcount(b) >= 2) { u32 q = keep(b, 2); return 2u << 26 | q << 13 | keep(a & ~q, 1); }
  if (b) return 1u << 26 | b << 13 | keep(a & ~b, 3);
  return keep(a, 5);
}
EX(evalTest) u32 evalTest(int *c) { u32 sm[4] = {0, 0, 0, 0}; for (int i = 0; i < 7; i++) sm[c[i] & 3] |= 1u << (c[i] >> 2); return eval7(sm); }
static u32 rkT[2][1400]; static u16 ordT[2][1400], ordB[1400]; static u32 kT[1400];
static int rankRun(int t, int r) {   /* fills rkT (0 = blocked) and ordT sorted ascending; returns nothing useful */
  u32 bm[4] = {0, 0, 0, 0}; int B[5], k = 0; for (int i = 0; i < nb; i++) B[k++] = board[i]; if (t >= 0) B[k++] = t; if (r >= 0) B[k++] = r;
  for (int i = 0; i < 5; i++) bm[B[i] & 3] |= 1u << (B[i] >> 2);
  for (int p = 0; p < 2; p++) {
    int m = 0;
    for (int i = 0; i < n[p]; i++) { int a = c1[p][i], b = c2[p][i]; if (a == t || b == t || a == r || b == r) { rkT[p][i] = 0; continue; }
      u32 sm[4] = {bm[0], bm[1], bm[2], bm[3]}; sm[a & 3] |= 1u << (a >> 2); sm[b & 3] |= 1u << (b >> 2); rkT[p][i] = eval7(sm) + 1; ordT[p][m++] = i; }
    for (int sh = 0; sh < 32; sh += 8) { int ct[257]; for (int i = 0; i < 257; i++) ct[i] = 0;   /* radix sort */
      for (int i = 0; i < m; i++) ct[(rkT[p][ordT[p][i]] >> sh & 255) + 1]++; for (int i = 0; i < 256; i++) ct[i + 1] += ct[i];
      for (int i = 0; i < m; i++) ordB[ct[rkT[p][ordT[p][i]] >> sh & 255]++] = ordT[p][i]; for (int i = 0; i < m; i++) ordT[p][i] = ordB[i]; }
    ordT[p][m] = 65535; if (p) kT[1] = m; else kT[0] = m;
  }
  return 0;
}
static Run *getRun(int t, int r) {
  int key = t < 0 ? (r < 0 ? 0 : r * 53) : t < r ? t * 52 + r : r * 52 + t; if (runs[key]) return runs[key];
  rankRun(t, r); Run *R = NEW(Run, 1); int m[2] = {kT[0], kT[1]};
  for (int p = 0; p < 2; p++) { R->n[p] = m[p]; R->idx[p] = NEW(u16, m[p] + 1); R->same[p] = NEW(u16, m[p] + 1); R->a[p] = NEW(u8, m[p] + 1); R->b[p] = NEW(u8, m[p] + 1); }
  static u16 at[2][1400];
  for (int p = 0; p < 2; p++) { for (int i = 0; i <= n[p]; i++) at[p][i] = m[p]; for (int k = 0; k < m[p]; k++) { int i = ordT[p][k]; at[p][i] = k; R->idx[p][k] = i; R->a[p][k] = c1[p][i]; R->b[p][k] = c2[p][i]; } }
  for (int p = 0; p < 2; p++) for (int k = 0; k < m[p]; k++) R->same[p][k] = at[1 - p][sameI[p][R->idx[p][k]]];
  static u16 g0[1400], g1[1400]; int i = 0, j = 0, ng = 0;
  while (i < m[0] || j < m[1]) { u32 a = i < m[0] ? rkT[0][ordT[0][i]] : ~0u, b = j < m[1] ? rkT[1][ordT[1][j]] : ~0u, v = a < b ? a : b; int x = i, y = j;
    while (i < m[0] && rkT[0][ordT[0][i]] == v) i++; while (j < m[1] && rkT[1][ordT[1][j]] == v) j++; g0[ng] = i - x; g1[ng++] = j - y; }
  R->ng = ng; R->g[0] = NEW(u16, ng); R->g[1] = NEW(u16, ng); for (int k = 0; k < ng; k++) { R->g[0][k] = g0[k]; R->g[1][k] = g1[k]; }
  if (!ident) for (int p = 0; p < 2; p++) {   /* equal-mass strength buckets of the range that started the street */
    R->bk[p] = NEW(u16, m[p] + 1); double tot = 0, c = 0; for (int k = 0; k < m[p]; k++) tot += w[p][R->idx[p][k]];
    for (int k = 0; k < m[p];) { int e = k; double x = 0; u32 v = rkT[p][R->idx[p][k]]; while (e < m[p] && rkT[p][R->idx[p][e]] == v) x += w[p][R->idx[p][e++]];
      int b = (int)((c + x * .5) / tot * NB); if (b >= NB) b = NB - 1; for (; k < e; k++) R->bk[p][k] = b; c += x; } }
  return runs[key] = R;
}
/* win-minus-loss counts for lines that are all-in, over every remaining card */
static void addSigns(i16 *acc, int st) {
  static i16 r1[1408] __attribute__((aligned(16))); static u16 dn[1400]; int m0 = kT[0], m1 = kT[1], i = 0, j = 0, d = 1;
  while (i < m0 || j < m1) { u32 a = i < m0 ? rkT[0][ordT[0][i]] : ~0u, b = j < m1 ? rkT[1][ordT[1][j]] : ~0u, v = a < b ? a : b;
    while (i < m0 && rkT[0][ordT[0][i]] == v) dn[ordT[0][i++]] = d; while (j < m1 && rkT[1][ordT[1][j]] == v) r1[ordT[1][j++]] = d; d++; }
  for (int q = 0; q < n[1]; q++) if (!rkT[1][q]) r1[q] = 0;
  s8v *B = (s8v *)r1; int nv = st / 8;
  for (int q = 0; q < n[0]; q++) { if (!rkT[0][q]) continue; short x = dn[q]; s8v X = {x, x, x, x, x, x, x, x}, *A = (s8v *)(acc + q * st);
    for (int k = 0; k < nv; k++) A[k] += ((X < B[k]) - (X > B[k])) & (B[k] != 0); }
}
static i16 *accM; static int accSt;
typedef signed char b16 __attribute__((vector_size(16)));
static int MS[2];                                              /* row strides, multiples of 16 */
#define CLASH(i, j) (c1[0][i] == c1[1][j] || c1[0][i] == c2[1][j] || c2[0][i] == c1[1][j] || c2[0][i] == c2[1][j])
static void clrM(void) { accSt = (NP + 7) & ~7; MS[0] = MS[1] = (NP + 15) & ~15; if (!accM) accM = NEW(i16, n[0] * accSt); else __builtin_memset(accM, 0, n[0] * accSt * 2); }
static int dead(int c) { for (int i = 0; i < nb; i++) if (board[i] == c) return 1; return 0; }
/* M[0]: seat 0 rows, M[1]: seat 1 rows (sign flipped), so both seats read along rows */
static signed char *getMat(int ti) {
  if (mat[ti]) return mat[ti]; clrM(); int t = td.card[ti]; for (int r = 0; r < 52; r++) if (r != t && !dead(r)) { rankRun(t, r); addSigns(accM, accSt); }
  signed char *M = NEW(signed char, (n[0] + n[1]) * MS[0]), *T = M + n[0] * MS[0];
  for (int i = 0; i < n[0]; i++) for (int j = 0; j < n[1]; j++) if (!CLASH(i, j)) { int v = accM[i * accSt + j]; M[i * MS[0] + j] = v; T[j * MS[0] + i] = -v; } return mat[ti] = M; }
static i16 *getMatF(void) {
  if (matF) return matF; clrM(); for (int t = 0; t < 52; t++) if (!dead(t)) for (int r = t + 1; r < 52; r++) if (!dead(r)) { rankRun(t, r); addSigns(accM, accSt); }
  i16 *M = NEW(i16, (n[0] + n[1]) * MS[0]), *T = M + n[0] * MS[0];
  for (int i = 0; i < n[0]; i++) for (int j = 0; j < n[1]; j++) if (!CLASH(i, j)) { int v = accM[i * accSt + j]; M[i * MS[0] + j] = v; T[j * MS[0] + i] = -v; } return matF = M; }

/* ---- terminal values, one line, SIMD where it helps ---- */
static void validF(int trav, const float *ro, float *u) {
  int o = 1 - trav, no = n[o], nt = n[trav]; float cs[52]; for (int i = 0; i < 52; i++) cs[i] = 0; float t = 0;
  for (int j = 0; j < no; j++) { float x = ro[j]; t += x; cs[c1[o][j]] += x; cs[c2[o][j]] += x; }
  for (int i = 0; i < nt; i++) u[i] = t - cs[c1[trav][i]] - cs[c2[trav][i]] + (sameI[trav][i] < no ? ro[sameI[trav][i]] : 0);
}
/* reach is quantised to 16 bits; counts are at most 44 (one card to come) or 990 (two), so the 32-bit sums cannot overflow */
static float quant(const float *ro, int m, i16 *q, float lim) { float mx = 0; for (int i = 0; i < m; i++) if (ro[i] > mx) mx = ro[i]; float k = mx > 0 ? lim / mx : 0; for (int i = 0; i < m; i++) q[i] = (i16)(ro[i] * k + .5f); return mx / lim; }
static void allinMany(int trav, const signed char *M8, const i16 *M16, int cnt, float **ro, const float *c, float div, float **u) {
  static i16 q[8][1408] __attribute__((aligned(16))); float k[8], h = P0 * .5f; int o = 1 - trav, st = MS[0];
  for (int z = 0; z < cnt; z++) { __builtin_memset(q[z], 0, sizeof q[z]); validF(trav, ro[z], u[z]); k[z] = quant(ro[z], n[o], q[z], M8 ? 32000.f : 2000.f) * (h + c[z]) * div; }
  for (int i = 0; i < n[trav]; i++) { int row = (trav ? n[0] + i : i) * st, nv = (n[o] + 15) / 16;
    for (int z = 0; z < cnt; z++) { i4 a = {0, 0, 0, 0}, b = {0, 0, 0, 0}; const s8v *Q = (const s8v *)q[z];
      if (M8) { const b16 *A = (const b16 *)(M8 + row); for (int j = 0; j < nv; j++) { a += (i4)__builtin_wasm_dot_s_i32x4_i16x8(__builtin_convertvector(__builtin_shufflevector(A[j], A[j], 0, 1, 2, 3, 4, 5, 6, 7), s8v), Q[2 * j]); b += (i4)__builtin_wasm_dot_s_i32x4_i16x8(__builtin_convertvector(__builtin_shufflevector(A[j], A[j], 8, 9, 10, 11, 12, 13, 14, 15), s8v), Q[2 * j + 1]); } }
      else { const s8v *A = (const s8v *)(M16 + row); for (int j = 0; j < 2 * nv; j++) a += (i4)__builtin_wasm_dot_s_i32x4_i16x8(A[j], Q[j]); }
      a += b; u[z][i] = u[z][i] * h + k[z] * (float)(a[0] + a[1] + a[2] + a[3]); } }
}
/* ---- river: four lines at once, hands in strength order of the run-out ---- */
static float *lcf; static double *lmass; static int recR;
EX(riverCf) float *riverCf(void) { return lcf; }
EX(riverMass) double *riverMass(void) { return lmass; }
EX(riverSum) float *riverSum(void) { return (float *)sumR; }
EX(rowOf) int rowOf(int p, int i) { Run *q = runs[0]; if (q) for (int k = 0; k < q->n[p]; k++) if (q->idx[p][k] == i) return k; return -1; }
static int trav, mode; static float dP, dN = .5f, tw; static const Run *R; static v4 *rg, *sg; static float wS[2][1400];
static void foldV(const v4 *ro, v4 amt, v4 *out) {
  int o = 1 - trav, no = R->n[o], nt = R->n[trav]; v4 cs[52]; for (int i = 0; i < 52; i++) cs[i] = sp(0); v4 t = sp(0);
  const u8 *a = R->a[o], *b = R->b[o]; for (int j = 0; j < no; j++) { v4 x = ro[j]; t += x; cs[a[j]] += x; cs[b[j]] += x; }
  a = R->a[trav]; b = R->b[trav]; const u16 *sm = R->same[trav]; for (int i = 0; i < nt; i++) out[i] = amt * (t - cs[a[i]] - cs[b[i]] + ro[sm[i]]);
}
static void showV(const v4 *ro, v4 half, v4 mult, v4 *out) {
  int o = 1 - trav, nt = R->n[trav], ng = R->ng; v4 cs[52]; for (int i = 0; i < 52; i++) cs[i] = sp(0); v4 t = sp(0);
  const u8 *a = R->a[o], *b = R->b[o], *c = R->a[trav], *d = R->b[trav]; const u16 *gt = R->g[trav], *go = R->g[o]; int i = 0, j = 0;
  for (int g = 0; g < ng; g++) { int e = i + gt[g], f = j + go[g]; for (int k = i; k < e; k++) out[k] = t - cs[c[k]] - cs[d[k]];
    for (; j < f; j++) { v4 x = ro[j]; t += x; cs[a[j]] += x; cs[b[j]] += x; }
    for (; i < e; i++) out[i] += t - cs[c[i]] - cs[d[i]]; }
  const u16 *sm = R->same[trav]; for (int k = 0; k < nt; k++) { v4 q = t - cs[c[k]] - cs[d[k]]; out[k] = half * (q + ro[sm[k]]) + mult * (out[k] - q); }
}
/* strategy from regrets (or from the average when measuring), one row per bucket or per hand */
static void stratV(const v4 *r, int a, int st, int m, v4 *s) {
  v4 e = sp(1.f / a);
  if (a == 2) { const v4 *r1 = r + st; v4 *s1 = s + NP; for (int k = 0; k < m; k++) { v4 x = pos(r[k]), y = pos(r1[k]), t = x + y; i4 z = t > sp(0); v4 inv = sp(1) / sel(z, t, sp(1)); s[k] = sel(z, x * inv, e); s1[k] = sel(z, y * inv, e); } return; }
  for (int k = 0; k < m; k++) { v4 t = sp(0); for (int q = 0; q < a; q++) t += pos(r[q * st + k]); i4 z = t > sp(0); v4 inv = sp(1) / sel(z, t, sp(1)); for (int q = 0; q < a; q++) s[q * NP + k] = sel(z, pos(r[q * st + k]) * inv, e); }
}
static void riv(int ni, int d, const v4 *ro, const v4 *rs, v4 *out) {
  const LNode *N = &LN[ni]; int nt = R->n[trav];
  v4 ct = *(const v4 *)(trav ? N->c1 : N->c0), co = *(const v4 *)(trav ? N->c0 : N->c1);
  if (N->type == FOLD) { foldV(ro, N->folder == trav ? -ct : sp(P0) + co, out); return; }
  if (N->type == SHOW) { showV(ro, sp(P0 * .5f), sp(P0 * .5f) + ct, out); return; }
  Scr *Z = &scr[d]; int a = N->na, m = R->n[N->p], bn = ident ? NP : NB; v4 *r = rg + N->off * bn, *sm = sg + N->off * bn; const u16 *bk = ident ? 0 : R->bk[N->p];
  if (N->p != trav) {
    stratV(mode ? sm : r, a, bn, ident ? m : bn, Z->s); for (int i = 0; i < nt; i++) out[i] = sp(0);
    if (usePr && nb == 5 && ident && trav == hero && prL[ni] && (!mode || recR)) { const u16 *ix = R->idx[N->p]; for (int k = 0; k < a; k++) { const float *z = prL[ni] + k * NP; v4 *s = Z->s + k * NP; for (int j = 0; j < m; j++) s[j] = s[j] * sp(1 - lam) + sp(lam * z[ix[j]]); } }
    for (int k = 0; k < a; k++) { v4 any = sp(0); const v4 *s = Z->s + k * NP; if (ident) for (int j = 0; j < m; j++) { v4 x = ro[j] * s[j]; Z->r2[j] = x; any += x; } else for (int j = 0; j < m; j++) { v4 x = ro[j] * s[bk[j]]; Z->r2[j] = x; any += x; } Z->r2[m] = sp(0); if (!any4(any)) continue; riv(KN[N->kid0 + k], d + 1, Z->r2, rs, Z->x); for (int i = 0; i < nt; i++) out[i] += Z->x[i]; }
    return;
  }
  if (mode == 1) { int row = recR && trav == hero && hi >= 0 ? rowOf(hero, hi) : -1; if (row >= 0) { double z = 0; const u8 *p = R->a[1 - trav], *q = R->b[1 - trav]; int h = c1[hero][hi], l = c2[hero][hi]; for (int j = 0; j < R->n[1 - trav]; j++) if (p[j] != h && p[j] != l && q[j] != h && q[j] != l) z += ro[j][0]; lmass[ni] = z; }
    for (int k = 0; k < a; k++) { v4 *x = k ? Z->x : out; riv(KN[N->kid0 + k], d + 1, ro, rs, x); if (row >= 0) lcf[ni * maxA + k] = x[row][0]; if (k) for (int i = 0; i < nt; i++) out[i] = vmax(out[i], x[i]); } return; }
  stratV(mode ? sm : r, a, bn, ident ? m : bn, Z->s);
  for (int k = 0; k < a; k++) { const v4 *q = rs; if (measure) { for (int i = 0; i < nt; i++) Z->r2[i] = rs[i] * Z->s[k * NP + (ident ? i : bk[i])]; q = Z->r2; } riv(KN[N->kid0 + k], d + 1, ro, q, Z->ua + k * NP); }
  v4 vp = sp(dP), vn = sp(dN); const v4 *S = Z->s, *UA = Z->ua;
  if (ident) {
    for (int i = 0; i < nt; i++) { v4 u = S[i] * UA[i]; for (int k = 1; k < a; k++) u += S[k * NP + i] * UA[k * NP + i]; out[i] = u; }
    if (mode) return;
    for (int k = 0; k < a; k++) { v4 *q = r + k * bn; const v4 *x = UA + k * NP; for (int i = 0; i < nt; i++) { v4 o = q[i]; q[i] = o * sel(o > sp(0), vp, vn) + x[i] - out[i]; } }
  } else {
    if (!mode) for (int k = 0; k < a; k++) { v4 *q = r + k * bn; for (int b = 0; b < bn; b++) { v4 o = q[b]; q[b] = o * sel(o > sp(0), vp, vn); } }
    const float *W = wS[trav];
    if (a == 2) { v4 *q1 = r + bn; const v4 *S1 = S + NP, *U1 = UA + NP; for (int i = 0; i < nt; i++) { int b = bk[i]; v4 x = UA[i], y = U1[i], u = S[b] * x + S1[b] * y; out[i] = u; if (!mode) { v4 z = sp(W[i]); r[b] += z * (x - u); q1[b] += z * (y - u); } } }
    else for (int i = 0; i < nt; i++) { int b = bk[i]; v4 u = sp(0); for (int k = 0; k < a; k++) u += S[k * NP + b] * UA[k * NP + i]; out[i] = u; if (!mode) { v4 z = sp(W[i]); for (int k = 0; k < a; k++) r[k * bn + b] += z * (UA[k * NP + i] - u); } }
    if (mode) return;
  }
  if (measure) for (int k = 0; k < a; k++) { v4 *q = sm + k * bn; const v4 *s = Z->s + k * NP; if (ident) for (int i = 0; i < nt; i++) q[i] += sp(tw) * rs[i] * s[i]; else for (int i = 0; i < nt; i++) q[bk[i]] += sp(tw) * rs[i] * s[bk[i]]; }
}
/* ---- root street and turn trees: one line, SIMD across hands ---- */
static void strat(const float *r, int a, int p, float *s) {
  const v4 *V = (const v4 *)r; v4 *O = (v4 *)s; int nv = NP / 4; v4 e = sp(1.f / a); (void)p;
  for (int k = 0; k < nv; k++) { v4 t = sp(0); for (int q = 0; q < a; q++) t += pos(V[q * nv + k]); i4 z = t > sp(0); v4 inv = sp(1) / sel(z, t, sp(1)); for (int q = 0; q < a; q++) O[q * nv + k] = sel(z, pos(V[q * nv + k]) * inv, e); }
}
static void fwd(Node *N, int *K, St *s, int cnt, int from) {
  for (int i = from; i < cnt; i++) { if (N[i].type != DEC) continue; int a = N[i].na, p = N[i].p, nv = NP / 4;
    if (s == st0 && p == lockP) __builtin_memcpy(s[i].s, lockS[i], a * NP * 4); else strat(mode ? s[i].sum : s[i].reg, a, p, s[i].s);
    for (int k = 0; k < a; k++) { St *c = &s[K[N[i].kid0 + k]]; const v4 *q = (const v4 *)(s[i].s + k * NP);
      if (p == trav) { c->ro = s[i].ro; if (s == st0 || measure) { c->rs = c->rsb; for (int j = 0; j < nv; j++) ((v4 *)c->rs)[j] = ((v4 *)s[i].rs)[j] * q[j]; } }
      else if (usePr && !mode && s == st0 && pr0[i]) { const v4 *z = (const v4 *)(pr0[i] + k * NP); v4 l = sp(lam), m = sp(1 - lam); c->ro = c->rob; c->rs = s[i].rs; for (int j = 0; j < nv; j++) ((v4 *)c->ro)[j] = ((v4 *)s[i].ro)[j] * (m * q[j] + l * z[j]); }
      else { c->ro = c->rob; c->rs = s[i].rs; for (int j = 0; j < nv; j++) ((v4 *)c->ro)[j] = ((v4 *)s[i].ro)[j] * q[j]; } } }
}
static double heroMass(const float *ro) { int o = 1 - hero, a = c1[hero][hi], b = c2[hero][hi]; double m = 0; for (int j = 0; j < n[o]; j++) if (c1[o][j] != a && c2[o][j] != a && c1[o][j] != b && c2[o][j] != b) m += ro[j]; return m; }
static int iter_; static int valMode;
static void bwd(Node *N, int *K, St *s, int cnt, float dp) {
  int nv = NP / 4;
  for (int i = cnt - 1; i >= 0; i--) { v4 *u = (v4 *)s[i].u; float ct = trav ? N[i].c1 : N[i].c0, co = trav ? N[i].c0 : N[i].c1;
    if (N[i].type == FOLD) { validF(trav, s[i].ro, s[i].u); v4 m = sp(N[i].folder == trav ? -ct : P0 + co); for (int j = 0; j < nv; j++) u[j] *= m; continue; }
    if (N[i].type != DEC) continue;
    int a = N[i].na;
    if (N[i].p != trav) { for (int j = 0; j < nv; j++) u[j] = sp(0); for (int k = 0; k < a; k++) { const v4 *x = (v4 *)s[K[N[i].kid0 + k]].u; for (int j = 0; j < nv; j++) u[j] += x[j]; } continue; }
    if (s == st0 && valMode && trav == hero && hi >= 0) { s[i].mass = heroMass(s[i].ro); for (int k = 0; k < a; k++) s[i].cf[k] = s[K[N[i].kid0 + k]].u[hi]; }
    if (mode == 1) { for (int k = 0; k < a; k++) { const v4 *x = (v4 *)s[K[N[i].kid0 + k]].u; for (int j = 0; j < nv; j++) u[j] = k ? vmax(u[j], x[j]) : x[j]; } continue; }
    for (int j = 0; j < nv; j++) u[j] = sp(0);
    for (int k = 0; k < a; k++) { const v4 *x = (v4 *)s[K[N[i].kid0 + k]].u, *q = (v4 *)(s[i].s + k * NP); for (int j = 0; j < nv; j++) u[j] += x[j] * q[j]; }
    if (mode) continue;
    if (s == st0 && trav == hero && hi >= 0 && iter_ > total * .5) { double m = heroMass(s[i].ro); if (m > 1e-10) { s[i].mass += (double)tw * m; s[i].visits++; for (int k = 0; k < a; k++) s[i].cf[k] += tw * s[K[N[i].kid0 + k]].u[hi]; } }
    v4 vp = sp(dp), vn = sp(dN), T = sp(tw);
    for (int k = 0; k < a; k++) { const v4 *x = (v4 *)s[K[N[i].kid0 + k]].u; v4 *r = (v4 *)(s[i].reg + k * NP);
      if (!(s == st0 && N[i].p == lockP)) for (int j = 0; j < nv; j++) { v4 o = r[j]; r[j] = o * sel(o > sp(0), vp, vn) + x[j] - u[j]; }
      if (s[i].sum) { v4 *z = (v4 *)(s[i].sum + k * NP); const v4 *q = (v4 *)(s[i].s + k * NP), *y = (v4 *)s[i].rs; for (int j = 0; j < nv; j++) z[j] += T * y[j] * q[j]; } } }
}
static float pw15(int t) { return (float)t * __builtin_sqrtf((float)t); }
/* which chance cards this visit deals: evenly spaced through the rank-ordered list, rotating so each is dealt equally often */
static int pick(int j, int batch, int tot, int off) { return batch >= tot ? j : (off + j * tot / batch) % tot; }
static void weights(const Deal *D, int batch, int off, float *vt, float *vo) {   /* sampled weight that does not collide with each hand */
  int o = 1 - trav; double W = 0; for (int i = 0; i < NP; i++) vt[i] = vo[i] = 0; float cw[52]; for (int i = 0; i < 52; i++) cw[i] = 0;
  static const u8 sw[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
  for (int j = 0; j < batch; j++) { int q = pick(j, batch, D->n, off), c = D->card[q]; for (int m = D->mem0[q]; m < D->mem0[q + 1]; m++) { int g = D->mem[m], s = c & 3, e = c; if (g >= 0) e = (c & ~3) | (s == sw[g][0] ? sw[g][1] : sw[g][0]); cw[e] += D->w[q]; W += D->w[q]; } }
  for (int i = 0; i < n[trav]; i++) { float v = W - cw[c1[trav][i]] - cw[c2[trav][i]]; vt[i] = v > 1e-6f ? 1 / v : 0; }
  float k = (float)(D->D - 2) * (D->D - 2) / ((float)D->D * (D->D - 4)) * W; for (int j = 0; j < n[o]; j++) { float v = W - cw[c1[o][j]] - cw[c2[o][j]]; vo[j] = v > 1e-6f ? k / v : 0; }
}
static float vtR[1408], voR[1408], vtT[1408] __attribute__((aligned(16))), voT[1408] __attribute__((aligned(16)));
static int *grpLive;
/* deal rivers under turn class ti, filling the value of every river-chance node in s */
static void rivers(int ti, St *s) {
  int t = nb == 3 ? td.card[ti] : -1, o = 1 - trav, no = n[o], nt = n[trav];
  { float *ar[8], *au[8], ac[8]; int c = 0; for (int k = 0; k <= nRC; k++) { if (c == 8 || (k == nRC && c)) { allinMany(trav, getMat(ti), 0, c, ar, ac, 1.f / (rd[ti].D - 4), au); c = 0; } if (k < nRC && rc[k].allin) { ar[c] = s[rc[k].node].ro; au[c] = s[rc[k].node].u; ac[c++] = rc[k].c; } } }
  if (!nG) return;
  const Deal *D = &rd[ti]; int batch = mode || rbatch <= 0 || rbatch > D->n ? D->n : rbatch, off = mode ? 0 : (iter_ - 1 + 7 * ti) % D->n;
  if (nb == 5) { for (int i = 0; i < NP; i++) vtR[i] = voR[i] = 1; } else weights(D, batch, off, vtR, voR);
  if (!grpLive) grpLive = NEW(int, nG);
  for (int g = 0; g < nG; g++) { const float *src[4]; const float *own[4]; v4 any = sp(0); for (int l = 0; l < 4; l++) { int k = grp[g].rc[l]; src[l] = k < 0 ? one : s[rc[k].node].ro; own[l] = k < 0 ? one : s[rc[k].node].rs; }
    v4 *O = roL + g * NP, *A = accL + g * NP; for (int j = 0; j < no; j++) { v4 x = {src[0][j], src[1][j], src[2][j], src[3][j]}; O[j] = x * sp(voR[j]); any += x; }
    if (measure) { v4 *Q = rsL + g * NP; for (int i = 0; i < nt; i++) Q[i] = (v4){own[0][i], own[1][i], own[2][i], own[3][i]}; }
    for (int i = 0; i < nt; i++) A[i] = sp(0); grpLive[g] = any4(any); }
  static v4 ros[1408], rss[1408], res[1408];
  for (int j = 0; j < batch; j++) { int q = pick(j, batch, D->n, off), run = rbase[ti] + q; R = getRun(t, nb == 5 ? -1 : D->card[q]);
    if (!mode) { if (trav == 0) visR[slot[run]]++; dP = pw15(visR[slot[run]]); dP /= dP + 1; }
    const u16 *ix = R->idx[trav], *ox = R->idx[o]; int m = R->n[trav], mo = R->n[o]; if (!ident) for (int i = 0; i < m; i++) wS[trav][i] = w[trav][ix[i]];
    for (int g = 0; g < nG; g++) { if (!grpLive[g]) continue; const v4 *O = roL + g * NP; for (int i = 0; i < mo; i++) ros[i] = O[ox[i]]; ros[mo] = sp(0);
      if (measure) { const v4 *Q = rsL + g * NP; for (int i = 0; i < m; i++) rss[i] = Q[ix[i]]; }
      rg = regR + (unsigned long)slot[run] * gsize + grp[g].off; if (measure) sg = sumR + (unsigned long)slot[run] * gsize + grp[g].off;
      riv(grp[g].root, 0, ros, rss, res);
      v4 *A = accL + g * NP, W = sp(D->w[q]);
      for (int z = D->mem0[q]; z < D->mem0[q + 1]; z++) { int gi = D->mem[z]; if (gi < 0) for (int i = 0; i < m; i++) A[ix[i]] += W * res[i]; else { const u16 *pm = perm[trav][gi]; for (int i = 0; i < m; i++) A[pm[ix[i]]] += W * res[i]; } } } }
  for (int g = 0; g < nG; g++) { const v4 *A = accL + g * NP; for (int l = 0; l < 4; l++) { int k = grp[g].rc[l]; if (k < 0) continue; float *u = s[rc[k].node].u; for (int i = 0; i < nt; i++) u[i] = A[i][l] * vtR[i]; } }
}
static double pass(void) {
  int o = 1 - trav, nv = NP / 4; L0n ? 0 : 0; st0[0].ro = st0[0].rob; st0[0].rs = st0[0].rsb;
  for (int i = 0; i < NP; i++) { st0[0].rob[i] = i < n[o] ? w[o][i] : 0; st0[0].rsb[i] = i < n[trav] ? w[trav][i] : 0; }
  fwd(L0, K0, st0, L0n, 0); float d0 = pw15(iter_); d0 /= d0 + 1;
  if (nb == 3) {
    for (int k = 0; k < nFC; k++) if (fc[k].allin) { float dv = 1.f / ((td.D - 4) * (td.D - 5)); float *x = st0[fc[k].node].ro, *y = st0[fc[k].node].u; allinMany(trav, 0, getMatF(), 1, &x, &fc[k].c, 2 * dv, &y); } else { v4 *u = (v4 *)st0[fc[k].node].u; for (int j = 0; j < nv; j++) u[j] = sp(0); }
    int batch = mode || tbatch <= 0 || tbatch > td.n ? td.n : tbatch, off = mode ? 0 : (iter_ - 1) % td.n; if (L1n) {
    weights(&td, batch, off, vtT, voT); int bl = useBase && !mode && batch < td.n;
    if (bl) for (int k = 0; k < nFC; k++) if (!fc[k].allin) { int m = n[trav]; float *B = baseAvg + k * NP; for (int i = 0; i < NP; i++) B[i] = 0; double W = 0;   /* control variate: average of remembered values over all turns */
      for (int ti = 0; ti < td.n; ti++) { const float *b = base1 + ((unsigned long)(trav * nFC + k) * td.n + ti) * NP; float x = td.w[ti]; for (int z = td.mem0[ti]; z < td.mem0[ti + 1]; z++) { W += x; int g = td.mem[z]; if (g < 0) for (int i = 0; i < m; i++) B[i] += x * b[i]; else { const u16 *pm = perm[trav][g]; for (int i = 0; i < m; i++) B[pm[i]] += x * b[i]; } } }
      float iv = 1.f / (W * (td.D - 2) / td.D); for (int i = 0; i < m; i++) B[i] *= iv; }
    for (int j = 0; j < batch; j++) { int ti = pick(j, batch, td.n, off), t = td.card[ti]; int o1 = o;
      if (!mode && trav == 0) visT[ti]++;
      for (int i = 0; i < L1n; i++) if (L1[i].type == DEC) { st1[i].reg = reg1 + (unsigned long)ti * l1size + L1[i].ref; st1[i].sum = measure ? sum1 + (unsigned long)ti * l1size + L1[i].ref : 0; }
      for (int k = 0; k < nFC; k++) if (!fc[k].allin) { St *r = &st1[fc[k].root]; const float *x = st0[fc[k].node].ro, *y = st0[fc[k].node].rs; r->ro = r->rob; r->rs = r->rsb;
        for (int i = 0; i < n[o1]; i++) r->rob[i] = c1[o1][i] == t || c2[o1][i] == t ? 0 : x[i] * voT[i]; for (int i = 0; i < n[trav]; i++) r->rsb[i] = c1[trav][i] == t || c2[trav][i] == t ? 0 : y[i]; }
      fwd(L1, K1, st1, L1n, 0); rivers(ti, st1); float d1 = pw15(visT[ti]); bwd(L1, K1, st1, L1n, d1 / (d1 + 1));
      for (int k = 0; k < nFC; k++) if (!fc[k].allin) { float *u = st0[fc[k].node].u, *x = st1[fc[k].root].u; int m = n[trav]; float W = td.w[ti];
        for (int i = 0; i < m; i++) if (c1[trav][i] == t || c2[trav][i] == t) x[i] = 0;
        for (int z = td.mem0[ti]; z < td.mem0[ti + 1]; z++) { int g = td.mem[z]; const u16 *pm = g < 0 ? 0 : perm[trav][g];
          if (!bl) { if (g < 0) for (int i = 0; i < m; i++) u[i] += W * x[i]; else for (int i = 0; i < m; i++) u[pm[i]] += W * x[i]; }
          else { const float *b = base1 + ((unsigned long)(trav * nFC + k) * td.n + ti) * NP; if (g < 0) for (int i = 0; i < m; i++) u[i] += W * (x[i] - b[i]); else for (int i = 0; i < m; i++) u[pm[i]] += W * (x[i] - b[i]); } }
        if (bl) { float *b = base1 + ((unsigned long)(trav * nFC + k) * td.n + ti) * NP; for (int i = 0; i < m; i++) b[i] = x[i]; }
      }
      js_tick();
    }
    for (int k = 0; k < nFC; k++) if (!fc[k].allin) { float *u = st0[fc[k].node].u; for (int i = 0; i < n[trav]; i++) u[i] *= vtT[i];
      if (bl) { const float *B = baseAvg + k * NP; for (int i = 0; i < n[trav]; i++) u[i] += B[i]; } } }
  } else rivers(0, st0);
  bwd(L0, K0, st0, L0n, d0); double v = 0; for (int i = 0; i < n[trav]; i++) v += (double)w[trav][i] * st0[0].u[i]; return v;
}
/* Rivers that change the two ranges alike share one strategy (stored by strength percentile). Similarity: each seat's
   equity curve over the percentiles of its own range against the other range; clustered per turn card with k-means. */
#define FD 24
static void curve(const Run *R, float *f) {
  for (int p = 0; p < 2; p++) { int o = 1 - p, H = FD / 2; double T = 0, W = 0, below = 0, c = 0, a[FD / 2], b[FD / 2]; for (int i = 0; i < H; i++) a[i] = b[i] = 0;
    for (int j = 0; j < R->n[o]; j++) T += w[o][R->idx[o][j]]; for (int j = 0; j < R->n[p]; j++) W += w[p][R->idx[p][j]];
    int i = 0, j = 0; for (int g = 0; g < R->ng; g++) { double t = 0; for (int k = 0; k < R->g[o][g]; k++) t += w[o][R->idx[o][j++]]; double e = (below + t * .5) / T; below += t;
      for (int k = 0; k < R->g[p][g]; k++) { double x = w[p][R->idx[p][i++]]; int z = (int)((c + x * .5) / W * H); if (z >= H) z = H - 1; a[z] += x * e; b[z] += x; c += x; } }
    float last = 0; for (int z = 0; z < H; z++) { if (b[z] > 0) last = a[z] / b[z]; f[p * H + z] = last; } }
}
static void classes(void) {
  static float F[52][FD], M[52][FD], dist[52]; static int cl[52];
  for (int ti = 0; ti < td.n; ti++) { const Deal *D = &rd[ti]; int m = D->n, t = nb == 3 ? td.card[ti] : -1;
    if (m <= KC) { for (int j = 0; j < m; j++) slot[rbase[ti] + j] = ti * KC + j; continue; }
    for (int j = 0; j < m; j++) { curve(getRun(t, D->card[j]), F[j]); dist[j] = 1e9f; }
    #define DST(a, b, v) { v = 0; for (int z = 0; z < FD; z++) { float x = (a)[z] - (b)[z]; v += x * x; } }
    for (int z = 0; z < FD; z++) { M[0][z] = 0; for (int j = 0; j < m; j++) M[0][z] += F[j][z] / m; }
    for (int k = 0; k < KC; k++) { if (k) { int b = 0; for (int j = 1; j < m; j++) if (dist[j] > dist[b]) b = j; for (int z = 0; z < FD; z++) M[k][z] = F[b][z]; } for (int j = 0; j < m; j++) { float v; DST(F[j], M[k], v); if (v < dist[j]) dist[j] = v; } }
    for (int it = 0; it < 12; it++) { for (int j = 0; j < m; j++) { float bd = 1e9f; for (int k = 0; k < KC; k++) { float v; DST(F[j], M[k], v); if (v < bd) { bd = v; cl[j] = k; } } }
      for (int k = 0; k < KC; k++) { float ct = 0, S[FD]; for (int z = 0; z < FD; z++) S[z] = 0; for (int j = 0; j < m; j++) if (cl[j] == k) { ct += 1; for (int z = 0; z < FD; z++) S[z] += F[j][z]; } if (ct > 0) for (int z = 0; z < FD; z++) M[k][z] = S[z] / ct; } }
    for (int j = 0; j < m; j++) slot[rbase[ti] + j] = ti * KC + cl[j]; }
}
EX(init2) void init2(void) { if (KC) classes(); if (nb == 5) { lcf = NEW(float, LNn * maxA); lmass = NEW(double, LNn); } for (int d = 0; d < 24 && nG; d++) { scr[d].s = NEW(v4, maxA * NP); scr[d].ua = NEW(v4, maxA * NP); scr[d].r2 = NEW(v4, NP); scr[d].x = NEW(v4, NP); } }
EX(iterate) void iterate(int t) { iter_ = t; mode = 0; tw = gam == 2 ? (float)t * t : gam == 3 ? (float)t * t * t : (float)t * t * t * t; for (trav = 0; trav < 2; trav++) pass(); }
/* mode 1: best response of p to the opponent's average; mode 2: average against average. Result per unit of compatible range weight. */
EX(evaluate) double evaluate(int p, int m, int rec) { mode = m; trav = p; valMode = recR = rec; double v = pass(), k = 0; valMode = recR = 0; mode = 0; validF(p, w[1 - p], tmpA); for (int i = 0; i < n[p]; i++) k += (double)w[p][i] * tmpA[i]; return v / k; }
EX(rootU) float *rootU(void) { return st0[0].u; }
