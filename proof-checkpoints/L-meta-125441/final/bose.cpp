// Replica of the bose317 `nopt` forward live-set search (V_meta_125233) on 36-bit tables.
// Counts nodes to estimate kernel cost. usage: bose TABLE K [samplefile]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <array>
#include <algorithm>
#include <chrono>
#include <unordered_map>
using namespace std;
typedef uint64_t u64;
static const u64 M = (1ULL << 36) - 1;
static u64 T, NG;
static int nT, nF;
static int tc[36], fc[36];
static u64 smask[36];  // per true cell: allowed false-cell bits (sample)
struct Sep { u64 w[36]; };
static long long nodes = 0, kids = 0;

static inline u64 fbits(u64 x) {  // compress x on false cells
  u64 r = 0;
  for (int i = 0; i < nF; i++) r |= ((x >> fc[i]) & 1ULL) << i;
  return r;
}
static unordered_map<u64, array<u64, 3>> fcache;
static inline void seps(u64 x, Sep& s0, Sep& s1, Sep& sA) {
  u64 xf = fbits(x), nf = (~xf) & ((1ULL << nF) - 1);
  for (int t = 0; t < nT; t++) {
    bool v = (x >> tc[t]) & 1;
    s0.w[t] = v ? nf : 0;
    sA.w[t] = v ? 0 : xf;
    s1.w[t] = v ? nf : xf;
  }
}
static inline u64 nsepw(int d, u64 x, int t, u64 xf) {
  bool v = (x >> tc[t]) & 1;
  u64 nf = (~xf) & ((1ULL << nF) - 1);
  return d ? (v ? nf : xf) : (v ? nf : 0);
}
static bool full(const u64* w) {
  for (int t = 0; t < nT; t++) if ((w[t] | ~smask[t]) != ~0ULL) return false;
  return true;
}
static void cuts(int d, const vector<u64>& ws, u64* out, int skipA = -1, int skipB = -1) {
  for (int t = 0; t < nT; t++) out[t] = 0;
  for (int i = 0; i < (int)ws.size(); i++) {
    if (i == skipA || i == skipB) continue;
    u64 xf = fbits(ws[i]);
    for (int t = 0; t < nT; t++) out[t] |= nsepw(d, ws[i], t, xf);
  }
}
static bool cutsFull(int d, const vector<u64>& ws) { u64 o[36]; cuts(d, ws, o); return full(o); }
// disjPair: exists split into G0 (positive sep) and GA (negative sep) covering all pairs
static bool dpGo(const vector<u64>& ws, int i, u64* r0) {
  if (full(r0)) return true;
  if (i == (int)ws.size()) return false;
  { u64 o[36]; for (int t = 0; t < nT; t++) o[t] = r0[t];
    for (int q = i; q < (int)ws.size(); q++) { u64 xf = fbits(ws[q]); for (int t = 0; t < nT; t++) o[t] |= nsepw(1, ws[q], t, xf); }
    if (!full(o)) return false; }
  u64 a[36], b[36];
  u64 xf = fbits(ws[i]);
  u64 nf = (~xf) & ((1ULL << nF) - 1);
  for (int t = 0; t < nT; t++) {
    bool v = (ws[i] >> tc[t]) & 1;
    a[t] = r0[t] | (v ? nf : 0);
    b[t] = r0[t] | (v ? 0 : xf);
  }
  return dpGo(ws, i + 1, a) || dpGo(ws, i + 1, b);
}
static bool disjPair(const vector<u64>& ws) {
  if (cutsFull(0, ws)) return true;
  u64 z[36] = {0};
  return dpGo(ws, 0, z);
}
static bool keepChk(bool chkT, bool chkS, const vector<u64>& c) {
  if (chkT) return cutsFull(0, c);
  if (chkS) return disjPair(c);
  return true;
}
static vector<u64> insw(vector<u64> r, u64 w) { r.insert(lower_bound(r.begin(), r.end(), w), w); return r; }
static bool nopt(int k, const vector<u64>& ws);
static bool tryKid(int k, bool chkT, bool chkS, const vector<u64>& c) {
  kids++;
  if (!keepChk(chkT, chkS, c)) return false;
  return nopt(k - 1, c);
}
static bool fresh(u64 w, const vector<u64>& ws) {
  if (w == 0 || w == M) return false;
  return !binary_search(ws.begin(), ws.end(), w);
}
static bool or3(const u64* a, const u64* b, const u64* c) {
  for (int t = 0; t < nT; t++) if (((a[t] | b[t] | (c ? c[t] : 0)) | ~smask[t]) != ~0ULL) return false;
  return true;
}
static bool nopt(int k, const vector<u64>& ws) {
  nodes++;
  if (ws.size() == 1 && ws[0] == T) return true;
  if (k == 0) return false;
  if (k == 1) {
    if (ws.size() == 1) return ws[0] == T || ws[0] == NG;
    if (ws.size() == 2) return (ws[0] & ws[1]) == T || (ws[0] | ws[1]) == T;
    return false;
  }
  int sz = ws.size(), cap = k + 1, maxNext = k;
  int d;
  if (sz == cap) { if (!cutsFull(0, ws)) return false; d = 0; } else d = 1;
  // binary kids
  for (int i = 0; i < sz; i++)
    for (int j = i + 1; j < sz; j++) {
      u64 a = ws[i], b = ws[j];
      vector<u64> r;
      for (int q = 0; q < sz; q++) if (q != i && q != j) r.push_back(ws[q]);
      u64 base[36]; cuts(d, ws, base, i, j);
      u64 sa[36], sb[36];
      u64 af = fbits(a), bf = fbits(b);
      for (int t = 0; t < nT; t++) { sa[t] = nsepw(d, a, t, af); sb[t] = nsepw(d, b, t, bf); }
      for (int o = 0; o < 2; o++) {
        u64 w = o == 0 ? (a & b) : (a | b);
        if (!fresh(w, ws)) continue;
        u64 sw[36]; u64 wf = fbits(w);
        for (int t = 0; t < nT; t++) sw[t] = nsepw(d, w, t, wf);
        if (sz - 1 <= maxNext && or3(sw, base, nullptr))
          if (tryKid(k, false, d && sz == maxNext, insw(r, w))) return true;
        if (sz <= maxNext && or3(sw, base, sa))
          if (tryKid(k, d && sz == maxNext, d && sz + 1 == maxNext, insw(insw(r, a), w))) return true;
        if (sz <= maxNext && or3(sw, base, sb))
          if (tryKid(k, d && sz == maxNext, d && sz + 1 == maxNext, insw(insw(r, b), w))) return true;
        if (sz + 1 <= maxNext)
          if (tryKid(k, d && sz + 1 == maxNext, d && sz + 2 == maxNext, insw(insw(insw(r, b), a), w))) return true;
      }
    }
  if (d)
    for (int i = 0; i < sz; i++) {
      u64 a = ws[i], w = M ^ a;
      if (!fresh(w, ws)) continue;
      vector<u64> r;
      for (int q = 0; q < sz; q++) if (q != i) r.push_back(ws[q]);
      u64 base[36]; cuts(1, ws, base, i);
      u64 sw[36]; u64 wf = fbits(w);
      for (int t = 0; t < nT; t++) sw[t] = nsepw(1, w, t, wf);
      if (sz <= maxNext && or3(sw, base, nullptr))
        if (tryKid(k, sz == maxNext, sz + 1 == maxNext, insw(r, w))) return true;
      if (sz + 1 <= maxNext)
        if (tryKid(k, sz + 1 == maxNext, sz + 2 == maxNext, insw(insw(r, a), w))) return true;
    }
  return false;
}
int main(int argc, char** argv) {
  T = strtoull(argv[1], 0, 10) & M;
  int K = atoi(argv[2]);
  NG = M ^ T;
  nT = nF = 0;
  for (int c = 0; c < 36; c++) { if ((T >> c) & 1) tc[nT++] = c; else fc[nF++] = c; }
  for (int t = 0; t < nT; t++) smask[t] = (1ULL << nF) - 1;
  if (argc > 3) {  // sample file: lines "ti tj fi fj"
    for (int t = 0; t < nT; t++) smask[t] = 0;
    FILE* f = fopen(argv[3], "r"); int a, b, c, e;
    while (fscanf(f, "%d %d %d %d", &a, &b, &c, &e) == 4) {
      int tcell = 6 * a + b, fcell = 6 * c + e;
      int ti = -1, fi = -1;
      for (int t = 0; t < nT; t++) if (tc[t] == tcell) ti = t;
      for (int q = 0; q < nF; q++) if (fc[q] == fcell) fi = q;
      smask[ti] |= 1ULL << fi;
    }
  }
  vector<u64> inp;
  for (int i = 0; i < 6; i++) inp.push_back(63ULL << (6 * i));
  for (int j = 0; j < 6; j++) { u64 x = 0; for (int i = 0; i < 6; i++) x |= 1ULL << (6 * i + j); inp.push_back(x); }
  long long tot = 0; int nroots = 0;
  const char* only = getenv("ROOT");
  for (int s = 1; s < 4096; s++) {
    if (only && s != (int)strtol(only, 0, 16)) continue;
    vector<u64> l;
    for (int i = 0; i < 12; i++) if (s >> i & 1) l.push_back(inp[i]);
    sort(l.begin(), l.end());
    int len = l.size();
    if (len > K + 1) continue;
    if (!cutsFull(len != K + 1, l)) continue;
    if (len == K && !disjPair(l)) continue;
    nroots++;
    long long n0 = nodes;
    auto t0 = chrono::steady_clock::now();
    bool r = nopt(K, l);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("root %03x len %d -> %s nodes %lld kids %lld (%.1fs)\n", s, len, r ? "REACH" : "no", nodes - n0, kids, dt);
    fflush(stdout);
  }
  printf("roots %d nodes %lld kids %lld\n", nroots, nodes, kids);
}
