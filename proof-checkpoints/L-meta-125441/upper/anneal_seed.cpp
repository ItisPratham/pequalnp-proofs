// Seeded annealing: start from a 14-gate solution with one gate deleted, search K=13.
// usage: anneal_seed seeds.txt seconds seed
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
using u64 = uint64_t;
const u64 T = 15088035712ull, M = (1ull << 36) - 1;
struct G { int op, a, b; };
const int K = 13;
static inline u64 val(const G& g, const u64* w) {
    return g.op == 0 ? (w[g.a] & w[g.b]) : g.op == 1 ? (w[g.a] | w[g.b]) : (M ^ w[g.a]);
}
int main(int argc, char** argv) {
    std::vector<std::vector<G>> seeds;
    FILE* f = fopen(argv[1], "r"); char buf[4096];
    while (fgets(buf, sizeof buf, f)) {
        if (strncmp(buf, "FOUND", 5)) continue;
        std::vector<G> c; char* p = buf + 5; int o, a, b, n;
        while (sscanf(p, "%d %d %d%n", &o, &a, &b, &n) == 3) { c.push_back({o, a, b}); p += n; }
        if (c.size() == 14) seeds.push_back(c);
    }
    int secs = atoi(argv[2]); std::mt19937_64 rng(atoi(argv[3]));
    u64 w[12 + K] = {};
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { w[i] |= 1ull << (6*i+j); w[6+j] |= 1ull << (6*i+j); }
    auto end = std::chrono::steady_clock::now() + std::chrono::seconds(secs);
    long long tries = 0; int best = 99;
    auto err = [&](std::vector<G>& c) { for (int i = 0; i < K; i++) w[12+i] = val(c[i], w); return __builtin_popcountll(w[11+K] ^ T); };
    while (std::chrono::steady_clock::now() < end) {
        auto& s = seeds[rng() % seeds.size()];
        int d = rng() % 14; G del = s[d]; int repl = (rng() & 1) && del.op != 2 ? del.b : del.a;
        std::vector<G> c;
        auto ren = [&](int x) { if (x == 12 + d) x = repl; return x > 12 + d ? x - 1 : x; };
        for (int i = 0; i < 14; i++) if (i != d) c.push_back({s[i].op, ren(s[i].a), ren(s[i].b)});
        if (d == 13) { /* deleted output: last remaining gate is output */ }
        int e = err(c);
        const int steps = 1000000;
        for (int st = 0; st < steps; st++) {
            tries++;
            int p = rng() % K; G old = c[p]; int m = rng() % 4;
            if (m == 0) c[p].op = rng() % 3; else if (m < 3) c[p].a = rng() % (12+p); else c[p].b = rng() % (12+p);
            int ne = err(c);
            double t = 0.05 + 1.0 * (steps - st) / steps;
            if (ne <= e || std::generate_canonical<double, 32>(rng) < std::exp((e - ne) / t)) e = ne; else c[p] = old;
            if (e < best) { best = e; fprintf(stderr, "best %d after %lld\n", best, tries); }
            if (e == 0) { printf("FOUND"); for (auto& g : c) printf(" %d %d %d", g.op, g.a, g.b); printf("\n"); fflush(stdout); break; }
        }
    }
    fprintf(stderr, "done %lld best %d\n", tries, best);
}
