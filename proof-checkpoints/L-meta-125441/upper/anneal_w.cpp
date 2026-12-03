// Simulated annealing over K-gate AND/OR/NOT circuits on the 36 promised inputs (36-bit masks).
// usage: anneal K seconds seed   -> prints "gates: op a b ..." for any exact hit.
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using u64 = uint64_t;
const u64 T = 15088035712ull, M = (1ull << 36) - 1;
struct G { int op, a, b; };
int K;
u64 in[12];
static inline u64 val(const G& g, const u64* w) {
    return g.op == 0 ? (w[g.a] & w[g.b]) : g.op == 1 ? (w[g.a] | w[g.b]) : (M ^ w[g.a]);
}
u64 H = 0;
int err(const std::vector<G>& c, u64* w) {
    for (int i = 0; i < K; i++) w[12 + i] = val(c[i], w);
    u64 x = w[11 + K] ^ T; return __builtin_popcountll(x) + __builtin_popcountll(x & H);
}
int main(int argc, char** argv) {
    K = atoi(argv[1]);
    int secs = atoi(argv[2]);
    std::mt19937_64 rng(atoi(argv[3]));
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { in[i] |= 1ull << (6*i+j); in[6+j] |= 1ull << (6*i+j); }
    auto end = std::chrono::steady_clock::now() + std::chrono::seconds(secs);
    std::vector<u64> w(12 + K);
    for (int i = 0; i < 12; i++) w[i] = in[i];
    long long tries = 0; int best = 99;
    while (std::chrono::steady_clock::now() < end) {
        std::vector<G> c(K); H = rng() & rng() & M;
        for (int p = 0; p < K; p++) c[p] = {int(rng()%3), int(rng()%(12+p)), int(rng()%(12+p))};
        int e = err(c, w.data());
        const int steps = 2000000;
        for (int s = 0; s < steps; s++) {
            tries++;
            int p = rng() % K; G old = c[p];
            int m = rng() % 4;
            if (m == 0) c[p].op = rng() % 3; else if (m < 3) c[p].a = rng() % (12+p); else c[p].b = rng() % (12+p);
            int ne = err(c, w.data());
            double t = 0.05 + 2.0 * (steps - s) / steps;
            if (ne <= e || std::generate_canonical<double, 32>(rng) < std::exp((e - ne) / t)) e = ne; else c[p] = old;
            if (e < best) { best = e; fprintf(stderr, "best %d after %lld\n", best, tries); }
            if (e == 0) {
                printf("FOUND");
                for (auto& g : c) printf(" %d %d %d", g.op, g.a, g.b);
                printf("\n"); fflush(stdout);
                break;
            }
        }
    }
    fprintf(stderr, "done %lld tries best %d\n", tries, best);
}
