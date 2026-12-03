// Annealing over S gate slots; score = W*errors + live gates. Reports exact circuits with live <= goal.
// usage: anneal2 S goal seconds seed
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
int S;
static inline u64 val(const G& g, const u64* w) {
    return g.op == 0 ? (w[g.a] & w[g.b]) : g.op == 1 ? (w[g.a] | w[g.b]) : (M ^ w[g.a]);
}
int live(const std::vector<G>& c) {
    std::vector<char> need(12 + S, 0); need[11 + S] = 1; int n = 0;
    for (int i = S - 1; i >= 0; i--) if (need[12 + i]) { n++; need[c[i].a] = 1; if (c[i].op != 2) need[c[i].b] = 1; }
    return n;
}
int main(int argc, char** argv) {
    S = atoi(argv[1]); int goal = atoi(argv[2]); int secs = atoi(argv[3]);
    std::mt19937_64 rng(atoi(argv[4]));
    std::vector<u64> w(12 + S, 0);
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { w[i] |= 1ull << (6*i+j); w[6+j] |= 1ull << (6*i+j); }
    auto end = std::chrono::steady_clock::now() + std::chrono::seconds(secs);
    long long tries = 0; int bestlive = 99;
    const int W = argc > 5 ? atoi(argv[5]) : 3;
    while (std::chrono::steady_clock::now() < end) {
        std::vector<G> c(S);
        for (int p = 0; p < S; p++) c[p] = {int(rng()%3), int(rng()%(12+p)), int(rng()%(12+p))};
        auto score = [&](int& e) {
            for (int i = 0; i < S; i++) w[12 + i] = val(c[i], w.data());
            e = __builtin_popcountll(w[11 + S] ^ T);
            return W * e + live(c);
        };
        int e; int sc = score(e);
        const int steps = 3000000;
        for (int s = 0; s < steps; s++) {
            tries++;
            int p = rng() % S; G old = c[p];
            int m = rng() % 4;
            if (m == 0) c[p].op = rng() % 3; else if (m < 3) c[p].a = rng() % (12+p); else c[p].b = rng() % (12+p);
            int ne; int ns = score(ne);
            double t = 0.1 + 2.5 * (steps - s) / steps;
            if (ns <= sc || std::generate_canonical<double, 32>(rng) < std::exp((sc - ns) / t)) { sc = ns; e = ne; } else c[p] = old;
            if (e == 0) {
                int l = live(c);
                if (l < bestlive) {
                    bestlive = l;
                    fprintf(stderr, "exact with %d live after %lld\n", l, tries);
                    if (l <= goal) {
                        printf("FOUND %d", l);
                        for (auto& g : c) printf(" %d %d %d", g.op, g.a, g.b);
                        printf("\n"); fflush(stdout);
                    }
                }
            }
        }
    }
    fprintf(stderr, "done %lld tries bestlive %d\n", tries, bestlive);
}
