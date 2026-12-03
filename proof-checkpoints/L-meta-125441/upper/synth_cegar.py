"""CEGAR variant of synth.py (samples added lazily on counterexamples).
Exact SAT synthesis for L-meta-125441 on the 36 promised inputs (adapted from L-meta-124005/synthesize.py).

Encoding: k gates, gate g is wire 12+g, op one-hot {and,or,not}, operands left<=right one-hot over
earlier wires (not: left==right; and/or: left<right with --distinct), output = last gate, every
other gate read. --productive: each gate nonconstant on the 36 samples and differs from every input
and every earlier gate. --ordered: adjacent independent gates in lexicographic order.
"""
import argparse, json, runpy, time
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SAT = runpy.run_path(str(HERE.parents[1] / "L-meta-18683" / "synthesize.py"))["SAT"]
TARGET = 15088035712
N = 6
NIN = 2 * N
SAMPLES = [(i, N + j) for i in range(N) for j in range(N)]  # sample 6i+j
INPUTS = [sum(1 << s for s, act in enumerate(SAMPLES) if w in act) for w in range(NIN)]
MASK = (1 << len(SAMPLES)) - 1


def replay(gates):
    v = INPUTS.copy()
    for op, ins in gates:
        assert all(0 <= i < len(v) for i in ins)
        if op == "and": v.append(v[ins[0]] & v[ins[1]])
        elif op == "or": v.append(v[ins[0]] | v[ins[1]])
        else: v.append(MASK ^ v[ins[0]])
    return v


def add_sample(sat, wiring, values, r):
    act = SAMPLES[r]
    for g, (ops, left, right) in enumerate(wiring):
        values[g][r] = sat.variables(1)[0]
    for g, (ops, left, right) in enumerate(wiring):
                a, b = sat.variables(2)
                z = values[g][r]
                for vec, choices in ((a, left), (b, right)):
                    for i, ch in enumerate(choices):
                        if i < NIN:
                            sat.clause((-ch, vec if i in act else -vec))
                        else:
                            q = values[i - NIN][r]
                            sat.clause((-ch, -vec, q)); sat.clause((-ch, vec, -q))
                sat.clause((-ops[0], -a, -b, z)); sat.clause((-ops[0], a, -z)); sat.clause((-ops[0], b, -z))
                sat.clause((-ops[1], a, b, -z)); sat.clause((-ops[1], -a, z)); sat.clause((-ops[1], -b, z))
                sat.clause((-ops[2], a, z)); sat.clause((-ops[2], -a, -z))
    v = values[-1][r]
    sat.clause((v if TARGET >> r & 1 else -v,))


def search(count, seconds, seed, distinct, ordered, productive, max_not, cnf=None, min_not=None, not_at=(), last_op=None):
    sat = SAT(seed)
    use = [[] for _ in range(NIN + count - 1)]
    wiring, values = [], [[None]*len(SAMPLES) for _ in range(count)]
    for g in range(count):
        ops = sat.variables(3)
        left, right = sat.variables(NIN + g), sat.variables(NIN + g)
        sat.one(ops); sat.one(left); sat.one(right)
        for i in range(NIN + g):
            for j in range(i):
                sat.clause((-left[i], -right[j]))
            sat.clause((-ops[2], -left[i], right[i]))
            if distinct:
                sat.clause((ops[2], -left[i], -right[i]))
            use[i].extend((left[i], right[i]))
        if ordered and g:
            _, pl, pr = wiring[-1]
            for j in range(len(pr)):
                for i in range(j + 1, len(pr)):
                    sat.clause((-right[j], -pr[i]))
                for i in range(j + 1):
                    for k in range(i):
                        sat.clause((-right[j], -pr[j], -pl[i], -left[k]))
        wiring.append((ops, left, right))
        if productive:
            zs = values[g]
            sat.clause(zs); sat.clause(tuple(-z for z in zs))
            for i in range(NIN):
                sat.clause(tuple(-z if i in act else z for z, act in zip(zs, SAMPLES)))
            for prior in values[:g]:
                d = sat.variables(len(SAMPLES))
                sat.clause(d)
                for x, y, dd in zip(zs, prior, d):
                    sat.clause((-dd, x, y)); sat.clause((-dd, -x, -y))
    for w in range(NIN, len(use)):
        sat.clause(use[w])
    # every row wire except row 0 and every column wire except col 5 must be read? Only wires whose
    # row/col pattern differs from another wire on the same side are needed; keep it simple: two
    # wires on one side with different table lines cannot both be unread.
    rows = [tuple(TARGET >> (N*i+j) & 1 for j in range(N)) for i in range(N)]
    cols = [tuple(TARGET >> (N*i+j) & 1 for i in range(N)) for j in range(N)]
    for side, lines in ((0, rows), (N, cols)):
        for i, j in combinations(range(N), 2):
            if lines[i] != lines[j]:
                sat.clause(use[side+i] + use[side+j])
    neg = [ops[2] for ops, _, _ in wiring]
    if max_not is not None:
        for gs in combinations(neg, max_not + 1):
            sat.clause(tuple(-x for x in gs))
    if min_not:
        for gs in combinations(neg, count - min_not + 1):
            sat.clause(gs)
    for g in not_at:
        sat.clause((neg[g],))
    if last_op:
        sat.clause((wiring[-1][0][("and", "or", "not").index(last_op)],))
    if cnf:
        Path(cnf).write_text(f"p cnf {sat.count} {sat.pending.count(0)}\n" +
                             "".join(f"{v} " if v else "0\n" for v in sat.pending))
    import random
    rnd = random.Random(seed)
    for r in rnd.sample(range(len(SAMPLES)), 10):
        add_sample(sat, wiring, values, r)
    t = time.time(); used = 10
    while True:
        left_ms = int((seconds - (time.time() - t)) * 1000)
        res = sat.solve(max(left_ms, 1)) if left_ms > 0 else 0
        if res != 10:
            break
        gates = []
        for ops, left, right in wiring:
            op = sat.one_value(ops)
            ins = [sat.one_value(left)] + ([sat.one_value(right)] if op < 2 else [])
            gates.append((("and", "or", "not")[op], ins))
        bad = [r for r in range(len(SAMPLES)) if (replay(gates)[-1] ^ TARGET) >> r & 1]
        if not bad:
            break
        add_sample(sat, wiring, values, rnd.choice(bad)); used += 1
    print(f"{count} gates: {sat.count} vars, samples {used}", flush=True)
    print(f"result {res} ({ {10:'SAT',20:'UNSAT'}.get(res,'TIMEOUT') }) in {time.time()-t:.1f}s", flush=True)
    if res == 10:
        tab = replay(gates)
        assert tab[-1] == TARGET, "replay mismatch"
        p = HERE / f"witness-{count}-s{seed}.json"
        p.write_text(json.dumps({"gates": gates, "output": NIN + count - 1}) + "\n")
        print(p, gates, flush=True)
    sat.close()
    return res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("gates", type=int)
    ap.add_argument("--seconds", type=float, default=600)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--distinct", action="store_true")
    ap.add_argument("--ordered", action="store_true")
    ap.add_argument("--productive", action="store_true")
    ap.add_argument("--max-not", type=int)
    ap.add_argument("--cnf")
    ap.add_argument("--min-not", type=int)
    ap.add_argument("--not-at", type=int, nargs="*", default=[])
    ap.add_argument("--last-op", choices=("and", "or", "not"))
    a = ap.parse_args()
    search(a.gates, a.seconds, a.seed, a.distinct, a.ordered, a.productive, a.max_not, a.cnf,
           a.min_not, a.not_at, a.last_op)
