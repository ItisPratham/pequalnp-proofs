"""Literal variant: AND/OR gates over 12 inputs and their 12 negations (wires 12..23);
cost = gates + number of distinct negated wires read (each is one NOT gate). --neg N caps that number.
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
NIN = 4 * N
SAMPLES = [(i, N + j) for i in range(N) for j in range(N)]  # sample 6i+j
def inval(i, act): return (i in act) if i < 2 * N else ((i - 2 * N) not in act)
INPUTS = [sum(1 << s for s, act in enumerate(SAMPLES) if inval(w, act)) for w in range(NIN)]
MASK = (1 << len(SAMPLES)) - 1


def replay(gates):
    v = INPUTS.copy()
    for op, ins in gates:
        assert all(0 <= i < len(v) for i in ins)
        if op == "and": v.append(v[ins[0]] & v[ins[1]])
        elif op == "or": v.append(v[ins[0]] | v[ins[1]])
        else: v.append(MASK ^ v[ins[0]])
    return v


def search(count, seconds, seed, distinct, ordered, productive, max_not, cnf=None, min_not=None, not_at=(), last_op=None, not_inputs=False, fix=()):
    sat = SAT(seed)
    use = [[] for _ in range(NIN + count - 1)]
    wiring, values = [], [sat.variables(len(SAMPLES)) for _ in range(count)]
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
            if not_inputs and i >= NIN and g < count - 1:
                sat.clause((-ops[2], -left[i]))  # NOT only on input wires (or as output gate)
        if ordered and g:
            _, pl, pr = wiring[-1]
            for j in range(len(pr)):
                for i in range(j + 1, len(pr)):
                    sat.clause((-right[j], -pr[i]))
                for i in range(j + 1):
                    for k in range(i):
                        sat.clause((-right[j], -pr[j], -pl[i], -left[k]))
        wiring.append((ops, left, right))
        for r, act in enumerate(SAMPLES):
            a, b = sat.variables(2)
            z = values[g][r]
            for vec, choices in ((a, left), (b, right)):
                for i, ch in enumerate(choices):
                    if i < NIN:
                        sat.clause((-ch, vec if inval(i, act) else -vec))
                    else:
                        q = values[i - NIN][r]
                        sat.clause((-ch, -vec, q)); sat.clause((-ch, vec, -q))
            sat.clause((-ops[0], -a, -b, z)); sat.clause((-ops[0], a, -z)); sat.clause((-ops[0], b, -z))
            sat.clause((-ops[1], a, b, -z)); sat.clause((-ops[1], -a, z)); sat.clause((-ops[1], -b, z))
            sat.clause((-ops[2], a, z)); sat.clause((-ops[2], -a, -z))
        if productive:
            zs = values[g]
            sat.clause(zs); sat.clause(tuple(-z for z in zs))
            for i in range(NIN):
                sat.clause(tuple(-z if inval(i, act) else z for z, act in zip(zs, SAMPLES)))
            for prior in values[:g]:
                d = sat.variables(len(SAMPLES))
                sat.clause(d)
                for x, y, dd in zip(zs, prior, d):
                    sat.clause((-dd, x, y)); sat.clause((-dd, -x, -y))
    for s, val in enumerate(values[-1]):
        sat.clause((val if TARGET >> s & 1 else -val,))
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
                sat.clause(use[side+i] + use[side+j] + use[2*N+side+i] + use[2*N+side+j])
    for ops, _, _ in wiring:
        sat.clause((-ops[2],))
    negused = sat.variables(2 * N)
    for k in range(2 * N):
        for u in use[2 * N + k]:
            sat.clause((-u, negused[k]))
    for gs in combinations(negused, NEG + 1):
        sat.clause(tuple(-x for x in gs))
    neg = [ops[2] for ops, _, _ in wiring]
    if max_not is not None:
        for gs in combinations(neg, max_not + 1):
            sat.clause(tuple(-x for x in gs))
    if min_not:
        for gs in combinations(neg, count - min_not + 1):
            sat.clause(gs)
    for g in not_at:
        sat.clause((neg[g],))
    for spec in fix:  # "g:op:a[:b]" forces gate g
        g, op, *ins = spec.split(":")
        g = int(g) % count; ops, left, right = wiring[g]
        sat.clause((ops[("and", "or", "not").index(op)],))
        ins = sorted(int(i) for i in ins)
        sat.clause((left[ins[0]],)); sat.clause((right[ins[-1]],))
    if last_op:
        sat.clause((wiring[-1][0][("and", "or", "not").index(last_op)],))
    if cnf:
        Path(cnf).write_text(f"p cnf {sat.count} {sat.pending.count(0)}\n" +
                             "".join(f"{v} " if v else "0\n" for v in sat.pending))
    print(f"{count} gates: {sat.count} vars, {sat.pending.count(0)} clauses", flush=True)
    t = time.time()
    res = sat.solve(int(seconds * 1000))
    print(f"result {res} ({ {10:'SAT',20:'UNSAT'}.get(res,'TIMEOUT') }) in {time.time()-t:.1f}s", flush=True)
    if res == 10:
        gates = []
        for ops, left, right in wiring:
            op = sat.one_value(ops)
            ins = [sat.one_value(left)] + ([sat.one_value(right)] if op < 2 else [])
            gates.append((("and", "or", "not")[op], ins))
        tab = replay(gates)
        assert tab[-1] == TARGET, "replay mismatch"
        p = HERE / f"litwitness-{count}-n{NEG}-s{seed}.json"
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
    ap.add_argument("--not-inputs", action="store_true")
    ap.add_argument("--fix", nargs="*", default=[])
    ap.add_argument("--neg", type=int, default=1)
    a = ap.parse_args()
    NEG = a.neg
    search(a.gates, a.seconds, a.seed, a.distinct, a.ordered, a.productive, a.max_not, a.cnf,
           a.min_not, a.not_at, a.last_op, a.not_inputs, a.fix)
