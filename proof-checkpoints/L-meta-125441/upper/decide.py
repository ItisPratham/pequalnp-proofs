"""Decide one (size, NOT positions) case for L-meta-125441 on the 36 promised inputs.

usage: decide.py S --nots P1 [P2 ...] [--seconds T] [--ordered] [--productive] [--seed N]

Encoding (each item is a size-preserving normalization of a minimum circuit, or a fact about it):
- gates 0..S-1, gate g is wire 12+g; gates listed in --nots are NOT gates, all others AND/OR;
  NOT reads one earlier wire; AND/OR read two distinct earlier wires a<b; output = last gate.
- every non-output gate is read (a minimum circuit has no dead gate);
- among the six row wires at most one is unread, same for columns (all row lines differ, all
  column lines differ, so two unread rows would be indistinguishable);
- read budget: (total operand reads) - (distinct wires read) <= B - 9, B = number of AND/OR gates.
  Total reads = 2B + n; distinct wires read >= (S-1 gates) + 10 inputs, by the two items above;
- no NOT reads a NOT gate (NOT NOT x can be replaced by x, saving two gates);
- --productive: no gate is constant on the 36 inputs or equal to an input or an earlier gate;
- --ordered: if gate g+1 does not read gate g then (right,left) of g <= (right,left) of g+1
  lexicographically (adjacent independent gates can be swapped; same rule as L-meta-124005).
- --lite: every AND/OR gate has operands that are incomparable on the 36 inputs (otherwise the gate
  equals one operand), and no gate is constant or equal to an input wire;
- --support: redundant structural-support variables; a gate whose support omits two row wires
  (or two column wires) takes equal values on the two inputs that differ only there;
- --unread R C: case split; row R (column C) is the unread wire of its side, -1 = all six read;
- --canon (implies the unit form of --ordered): every NOT that reads an input sits in a prefix
  0..k-1 of NOT gates reading inputs in increasing order; every other NOT reads the gate just
  before it (move each NOT right after its operand). Consecutive AND/OR gates p < q (at most one
  NOT between them, the NOT of p) with q reading neither p nor NOT p satisfy key(p) <= key(q).
  Validity: units (AND/OR gate + its NOT) can be bubble-sorted by key; the key sequence decreases
  lexicographically at each swap, so the process ends.
"""
import argparse, json, runpy, time
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SAT = runpy.run_path(str(HERE.parents[1] / "L-meta-18683" / "synthesize.py"))["SAT"]
TARGET = 15088035712
N, NIN = 6, 12
SAMPLES = [(i, N + j) for i in range(N) for j in range(N)]
INPUTS = [sum(1 << s for s, act in enumerate(SAMPLES) if w in act) for w in range(NIN)]
MASK = (1 << 36) - 1


def replay(gates):
    v = INPUTS.copy()
    for op, ins in gates:
        v.append(v[ins[0]] & v[ins[1]] if op == "and" else v[ins[0]] | v[ins[1]] if op == "or" else MASK ^ v[ins[0]])
    return v


def at_most(sat, lits, k):
    """Sequential counter: at most k of lits true."""
    if k >= len(lits):
        return
    if k == 0:
        for l in lits:
            sat.clause((-l,))
        return
    prev = None
    for idx, l in enumerate(lits):
        cur = sat.variables(k)
        sat.clause((-l, cur[0]))
        if prev:
            for j in range(k):
                sat.clause((-prev[j], cur[j]))
            for j in range(1, k):
                sat.clause((-l, -prev[j - 1], cur[j]))
            sat.clause((-l, -prev[k - 1]))
        prev = cur


def decide(S, nots, seconds, ordered, productive, seed, canon=False, force=None, lite=False, support=False, unread=(None, None)):
    nots = set(nots)
    kpre = 0
    while kpre in nots:
        kpre += 1
    if canon:
        for t in nots:
            assert t < kpre or (t >= 1 and t - 1 not in nots), 'cube not canonical'
    B = S - len(nots)
    sat = SAT(seed)
    nw = NIN + S
    use = [[] for _ in range(nw)]
    vals = [sat.variables(36) for _ in range(S)]
    gates = []  # (is_or or None, left, right or None)
    for g in range(S):
        m = NIN + g
        left = sat.variables(m)
        sat.one(left)
        if g in nots:
            right, is_or = None, None
            for i in range(NIN, m):
                if i - NIN in nots:
                    sat.clause((-left[i],))
            if canon:
                if g < kpre:
                    for i in range(NIN, m):
                        sat.clause((-left[i],))
                    if g:  # increasing input index within the prefix
                        pl0 = gates[g - 1][1]
                        for i in range(NIN):
                            for j in range(i + 1):
                                sat.clause((-pl0[i], -left[j]))
                else:
                    sat.clause((left[m - 1],))
            for i in range(m):
                use[i].append(left[i])
        else:
            right = sat.variables(m)
            sat.one(right)
            is_or = sat.variables(1)[0]
            for i in range(m):
                for j in range(i + 1):
                    sat.clause((-left[i], -right[j]))  # left < right
                use[i].extend((left[i], right[i]))
        gates.append((is_or, left, right))
        prev = g - 1 if (g - 1 not in nots) else (g - 2 if canon and g - 1 >= kpre else -1)
        if (ordered or canon) and g not in nots and prev >= 0 and prev not in nots:
            _, pl, pr = gates[prev]
            # if g does not read g-1 (right != NIN+g-1), key(g-1) <= key(g)
            for j in range(len(pr)):
                for i in range(j + 1, len(pr)):
                    sat.clause((-right[j], -pr[i]))
                for i in range(j + 1):
                    for k in range(i):
                        sat.clause((-right[j], -pr[j], -pl[i], -left[k]))
        inc = ([], [])
        for r, act in enumerate(SAMPLES):
            z = vals[g][r]
            ops = [(left, sat.variables(1)[0])] + ([(right, sat.variables(1)[0])] if right else [])
            for choices, x in ops:
                for i, ch in enumerate(choices):
                    if i < NIN:
                        sat.clause((-ch, x if i in act else -x))
                    else:
                        q = vals[i - NIN][r]
                        sat.clause((-ch, -x, q)); sat.clause((-ch, x, -q))
            if right is None:
                a = ops[0][1]
                sat.clause((a, z)); sat.clause((-a, -z))
            else:
                a, b = ops[0][1], ops[1][1]
                if lite:
                    inc[0].append(sat.variables(1)[0]); inc[1].append(sat.variables(1)[0])
                    sat.clause((-inc[0][-1], a)); sat.clause((-inc[0][-1], -b))
                    sat.clause((-inc[1][-1], b)); sat.clause((-inc[1][-1], -a))
                # AND: z = a&b when not is_or; OR: z = a|b when is_or
                sat.clause((is_or, -a, -b, z)); sat.clause((is_or, a, -z)); sat.clause((is_or, b, -z))
                sat.clause((-is_or, a, b, -z)); sat.clause((-is_or, -a, z)); sat.clause((-is_or, -b, z))
        if lite:
            zs = vals[g]
            if right is not None:
                sat.clause(inc[0]); sat.clause(inc[1])  # operands incomparable
            sat.clause(zs); sat.clause(tuple(-z for z in zs))
            for i in range(NIN):
                sat.clause(tuple(-z if i in act else z for z, act in zip(zs, SAMPLES)))
        if productive:
            zs = vals[g]
            sat.clause(zs); sat.clause(tuple(-z for z in zs))
            for i in range(NIN):
                sat.clause(tuple(-z if i in act else z for z, act in zip(zs, SAMPLES)))
            for prior in vals[:g]:
                d = sat.variables(36)
                sat.clause(d)
                for x, y, dd in zip(zs, prior, d):
                    sat.clause((-dd, x, y)); sat.clause((-dd, -x, -y))
    if support:
        sup = []
        for g, (is_or, left, right) in enumerate(gates):
            sg = sat.variables(NIN)
            sup.append(sg)
            sels = [left] + ([right] if right is not None else [])
            for w in range(NIN):
                reasons = []
                for sl in sels:
                    sat.clause((-sl[w], sg[w]))
                    reasons.append(sl[w])
                    for x in range(NIN, len(sl)):
                        t = sat.variables(1)[0]
                        sat.clause((-sl[x], -sup[x - NIN][w], sg[w]))
                        sat.clause((-t, sl[x])); sat.clause((-t, sup[x - NIN][w]))
                        reasons.append(t)
                sat.clause([-sg[w]] + reasons)
            z = vals[g]
            for side in (0, 1):
                for a_, b_ in combinations(range(N), 2):
                    wa, wb = side * N + a_, side * N + b_
                    for o in range(N):
                        ra = N * a_ + o if side == 0 else N * o + a_
                        rb = N * b_ + o if side == 0 else N * o + b_
                        sat.clause((sg[wa], sg[wb], -z[ra], z[rb]))
                        sat.clause((sg[wa], sg[wb], z[ra], -z[rb]))
    for s, v in enumerate(vals[-1]):
        sat.clause((v if TARGET >> s & 1 else -v,))
    for w in range(NIN, nw - 1):
        sat.clause(use[w])
    rows = [tuple(TARGET >> (N*i+j) & 1 for j in range(N)) for i in range(N)]
    cols = [tuple(TARGET >> (N*i+j) & 1 for i in range(N)) for j in range(N)]
    for side, lines in ((0, rows), (N, cols)):
        for i, j in combinations(range(N), 2):
            if lines[i] != lines[j]:
                sat.clause(use[side+i] + use[side+j])
    for side, u in ((0, unread[0]), (N, unread[1])):
        if u is None:
            continue
        for i in range(N):
            if i == u:
                for sel in use[side + i]:
                    sat.clause((-sel,))
            else:
                sat.clause(use[side + i])
    # read budget: excess reads <= B - 9
    slots = []
    for is_or, left, right in gates:
        slots.append(left)
        if right is not None:
            slots.append(right)
    seen = [None] * nw
    excess = []
    for sl in slots:
        e = sat.variables(1)[0]
        excess.append(e)
        new_seen = [None] * nw
        for w, sel in enumerate(sl):
            if seen[w] is not None:
                sat.clause((-sel, -seen[w], e))
            ns = sat.variables(1)[0]
            sat.clause((-sel, ns))
            if seen[w] is not None:
                sat.clause((-seen[w], ns))
            new_seen[w] = ns
        for w in range(len(sl), nw):
            new_seen[w] = seen[w]
        seen = new_seen
    at_most(sat, excess, B - 9)
    if force:
        for g, (op, ins) in enumerate(json.loads(Path(force).read_text())["gates"]):
            is_or, left, right = gates[g]
            sat.clause((left[ins[0]],))
            if right is not None:
                sat.clause((right[ins[1]],)); sat.clause((is_or if op == "or" else -is_or,))
    t = time.time()
    res = sat.solve(int(seconds * 1000))
    status = {10: "SAT", 20: "UNSAT"}.get(res, "TIMEOUT")
    out = {"size": S, "nots": sorted(nots), "ordered": ordered, "canon": canon, "productive": productive, "lite": lite, "support": support, "unread": unread,
           "result": status, "secs": round(time.time() - t, 1), "vars": sat.count}
    if res == 10:
        gl = []
        for g, (is_or, left, right) in enumerate(gates):
            if right is None:
                gl.append(("not", [sat.one_value(left)]))
            else:
                op = "or" if sat.lib.pnp_sat_val(sat.solver, is_or) > 0 else "and"
                gl.append((op, [sat.one_value(left), sat.one_value(right)]))
        assert replay(gl)[-1] == TARGET, "replay mismatch"
        p = HERE / f"witness-{S}-n{'_'.join(map(str, sorted(nots)))}.json"
        p.write_text(json.dumps({"gates": gl, "output": NIN + S - 1}) + "\n")
        out["witness"] = str(p)
    sat.close()
    print(json.dumps(out), flush=True)
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("S", type=int)
    ap.add_argument("--nots", type=int, nargs="*", default=[])
    ap.add_argument("--seconds", type=float, default=300)
    ap.add_argument("--ordered", action="store_true")
    ap.add_argument("--productive", action="store_true")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--canon", action="store_true")
    ap.add_argument("--force")
    ap.add_argument("--lite", action="store_true")
    ap.add_argument("--support", action="store_true")
    ap.add_argument("--unread", type=int, nargs=2, help="row col left unread; -1 = every wire of that side read")
    a = ap.parse_args()
    ur = (None, None) if a.unread is None else tuple(None if False else x for x in a.unread)
    decide(a.S, a.nots, a.seconds, a.ordered, a.productive, a.seed, a.canon, a.force, a.lite, a.support, ur)
