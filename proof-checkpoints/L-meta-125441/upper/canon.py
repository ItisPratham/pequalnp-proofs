"""Put a circuit into the --canon form of decide.py (for sanity checks). usage: canon.py in.json out.json"""
import json, sys
sys.path.insert(0, '.')
NIN = 12
def canon(gates):
    # gates: list of (op, ins); wire of gate g = NIN+g. Represent by node ids to survive reordering.
    nodes = {NIN + g: (op, list(ins)) for g, (op, ins) in enumerate(gates)}
    out = NIN + len(gates) - 1
    innots = sorted([w for w, (op, ins) in nodes.items() if op == 'not' and ins[0] < NIN], key=lambda w: nodes[w][1][0])
    notof = {nodes[w][1][0]: w for w, (op, ins) in nodes.items() if op == 'not' and ins[0] >= NIN}
    units = [w for w, (op, ins) in nodes.items() if op != 'not']  # topological (original order)
    def layout(units):
        order = innots + [x for u in units for x in ([u, notof[u]] if u in notof else [u])]
        pos = {w: (w if w < NIN else NIN + i) for i, w in enumerate(order)}
        pos.update({w: w for w in range(NIN)})
        return order, pos
    changed = True
    while changed:
        changed = False
        order, pos = layout(units)
        for a in range(len(units) - 1):
            p, q = units[a], units[a + 1]
            reads = set(nodes[q][1])
            if p in reads or notof.get(p) in reads:
                continue
            kp = tuple(sorted((pos[x] for x in nodes[p][1]), reverse=True))
            kq = tuple(sorted((pos[x] for x in nodes[q][1]), reverse=True))
            if kq < kp:
                units[a], units[a + 1] = q, p; changed = True; break
    order, pos = layout(units)
    assert order[-1] == out or (out in notof.values() and order[-1] == out)
    res = []
    for w in order:
        op, ins = nodes[w]
        res.append((op, sorted(pos[x] for x in ins)))
    return res
if __name__ == '__main__':
    d = json.load(open(sys.argv[1]))
    c = canon(d['gates'])
    json.dump({'gates': c, 'output': NIN + len(c) - 1}, open(sys.argv[2], 'w'))
    print(c, [g for g, (op, _) in enumerate(c) if op == 'not'])
