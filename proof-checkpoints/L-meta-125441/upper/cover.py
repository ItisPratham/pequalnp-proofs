"""Cost-model cover search (no sharing between terms): f = OR of terms, or f = NOT(OR of terms over zeros).
term = rectangle R x C, or cross product (R1|C1)&(R2|C2). Set costs use NOT complements."""
from itertools import combinations
import sys
T=15088035712
ONES={(i,j) for i in range(6) for j in range(6) if T>>(6*i+j)&1}
ALL={(i,j) for i in range(6) for j in range(6)}
def c(S):  # cost of OR of a nonempty proper row (or col) set
    return min(len(S)-1, 6-len(S))
def fcost(A,B):  # cost of union of full rows A and full cols B
    if not A: return c(B)
    if not B: return c(A)
    return min(c(A)+c(B)+1, (5-len(A))+(5-len(B))+2 if len(A)<6 and len(B)<6 else 99)
def cells(R,C): return {(i,j) for i in R for j in C}
subsets=[frozenset(s) for k in range(1,6) for s in combinations(range(6),k)]
def terms(U):
    out={}
    def add(cs,cost,name):
        cs=frozenset(cs)
        if cs and (cs not in out or out[cs][0]>cost): out[cs]=(cost,name)
    for R in subsets:
        for C in subsets:
            if cells(R,C)<=U:
                add(cells(R,C), min(c(R)+c(C)+1, (6-len(R))+(6-len(C))), f"rect{sorted(R)}x{sorted(C)}")
    rects=[(R,C) for R in subsets for C in subsets if cells(R,C)<=U]
    for (R1,C2) in rects:
        for (R2,C1) in rects:
            for I in ([frozenset()] + [frozenset({k}) for k in range(6)]):
              for J in ([frozenset()] + [frozenset({k}) for k in range(6)]):
                A1,A2=R1|I,R2|I; B1,B2=C1|J,C2|J
                if A1&A2!=I or B1&B2!=J: continue
                cs=cells(A1,B2)|cells(A2,B1)|cells(I,range(6))|cells(range(6),J)
                if cs<=U:
                    add(cs, fcost(A1,B1)+fcost(A2,B2)+1, f"cross({sorted(A1)}|{sorted(B1)})&({sorted(A2)}|{sorted(B2)})")
    return out
def best_cover(U, budget):
    tl=terms(U)
    # keep maximal-ish: drop terms dominated (subset cells, >= cost)
    items=sorted(tl.items(), key=lambda kv:(kv[1][0]-len(kv[0])/10))
    print(len(items),"terms",file=sys.stderr)
    U=frozenset(U); best=[budget+1,None]
    cellterms={x:[t for t in items if x in t[0]] for x in U}
    def dfs(cov,cost,chosen):
        if cost>=best[0]: return
        if cov==U:
            best[0]=cost; best[1]=list(chosen); print(cost,[t[1][1] for t in chosen],flush=True); return
        x=min(U-cov, key=lambda x:len(cellterms[x]))
        for t in cellterms[x]:
            nc=cost+t[1][0]+(1 if chosen else 0)
            if nc<best[0]: chosen.append(t); dfs(cov|t[0],nc,chosen); chosen.pop()
    dfs(frozenset(),0,[])
    return best
mode=sys.argv[1]
if mode=='ones': best_cover(ONES, 15)
else:
    b=best_cover(ALL-ONES, 15)
