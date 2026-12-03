# Saturated monotone 10-gate case: output support F+{x}, disjoint split, monotone factors.
import itertools
exec(open('monofac.py').read().split('import sys')[0])
for U in (list(range(0,11)), list(range(1,12))):
    full=sum(1<<k for k in U); cnt=0
    for m in range(1,(1<<len(U))-1):
        A=sum(1<<U[i] for i in range(len(U)) if m>>i&1); B=full&~A
        cnt+=feasible_or(A,B)+feasible_and(A,B)
    print(U, 'monotone disjoint splits feasible:', cnt)
