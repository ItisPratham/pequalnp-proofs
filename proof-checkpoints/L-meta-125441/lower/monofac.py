import itertools
N=15088035712
T=[[ (N>>(6*i+j))&1 for j in range(6)] for i in range(6)]
cells=[(i,j) for i in range(6) for j in range(6)]
def inp(c): return (1<<c[0])|(1<<(6+c[1]))
def tv(c): return T[c[0]][c[1]]
ones=[inp(c) for c in cells if tv(c)]; zeros=[inp(c) for c in cells if not tv(c)]
def le(x,y,M): return (x&M)&~(y&M)==0
def feasible_or(A,B):
    for p in ones:
        ga=all(not le(p,z,A) for z in zeros); hb=all(not le(p,z,B) for z in zeros)
        if not(ga or hb): return False
    return True
def feasible_and(A,B):
    for z in zeros:
        ga=all(not le(p,z,A) for p in ones); hb=all(not le(p,z,B) for p in ones)
        if not(ga or hb): return False
    return True
import sys
U=list(range(int(sys.argv[1]),int(sys.argv[2])))
full=sum(1<<k for k in U)
res=[]
for assign in itertools.product(range(3),repeat=len(U)):
    A=sum(1<<U[i] for i in range(len(U)) if assign[i]!=1); B=sum(1<<U[i] for i in range(len(U)) if assign[i]!=0)
    if A==full or B==full: continue
    for name,fn in (('or',feasible_or),('and',feasible_and)):
        if fn(A,B): res.append((name,bin(A).count('1'),bin(B).count('1'),bin(A&B).count('1'),[k for k in U if A>>k&1],[k for k in U if B>>k&1]))
print(len(res))
for r in sorted(res,key=lambda r:r[3])[:30]: print(r)
