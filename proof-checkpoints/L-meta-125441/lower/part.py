import itertools,sys
N=15088035712
T=[[ (N>>(6*i+j))&1 for j in range(6)] for i in range(6)]
cells=[(i,j) for i in range(6) for j in range(6)]
def inp(c): return (1<<c[0])|(1<<(6+c[1]))
def tv(c): return T[c[0]][c[1]]
def check(S):
    S=list(S); Sm=sum(1<<k for k in S)
    bad=[]
    for m in range(1,(1<<len(S))-1):
        A=sum(1<<S[i] for i in range(len(S)) if m>>i&1); B=Sm&~A
        for pol in (0,1):
            # pol=1 AND: need p target0, q,r target1, p~q on A, p~r on B
            found=None
            for p in cells:
                if tv(p)!=(1-pol): continue
                for q in cells:
                    if tv(q)!=pol or (inp(p)^inp(q))&A: continue
                    for r in cells:
                        if tv(r)!=pol or (inp(p)^inp(r))&B: continue
                        found=(p,q,r);break
                    if found:break
                if found:break
            if not found: bad.append((m,pol))
    return bad
F=range(1,11)
print('F',len(check(F)))
print('F+0',len(check([0]+list(F))))
print('F+11',len(check(list(F)+[11])))
print('all',len(check(range(12))))
