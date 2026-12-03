# Greedy small certificate lists covering all 1022 proper marks, per polarity.
N=15088035712
T=[[ (N>>(6*i+j))&1 for j in range(6)] for i in range(6)]
cells=[(i,j) for i in range(6) for j in range(6)]
def inp(c): return (1<<c[0])|(1<<(6+c[1]))
def tv(c): return T[c[0]][c[1]]
def bits(x): return sum(1<<(k-1) for k in range(1,11) if x>>k&1)  # F-wire k -> mark bit k-1
out={}
for pol in (0,1):
    certs={}
    for p in cells:
        if tv(p)!=1-pol: continue
        for q in cells:
            if tv(q)!=pol: continue
            for r in cells:
                if tv(r)!=pol: continue
                D1=bits(inp(p)^inp(q)); D2=bits(inp(p)^inp(r))
                if D1&D2: continue
                cov=frozenset(m for m in range(1,1023) if m&D1==0 and m&D2==D2)
                if cov: certs.setdefault(cov,(p,q,r))
    left=set(range(1,1023)); chosen=[]
    while left:
        cov,c=max(certs.items(),key=lambda kv:len(kv[0]&left))
        assert cov&left
        chosen.append(c); left-=cov
    out[pol]=chosen
    print(pol,len(chosen))
idx=lambda c:6*c[0]+c[1]
for pol,name in ((0,'orCerts'),(1,'andCerts')):
    print(f'def {name} : List Nat := [' + ', '.join(str(idx(p)*1296+idx(q)*36+idx(r)) for p,q,r in out[pol])+']')
