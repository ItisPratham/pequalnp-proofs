N=15088035712
T=[[ (N>>(6*i+j))&1 for j in range(6)] for i in range(6)]
cells=[(i,j) for i in range(6) for j in range(6)]
def inp(c): return (1<<c[0])|(1<<(6+c[1]))
def tv(c): return T[c[0]][c[1]]
# useful conflicts for k=1..10
oth=[];P=[];Q=[];R=[];S=[]
for k in range(1,11):
    done=False
    for j in range(12):
        fall=rise=None
        for p in cells:
            for q in cells:
                x=inp(p); y=inp(q)|(1<<k)
                if x^y==(1<<j) and (y>>j)&1:
                    if tv(p)==1 and tv(q)==0 and not fall: fall=(p,q)
                    if tv(p)==0 and tv(q)==1 and not rise: rise=(p,q)
        if fall and rise:
            oth.append(j);P.append(fall[0]);Q.append(fall[1]);R.append(rise[0]);S.append(rise[1]);break
fmt=lambda L:'![' + ', '.join(f'({a},{b})' for a,b in L)+']'
print('other',oth);print('p',fmt(P));print('q',fmt(Q));print('r',fmt(R));print('s',fmt(S))
# obstruction table: mark index m bit i <-> wire i+1 in A
Fw=list(range(1,11))
tabs={0:[],1:[]}
for pol in (0,1):
    for m in range(1024):
        A=sum(1<<Fw[i] for i in range(10) if m>>i&1); B=sum(1<<Fw[i] for i in range(10) if not m>>i&1)
        cert=0
        if 0<m<1023:
            found=None
            for p in cells:
                if tv(p)!=1-pol: continue
                for q in cells:
                    if tv(q)!=pol or (inp(p)^inp(q))&A: continue
                    for r in cells:
                        if tv(r)!=pol or (inp(p)^inp(r))&B: continue
                        found=(p,q,r);break
                    if found:break
                if found:break
            assert found
            idx=lambda c:6*c[0]+c[1]
            cert=idx(found[0])*1296+idx(found[1])*36+idx(found[2])
        tabs[pol].append(cert)
for pol,name in ((0,'orCases'),(1,'andCases')):
    L=tabs[pol]
    print(f'def {name} : Array Nat := #[')
    for i in range(0,1024,16): print('  '+', '.join(map(str,L[i:i+16]))+(',' if i+16<1024 else ']'))
