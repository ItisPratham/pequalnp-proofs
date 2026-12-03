import sys, glob
T=15088035712; M=(1<<36)-1
IN=[sum(1<<(6*i+j) for j in range(6)) for i in range(6)]+[sum(1<<(6*i+j) for i in range(6)) for j in range(6)]
def run(c):
    v=IN[:]
    for op,a,b in c: v.append(v[a]&v[b] if op==0 else v[a]|v[b] if op==1 else M^v[a])
    return v
def pure(x):
    rows=[(x>>(6*i))&63 for i in range(6)]
    if all(r in (0,63) for r in rows): S={i for i in range(6) if rows[i]}; return 'R',S
    if len(set(rows))==1: S={j for j in range(6) if rows[0]>>j&1}; return 'C',S
    return None
for f in sys.argv[1:]:
  for line in open(f):
    if not line.startswith('FOUND'): continue
    n=list(map(int,line.split()[1:])); c=[tuple(n[i:i+3]) for i in range(0,len(n),3)]
    K=len(c); v=run(c); assert v[-1]==T
    for g in range(K):
        p=pure(v[12+g])
        if not p: continue
        # mffc: gates only feeding into g
        fan={}
        for h,(op,a,b) in enumerate(c):
            for w in ({a} if op==2 else {a,b}): fan.setdefault(w,set()).add(12+h)
        cone={12+g}; changed=True
        while changed:
            changed=False
            for h in range(g-1,-1,-1):
                w=12+h
                if w not in cone and fan.get(w) and fan[w]<=cone: cone.add(w); changed=True
        S=p[1]; cheap=min(len(S)-1, 6-len(S)) if 0<len(S)<6 else 0
        if cheap < len(cone): print(f, 'gate',g,p,'cone',len(cone),'cheap',cheap, c)
