import itertools
N=15088035712
T=[[ (N>>(6*i+j))&1 for j in range(6)] for i in range(6)]
for r in T: print(''.join('1' if x else '.' for x in r))
cells=[(i,j) for i in range(6) for j in range(6)]
def inp(c): return (1<<c[0])|(1<<(6+c[1]))
def tv(c): return T[c[0]][c[1]]
# forced wires: omit wire k (repair), increase j
def pairs(k):
    res={}
    for p in cells:
        for q in cells:
            x=inp(p); y=inp(q)|(1<<k)
            d=x^y
            if d and d&(d-1)==0 and (y&d):
                j=d.bit_length()-1
                res.setdefault(j,[]).append((p,q,tv(p),tv(q)))
    return res
for k in range(12):
    pr=pairs(k)
    unate=[j for j,l in pr.items() if any(a==1 and b==0 for *_,a,b in l) and any(a==0 and b==1 for *_,a,b in l)]
    mono=[j for j,l in pr.items() if any(a==1 and b==0 for *_,a,b in l)]
    print(k,'unate-forced via',unate,'mono-forced via',mono)
