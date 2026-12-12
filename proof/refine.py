"""Direct capacity check on the tied 7-grid cases. Use row-by-row DFS."""
from itertools import combinations,product
import json
n=7
P=json.load(open('data/planes7.json'))
def points(f):return [(x,y) for y,row in enumerate(f) for x in row]
def col(a,b,c):
    u=[x-y for x,y in zip(a,b)]
    v=[x-y for x,y in zip(a,c)]
    return all(u[i]*v[j]==v[i]*u[j] for i,j in [(0,1),(1,2),(2,0)])
def cap(forced,allowed):
    # It suffices to upper-bound capacity by 11 if no solution of size at least 12.
    rows=[]
    for y in range(n):
        pre=[p for p in forced if p[1]==y]
        opts=[p for p in allowed if p[1]==y]
        rows.append([pre+list(c) for l in range(2-len(pre),-1,-1) for c in combinations(opts,l)])
    rows.sort(key=len)
    best=11
    def step(i,S):
        nonlocal best
        if len(S)+2*(n-i)<=best:return
        if i==n:
            best=len(S);return
        for r in rows[i]:
            if len(S)+len(r)+2*(n-i-1)<=best:break
            if all((a[0]-b[0])*(a[1]-c[1])!=(a[0]-c[0])*(a[1]-b[1]) for a,b in combinations(S,2) for c in r):
                step(i+1,S+r)
    step(0,[])
    return best
def bound(h):
    i,j,k,a,b,c,d=h
    S={(x,y,k) for x,y in points(P[a])}|{(x,j,z) for x,z in points(P[b])}|{(i,y,z) for y,z in points(P[c])}
    avail=[v for v in product(range(n),repeat=3) if v not in S and all(not col(p,q,v) for p,q in combinations(S,2))]
    caps=[]
    for t,skip in enumerate((i,j,k)):
        v=n*2
        for r in range(n):
            if r==skip:continue
            sl=lambda pts:[p[:t]+p[t+1:] for p in pts if p[t]==r]
            v+=min(cap(sl(S),sl(avail)),13 if min(r,n-1-r)>skip else 14)
        caps.append(v)
    return min(caps)
from collections import Counter
hist=Counter()
for h in json.load(open('data/nine7.json')):
    v=bound(h);hist[v]+=1
    if v>88:print('unresolved',h,v,flush=True)
print(hist)
if sum(hist.values())!=72 or max(hist)>88:raise ValueError(hist)
