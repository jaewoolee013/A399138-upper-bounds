"""A second path for the 465 ties, using 2D masks and primitive steps."""
import json, itertools, math
from collections import defaultdict
from functools import cache
full=json.load(open('data/planes8.json'))
near=json.load(open('data/near8.json'))
masks=[sum(1<<(8*y+x) for y,row in enumerate(f) for x in row) for f in full]
masks.extend(sum(t<<(8*y) for y,t in enumerate(f)) for f in near)
rows=defaultdict(list)
for m in masks:
    for y in range(8):rows[y,(m>>(8*y))&255].append(m)
def plane(ax,t,m):
    return {p[:ax]+(t,)+p[ax:] for i in range(64) if (m>>i)&1 for p in [(i%8,i//8)]}
@cache
def line(p,q):
    x,y,z=p
    a,b,c=[v-w for v,w in zip(q,p)]
    g=math.gcd(a,b,c)
    return [(x+k*(a//g),y+k*(b//g),z+k*(c//g)) for k in range(-7,8) if k not in [0,g]
            and 0<=x+k*(a//g)<8 and 0<=y+k*(b//g)<8 and 0<=z+k*(c//g)<8]
def forbidden(S):
    out=set()
    for p,q in itertools.combinations(sorted(S),2):out.update(line(p,q))
    return out
def slices(S,ban,T,ax):
    u,v=[d for d in range(3) if d!=ax]
    want=[0]*8; bad=[0]*8
    for pts,target in [(S,want),(ban,bad)]:
        for p in pts:target[p[ax]]|=1<<(p[u]+8*p[v])
    for t in range(8):
        if t==T[ax]:continue
        y=T[v]
        allowed=rows[y,(want[t]>>(8*y))&255]
        deep=min(t,7-t)>T[ax]
        best=2
        choices=[]
        for m in allowed:
            cost=16-m.bit_count()
            if cost>best:break
            if cost==0 and deep:continue
            if want[t]&m==want[t] and not m&bad[t]:
                choices.append(m)
                best=cost
        yield best,t,choices
branches=0
for i,j,k,a,b,c,original in json.load(open('ties.json')):
    T=(i,j,k)
    S=plane(0,i,masks[c])|plane(1,j,masks[b])|plane(2,k,masks[a])
    ban=forbidden(S)
    assert not S&ban
    groups=[]
    for ax in range(3):
        parts=list(slices(S,ban,T,ax))
        cost=sum(r[0] for r in parts)
        if cost>9:break
        if cost>=8:
            # Different tie order: prefer larger slice indices and axes.
            options=sorted((len(ms),-t,ms) for _,t,ms in parts if ms)[:10-cost]
            assert len(options)==10-cost
            groups.append((sum(q[0] for q in options),-ax,options))
    else:
        _,neg,options=min(groups)
        for _,nt,ms in options:
            for m in ms:
                branches+=1
                A=S|plane(-neg,-nt,m)
                B=forbidden(A)
                if A&B:continue
                assert any(sum(q[0] for q in slices(A,B,T,axis))>9 for axis in range(3)),(T,a,b,c,m)
print('All 465 ties eliminated, fourth planes checked:',branches)
