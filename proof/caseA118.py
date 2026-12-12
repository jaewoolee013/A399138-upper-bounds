"""Side 8, size 118, with a full plane in every direction. Run roots118.js first.
All points and planes are represented in a common 512-bit coordinate system.
Only this conditional subcase is addressed here.
"""
from itertools import combinations, product
from collections import Counter,defaultdict
from functools import cache
from math import gcd
import json

def read(path):
    with open(path) as f:return json.load(f)
F=[tuple(sum(1<<x for x in r) for r in board) for board in read('data/planes8.json')]
U=F+list(map(tuple,read('data/near8.json')))
V=[tuple(sum(((row>>x)&1)<<y for y,row in enumerate(b)) for x in range(8)) for b in U]
coords=list(product(range(8), repeat=3))
bits=[1<<i for i in range(512)]
def idx(p):return p[0]*64+p[1]*8+p[2]
def members(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

# For every pair of points, collect all other cube points on its line.
line=[]
for u,(x,y,z) in enumerate(coords):
    grp=defaultdict(int); keys=[]
    for v,(i,j,k) in enumerate(coords):
        g=(gcd(i-x,j-y,k-z) or 1)*(1 if v>u else -1)
        key=((i-x)//g,(j-y)//g,(k-z)//g)
        grp[key]|=bits[v]; keys.append(key)
    line.append([grp[keys[v]]^bits[v] for v in range(512)])
def expand(S,ban,extra):
    for p in members(extra & ~S):
        if ban&bits[p]:return None
        for q in members(S):ban|=line[p][q]
        S|=bits[p]
    return S,ban
layers={(a,t):sum(bits[i] for i,p in enumerate(coords) if p[a]==t)
        for a in range(3) for t in range(8)}
@cache
def plane(a,t,i):
    def place(x,y):
        p=(x,y)
        return bits[idx(p[:a]+(t,)+p[a:])]
    return sum(place(x,y) for y,row in enumerate(U[i]) for x in members(row))
@cache
def match(col,row):
    groups=defaultdict(list)
    for i,b in enumerate(U):groups[b[row],V[i][col]].append(i)
    return groups
stats=Counter()
def exclude(S,ban,fixed,depth):
    stats['nodes',depth]+=1
    best=None
    for ax in range(3):
        cost=0; options=[]
        for t in range(8):
            if (ax,t) in fixed:
                cost+=fixed[ax,t]
                continue
            required=layers[ax,t]&S
            valid=[]; loss=2
            for i in lists[ax,t]:
                d=int(i>=len(F))
                if d>loss:break
                if d==0 and min(t,7-t)>xyz[ax]:continue
                m=plane(ax,t,i)
                if m&ban or required&~m:continue
                valid.append(m);loss=d
            cost+=loss
            if valid:options.append((len(valid),t,loss,valid))
        if cost>10:return True
        # At least one of any 11-cost unassigned layers must attain its minimum.
        count=11-cost
        if count<=len(options):
            pick=sorted(options)[:count]
            key=(sum(l[0] for l in pick),ax,pick)
            if best is None or key<best:best=key
    if best is None:return False
    _,ax,pick=best
    for _,t,d,patterns in pick:
        for m in patterns:
            stats['branches',depth]+=1
            ext=expand(S,ban,m)
            if ext and not exclude(*ext,{**fixed,(ax,t):d},depth+1):return False
    return True

roots=read('roots118.json')
assert Counter(r[-1] for r in roots)=={8:15,9:450,10:7059}
for i,j,k,a,b,c,initial in roots:
    xyz=(i,j,k)
    ext=expand(0,0,plane(2,k,a)|plane(1,j,b)|plane(0,i,c))
    assert ext
    lists={}
    for ax,(col,row,rr,cc) in enumerate([(j,k,V[a],V[b]),(i,k,U[a],V[c]),(i,j,U[b],U[c])]):
        for t in range(8):
            lists[ax,t]=match(col,row).get((rr[t],cc[t]),())
    if not exclude(*ext,{(ax,t):0 for ax,t in enumerate(xyz)},0):
        raise RuntimeError(('unresolved',xyz,a,b,c))
print('size 118, case A only, roots',len(roots),'unresolved 0')
for key in sorted(stats):print(*key,stats[key])
