"""Independent bitset verifier. Python 3.10+. Run after enum.js confirms all catalogues."""
import json,sys,itertools as it
from math import gcd
from collections import defaultdict,Counter
from functools import cache
def verify(n):
    def read(t):return json.load(open('data/'+t+str(n)+'.json'))
    F=[tuple(sum(1<<x for x in r) for r in p) for p in read('planes')]
    U=F+list(map(tuple,read('near')))
    coord=list(it.product(range(n),repeat=3))
    N=len(coord)
    ids={p:i for i,p in enumerate(coord)}
    bits=[1<<i for i in range(N)]
    # For a fixed p, group all other points by the reduced unoriented direction to p.
    block=[]
    for i,(a,b,c) in enumerate(coord):
        groups=defaultdict(int);keys=[]
        for j,(x,y,z) in enumerate(coord):
            d=gcd(x-a,y-b,z-c)*(1 if j>i else -1) or 1
            key=((x-a)//d,(y-b)//d,(z-c)//d)
            keys.append(key);groups[key]|=bits[j]
        block.append([groups[k]^bits[j] for j,k in enumerate(keys)])
    def transpose(P):
        return [tuple(sum(((r>>x)&1)<<y for y,r in enumerate(p)) for x in range(n)) for p in P]
    T=transpose(U)
    @cache
    def table(col,row):
        h=defaultdict(list)
        for l,p in enumerate(U):
            if p[row].bit_count()==2 and T[l][col].bit_count()==2:
                h[p[row],T[l][col]].append(l)
        return h
    @cache
    def pt(axis,z,l):
        # remaining axes in ascending order are in-plane column, row
        return tuple(ids[q[:axis]+(z,)+q[axis:]] for y,r in enumerate(U[l]) for x in range(n) if r>>x&1 for q in [(x,y)])
    @cache
    def word(axis,z,l):return sum(bits[p] for p in pt(axis,z,l))
    def bans(S):
        b=0
        for u,v in it.combinations(S,2):
            b|=block[u][v]
            if b&occupied:return -1
        return b
    # Exact check for existence of 12 in a tied plane. Branch on points; dynamic
    # restriction from any newly created secant. A two-per-row upper bound prunes.
    def twelve(axis,z,S,ban):
        fixed=[p for p in S if coord[p][axis]==z]
        rows=defaultdict(list)
        for p in range(N):
            if coord[p][axis]==z and not ((ban|occupied)&bits[p]):
                rows[coord[p][(axis+1)%3]].append(p)
        opts=sorted(rows.values(),key=len)
        def rec(r,mask):
            if len(fixed)>=12:return True
            if r==len(opts) or len(fixed)+sum(min(2,sum(not (bits[p]&mask) for p in row)) for row in opts[r:])<12:return False
            for k in [2,1,0]:
                for Q in it.combinations(opts[r],k):
                    m=mask
                    ok=True
                    for u in Q:
                        if bits[u]&m:ok=False;break
                        for v in fixed:m|=block[u][v]
                    if ok:
                        fixed.extend(Q)
                        if rec(r+1,m):return True
                        if k:del fixed[-k:]
            return False
        return rec(0,ban)
    hist=Counter();tot=0;ties=0
    limit=9 if n==7 else 7
    for xyz in it.combinations_with_replacement(range((n+1)//2),3):
        i,j,k=xyz
        h=defaultdict(list)
        for c in range(len(F)):h[F[c][k],T[c][j]].append(c)
        for a,b in it.product(range(len(F)),repeat=2):
            if F[a][j]!=F[b][k]:continue
            for c in h[T[a][i],T[b][i]]:
                tot+=1
                S=set(pt(2,k,a)+pt(1,j,b)+pt(0,i,c))
                occupied=sum(bits[p] for p in S)
                ban=bans(S)
                if ban<0:continue
                lower=[]
                for axis,(col,row,rr,cc) in enumerate([(j,k,T[a],T[b]),(i,k,F[a],T[c]),(i,j,F[b],F[c])]):
                    losses=[]
                    lookup=table(col,row)
                    for z in range(n):
                        if z==xyz[axis]:losses.append(0);continue
                        l=next((l for l in lookup.get((rr[z],cc[z]),()) if not word(axis,z,l)&ban),None)
                        losses.append(2 if l is None else int(l>=len(F) or min(z,n-1-z)>xyz[axis]))
                    lower.append(losses)
                d=max(map(sum,lower));hist[d]+=1
                if d<=limit:
                    ties+=1
                    if n==8:raise ValueError('8 survivor')
                    if all(sum(loss)+sum(not twelve(t,z,S,ban) for z,v in enumerate(loss) if v==2)<=limit for t,loss in enumerate(lower)):
                        raise ValueError(('7 survivor',xyz,a,b,c))
    print(n,tot,sum(hist.values()),sorted(hist.items()),'ties',ties,'unresolved 0',flush=True)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):verify(n)
