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

    # Up to one unit of slack on a tight axis.
    # Pick a slice whose catalogue is mandatory, then check all its possibilities.
    fourth=0
    def test(S,occupied,ban,xyz,views):
        nonlocal fourth
        candidates=[]
        for axis,(col,row,rr,cc) in enumerate(views):
            total=0
            options=[]
            for z in range(8):
                if z==xyz[axis]: continue
                deep=min(z,7-z)>xyz[axis]
                possible=[l for l in table(col,row).get((rr[z],cc[z]),())
                    if not (deep and l<len(F)) and not word(axis,z,l)&ban]
                loss=min([int(l>=len(F)) for l in possible],default=2)
                total+=loss
                if loss<2:
                    valid=[l for l in possible if int(l>=len(F))==loss]
                    options.append((len(valid),axis,z,valid))
            if total>9:return True
            if total>=8:
                options.sort()
                take=10-total
                assert len(options)>=take
                candidates.append((sum(v[0] for v in options[:take]),options[:take]))
        assert candidates
        for _,axis,z,lst in min(candidates)[1]:
            for l in lst:
                fourth+=1
                A=S.union(pt(axis,z,l))
                occ=occupied|word(axis,z,l)
                forbidden=ban
                for p in A-S:
                    for q in A:
                        if q!=p:forbidden|=block[p][q]
                if forbidden&occ:continue
                for ax,(col,row,rr,cc) in enumerate(views):
                    total=0
                    for h in range(8):
                        if h==xyz[ax]:continue
                        required=sum(bits[p] for p in A if coord[p][ax]==h)
                        loss=2
                        for idx in table(col,row).get((rr[h],cc[h]),()):
                            if idx<len(F) and min(h,7-h)>xyz[ax]:continue
                            mask=word(ax,h,idx)
                            if mask&forbidden or required&~mask:continue
                            loss=int(idx>=len(F))
                            break
                        total+=loss
                    if total>9:break
                else:
                    print("unresolved",xyz,axis,z,l)
                    return False
        return True
    hist=Counter();tot=0;ties=0
    limit=9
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

                    if not test(S,occupied,ban,xyz,[(j,k,T[a],T[b]),(i,k,F[a],T[c]),(i,j,F[b],F[c])]):
                        raise ValueError(('survivor',xyz,a,b,c))
    print(n,tot,sum(hist.values()),sorted(hist.items()),'ties',ties,'fourth slices',fourth,'unresolved 0',flush=True)
    assert (tot,sum(hist.values()),ties)==(239005,49375,465)
if __name__=='__main__': verify(8)
