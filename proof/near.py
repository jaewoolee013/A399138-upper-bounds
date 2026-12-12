# Near-full planar solutions. Every row and column has 2 except one of each.
from itertools import combinations
from math import gcd
import json
def generate(n):
    pairs=list(combinations(range(n),2))
    single=[(x,) for x in range(n)]
    used=[0]*n
    bans=[[0]*n for _ in range(n)]
    def rec(y,rows,hole):
        if y==n:
            if hole: yield [sum(1<<x for x in r) for r in rows]
            return
        req={x for x in range(n) if used[x]+n-y==2}
        if len(req)>3:return
        for row in (pairs if hole else single if y==n-1 else pairs+single):
            if len(req.difference(row))>1 or any(used[x]==2 or bans[y][x] for x in row):continue
            ch=[]
            for x in row:
                used[x]+=1
                for r,rr in enumerate(rows):
                    for v in rr:
                        g=gcd(y-r,x-v)
                        dx,dy=(x-v)//g,(y-r)//g
                        i,j=x+dx,y+dy
                        while 0<=i<n and j<n:
                            bans[j][i]+=1;ch.append((j,i))
                            i+=dx;j+=dy
            yield from rec(y+1,rows+[row],hole or len(row)==1)
            for x in row:used[x]-=1
            for j,i in ch:bans[j][i]-=1
    yield from rec(0,[],False)
for n in [7,8]:
    f=list(generate(n))
    print(n,len(f),flush=True)
    json.dump(f,open(f'data/near{n}.json','w'))
