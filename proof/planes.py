import itertools as it
from math import gcd
def full(n):
    out=[]
    pairs=list(it.combinations(range(n),2))
    used=[0]*n
    b=[[0]*n for _ in range(n)]
    def step(y,rows):
        if y==n:
            out.append(rows)
            return
        force={x for x in range(n) if used[x]+n-y==2}
        if len(force)>2:return
        for a,c in pairs:
            if used[a]==2 or used[c]==2 or b[y][a] or b[y][c] or not force.issubset((a,c)):continue
            ch=[]
            for x in (a,c):
                used[x]+=1
                for r,rr in enumerate(rows):
                    for v in rr:
                        g=gcd(y-r,x-v)
                        dx,dy=(x-v)//g,(y-r)//g
                        i,j=x+dx,y+dy
                        while 0<=i<n and j<n:
                            b[j][i]+=1;ch.append((j,i))
                            i+=dx;j+=dy
            step(y+1,rows+[(a,c)])
            used[a]-=1;used[c]-=1
            for j,i in ch:b[j][i]-=1
    step(0,[])
    return out
if __name__=='__main__':
    import json
    for n in [7,8]:
        f=full(n)
        print(n,len(f),flush=True)
        json.dump(f,open('data/planes%d.json'%n,'w'))
