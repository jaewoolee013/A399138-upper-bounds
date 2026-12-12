"""Independent certificate verifier: Python 3, no imports from the optimizers."""
from itertools import combinations
import json,math,sys,hashlib
from pathlib import Path
def check(n,path):
    content=Path(path).read_bytes()
    A=json.loads(content)
    if not isinstance(A,list) or not all(isinstance(p,list) and len(p)==3 and all(type(t)==int and 0<=t<n for t in p) for p in A):
        raise ValueError('out of grid or malformed')
    if len(set(map(tuple,A)))!=len(A):raise ValueError('duplicate')
    count=0
    for p,q,r in combinations(A,3):
        x,y,z=[a-b for a,b in zip(q,p)]
        u,v,w=[a-b for a,b in zip(r,p)]
        if x*v==y*u and x*w==z*u and y*w==z*v:
            raise ValueError((p,q,r))
        count+=1
    print(path,n,len(A),count,'OK',hashlib.sha256(content).hexdigest())
if __name__=='__main__':
    for file in sys.argv[2:]:check(int(sys.argv[1]),file)
