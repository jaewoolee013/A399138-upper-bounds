from itertools import combinations
import tempfile,json
from pathlib import Path
from verify import check
sets=list(combinations(range(7),5))
if len(sets)!=21 or any(not any(a+c==2*b for a,b,c in combinations(S,3)) for S in sets):
    raise ValueError('AP lemma')
print('all 21 five-subsets contain an arithmetic progression')
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'x.json'
    for A in [[[0,0,0]]*2,[[7,0,0]],[[0,1,2],[2,2,3],[6,4,5]],[[1,0,2],[1,0,3],[1,0,5]]]:
        p.write_text(json.dumps(A))
        try:check(7,p)
        except ValueError:continue
        raise ValueError('negative test accepted')
    print('four malformed or collinear examples rejected')
