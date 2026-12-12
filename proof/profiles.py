"""Classify layer SIZES only. Assumes the four-layer obstruction proved by enumeration."""
from itertools import combinations_with_replacement
H=range(8)
progressions=[tuple(s+k*d for k in range(4)) for d in [1,2] for s in H if s+3*d<8]
assert len(progressions)==7
raw=[]
for losses in combinations_with_replacement(H,2):
    # Two losses from the all-15 vector, including both at one height.
    sizes=tuple(15-losses.count(k) for k in H)
    if all(sum(sizes[k] for k in p)<=59 for p in progressions):
        raw.append(sizes)
reps=sorted({max(s,s[::-1]) for s in raw},reverse=True)
print('size vectors tried 36, survivors',len(raw),'up to reflection',len(reps))
for s in reps:
    print('sizes',s,'14-point heights',tuple(k for k in H if s[k]==14))
assert len(raw)==4
assert {tuple(k for k in H if s[k]==14) for s in reps}=={(3,4),(2,5),(3,6)}
