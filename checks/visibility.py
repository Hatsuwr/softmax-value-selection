"""Exhaust all quarter-grid inputs with up to four identical keys."""
from fractions import Fraction as F
from itertools import product,accumulate
if not __debug__: raise RuntimeError("Enable assertions.")
def dist(x):return abs(x-round(x))
count=0
for n in range(1,5):
    for x in product([F(i,4) for i in range(5)],repeat=n):
        count+=1
        S=list(accumulate(x))
        exact=(dist(S[-1])/n,max(dist(v)/i for i,v in enumerate(S,1)),max(map(dist,x)))
        errors=[]
        for y in product([0,1],repeat=n):
            e=[a-b for a,b in zip(x,y)]
            errors.append((abs(sum(e))/n,max(abs(v)/i for i,v in enumerate(accumulate(e),1)),max(abs(sum(u for u,v in zip(e,m) if v))/sum(m) for m in product([0,1],repeat=n) if any(m))))
        assert tuple(map(min,zip(*errors)))==exact
assert count==780
print(count,'quarter-grid banks, full, prefix and arbitrary visibility')
