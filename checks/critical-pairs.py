"""Rational two-sign checks. Keys have scalar errors in multiples of log(4)."""
from fractions import Fraction as R
from itertools import combinations,product
from collections import Counter
if not __debug__:
    raise RuntimeError("Enable assertions")
def strict(G,lo,hi,blo,bhi,U):
    # For decoded high mass z/(1+z), the upper signed error < U
    # is equivalent to positivity of a quadratic on z >= 0.
    c=U+blo
    a=G*(U+bhi)
    b=c*G+(U+bhi)-(hi-lo)*(G-1)
    return c>0 and a>0 and (b>=0 or b*b<4*a*c)
def trial(bank,base=2):
    edges=[]
    for (v,i),(w,j) in combinations(sorted(bank),2):
        r=base**abs(i-j)
        edges.append(((w-v)*R(r-1,r+1),(w-v)*R(r*r-1,2*(r*r+1)),(v,i),(w,j),r))
    U=max(a for a,*_ in edges)
    L=max(b for a,b,*_ in edges)
    D=base**(max(i for v,i in bank)-min(i for v,i in bank))
    assert L<=U<=(1+R(D-1,D+1)**2)*L
    if not U:return "zero",U,L
    low={i for a,b,i,j,r in edges if a==U}
    high={j for a,b,i,j,r in edges if a==U}
    if low&high:
        # The two strict inequalities imply the opposite signs by elimination.
        for a,b,i,j,r in edges:
            if a==U:
                t=R(1,1+r)
                assert (1-t)**2-t*t>0
                f=r*r*t/(1+(r*r-1)*t)
                assert (j[0]-i[0])*(f-t)==U
        return "conflict",U,L
    for k in range(1,65):
        step=U/(1<<k)
        shift={i:step*(int(i in low)-int(i in high)) for i in bank}
        if any(not (0<=i[0]+shift[i]<=1 and abs(shift[i])<U) for i in bank):
            continue
        if all(strict(r*r,i[0],j[0],shift[i],shift[j],U) and
               strict(r*r,-j[0],-i[0],-shift[j],-shift[i],U) for a,b,i,j,r in edges):
            return "strict",U,L
    raise AssertionError(bank)
pool=list(product((R(i,4) for i in range(5)),range(3)))
counts=Counter(trial(bank)[0] for m in (2,3,4) for bank in combinations(pool,m))
print('Exact banks:',sum(counts.values()),dict(sorted(counts.items())))
assert trial([(R(0),0),(R(1,2),1),(R(1),0)],3)==("conflict",R(1,4),R(1,5))
print('Odds ratio 9: pair floor 1/5, unchanged and optimal bank error 1/4.')
