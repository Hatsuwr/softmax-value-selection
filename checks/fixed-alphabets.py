"""Supplementary checks with Python 3.12 or newer. Use assertions."""
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, factorial as fac, cos, sin, asin, pi, sqrt, exp
from random import Random
if not __debug__: raise RuntimeError("Enable assertions.")
rng=Random(112713)

def fixed_precision():
    # The four rows of a gadget. Unscaled private coordinates are integers.
    choices=[]
    for bits in product((0,1),repeat=4):
        a=sum(bits)-3
        b=bits[2]-bits[3]
        v=bits[0]-bits[1]
        if a==b==0:assert abs(v)==1
        else:assert a*a+b*b>=1
        choices.append((a*a+b*b,v))
    assert sorted(v for c,v in choices if c==0)==[-1,1]
    count=0
    for items in product(choices,repeat=4):
        sq=sum(x[0]for x in items)+sum(x[1]for x in items)**2
        if sq==0:count+=1
    assert count==6
    # A no instance: all 5 four-subsets of 5 items.
    vals=set(choices)
    for items in product(vals,repeat=5):
        q=[x[1]for x in items]
        assert sum(x[0]for x in items)+sum((sum(q)-t)**2 for t in q)>=1
    print('reduction tests',len(choices)**4,'one-set assignments,',len(vals)**5,'five-item states')
    # Constant originals a/k. The two path blocks have one private axis
    # per link, so every nonuniform block has squared cost at least one.
    nr=nc=0
    for k in range(2,65):
        for a in range(1,k):
            if gcd(a,k)!=1:continue
            m=3*k;t=3*a;p=t-1;q=m-t-1
            assert min(p,q)>=2 and p+q==m-2
            legal=set()
            for z1,z2,x,y in product((0,1),repeat=4):
                if z1+z2+p*x+q*y==t:
                    assert z1+z2==1 and x+y==1
                    legal.add(z1-z2)
            assert legal=={-1,1}
            nr+=1
            if k<=6:
                for v in product((0,1),repeat=m):
                    cost=(sum(v)-t)**2
                    for block in [v[2:2+p],v[2+p:]]:
                        cost+=sum((u-w)**2 for u,w in zip(block,block[1:]))
                    if not cost:assert abs(v[0]-v[1])==1
                    nc+=1
    print('common originals',nr,'reduced fractions,',nc,'full assignments')
    def kernel(x,y):
        return 1/(1-sum(a*b for a,b in zip(x,y)))
    # Exact greedy choices and squared norm at each step.
    banks=0
    for _ in range(25):
        D=5;N=20
        keys=[tuple(F(rng.randrange(-1,2),8)for i in range(D))for j in range(N)]
        values=[F(rng.randrange(5),4)for j in keys]
        groups={}
        for k,v in zip(keys,values):groups[k]=groups.get(k,F(0))+v
        assigned={};norm=F(0);b=0
        for x,s in groups.items():
            p=s%1
            if not p:continue
            b+=1
            d=sum(r*kernel(x,y)for y,r in assigned.items())
            def update(r):return 2*r*d+r*r*kernel(x,x)
            t=min([-p,1-p],key=update)
            assert update(t)<=p*(1-p)*kernel(x,x)
            norm+=update(t);assigned[x]=t
        assert F(0)<=norm<=F(b,3)
        assert norm==sum(a*r*kernel(x,y) for x,a in assigned.items() for y,r in assigned.items())
        assert all((s+assigned.get(x,0))%1==0 for x,s in groups.items())
        banks+=1
    print('rational kernel tests',banks,'banks')

fixed_precision()
