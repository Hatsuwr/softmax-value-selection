"""The fixed-key check tests 28,742 rational distances and the sign and clause conditions. It verifies the selector gaps and the arithmetic margins on the stated families. The repeated-row test bounds both logarithm remainders and checks the odd and even splits through mask size 128. These checks illustrate the reductions. The paper proves its validity for general input size."""
import math
import random
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import comb as C, exp, log, sin, cos, sinh, cosh, pi, sqrt

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def keys():
    assert 37**51<3**50*13**51
    def passes(a,b,c,M,g):
        return c>=0 and c-a+b>=0 and (M>=0 or M*M<=4*c*g*(c-a+b))
    for gap,g,low,high,test in [(100,3,11,0,True),(50,9,11,0,True),(50,9,0,11,True),(50,9,11,11,False),(50,F(37,13)**2,11,11,True)]:
        # Reverse sign after complement and reordering. Scale by 100.
        b=gap+high-low; c=35-high
        assert passes(gap,b,c,c+b-g*(gap-c),g)==test
        assert passes(gap,b,35+low,35+low+b-g*(gap-35-low),g)
    count=0
    for n in list(range(1,35))+[64,101]:
        b=F(4,9)+F(1,100*n*n)
        assert 3*b*b<F(26,25)
        U=[(F(n*n-i*i,n*n+i*i),F(2*n*i,n*n+i*i)) for i in range(n+1)]
        for i in range(1,n+1):
            for j in range(n+1):
                d=sum((x/3+b*y)**2 for x,y in zip(U[i],U[j]))+2*b*b
                assert d<=F(26,25) and (d>1)==(i==j)
                assert abs(d-1)>=F(1,30*n*n)
                count+=1
    # Exhaust all clauses on three slots, with optional missing slots.
    truth=0
    for bits in product([0,1],repeat=3):
        false={(i,1-a) for i,a in enumerate(bits)}
        for signs in product([0,1,None],repeat=3):
            J=[(i,a) for i,a in enumerate(signs) if a is not None]
            if not J:continue
            assert any(bits[i]==a for i,a in J)==any((i,a) not in false for i,a in J)
            truth+=1
    print('Signed coefficient endpoints, rational cross distances =',count,'clause truth tests =',truth)

def selectors():
    """Check rational witnesses for the zero-bias full-mask construction."""
    pairs=0
    for q in (1,2,3):
        # q variables per slot. All one-, two- and three-slot choices.
        raw=[r for r in product(*(tuple(range(1+h*q,1+(h+1)*q))+(None,) for h in range(3))) if any(r)]
        n=q*3
        T=n+len(raw)+1
        a,b=F(1,3),F(4,9)+F(1,100*T*T)
        L=1000*T**3
        U=[(F(T*T-i*i,T*T+i*i),F(2*T*i,T*T+i*i)) for i in range(T)]
        def unit(j,h):
            return tuple([0]*(2*h)+list(U[j])+[0]*(4-2*h))
        def mul(a,v):return tuple(a*x for x in v)
        def dot(u,v):return sum(x*y for x,y in zip(u,v))
        def sub(u,v):return tuple(x-y for x,y in zip(u,v))
        E=[(0,)*6];W=E.copy()
        for i in range(1,n+1):
            x=unit(i,(i-1)//q)
            E.append(mul(a,x)); W.append(mul(-L*(a+3*b)/(a+b),x))
        for j,r in enumerate(raw,n+1):
            x=tuple(u for i in r for u in U[i or j])
            E.append(mul(-b,x)); W.append(mul(-L,x))
        assert len(E)==len(W)==T and max(dot(u,u) for u in E)<=1
        for j,r in enumerate(raw,n+1):
            for i in range(1,n+1):
                v=sub(E[j],E[i]); d2=dot(v,v)
                assert d2<=F(26,25) and (d2>1)==(i in r)
                if d2<=1:continue
                assert d2>=1+F(1,30*T*T)
                assert dot(v,W[i])==dot(v,W[j])==L*(a+3*b)
                assert all(dot(v,sub(W[i],W[l]))>=100*T for l in range(T) if l not in (i,j))
                assert F(12*T,(100*T-4)**3)<F(1,500*T*T)
                pairs+=1
    print("Exact full-mask exposure checks on conflicting incidences =",pairs)


def fixed_masks():
    """Use exact fractions for the rational logs, multiplicities and error budget."""
    from fractions import Fraction as Rat
    def series(x,m):
        u=(x-1)/(x+1)
        assert 0<=u<=Rat(1,2)
        return sum(2*u**(2*j+1)/(2*j+1) for j in range(m))
    count=0
    for h in range(2,129):
        A,B=(h+1)//2,h//2
        copies=3*A-2
        assert A+B==h and (copies+2)//3==A and 2*copies>=h
        for T in (2,3,4,5,8,9,16,31,32,33,100,1000,10**6):
            m=(32*T-1).bit_length()
            assert 2**(m-1)<32*T<=2**m
            num,den=series(Rat(A,B),m),series(Rat(37,13),m)
            tail=Rat(4,3*4**m)
            c=num/(2*den)
            assert 0<=c<=Rat(1,2) and (c==0)==(h%2==0)
            assert abs(c-Rat(1,2))<=1 and c+Rat(1,2)<=1
            # Lower and upper endpoints of c Q - log(A/B).
            assert 2*c*den-num-tail>=-Rat(1,100*T*T)
            assert 2*c*(den+tail)-num<=Rat(1,100*T*T)
            # Bound the multiplicity shift divided by d-1, then the loss.
            r=Rat(9,10)+2*c*(den+tail)
            assert r<2 and r*r/(8*50)<Rat(3,16)
            count+=1
    print("Certified rational splits for mask sizes 2 through 128 =",count)

if __name__ == "__main__":
    keys()
    selectors()
    fixed_masks()
