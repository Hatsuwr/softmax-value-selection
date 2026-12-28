"""Exact checks of the finite balance reduction plus illustrative numeric queries."""
from fractions import Fraction as F
from itertools import product, combinations
from math import cosh, exp, log
if not __debug__:raise RuntimeError("Enable assertions.")

def balance(X,s):
    return all(sum(a*b for a,b in zip(col,s))==0 for col in zip(*X))

def evaluate(X,s,y):
    d=len(y);n=len(X)
    data=[]
    for j in range(d):
        for direction in [-1,1]:
            for sig in [-1,1]:
                data.append((direction*y[j]/2,.5,sig))
        for a in range(16):data.append((0,int(a==0),(-1)**a))
    for x,sig in zip(X,s):
        data.extend([(sum(float(a)*b for a,b in zip(x,y)),.15,sig),(0,.15,-sig)])
    Z=sum(exp(t)for t,v,h in data)
    F0=sum(v*exp(t)for t,v,h in data)/Z
    S=sum(h*exp(t)for t,v,h in data)
    lo=sum(1.4*(cosh(z/2)-1)for z in y)
    hi=sum(1.4*cosh(z/2)+12.6 for z in y)+.7*sum(exp(t)for t,v,h in data[20*d:])
    assert abs(Z*(F0-.15)-lo)<1e-9 and abs(Z*(.85-F0)-hi)<1e-9
    err=max(abs(sum(exp(t)for t,v,h in data if h==b)/Z-F0)for b in [-1,1])
    assert abs(err-(.35+(.5*abs(S)-min(lo,hi))/Z))<1e-11
    return err

def one():
    instances=queries=0
    for a in product(range(1,6),repeat=4):
        x=[[F(b,2*sum(a))]for b in a]
        for s in product([-1,1],repeat=4):
            ok=balance(x,s)
            assert ok==(sum(b for b,c in zip(a,s)if c==1)*2==sum(a))
            instances+=1
            if not ok:continue
            for t in [-4,-2*log(37/13),-.1,0,.1,2*log(37/13),4]:
                assert evaluate(x,s,[t])<=.35+1e-11
                queries+=1
    print("One-dimensional signed sums =",instances,"numeric balanced queries =",queries)

def clauses():
    # All subsets of the eight possible signed three-variable clauses.
    patterns=list(product([0,1],repeat=3))
    tests=0
    for i in range(256):
        clauses=[v for j,v in enumerate(patterns)if i>>j&1]
        d=len(clauses)+3
        alpha=F(1,12*d)
        n=7+2*len(clauses)
        X=[[F(0)]*d for _ in range(n)]
        for j in range(3):X[2*j][j]=X[2*j+1][j]=alpha
        for r,cl in enumerate(clauses):
            for j in [6,7+2*r,8+2*r]+[2*t+u for t,u in enumerate(cl)]:X[j][3+r]=alpha
        assert all(sum(row)<=F(1,2)for row in X)
        assert all(sum(col)<=F(1,2)for col in zip(*X))
        satisfiable=feasible=False
        for assignment in product([0,1],repeat=3):
            ok=all(any(a!=b for a,b in zip(assignment,cl)) for cl in clauses)
            satisfiable|=ok
            signs=[v for a in assignment for v in (1-2*a,2*a-1)]+[1]
            for r,cl in enumerate(clauses):
                t=1+sum(signs[2*j+v]for j,v in enumerate(cl))
                matches=[ab for ab in product([-1,1],repeat=2) if sum(ab)==-t]
                signs.extend(matches[0] if matches else (1,1))
            hit=balance(X,signs)
            assert hit==ok
            feasible|=hit
            tests+=1
        assert satisfiable==feasible
    print("Clause systems = 256, truth assignments =",tests)

def gap():
    count=0
    for d in range(1,257):
        alpha=F(1,12*d);t=alpha/32
        assert t<=F(1,384)
        assert 2*F(5,4)/2<=2
        assert (t*alpha/2-F(12,5)*t*t)/2>alpha*alpha/256
        count+=1
    # Verify that all competing even anchor sums are separated from nonzero item derivatives.
    for s1,s2 in product((-2,0,2),repeat=2):
        for j in range(-6,7):
            if j:assert abs(F(s1-s2,2)+F(j,12))>=F(1,12)
    print("Rational gap constants: dimensions =",count)
one();clauses();gap()
