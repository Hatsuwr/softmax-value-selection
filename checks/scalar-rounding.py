"""Checks for the robust promise, first-order bounds and scalar perturbations.
Finite queries exercise the construction only. Distinct dyadic rows are checked exactly."""
from itertools import product
from math import ceil,sqrt,cosh,sinh,exp,fsum
from random import Random
from fractions import Fraction as R
assert __debug__
r=Random(13097)
tau=.35
B=4
delta=R(1,5)
c=delta/(3584*B*B)
yes=[[0,1,2,3],[2,3,4,5],[0,1,4,5]]
no=[[i for i in range(5) if i!=k] for k in range(5)]
def unsplit(sets,xi):
    return sum(sum(xi[i] for i in a)!=0 for a in sets)
assert all(unsplit(no,x)>=len(no)*delta for x in product((-1,1),repeat=5))
assert not unsplit(yes,[1,-1]*3)
def bank(sets):
    d=len(sets);n=max(map(max,sets))+1
    rows=[]
    z=[0.]*d
    for i in range(d):
        for a in (1,-1):
            for sign in (1,-1):
                y=z.copy();y[i]=a/2
                rows.append((y,.5,sign))
        for k in range(16):
            rows.append((z,float(k==0),(-1)**k))
    for i in range(n):
        rows.append(([(i in a)/(2*B) for a in sets],.15,(-1)**i))
    for i in range(n):
        rows.append((z,.15,-(-1)**i))
    return rows
def err(rows,q):
    weights=[exp(sum(a*b for a,b in zip(k,q))) for k,v,s in rows]
    Z=sum(weights)
    value=sum(w*v for w,(_,v,s) in zip(weights,rows))/Z
    sign=sum(w*s for w,(_,v,s) in zip(weights,rows))/Z
    return abs(.5-value)+abs(sign)/2
num=0
for sets in (yes,no):
    d=len(sets)
    original=bank(sets)
    N=len(original)
    for Q in [R(1,4),1,3,8,16]:
        theta=c*min(R(1),R(Q,2*ceil(sqrt(d))))
        kappa=theta/(100*(1+Q))
        assert 0<theta<R(1,4) and kappa<R(1,4*B)
        assert tau-0.35*float(theta)+0.03*float(theta)<tau-float(theta)/4
        assert R(1)-R(51,100)-R(2,100)>R(1,4)
        shrunk=[([t*.5 for t in k],v,s) for k,v,s in original]
        pert=[]
        for i,(k,v,s) in enumerate(shrunk,1):
            z=k.copy()
            z[0]+=float(kappa*i/N)
            u=float((1-theta)*R(str(v))+theta/2+theta*i/(100*N))
            assert 0<u<1 and sum(t*t for t in z)<1/4
            pert.append((z,u,s))
        assert len(set(tuple(z) for z,_,_ in pert))==len(set(u for _,u,_ in pert))==N
        for j in range(250):
            x=[r.gauss(0,1) for _ in range(d)]
            k=float(Q)*(0 if j==0 else r.random())/sqrt(sum(t*t for t in x))
            q=[t*k for t in x]
            g=err(pert,q)
            assert abs(err(shrunk,q)-g)<=.53*float(theta)+1.e-14
            if sets==yes:assert g<=tau-float(theta)/4
            num+=1
        if sets==no:
            for xi in product((-1,1),repeat=5):
                h=[sum(xi[i] for i in a)/(2*B) for a in sets]
                theta0=min(1/16,float(Q)/(2*sqrt(sum(v*v for v in h))))
                q=[2*theta0*v for v in h]
                signed=pert[:-10]+[(z,u,t) for (z,u,s),t in zip(pert[-10:],xi+tuple(-x for x in xi))]
                assert err(signed,q)>tau+float(theta)/4
print("Radius and bank combinations",10,"queries",num)
print("Unsplittable example with balanced anchors and opposite partners",5*32,"sign and radius tests")

# Proposition 6. Evaluate the original softmax at explicit queries with the
# same nonnegative absolute coordinates. No numerical optimization is needed.
def signed(X,scale,xi,anc,zeros,y):
    z=[u/2 for u in y]
    a=[exp(v) for u in z for v in [u,u,-u,-u]]
    item=[exp(scale*fsum(u*v for u,v in zip(row,y))) for row in X]
    weights=a+item+[1.]*len(zeros)
    signs=anc+xi+zeros
    return abs(fsum(s*w for s,w in zip(signs,weights)))/(2*fsum(weights))
count=0
for n,d in ((1,1),(3,2),(5,5),(6,2),(4,7)):
    for samp in range(24):
        X=[[r.randrange(5) for _ in range(d)] for _ in range(n)]
        factor=2*max(1,max(map(sum,X)),max(map(sum,zip(*X))))
        X=[[v/factor for v in row] for row in X]
        assert max(map(sum,X))<=.5+1.e-14 and max(map(sum,zip(*X)))<=.5+1.e-14
        xi=[r.choice((-1,1)) for _ in X]
        v=[fsum(u*s for u,s in zip(col,xi)) for col in zip(*X)]
        anc=[r.choice((-1,1)) for _ in range(4*d)]
        zeros=[r.choice((-1,1)) for _ in X]
        a=[sum(anc[j:j+2])-sum(anc[j+2:j+4]) for j in range(0,4*d,4)]
        for scale in (.5,.125,2**-9):
            for radius in (0.,1.e-4,.5,sqrt(d),2.*sqrt(d),10.):
                f=[r.random() for _ in range(d)]
                mult=radius/sqrt(fsum(u*u for u in f))
                q=[u*mult for u in f]
                L=fsum(abs(u)*w for u,w in zip(v,q))
                main=scale*L/(2*(4*fsum(cosh(w/2) for w in q)+2*n))
                rem=(5/16)*scale**2*min(1.,radius/sqrt(d))
                y=[u*r.choice((-1,1)) for u in q]
                assert signed(X,scale,xi,[1,-1]*2*d,[-s for s in xi],y)<=main+rem+2.e-14
                oriented=[u if b*sinh(u/2)+scale*w*u>=0 else -u for b,w,u in zip(a,v,q)]
                errs=[signed(X,scale,xi,anc,zeros,[s*u for u in oriented]) for s in (1,-1)]
                assert max(errs)+rem+2.e-14>=main
                count+=1
print("Scalar upper and reflected lower tests",count)

# Theorem 7. Rounding to a common negative power of two, with no float casts.
def dyadic(u,eps):
    m=1
    while eps*m<1:m*=2
    v=R(round(m*u),m)
    assert abs(u-v)<=eps and (v.denominator & (v.denominator-1))==0
    return v
c=delta/(96*B)
examples=0
for sets in (yes,no):
    d=len(sets)
    n=max(map(max,sets))+1
    N=4*d+2*n
    for scale in (c/8,R(1,2**40)):
        base=[[R(s*(j==i),4) for i in range(d)] for j in range(d) for s in (-1,-1,1,1)]
        base+=[[scale*R(int(i in A),4*B) for A in sets] for i in range(n)]
        base+=[[R(0)]*d for _ in range(n)]
        assert len(base)==N
        for Q in [R(1,8),R(1),R(9),R(127)]:
            t0=min(R(1),Q/(2*ceil(sqrt(d))))
            nu=scale**2*t0/100
            keys=set()
            values=set()
            for i,row in enumerate(base,1):
                K=tuple(dyadic(u+(nu*i/((1+Q)*N) if j==0 else 0),nu/(10*d*(1+Q)*N)) for j,u in enumerate(row))
                V=dyadic(R(1,2)+nu*i/N,nu/(10*N))
                assert R(1,2)<V<R(3,4) and sum(a*a for a in K)<=R(1,4)
                keys.add(K)
                values.add(V)
            assert len(keys)==len(values)==N
            assert scale**2*t0/2+4*nu<scale**2*t0<c*scale*t0/2<c*scale*t0-4*nu
            examples+=1
print("Distinct dyadic bank controls",examples)
