"""Tests both quantitative estimates, the adverse query and the rounded sum table on small matrices. This script uses synthetic data and runs entirely on the CPU."""
from itertools import product
from math import sqrt
import numpy as np

if not __debug__: raise RuntimeError("Enable assertions")
rng=np.random.default_rng(261227)

def p13():
    tests=adversarial=states=0
    for d in [1,2,3,5]:
        for n in range(1,7):
            for rep in range(5):
                M=rng.integers(0,9,size=(n,d))
                if rep==0 and n%2==0:M[n//2:]=M[:n//2]
                den=max(1,2*max(max(M.sum(0)),max(M.sum(1))))
                X=M/den
                N=20*d+2*n
                K=np.vstack([np.repeat(np.eye(d)/2,2,axis=0),np.repeat(-np.eye(d)/2,2,axis=0),np.zeros((16*d,d)),X,np.zeros((n,d))])
                values=np.r_[np.full(4*d,.5),np.ones(d),np.zeros(15*d),np.full(2*n,.15)]
                signs=np.array(list(product([-1,1],repeat=n)))
                optimal=np.argmin(np.linalg.norm(signs@X,axis=1))
                delta=np.linalg.norm(signs[optimal]@X)
                eta=1/10000
                grid=n*int(np.ceil(sqrt(5*d/(N*eta))))
                rounded=(2*grid*M+den)//(2*den)
                sums={(0,)*d:()}
                for y in rounded:
                    sums={tuple(np.array(a)+s*y):t+(s,) for a,t in sums.items() for s in (-1,1)}
                states+=len(sums)
                best=min(sums,key=lambda a:sum(z*z for z in a))
                chi=np.array(sums[best])
                assert np.linalg.norm(chi@X)<=delta+sqrt(d)*n/grid+1e-12
                if delta<1e-12:assert 2.5*np.linalg.norm(chi@X)**2/N<eta
                for radius in [.001,.5,1,5]:
                    def error(xi,y):
                        e=np.exp(K@y)
                        true=e@values/sum(e)
                        one=e@(xi+1)/2/sum(e)
                        return max(abs(one-true),abs(1-one-true))-.35
                    # Deliberately include assignments with unbalanced anchors.
                    for r in range(20):
                        sigma=rng.choice([-1,1],size=N)
                        if r%2==0:sigma=rng.permutation(np.tile([-1,1],N//2))
                        a=sigma[-2*n:-n]@X
                        g=sigma@K
                        h=np.sign(g)*abs(a)
                        if np.linalg.norm(h)>1e-10:
                            h*=min(1/16,radius/np.linalg.norm(h))
                        ev=max(error(sigma,h),error(sigma,-h))
                        assert ev>=delta*min(delta,radius)/(128*N)-1e-12
                        adversarial+=1
                    for x in [signs[optimal],chi,signs[rng.integers(len(signs))]]:
                        eps=np.linalg.norm(x@X)
                        sigma=np.r_[np.tile([1,-1],10*d),x,-x]
                        for _ in range(16):
                            u=rng.normal(size=d);v=radius*rng.random()*u/np.linalg.norm(u)
                            assert error(sigma,v)<=min(radius*eps,2.5*eps**2)/N+1e-12
                            tests+=1
    print('upper-bound tests',tests,'lower-bound witnesses',adversarial,'final rounded states',states,flush=True)

if __name__=='__main__':
    p13()
