"""Exact ordered pair tests for variable shared row biases."""
from fractions import Fraction as F
assert __debug__
def cone(G,lo,hi,tau):
    # Original pair (0,1). One sign of the signed pair test.
    c=tau+lo
    b=hi-lo
    c1=c-1+b
    M=c+b-G*(1-c)
    return c>=0 and c1>=0 and max(0,-M)**2<=4*c*G*c1
cases=0
for i in range(1,31):
    for j in range(1,i+1):
        r=F(i,j)
        G=r*r
        tau=(G-1)/(2*(G+1))
        slope=4*G/(G+1)**2
        lo=(1-slope)/2
        hi=1-lo
        assert cone(G,lo,hi,tau) and cone(G,1-hi,1-lo,tau)
        assert not cone(G,lo,hi,tau-F(1,10**8))
        raw=(r-1)/(r+1)
        assert cone(G,0,1,raw) and tau<=raw
        assert not cone(G,0,1,raw-F(1,10**8))
        for k in range(65):
            x=F(k,64)
            p=G*x/(1+(G-1)*x)
            q=x/(G-(G-1)*x)
            assert max(p-lo-x*slope,lo+x*slope-q)<=tau
            cases+=1
        assert (G/(G+1)-1/(G+1))/2==tau
        assert G/(r+G)-1/(1+r)==raw
print('Rational calibration comparisons:',cases)
print('At odds factor 9 the unchanged error is 1/2 and calibrated error is 2/5.')
assert cone(9,F(8,25),F(17,25),F(2,5))
