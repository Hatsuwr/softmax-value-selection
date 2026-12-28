"""For Theorem 4 the scalar staircase sweep is compared with all 7,840 signed grid cells. Exact calculations check 20 shift cases, all five coefficient rows and the 72 possible pairs of shifted coordinates and incidence bits. The code checks constants and local constraints. The proof supplies the reduction and the simultaneous Euclidean realization."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def signed(v,w,x,y,G,tau):
    if w<v:v,w,x,y=w,v,y,x
    A,B=w-v,y-x
    c=tau-v+x
    d=c-A+B
    M=c+B-G*(A-c)
    return (c>=0 and d>=0 and (M>=0 or 4*c*G*d>=M*M)),(c,M,d,4*c*G*d-M*M)
def finite_lists():
    # Hundredths. Compare the two monotone staircase traversals to full failure tables.
    entries=0
    for G in (1,3,8,9,25):
        for v,w in product([0,20,50,100],repeat=2):
            lists=[[-1,8,23,50,93,99,103],[1,24,60,68,77,78,99]]
            for sign in (1,-1):
                L,R=[sorted(sign*x for x in row) for row in lists]
                def bad(i,j):return not signed(sign*v,sign*w,L[i],R[j],G,35)[0]
                failed=set()
                j=len(R)-1
                for i in range(len(L)):
                    while j>=0 and not bad(i,j):j-=1
                    failed.update((i,z) for z in range(j+1))
                assert failed=={(i,j) for i in range(len(L)) for j in range(len(R)) if bad(i,j)}
                entries+=len(L)*len(R)
    assert 8**16>9**15 and 18*31**2*2<256**2
    assert 13**2*8<37**2
    blocks=[(0,0,3),(0,100,3),(50,50,9),(0,50,8),(0,50,9),(50,100,8)]
    cases=0
    for v,w,G in blocks:
        for dx,dy in product((0,11),(0,11) if w!=100 else (0,)):
            f,_=signed(v,w,v+dx,w+dy,G,35)
            g,row=signed(-v,-w,-v-dx,-w-dy,G,35)
            assert f
            assert (not g)==(G==9 and w-v==50 and dx==dy==11)
            cases+=1
    target={(100,3,11,0):(35,-71,24,5039),(50,8,11,11):(24,-134,24,476),
            (50,9,11,0):(35,-61,24,26519),(50,9,0,11):(24,-149,35,8039),(50,9,11,11):(24,-160,24,-4864)}
    for (d,G,x,y),values in target.items():assert signed(0,-d,-x,-d-y,G,35)[1]==values
    # All possible conflicts between a variable word and a clause word.
    for i,j,incident in product(range(6),range(6),[False,True]):
        G=9 if incident else 8
        passed=all(signed(0,-50,-11*(k==i),-50-11*(k==j),G,35)[0] for k in range(6))
        assert passed==(not incident or i!=j)
    print(entries,'signed scalar cells,',cases,'shift cases, 5 exact table rows and 72 six-coordinate conflicts')

if __name__ == "__main__":
    finite_lists()
