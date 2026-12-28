"""Exact checks for rational tensor rounding."""
from fractions import Fraction as F
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError('Enable assertions')


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def feature_test(keys, totals):
    D = max(dot(x, x) for x in keys)
    b = sum(x.denominator != 1 for x in totals)
    if D == 0:
        assert len(keys) == 1 and abs(round(totals[0]) - totals[0]) <= F(1, 2)
        return
    A = [[1/(1-dot(x, y)/(2*D)) for y in keys] for x in keys]
    err = []
    value = F(0)
    for z, row in zip(totals, A):
        j = len(err)
        a = row[j]
        assert 1 <= a <= 2
        p = z % 1
        h = 2*dot(row, err)
        inc, r = min((a*r*r+h*r, r) for r in (-p, 1-p) if p or not r)
        assert inc <= a*p*(1-p)
        err.append(r)
        value += inc
    assert 0 <= value <= F(b, 2)
    assert value == dot([dot(row, err) for row in A], err)


feature_test([(F(0),)], [F(3, 5)])
tested = 0
for scale in (F(1, 16), F(1, 3), F(2), F(17, 3)):
    keys = [(0, 0), (scale, 0), (-scale, 0), (scale, scale)]
    keys = [tuple(map(F, key)) for key in keys]
    for values in product([F(0), F(1, 7), F(1, 2), F(3, 4), F(8, 3)], repeat=4):
        feature_test(keys, values)
        tested += 1
print('Rational rounding cases including zero keys:', tested+1)


# Use rational proxies R even when Q is irrational. Cancel N and compare
# the thresholds after dividing by sqrt(d), using b/d <= 4m.
tested = 0
for Q2, R in [(F(1, 128), F(1, 8)), (F(2), F(2)), (F(100), F(13))]:
    assert Q2 < R*R < 4*Q2
    for B, m, rho in product([4, 19, 73], [6, 12, 45], [F(1, 32), F(3), F(11)]):
        C, c = max(m, 8*B), F(1, 100)
        h = F(1)
        while (h*h*(B+1) > rho*rho or R*R*h*h*(B+1) > F(1, 4)
               or (32*C*R*h)**2 * m >= c*c):
            h /= 2
        assert Q2*h*h*(B+1) <= F(1, 4)
        U = 2*C*(R*h)**2
        assert Q2*(h*c/4)**2 > (R*h*c/8)**2 > 4*m*U**2
        tested += 1
print('Radius and hardness threshold comparisons:', tested)
