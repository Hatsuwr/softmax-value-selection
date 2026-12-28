"""Exact finite tests for the transfer from four-set splitting to cache error.

Enumerate all signings on several small systems and compare squares of the
two error estimates. The hardness premise is external to these tests.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def bounds(d, n, B, unsplit, delta2):
    # Q2 denotes Q squared. The two key comparisons need no real roots.
    N = 20*d+2*n
    assert 20*d <= N <= 28*d
    assert F(unsplit, B*B) <= delta2 <= F(d, 4)
    assert (unsplit == 0) == (delta2 == 0)
    gap = F(unsplit, d*3584*B*B)
    for Q2 in [F(1, 10**8), F(1), F(d, 2), F(d), F(4*d)]:
        lower2 = delta2*min(delta2, Q2)/(128*N)**2
        upper2 = min(Q2*delta2, F(25, 4)*delta2**2)/N**2
        assert gap**2*min(1, Q2/d) <= lower2 <= upper2
        assert upper2 <= min(Q2/(1600*d), F(1, 32**2))


def check(sets):
    assert all(len(S) == len(set(S)) == 4 for S in sets)
    degree = Counter(i for S in sets for i in S)
    items = sorted(degree)  # Unused universe elements contribute no rows.
    n, d = len(items), len(sets)
    B = max(4, max(degree.values()))
    assert all(F(degree[x], 2*B) <= F(1, 2) for x in items)
    assert F(4, 2*B) <= F(1, 2)
    # Store the transpose of the scaled bank matrix, multiplied by 2B.
    columns = [tuple(int(i in S) for i in items) for S in sets]
    best_fail, best_sq = d+1, 16*d+1
    for xi in product((-1, 1), repeat=n):
        pos = {i for i, x in zip(items, xi) if x > 0}
        fail = sum(len(pos.intersection(S)) != 2 for S in sets)
        sq = sum(sum(a*b for a, b in zip(col, xi))**2 for col in columns)
        assert 4*fail <= sq <= 16*fail
        best_fail, best_sq = min(best_fail, fail), min(best_sq, sq)
    delta2 = F(best_sq, 4*B*B)
    bounds(d, n, B, best_fail, delta2)
    return n, B, best_fail, delta2


systems = infeasible = signs = 0
for n in range(4, 9):
    family = list(combinations(range(2, 2*n+1, 2), 4))
    samples = (range(1, 1 << len(family)) if n <= 5 else [(1 << len(family))-1])
    for mask in samples:
        used, B, fail, sq = check([S for j, S in enumerate(family) if mask >> j & 1])
        systems += 1
        infeasible += (fail > 0)
        signs += 2**used

# Independent copies have additive squared discrepancies. The incidence
# entries stay fixed at 1/8 in both the balanced and unbalanced examples.
assert check(list(combinations(range(5), 4))) == (5, 4, 2, F(1, 8))
assert check([(0, 1, 2, 3)]) == (4, 4, 0, 0)
for copies in [1, 2, 25, 10**6]:
    bounds(5*copies, 5*copies, 4, 2*copies, F(copies, 8))
    bounds(copies, 4*copies, 4, 0, F(0))
print("Four-set systems", systems, "infeasible", infeasible, "signings", signs)
print("Gap arithmetic checked at fixed and growing radii")
