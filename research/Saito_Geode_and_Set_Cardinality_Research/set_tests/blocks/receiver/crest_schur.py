"""Arithmetic receiver functions reproduced from the v2 research package."""
from fractions import Fraction as F


def bareiss(matrix, rhs):
    """Solve a positive-definite integer matrix with an integer RHS."""
    size = len(rhs)
    work = [list(row) + [entry] for row, entry in zip(matrix, rhs)]
    last = 1
    for col in range(size - 1):
        pivot = work[col][col]
        assert pivot > 0
        for i in range(col + 1, size):
            for j in range(col + 1, size + 1):
                n, remainder = divmod(pivot * work[i][j] - work[i][col] * work[col][j], last)
                assert remainder == 0
                work[i][j] = n
            work[i][col] = 0
        last = pivot
    sol = [F(0)] * size
    for i in reversed(range(size)):
        sol[i] = (F(work[i][-1]) - sum(work[i][j] * sol[j] for j in range(i+1, size))) / work[i][i]
    assert all(sum(a*b for a, b in zip(row, sol)) == q for row, q in zip(matrix, rhs))
    return sol


def log_bounds_at_most_two(v):
    t = (v - 1) / (v + 1)
    assert 0 <= t <= F(1, 3)
    steps = 22
    lo = 2 * sum(t ** (2*i+1) / (2*i+1) for i in range(steps))
    return lo, lo + 2 * t**(2*steps+1) / ((2*steps+1)*(1-t*t))


def log_prime(p):
    k = p.bit_length()-1
    a, b = log_bounds_at_most_two(F(2))
    c, d = log_bounds_at_most_two(F(p, 2**k))
    return k*a+c, k*b+d
