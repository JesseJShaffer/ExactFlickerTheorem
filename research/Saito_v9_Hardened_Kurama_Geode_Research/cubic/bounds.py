"""Integer and outward-decimal utilities shared by both physical tests."""
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from math import isqrt

S = 1 << 54
DISPLAY = 10**14
CONDUCTORS = (163, 427, 1007, 1483, 2683, 4027, 5923)

def ceildiv(n, d):
    return -((-n)//d)

def interval(lo, hi):
    """Input in rational units, output integer ticks at DISPLAY."""
    return [lo.numerator*DISPLAY//lo.denominator, ceildiv(hi.numerator*DISPLAY,hi.denominator)]

def jacobi(n, d):
    sign = 1
    n %= d
    while n:
        while not n%2:
            n //= 2
            if d%8 in (3,5):
                sign = -sign
        if n%4 == d%4 == 3:
            sign = -sign
        n, d = d%n, n
    return sign if d == 1 else 0

@lru_cache(maxsize=100000)
def log_lo(n):
    if n < 1:
        raise ValueError("positive log argument required")
    with localcontext() as ctx:
        ctx.prec = len(str(S)) + len(str(n.bit_length())) + 10
        return int(Decimal(n).ln()*S)-1

def loglog_upper_ratio(lo,hi):
    """Outward envelope for sum 1/p in (lo,hi], Rosser--Schoenfeld Thm 5."""
    if hi<=lo:
        return Fraction()
    assert lo >=286
    x, y = log_lo(lo), log_lo(hi)+2
    # log(y/x) = log(y) - log(x); inner rounding chosen outward.
    ratio = Fraction(log_lo(y)+2-log_lo(x), S)
    return ratio+Fraction(S*S,2*x*x)+Fraction(S*S,2*log_lo(hi)**2)
