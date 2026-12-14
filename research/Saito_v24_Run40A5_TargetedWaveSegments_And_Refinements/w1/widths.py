"""Generate certified floor(sqrt(N) * log2(N)) as an unsigned 16-bit little-endian table."""
from array import array
from functools import lru_cache
from math import isqrt
from pathlib import Path
import sys


def log_interval(num, den, bits, terms):
    """Positive atanh series for ln(num/den), with integral outward rounding."""
    if num == den:
        return 0, 0
    unit = 1 << bits
    x, rem = divmod((num-den)*unit, num+den)
    lo, hi = x, x+bool(rem)
    low2 = lo*lo//unit
    high2 = (hi*hi+unit-1)//unit
    low_sum = high_sum = 0
    for k in range(terms):
        odd = 2*k+1
        low_sum += lo//odd
        high_sum += (hi+odd-1)//odd
        lo = lo*low2//unit
        hi = (hi*high2+unit-1)//unit
    tail = (hi*unit+(2*terms+1)*(unit-high2)-1)//((2*terms+1)*(unit-high2))
    return 2*low_sum, 2*(high_sum+tail)


@lru_cache(None)
def base(i, bits):
    return log_interval(256+i, 256, bits, (bits+2)//3+3)


def halfwidth(n, bits=58):
    if n < 2:
        return 0
    k = n.bit_length()-1
    u = 1 << k
    if n == u:
        return isqrt(n*k*k)
    i = 256*(n-u)//u
    l0,h0 = base(i,bits)
    l,h = log_interval(n*256,u*(256+i),bits,1+bits//16)
    ll,hh = base(256,bits)
    # sqrt(n)*(k + ln(n/2^k)/ln(2)).
    low = isqrt(n*(k*hh+l0+l)**2)//hh
    high = isqrt(n*(k*ll+h0+h)**2)//ll
    if low == high:
        return low
    return halfwidth(n, bits+30)


if __name__ == '__main__':
    data = array('H', (halfwidth(i) for i in range(int(sys.argv[2])+1)))
    if sys.byteorder != 'little':
        data.byteswap()
    Path(sys.argv[1]).write_bytes(data.tobytes())
