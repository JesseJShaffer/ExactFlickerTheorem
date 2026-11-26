"""Outward rational P8 check of the submitted half-theta knot schedules.

All decisions use integers or Fraction. Each knot is in hundredths of r,
where t = r**4. The even theta has coefficients chi(n), the odd theta n*chi(n).
"""
from fractions import Fraction as F
from functools import cache
from math import ceil, floor

P = 10**8
PI_LO, PI_HI = F(314159265, P), F(314159266, P)
NEG_163 = (100,103,107,110,113,117,121,125,129,133,137,142,146,151,156,161,166,172,179,187,200)
POS_163 = (201,217,226,235,244,252,260,268,276,285,294,303,314,326,339,356,380)
NEG_53 = tuple(range(100,115,2))
POS_53 = tuple(range(117,188,5))


def atan_bounds(d):
    # Adjacent partial sums of atan(1/d), with the last negative term at j=7.
    terms = [F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(9)]
    return sum(terms[:8]), sum(terms)


def check_pi():
    lo5, hi5 = atan_bounds(5)
    lo239, hi239 = atan_bounds(239)
    # Machin's identity, pi = 16 atan(1/5) - 4 atan(1/239).
    assert PI_LO < 16*lo5 - 4*hi239 <= 16*hi5 - 4*lo239 < PI_HI


def exp_polynomial(x, degree):
    term = total = F(1)
    for j in range(1, degree+1):
        term *= -x / j
        total += term
    return total


def mul_upper(a,b):
    return (a*b + P-1) // P


@cache
def base(D,r):
    """Scaled lower and upper bounds for exp(-pi*r**4/D)."""
    left, right = PI_LO*r**4/D, PI_HI*r**4/D
    depth = 0
    while right > F(1,8):
        left, right = left/2, right/2
        depth += 1
    lo = floor(P*exp_polynomial(right,9))
    hi = ceil(P*exp_polynomial(left,8))
    for _ in range(depth):
        lo, hi = lo*lo//P, mul_upper(hi,hi)
    assert 0 <= lo <= hi < P
    return lo,hi


@cache
def power(q,n,upper):
    if n == 0:
        return P
    y = power(q,n//2,upper)
    y = mul_upper(y,y) if upper else y*y//P
    if n%2:
        y = mul_upper(y,q) if upper else y*q//P
    return y


def chi(D,n):
    if n%D == 0:
        return 0
    return 1 if pow(n,(D-1)//2,D) == 1 else -1


def tail(hi,M,linear,shift=0):
    """Bounds sum of n**linear times the Gaussian, for n>=M+1."""
    first = F(power(hi,(M+1)**2-shift,True),P)
    ratio = F(power(hi,2*M+3,True),P)
    assert ratio < 1
    if linear:
        return first*((M+1)/(1-ratio) + ratio/(1-ratio)**2)
    return first/(1-ratio)


def theta_range(D,e,M,a,b):
    # Monotonicity of each Gaussian term bounds the entire real box.
    lo, hi = base(D,b)[0], base(D,a)[1]
    small = big = 0
    for n in range(1,M+1):
        weight = chi(D,n)*n**e
        v, w = power(lo,n*n,False), power(hi,n*n,True)
        small += min(weight*v,weight*w)
        big += max(weight*v,weight*w)
    error = tail(hi,M,e)
    return F(small,P)-error, F(big,P)+error


def check_sign(D,e,M,a,b,positive,depth=0):
    lo,hi = theta_range(D,e,M,a,b)
    if (lo >= 0 if positive else hi <= 0):
        return 1
    if depth >= 22:
        raise ArithmeticError((D,a,b,positive))
    mid = (a+b)/2
    return (check_sign(D,e,M,a,mid,positive,depth+1)
            + check_sign(D,e,M,mid,b,positive,depth+1))


def check_positive_infinite_tail(D,e,M,r):
    # Divide by the positive first Gaussian. The magnitude of each
    # remaining relative term decreases for all t >= r**4.
    hi = base(D,r)[1]
    loss = sum(F(n**e*power(hi,n*n-1,True),P)
               for n in range(2,M+1) if chi(D,n) < 0)
    loss += tail(hi,M,e,shift=1)
    assert loss < 1


@cache
def antiderivative(D,e,M,r):
    lo,hi = base(D,r)
    small = big = F(0)
    for n in range(1,M+1):
        weight = F(chi(D,n),P*n**(2-e))
        v,w = power(lo,n*n,False), power(hi,n*n,True)
        small += min(weight*v,weight*w)
        big += max(weight*v,weight*w)
    error = tail(hi,M,0)/(M+1)**(2-e)
    scale_bounds = (F(D)/PI_HI,F(D)/PI_LO)
    products = [x*y for x in (small-error,big+error) for y in scale_bounds]
    return min(products),max(products)


def verify_schedule(D,e,M,negative,positive):
    neg = [F(n,100) for n in negative]
    pos = [F(n,100) for n in positive]
    left, right = neg[-1], pos[0]
    assert neg[0] == 1 and left < right
    pieces = 0
    net = F(0)
    for knots,positive_sign in ((neg,False),(pos,True)):
        for a,b in zip(knots,knots[1:]):
            assert a < b
            pieces += check_sign(D,e,M,a,b,positive_sign)
            delta = antiderivative(D,e,M,a)[0] - antiderivative(D,e,M,b)[1]
            end = b if positive_sign else a
            net += delta/end**(3-2*e)
    nodes = [left+(right-left)*F(j,64) for j in range(65)]
    gap = max([F(0)]+[-theta_range(D,e,M,a,b)[0] for a,b in zip(nodes,nodes[1:])])
    if e:
        cost = gap*F(4,3)*(right**3-left**3)
    else:
        cost = gap*4*(right-left)
    net -= cost
    check_positive_infinite_tail(D,e,M,pos[-1])
    assert net > 0
    print(D, "last r", pos[-1], "sign subboxes",pieces,"gap M <=",F(ceil(gap*10**6),10**6),
          "certified net >=",F(floor(net*10**6),10**6))
    return net


if __name__ == '__main__':
    check_pi()
    assert verify_schedule(163,1,35,NEG_163,POS_163) > F(1,5)
    # The prose ends at 1.87. The submitted 15-box loop actually ends at 1.92.
    assert verify_schedule(53,0,20,NEG_53,POS_53) > F(83,100)
    assert verify_schedule(53,0,20,NEG_53,POS_53+(192,)) > F(91,100)
    pos29 = [F(1),F(110,100),F(115,100)]
    pieces = sum(check_sign(29,0,20,a,b,True) for a,b in zip(pos29,pos29[1:]))
    check_positive_infinite_tail(29,0,20,pos29[-1])
    print(29,"positive subboxes",pieces,"and positive normalized tail")
