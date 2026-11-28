"""Replay the squared-sector degree floors using rational bounds on the logarithm."""
from fractions import Fraction as F
from math import floor


def unit_log(x, terms):
    if not 1 <= x <= 2:
        raise ValueError("Reduced log argument must lie in [1,2]")
    z = (x-1)/(x+1)
    partial = 2*sum(z**(2*k+1)/(2*k+1) for k in range(terms))
    error = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return partial, partial+error


def log_bounds(x, terms=32):
    power = floor(x).bit_length()-1
    lo, hi = unit_log(x/2**power, terms)
    a, b = unit_log(F(2), terms)
    return lo+power*a, hi+power*b


def sector_floor(q, height, constant):
    log_lo, log_hi = log_bounds(q*height)
    if log_lo <= 2 or constant < 5:
        raise ValueError("The monotonicity bounds used in the proof do not apply")
    def degree(log_qt):
        alpha = F(1, 2)-1/(constant*log_qt)
        if not 0 < alpha < height:
            raise ValueError("The squared sector must lie in the left half-plane")
        return ((height/alpha+alpha/height)/2)**2
    lo, hi = floor(degree(log_hi)), floor(degree(log_lo))
    if lo != hi:
        raise ValueError("Increase the series length to resolve this floor")
    return lo


def main():
    inputs = [("xi", 1, F(3_000_175_332_800), F(5558691, 1000000), 9230808759835755081505020),
              ("chi4", 4, F(10**8, 4), F(28, 5), 649958668162401),
              ("chi12", 12, F(10**8, 12), F(28, 5), 72217629795822)]
    for name, q, height, constant, expected in inputs:
        bound = sector_floor(q, height, constant)
        if bound != expected:
            raise ValueError(f"Documented sector floor changed for {name}")
        print(name, bound)


if __name__ == "__main__":
    main()
