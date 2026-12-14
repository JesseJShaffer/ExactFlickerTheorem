"""Order-certificate sufficient tests using exact integer inequalities."""
from math import isqrt

def excludes_two_factors(n,F):
    """Each prime divisor is 1 mod F from the verified orders."""
    if F*F>n:return True
    if F**3<=n:return False
    # A composite must be (1+iF)(1+jF) with positive i,j. Since ij<F,
    # i+j<=ij+1<=F. In 1..F that sum is fixed by (n-1)/F modulo F.
    total=((n-1)//F)%F or F
    prod=((n-1)//F-total)//F
    disc=total*total-4*prod
    return disc<0 or isqrt(disc)**2!=disc
