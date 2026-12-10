"""Exact rational Laplace/Weil test-function algebra, not evaluated analytic prime sums."""
from fractions import Fraction as F
from math import factorial,comb
from collections import defaultdict

def next_poly(P,l):
    # exp(-b*x) sum c_jm x^j b^(-m); g_{l+1}= -(partial_b g_l)/(8*l*b).
    Q=defaultdict(F)
    for (j,m),c in P.items():
        Q[j+1,m+1]+=c/F(8*l);Q[j,m+2]+=m*c/F(8*l)
    return dict(Q)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def inv(z):d=z[0]*z[0]+z[1]*z[1];return z[0]/d,-z[1]/d
def powc(a,k):
    r=(F(1),F(0))
    for _ in range(k):r=mul(r,a)
    return r

def run():
    P={(0,1):F(1,8)};rows=[];checks=0
    for l in range(1,26):
        for b in (F(5,8),F(3,4),F(1),F(3,2)):
            for t in (F(0),F(1,8),F(1),F(3),F(10**24)):
                # Fourier integral of even exponential polynomial via Laplace factorials.
                result=2*sum(c*factorial(j)*powc(inv((b,t)),j+1)[0]/b**m for (j,m),c in P.items())
                assert result==1/(4*(b*b+t*t))**l;checks+=1
        assert all(c>0 for c in P.values())
        rows.append({'ell':l,'terms':[[j,m,c] for (j,m),c in sorted(P.items())]})
        P=next_poly(P,l)
    # Degree-n Bernstein combination in the g_l basis: signed binomial coefficients, no sign inference in x-space.
    H=[[{'n':n,'k':k,'kernel_coefficients':[[k+r+1,comb(n,k)*(-1)**r*comb(n-k,r)] for r in range(n-k+1)]} for k in range(n+1)]for n in range(25)]
    return {'exponential_polynomial_kernels':rows,'exact_transform_checks':checks,'bernstein_kernels':H,'all_degree_prime_side_positivity_proved':False,'installed_compact_basis_transfer_compiled':False}
if __name__=='__main__':
    import sys
    from exact_io import dump
    dump(run(),sys.stdout)
