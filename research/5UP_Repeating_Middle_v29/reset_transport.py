#!/usr/bin/env python3
"""Signed marker replay for actual overlapping middle-core resets.
Compute exact change at the same physical target, not a shifted comparison.
"""
from run_renewal import *
from marker_compile import convolution

def conv_signed(A,B):
    out=Counter()
    for sa in (1,-1):
        a={i:sa*v for i,v in A.items() if sa*v>0}
        for sb in (1,-1):
            b={i:sb*v for i,v in B.items() if sb*v>0}
            for i,v in convolution(a,b).items():out[i]+=sa*sb*v
    return out

def coeff(P):return Counter({a:1 for a in P})
def sub(A,B):
    C=A.copy();C.subtract(B);return C

def derivative(P):
    Q=P.copy();Q.subtract({a+6:v for a,v in P.items()});return Q

def nonzero(C):return {i:v for i,v in C.items() if v}

def main():
    P=seed(5039);results=[]
    for H,d in [(120,24),(720,120),(5040,720),(5760,720),(6480,720),(7920,720)]:
        A=prime_clip((H+3)//4,3*H//4+1,P);B=prime_clip((H+d+3)//4,3*(H+d)//4+1,P)
        a,b=coeff(A),coeff(B);dx=sub(b,a);M=derivative(a);N=derivative(b);dm=sub(N,M)
        # Physical exponents are used here, so all three mod6 parent channels
        # remain in their actual physical residue classes.
        x=conv_signed(a,a);y=conv_signed(b,b);direct=sub(y,x);t=conv_signed(a,dx);u=conv_signed(dx,dx)
        expect=Counter({k:2*v for k,v in t.items()});expect.update(u);assert nonzero(direct)==nonzero(expect)
        v=conv_signed(M,dm);w=conv_signed(dm,dm);e=Counter({k:2*x for k,x in v.items()});e.update(w)
        exact=derivative(derivative(direct));assert nonzero(exact)==nonzero(e)
        assert nonzero(sub(conv_signed(N,N),conv_signed(M,M)))==nonzero(e)
        # Compare all coefficients at the SAME target in the common rung.
        lo=H+2;hi=H+min(d,H//2);checks=0
        for E in range(lo,hi+1,2):
            assert direct[E]==sum(E-p in B for p in B)-sum(E-p in A for p in A);checks+=1
        results.append(dict(H=H,Delta=d,retained_primes=len(A&B),physical_prime_edits=len(A^B),nonzero_marker_edits=len(nonzero(dm)),changed_ordered_coefficients=len(nonzero(direct)),changed_second_difference_coefficients=len(nonzero(e)),direct_common_target_checks=checks))
    save('reset_transport.csv',results);print('reset transport identities',len(results),'independent same-target checks',sum(x['direct_common_target_checks'] for x in results))
if __name__=='__main__':main()
