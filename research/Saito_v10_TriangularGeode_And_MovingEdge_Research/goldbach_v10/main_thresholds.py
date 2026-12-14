"""Rational certificates for the specified CRT-density main polynomial."""
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import json
import sys

SCALE=10**15
TAG='asymptotic_zero_pnt_proof'
HERE=Path(__file__).resolve().parent

def cs(d):
    t=d*(d+1)//2
    return [t*(-1)**k for k in range(d-1)]+[(-1)**(d-1)*(t-1),(-1)**d*d*(d-1)//2]

def polynomial(d):
    return [a*factorial(d)//factorial(k) for k,a in enumerate(cs(d))]

def scaled_eval(coefficients,t,scale):
    d=len(coefficients)-1
    return sum(a*t**k*scale**(d-k) for k,a in enumerate(coefficients))

def bracket(d):
    coeff=polynomial(d);a=0;b=d*SCALE
    assert scaled_eval(coeff,a,SCALE)>0>scaled_eval(coeff,b,SCALE)
    while b-a>1:
        m=(a+b)//2;v=scaled_eval(coeff,m,SCALE)
        if v==0:return m,m
        if v>0:a=m
        else:b=m
    return a,b

def exp_interval(x):
    term=total=F(1)
    steps=160
    for k in range(1,steps+1):
        term*=x/k;total+=term
    next_term=term*x/(steps+1)
    ratio=x/(steps+2)
    assert 0<=ratio<1
    return total,total+next_term/(1-ratio)

def exp_negative_bracket(lo,hi,divisor=1,outer=1):
    low_exp=exp_interval(F(lo,SCALE*divisor))[0]
    high_exp=exp_interval(F(hi,SCALE*divisor))[1]
    lower=1/(outer*high_exp);upper=1/(outer*low_exp)
    return [(lower.numerator*SCALE)//lower.denominator,
            -(-(upper.numerator*SCALE)//upper.denominator)]

def derive():
    rows=[]
    for d in (3,5,7):
        lo,hi=bracket(d)
        rows.append(dict(evidence_class=TAG,d=d,integer_polynomial_coefficients=polynomial(d),
            lambda_critical_numerators=[lo,hi],denominator=SCALE,
            alpha_2D_numerators=exp_negative_bracket(lo,hi,2,2)))
    # The local marked-source polynomial distinguishes coincident arm residues.
    checks=0
    for p in (3,5,7,11,13,17,19,23):
        for even in range(0,2*p,2):
            rank=[int(a%p==0)+int((even-a)%p==0) for a in range(p)]
            a=sum(rank);b=sum(comb(r,2) for r in rank)
            assert a==2 and b==int(even%p==0)
            checks+=1
    return dict(evidence_class=TAG,
        scope='canonical_full_bank_marked_CRT_density_main_only',
        lambda_2D='2*log(1/(2*alpha))',critical_rows=rows,
        local_marked_polynomial='1+2*t/p for p not dividing E; 1+(2*t+t*t)/p for p dividing E',
        local_residue_checks=checks,
        actual_physical_remainder_control_proved=False,
        barrier='LMT-GUARD-16: retain physical moment errors, product/onset constraints and boundary slivers')
