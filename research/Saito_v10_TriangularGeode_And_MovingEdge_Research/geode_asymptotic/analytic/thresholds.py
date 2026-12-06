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
    symbolic=[]
    envelope_rows=0
    for d in range(3,32,2):
        p=[F(a,factorial(k)) for k,a in enumerate(cs(d))]
        derivative=[(k+1)*p[k+1] if k+1<len(p) else F(0) for k in range(len(p))]
        lhs=[a+b for a,b in zip(p,derivative)]
        rhs=[F(0)]*(d+1)
        rhs[d-2]=-F(1,factorial(d-2));rhs[d-1]=F(1,factorial(d-2));rhs[d]=-F(1,2*factorial(d-2))
        assert lhs==rhs
        t=d*(d+1)//2
        for r in range(513):
            value=sum(a*comb(r,k) for k,a in enumerate(cs(d)) if k<=r)
            assert 2*value<=2*t-d*r
            envelope_rows+=1
        lo,hi=bracket(d)
        symbolic.append(dict(evidence_class=TAG,d=d,integer_polynomial_coefficients=polynomial(d),
                             lambda_critical_numerators=[lo,hi],denominator=SCALE,
                             alpha_1D_numerators=exp_negative_bracket(lo,hi),
                             alpha_2D_numerators=exp_negative_bracket(lo,hi,2,2),
                             scope='canonical_full_bank_CRT_density_main_only'))
    # Same mean, opposite Geode sign: no mean-only implication for arbitrary rank laws.
    def g3(r):return 6-6*r+5*comb(r,2)-3*comb(r,3)
    plus=F(g3(0)+g3(2),2)
    minus=F(9*g3(0)+g3(10),10)
    assert plus==F(5,2) and minus==F(-27,2)
    # Q2 lower cutter is negative on lambda >=2, hence positive coupling cannot
    # extend the cubic main's positive region past its existing root.
    q2_at_two=F(2)-F(4)+F(4)-F(8,3)
    assert q2_at_two==F(-2,3)
    return dict(evidence_class=TAG,proof_kind='written_general_proof_with_rational_algebraic_and_exponential_enclosures',
                main_threshold_scope='the specified full-bank CRT-density main; actual shell error supplier remains open',
                critical_rows=symbolic,
                actual_mean_envelope=dict(evidence_class=TAG,universal_inequality='2*F_d<=d*((d+1)*M0-M1)',
                    sharp_nonpositive_mean_cutoff='d+1 for odd d>=3',finite_identity_rows=envelope_rows,
                    fixed_head_log_free_sufficient_condition='(2*N/W)*(sum_{z<p<=B}(1/p)-(d+1))>number_of_primes_in_(z,B]+d+1; N>=B'),
                same_mean_rank_counterexample=dict(evidence_class=TAG,mean_numerator=1,mean_denominator=1,
                    first_distribution=[[0,1,2],[2,1,2]],second_distribution=[[0,9,10],[10,1,10]],
                    first_G3_numerator=5,first_G3_denominator=2,second_G3_numerator=-27,second_G3_denominator=2),
                face_coupling=dict(evidence_class=TAG,coefficient_range='0<=b<=1 for F3+b*Q2_lower',
                    normalized_Q2_cutter_at_lambda2=[-2,3],alpha3_lowering=False),
                external_theorem_inputs=[dict(author='Terence Tao',title='Mertens theorems',url='https://terrytao.wordpress.com/2013/12/11/mertens-theorems/',
                    use='first Mertens estimate and partial summation; no PNT'),
                    dict(author='Kiran Kedlaya',title='The Bombieri-Vinogradov theorem: statement',url='https://kskedlaya.org/ant/chap-bombieri.html',
                    use='range and error comparison only; no BV error estimate is assumed for this shell')])

if __name__=='__main__':
    output=json.dumps(derive(),sort_keys=True,indent=2)+'\n';path=HERE/'receipt.json'
    if '--write' in sys.argv:path.write_text(output)
    else:assert path.read_text()==output
    print('General main-polynomial identity and rational critical-threshold certificates verified.')
