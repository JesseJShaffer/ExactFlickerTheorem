"""Rational analytic certificates for conditional cubic supply and moving edges."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import json,sys
from discrete import prime_source_list,character,locate

HERE=Path(__file__).resolve().parent
U=1<<60
def ceil(a,b):return -(-a//b)

@lru_cache(None)
def log_interval(a,b):
    assert b<=a<=2*b
    t=F(a-b,a+b);power=t;value=F()
    for k in range(26):value+=2*power/(2*k+1);power*=t*t
    error=2*power/(53*(1-t*t))
    return (value.numerator*U//value.denominator,
            ceil((value+error).numerator*U,(value+error).denominator))

def f_interval(n,d):
    a,b=log_interval(n*n,4*d*(n-d))
    return a//2,ceil(b,2)

def conditional_roots(mesh=8192):
    nodes=[]
    for j in range(2*mesh,3*mesh+1):
        a,b=f_interval(j,mesh)
        den=j*(6*mesh-j)*(2 if j in (2*mesh,3*mesh) else 1)
        nodes.append((a,b,6*mesh*U//den,ceil(6*mesh*U,den)))
    error=ceil(2*U*U,mesh*mesh);precision=10**9
    rows=[]
    for kappa in (F(),F(1,4),F(1,3),F(1,2),F(3,4)):
        ratio=(1+kappa)/(1-kappa)
        def margin(t):
            lo=t*U//precision;hi=ceil(t*U,precision)
            jl=sum(max(0,a-hi)*w for a,b,w,z in nodes)-error
            ju=sum(max(0,b-lo)*z for a,b,w,z in nodes)+error
            return (2*ratio.denominator*jl-ratio.numerator*hi*hi,
                    2*ratio.denominator*ju-ratio.numerator*lo*lo)
        assert margin(0)[0]>0 and margin(50000000)[1]<0
        bounds=[]
        for side in (0,1):
            lo,hi=0,50000000
            while hi-lo>1:
                mid=(lo+hi)//2
                if margin(mid)[side]>0:lo=mid
                else:hi=mid
            bounds.append(lo if side==0 else hi)
        rows.append(dict(evidence_class='asymptotic_zero_pnt_proof',strict_conditional=True,
                         kappa=str(kappa),I_over_P_cap=str(ratio),root_billionths=bounds,
                         lower_margin_ticks=margin(bounds[0])[0],upper_margin_ticks=margin(bounds[1])[1],
                         assumption='eventually T >= -kappa*C on the full oriented D^6 carrier'))
    return dict(evidence_class='asymptotic_zero_pnt_proof',mesh=mesh,scale=U,
                trapezoid_error_ticks=error,rows=rows,
                rank_collapse_alone_sharpens_half_margin=False,
                uniform_orientation_premise_discharged=False)

def seam():
    rows=[]
    for d in (163,427,907,1007,1483,2683,4027,5923):
        bank=prime_source_list(20*d)
        split=[p for p in bank if character(p,d)==1]
        s,t=split[:2];so,to=[p for p in split if p>2][:2]
        assert s*t-1<d*d and so*to-1<d*d
        locate(s*t,s,30*d);locate(so*to,so,30*d)
        rows.append(dict(D=d,evidence_class='complete_census',census_scope='first_split_prime_seam',
                         prime_bank_max=20*d,max_target=20*d,carrier_count=len(bank),
                         s=s,t=t,st_minus_one=s*t-1,odd_s=so,odd_t=to,odd_st_minus_one=so*to-1,
                         rough_head=d*d,seam_below_rough_head=True))
    return rows

def moving_edge():
    inherited=json.loads((HERE/'inherited_extreme_pair.json').read_text())
    rows=[]
    for label,key in (('optimal_two_translate','maximum_prefactor_outward_billionths'),
                      ('spacing_1_over_3','spacing_one_third_prefactor_outward_billionths')):
        lo,hi=map(lambda q:F(q,10**9),inherited[key])
        for P in (F(3,2),F(2),F(3),F(4),F(8)):
            a,b=1/(hi*P),1/(lo*P)
            rows.append(dict(evidence_class='asymptotic_zero_pnt_proof',strict_conditional=True,
                             spacing=label,P=str(P),critical_density_lower=str(a),critical_density_upper=str(b),
                             sufficient_density_strictly_above=str(b),
                             signed_fraction_condition='liminf K(h)*P*(1-m_h(D)) > 1'))
    return dict(evidence_class='asymptotic_zero_pnt_proof',rows=rows,
                finite_exact_threshold='(B(D,h)+C_mov(D,h)-P_real(D,h,beta))/C_mov(D,h)',
                exact_split_identity='1-m_h = 1-A_h + 2*S_h + Z_h',
                signed_arithmetic_supplier_proved=False,
                merely_positive_density_sufficient_at_fixed_P=False)

def generate():
    return dict(evidence_class='asymptotic_zero_pnt_proof',conditional_cubic=conditional_roots(),
                seams=seam(),moving_edge=moving_edge())

if __name__=='__main__':
    r=generate();p=HERE/'analytic_receipt.json'
    if '--write' in sys.argv:p.write_text(json.dumps(r,separators=(',',':'))+'\n')
    else:assert r==json.loads(p.read_text())
    print('Cubic orientation thresholds, exact st-1 seams and moving-edge density criteria verified.')
