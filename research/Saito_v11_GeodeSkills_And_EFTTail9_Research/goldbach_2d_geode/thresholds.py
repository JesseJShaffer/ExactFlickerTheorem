"""Balanced marked-CRT main roots, recentered quartic steps and final pincer."""
from fractions import Fraction as F
from math import comb,factorial
from polynomials import TAG,main_coefficients,coefficients

def evaluate(c,x):
    y=F(0)
    for v in reversed(c):y=y*x+v
    return y

def shifted(c,x,k):return sum(v*comb(j,k)*x**(j-k) for j,v in enumerate(c) if j>=k)

def snap(x,bits):
    q=1<<bits
    return F(x.numerator*q//x.denominator,q)

def exp_bounds(x):
    assert x>=0
    term=F(1);total=term
    for k in range(1,161):term=term*x/k;total+=term
    following=term*x/161
    ratio=x/162
    assert ratio<1
    return total,total+following/(1-ratio)

def positive_root(c):
    k=1
    while evaluate(c,F(k,16))>0:k+=1
    lo=F(k-1,16);hi=F(k,16)
    if evaluate(c,hi)==0:hi+=F(1,16)
    assert evaluate(c,lo)>0 and evaluate(c,hi)<0
    x=(lo+hi)/2;trace=[]
    for bits in (32,64,128):
        c0=shifted(c,x,0);c1=-shifted(c,x,1)
        c2=shifted(c,x,2);c3=shifted(c,x,3)
        assert c1>0
        q=1/c1;h0=c0*q;t2=h0*c2*q;t3=h0*h0*c3*q
        h=h0*(1+t2*(1+2*t2)+t3)
        nxt=snap(x+h,bits)
        trace.append(dict(anchor=str(x),c0=str(c0),c1=str(c1),c2=str(c2),c3=str(c3),
            q=str(q),h0=str(h0),t2=str(t2),t3=str(t3),quartic_step=str(h),
            snapped_anchor=str(nxt),dyadic_bits=bits))
        x=nxt
    left=x-F(2,1<<128);right=x+F(2,1<<128)
    # The sole final RationalPincer. Coarse localization above is separate.
    fl=evaluate(c,left);fr=evaluate(c,right)
    assert fl>0>fr
    return dict(coarse_bracket=[str(lo),str(hi)],quartic_trace=trace,
        final_bracket=[str(left),str(right)],final_values=[str(fl),str(fr)],
        exact_final_pincer_checks=1)

def derive():
    rows=[]
    factorizations={3:(1,F(-2),(4,-7,6)),5:(3,F(-1,5),(5,-10,19)),
                    7:(5,F(-1,630),(105,-210,442))}
    for d in (3,5,7):
        c=main_coefficients(d)
        h=[2*v+(j+1)*c[j+1] if j<d else 2*v for j,v in enumerate(c)]
        power,mult,quadratic=factorizations[d]
        assert h==[F(0)]*power+[mult*v for v in quadratic]
        a,b,cc=quadratic
        discriminant=b*b-4*a*cc
        assert a>0 and cc>0 and discriminant<0
        root=positive_root(c)
        lower,upper=map(F,root['final_bracket'])
        el,_=exp_bounds(lower);_,eu=exp_bounds(upper)
        alpha_lo=1/(2*eu);alpha_hi=1/(2*el)
        scale=10**18
        dec_lo=alpha_lo.numerator*scale//alpha_lo.denominator
        dec_hi=-((-alpha_hi.numerator*scale)//alpha_hi.denominator)
        rows.append(dict(evidence_class=TAG,d=d,
            mixed_main_coefficients=[[i,j,str(F(v,factorial(i)*factorial(j)))] for (i,j),v in sorted(coefficients(d).items())],
            balanced_main_coefficients=[str(v) for v in c],
            mean_parameter='t = lambda_minus = lambda_plus = log(1/(2*alpha))',
            derivative_identity=dict(left='2*P(t)+P_prime(t)',power=power,
                multiplier=str(mult),quadratic_coefficients=list(quadratic),discriminant=discriminant),
            uniqueness='exp(2*t)*P(t) strictly decreases for t>0',root_certificate=root,
            alpha_enclosure_ticks=[dec_lo,dec_hi],alpha_tick_denominator=scale,
            alpha_relation='alpha = exp(-t_critical)/2',
            coefficient_absolute_norm=str(F(sum(abs(v) for key,v in coefficients(d).items() if key!=(0,0)),{3:10,5:9,7:16}[d]))))
    assert rows[0]['root_certificate']['quartic_trace'][-1]['snapped_anchor']=='1'
    # This compares two explicitly specified main models, not physical errors.
    additive={3:(183939720585721,183939720585722),
              5:(143924861244075,143924861244076),
              7:(111292275316475,111292275316476)}
    for row in rows:
        a,b=additive[row['d']]
        row['additive_v10_alpha_ticks']=[a,b]
        row['additive_v10_alpha_denominator']=10**15
        row['diagonal_threshold_strictly_larger']=row['alpha_enclosure_ticks'][0]>1000*b
    assert rows[1]['diagonal_threshold_strictly_larger']
    return dict(evidence_class=TAG,rows=rows,
        finite_noncoincident_factor='1 + (u+v)/p',
        finite_coincident_factor='1 + (u+v+u*v)/p for p dividing E',
        mixed_main_definition='coefficient of u^i*v^j in the product of the exact marked local factors',
        polynomial_head_limit='z=E^alpha, H=sqrt(E), t=log(1/(2*alpha)); reciprocal-prime Mertens, no PNT',
        coincidence_bound='number of distinct p>z dividing E is at most 1/alpha, so their reciprocal contribution tends to zero',
        physical_remainder_closed=False,
        guard_scope='LMT-GUARD-16 is only the open uniform physical remainder interface; these roots are not ceilings on other Geodes',
        conclusion='P5 diagonal improves the observed finite degree-five bound but does not improve this balanced marked-CRT head threshold')

if __name__=='__main__':
    import json
    print(json.dumps(derive(),sort_keys=True,indent=2))
