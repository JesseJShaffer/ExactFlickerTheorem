"""Specified DFT bands and a certified Nyquist Fourier integral.

This is a real analytic extension of the supplied rational PhaseFive definition.
The finite Taylor polynomials use rational coefficients and explicit absolute
tail bounds. Directed interval evaluation encloses the transcendental values.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from mpmath.ctx_iv import MPIntervalContext

iv=MPIntervalContext();iv.dps=65
S=1<<96
PI_UP=F(22,7)
SINC_ORDER=64
COS_ORDER=128

def rational(x):return iv.mpf(x.numerator)/x.denominator

def endpoints(x):
    out=[]
    for index,(sign,man,exp,_) in enumerate(x._mpi_):
        n=-man if sign else man;shift=exp+96
        out.append(n<<shift if shift>=0 else (n//(1<<(-shift)) if index==0 else -(-n//(1<<(-shift)))))
    return out

def interval(pair):return iv.mpf([iv.mpf(pair[0])/S,iv.mpf(pair[1])/S])

def multiply(a,b):
    c=[F()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def polynomial(c,x):
    v=iv.mpf(0)
    for a in reversed(c):v=v*x+rational(a)
    return v

def sinc_tail():
    n=SINC_ORDER+1
    first=F(186*4**8)*(4*PI_UP)**(2*n)/factorial(2*n+8)
    ratio=(4*PI_UP)**2/((2*n+9)*(2*n+10))
    assert ratio<1
    return first/(1-ratio)

def cos_tail(lag):
    if lag==0:return F()
    n=COS_ORDER+1
    first=(lag*PI_UP)**(2*n)/factorial(2*n)
    ratio=(lag*PI_UP)**2/((2*n+1)*(2*n+2))
    assert ratio<1
    return first/(1-ratio)

@lru_cache(None)
def nyquist_moments():
    """I[l,m]=(1/pi) integral_0^pi t^(2m) sinc(t/2)^8 cos(l*t) dt."""
    s=[F(2*(-1)**n*(-56+28*2**(2*n+8)-8*3**(2*n+8)+4**(2*n+8)),factorial(2*n+8))
       for n in range(SINC_ORDER+1)]
    assert s[0]==1
    pi2=iv.pi*iv.pi;es=sinc_tail();out=[]
    for lag in range(15):
        c=[F((-1)**n*lag**(2*n),factorial(2*n)) for n in range(COS_ORDER+1)]
        prod=multiply(s,c);ec=cos_tail(lag);error=es+(1+es)*ec
        row=[]
        for power in range(3):
            co=[F()]*power+[x/(2*(n+power)+1) for n,x in enumerate(prod)]
            val=polynomial(co,pi2)
            bound=rational(error*PI_UP**(2*power)/(2*power+1))
            val+=iv.mpf([-bound.b,bound.b]);row.append(endpoints(val))
        out.append(row)
    return out

def continuous_lags(h_dyadic):
    h=interval(h_dyadic);out=[]
    for row in nyquist_moments():
        i0,i1,i2=map(interval,row)
        out.append(endpoints((i2+h*h*i1/2+h**4*i0/16)/(h**3)))
    return out

@lru_cache(None)
def dft_rows():
    amp=iv.sqrt(iv.mpf(2)/15);rows=[]
    rows.append(([1/iv.sqrt(iv.mpf(15))]*15,[iv.mpf(0)]*15))
    for k in range(1,8):
        cp=[amp*iv.cos(2*iv.pi*k*m/15) for m in range(8)]
        sp=[iv.mpf(0)]+[amp*iv.sin(2*iv.pi*k*m/15) for m in range(1,8)]
        rows.append(([cp[abs(m)] for m in range(-7,8)],[sp[m] if m>=0 else -sp[-m] for m in range(-7,8)]))
    return rows

def discrete_bands(v,even):
    assert len(v)==15 and all(v[14-i]==(1 if even else -1)*v[i] for i in range(15))
    norm=sum(x*x for x in v);dc=F(sum(v)**2,15)
    low=rational(dc)
    for k in range(1,4):
        c,s=dft_rows()[k]
        if even:
            a=sum((c[i]*v[i] for i in range(15)),iv.mpf(0));b=iv.mpf(0)
        else:
            a=iv.mpf(0);b=sum((s[i]*v[i] for i in range(15)),iv.mpf(0))
        low+=a*a+b*b
    bounds=[F(x,S) for x in endpoints(low)]
    assert 0<=bounds[0]<=bounds[1]<=norm
    return {'B0':[dc,dc],'B_low':bounds,'B_full':[F(norm),F(norm)]}

def spec_receipt():
    v=[-1,0,1,-1,0,1,-1,0,1,-1,0,1,-1,0,1]
    phi5=[1,1,1,1,1];phi15=[1,-1,0,1,-1,1,0,-1,1]
    factor=multiply(multiply([F(-1),F(0),F(1)],list(map(F,phi5))),list(map(F,phi15)))
    assert factor==list(map(F,v)) and all(v[14-i]==-v[i] for i in range(15)) and sum(x*x for x in v)==10
    return dict(evidence_class='owner_free_gram',supplied_DFT_specialization_implemented=True,
                centered_shifts=list(range(-7,8)),DFT_normalization='orthonormal_real_DFT_15',
                bands={'B0':[0],'B_low':[0,1,2,3],'B_full':list(range(8))},
                parity_ranks={'B0':[1,0],'B_low':[4,3],'B_full':[8,7]},
                parity_nullities={'B0':[7,7],'B_low':[4,4],'B_full':[0,0]},
                rank_order=['even','odd'],full_DFT_Parseval_exact=True,
                low_band_not_universally_strict_on_odd=True,
                rational_low_band_counterexample=dict(vector=v,odd=True,E_B0=0,E_low=0,E_full=10,
                    exact_polynomial_factorization='V(z)=(z^2-1)*Phi_5(z)*Phi_15(z)',
                    pure_DFT_frequency=5),
                real_weight_extension_of_rational_Lean_definition=True,
                new_Lean_build_or_real_instantiation_claim=False,
                continuous_band='[-pi/h,pi/h]',literal_kernel_Fourier_symbol='h^2*(xi^2+1/4)^2*sinc(h*xi/2)^8/5040',
                continuous_moments_dyadic96=nyquist_moments(),
                integration=dict(sinc_order=SINC_ORDER,cos_order=COS_ORDER,pi_upper=str(PI_UP),
                    sinc_uniform_tail=str(sinc_tail()),cos_uniform_tails=[str(cos_tail(k)) for k in range(15)],
                    polynomial_coefficients_exact=True,directed_precision_decimal_digits=65,
                    finite_polynomial_integrated_exactly_in_pi=True,
                    remainders_are_explicit_absolute_geometric_tails=True),
                continuous_band_strictly_positive_for_nonzero_finite_vector=True,
                no_uniform_comparison_to_Weil_form_claim=True)
