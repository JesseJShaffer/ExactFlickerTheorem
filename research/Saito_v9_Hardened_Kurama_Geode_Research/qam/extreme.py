"""Explicit fixed-spacing extreme-pair constant and stationary-point enclosure."""
from fractions import Fraction as F
from intervals import S,iv,add,sub,scale,times,inv,exp,ceil

def coefficient(v,origin):
    decay=exp((-v[1]//2,ceil(-v[0],2)))
    quotient=times(scale(sub(iv(1),decay),2),inv(v))
    for _ in range(3):quotient=times(quotient,quotient)
    return scale(times(v,quotient),1/origin)

def run(origin):
    def f(x):return sub(scale(sub(exp(iv(x/2)),iv(1)),7),iv(4*x))
    N=1<<30;lo,hi=N//4,N
    assert f(F(lo,N))[1]<0<f(F(hi,N))[0]
    while hi-lo>1:
        m=(hi+lo)//2;v=f(F(m,N));assert v[0]>0 or v[1]<0
        if v[0]>0:hi=m
        else:lo=m
    val=coefficient((iv(F(lo,N))[0],iv(F(hi,N))[1]),origin)
    sample=coefficient(iv(F(1,3)),origin)
    return dict(evidence_class='asymptotic_zero_pnt_proof',fixed_extremal_basis=True,origin_B7=str(origin),
                maximum_spacing_ticks_over_2pow30=[lo,hi],
                maximum_prefactor_outward_billionths=[val[0]*10**9//S,ceil(val[1]*10**9,S)],
                spacing_one_third_prefactor_outward_billionths=[sample[0]*10**9//S,ceil(sample[1]*10**9,S)])
