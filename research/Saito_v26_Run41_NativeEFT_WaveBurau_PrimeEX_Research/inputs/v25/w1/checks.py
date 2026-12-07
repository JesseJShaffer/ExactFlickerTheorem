"""Independent historical cross-checks and a constructive instability witness."""
import json
from fractions import Fraction as F
from pathlib import Path
from sympy import Matrix
import native_frame as nf

def quadratic(lags, x):
    lo=hi=0
    for i,a in enumerate(x):
        for j,b in enumerate(x):
            v=a*b; s,t=lags[abs(i-j)]
            lo+=v*(s if v>=0 else t); hi+=v*(t if v>=0 else s)
    return [lo,hi]

def pole_prices():
    """Two-sided boundary prices 2H(1/2) in the original explicit-pole normalization."""
    eps=F(1,4)
    a=F(19,20); mu=F(857453,1000000)
    a4=F(108545004448088962816729671235254725,83076749736557242056487941267521536)
    assert a4*a4>1 and 2*a4**4-4*a4*a4+1>0
    num={
        'K3_1':F(16,3)/(1-eps)**3,
        'K4_Pell_upper_120':F(32,5)*a4**7/(a4*a4-eps)**4,
        'K2_K3_subthreshold':(1-mu)*4*a**3/(a*a-eps)**2+mu*F(16,3)*a**5/(a*a-eps)**3}
    vals={k:nf.interval(v) for k,v in num.items()}
    vals['SECH1_1']=nf.iv.pi/nf.iv.cos(nf.iv.pi/4)
    us=nf.interval(F(11,10))
    vals['USINH_11_10']=nf.iv.pi**2/(2*us*nf.iv.cos(nf.iv.pi/(4*us))**2)
    ticks={k:nf.ticks(v) for k,v in vals.items()}
    assert all(l>0 for l,u in ticks.values())
    return ticks

def controls(data):
    # Restore D=163 and the archived h=log(163)/36. Enumerate all n<=floor(sqrt(163)).
    base=json.loads((Path(__file__).parent/'historical_v13_control.json').read_text())
    h=nf.iv.log(163)/36
    rows=nf.price_rows(h); a=nf.arch_lags(h,rows)
    primes,_=nf.prime_bank(12,h)
    const=-nf.iv.log(nf.iv.pi)-nf.iv.euler-nf.iv.pi/2-3*nf.iv.log(2)
    zero=[nf.Z]*8
    for d in range(15):
        g=rows.get(d,zero)[0]
        r=-sum((sum(((x+y)*z for x,y,z in zip(rows.get(c-d,zero),rows.get(c+d,zero),mom)),nf.Z)
                for c,mom in enumerate(primes)),nf.Z)
        for key,val in [('G',g),('Dplus',const*g+a[d]),('R',r)]:
            lo,hi=nf.ticks(val); s,t=base[key][d]
            assert lo*base['denominator'] <= t*nf.Q and s*nf.Q <= hi*base['denominator'], (key,d)
    # Exact rational checks of #085 and one-sided Mellin collar sign.
    for s,t in [(F(1,4),F(1,7)), (F(1,2),F(3)),(F(3,4),F(9)),(F(5,4),F(0))]:
        u2=((s-1)**2+t*t)/(s*s+t*t)
        assert 1-u2 == (2*s-1)/(s*s+t*t)
        assert (u2<1)==(s>F(1,2))
    assert (F(3,4)-1)/((1-F(3,4))*1) == -1
    assert (F(5,4)-1)/((1-F(3,4))*1) == 1
    f=data['anchors'][1]
    n=16
    # The finite midpoint pencil proposes a vector, then full interval recomputation certifies it.
    def mat(key):return Matrix(n,n,lambda i,j:sum(f[key][abs(i-j)]))
    D,R=mat('D'),mat('R')
    p=next(p for p in f['pencils'] if p['dim']==n)
    assert p['rho'][0]>p['grid']
    shift=F(p['max_signed_R'][1]+1,p['grid'])
    pencil=shift.numerator*D-shift.denominator*R
    # Mixed parity excites both reversal sectors.
    raw=pencil.inv()*D*Matrix([1]+[0]*(n-1))
    bound=max(abs(v) for v in raw)
    x=[int(round(1000000*v/bound)) for v in raw]
    priced_D,priced_R=quadratic(f['D'],x),quadratic(f['R'],x)
    assert priced_R[0]>priced_D[1]>0
    x4=[1,2,2,1];last=data['anchors'][-1]
    negD=quadratic(last['D'],x4);posR=quadratic(last['R'],x4)
    assert negD[1]<0 and negD[0]+posR[0]>0
    return dict(explicit_packet_boundary_prices=pole_prices(),historical_v13_overlap_entries=45,mobius_rational_controls=4,
                rh_guard28_collar_controls=2,
                dimension16_witness=dict(B=60,vector=x,quad_D=priced_D,quad_R=priced_R,
                   quotient_lower=str(F(priced_R[0],priced_D[1])),
                   quotient_upper=str(F(priced_R[1],priced_D[0]))),
                dimension4_witness=dict(B=360360,vector=x4,quad_D=negD,quad_R=posR),
                normalized_matrices_common_denominator=str(nf.Q),
                explicit_pole_K3_unit_boundary_price=str(F(16,3)/(1-F(1,4))**3))
