"""New symbolic spectral criteria; no substitution of archive receipts for new lag data."""
from fractions import Fraction as F
from math import comb

def rat(x):return {'num':x.numerator,'den':x.denominator}
def poly_add(a,b):
    c=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=x
    return c

def poly_scale(a,c):return [x*c for x in a]
def shift_power(a,l,h):
    # p(l+(h-l)t), exact power coefficients.
    b=[F(0)]*len(a)
    for j,v in enumerate(a):
        for k in range(j+1):b[k]+=v*comb(j,k)*l**(j-k)*(h-l)**k
    return b

def bern(a):
    n=len(a)-1
    return [sum(a[k]*F(comb(i,k),comb(n,k)) for k in range(i+1)) for i in range(n+1)]

def symbol(lags):
    T0=[F(1)];T1=[F(0),F(1)];a=[lags[0]]
    for k in range(1,len(lags)):
        a=poly_add(a,poly_scale(T1,2*lags[k]));T0,T1=T1,poly_add([F(0)]+poly_scale(T1,2),poly_scale(T0,-1))
    return a

def boole():
    # Boole weights integrate monomials 0..5 exactly on [0,4].
    w=(7,32,12,32,7)
    moment=[F(4**(k+1),k+1)-F(2,45)*sum(w[i]*i**k for i in range(5)) for k in range(7)]
    assert moment[:6]==[0]*6 and moment[6]/720==F(-8,945)
    # Peano kernel (10800 times K) on t=1+u, u in [0,1].
    # Construct from the defining truncated power, not merely an asserted formula.
    a=poly_scale(shift_power([F(4**(6-j)*comb(6,j)*(-1)**j,720) for j in range(7)],F(1),F(2)),10800)
    for i in range(2,5):
        b=[F(comb(5,j)*(i-1)**(5-j)*(-1)**j,120) for j in range(6)]
        a=poly_add(a,poly_scale(b,-F(2*w[i]*10800,45)))
    assert a==[-13,-50,-55,20,85,-66,15]
    middle=bern(a);assert all(x<0 for x in middle)
    # On [0,1], K=t^5(15t-28)/10800; symmetry supplies [2,4].
    endpoint=F(15,7)-F(28,6);mid=sum(a[k]/(k+1) for k in range(7))
    integral=2*(endpoint+mid)/10800;assert integral==F(-8,945)
    return {'polynomial_exact_degrees':[0,1,2,3,4,5],'degree6_error':rat(moment[6]),'middle_power_coefficients':[rat(x) for x in a],'middle_bernstein_coefficients':[rat(x) for x in middle],'peano_integral':rat(integral),'composite_remainder_constant':rat(F(2,945)),'cauchy_radius_half_factor':46080,'scope':'Exact Peano polynomial checks plus analytic Taylor-integral proof in report. Split at all spline knots before using analytic Cauchy bounds.'}

def run(archive):
    # Demonstration of stronger certified receiver on signed lag vector.
    lags=[F(13,16),F(-1,2),F(1,4)];p=symbol(lags);assert p==[F(5,16),-1,1]
    # f(c)=(c-1/2)^2+1/16; exact subdivision at stationary point.
    bounds=[min(bern(shift_power(p,l,h))) for l,h in [(F(-1),F(1,2)),(F(1,2),F(1))]]
    g=lags[0]-2*sum(abs(z) for z in lags[1:]);floor=min(bounds);assert g<0<floor==F(1,16)
    # Block Schur scalar recurrence on a model tridiagonal, no dense inversion.
    a=F(3);b=F(1);target=F(1,2);m=a-target;ms=[m]
    for _ in range(80):m=a-target-b*b/m;assert m>0;ms.append(m)
    # The supplied Run47 receipt supplies only final certified margins/tails, not lag intervals.
    Bset={12,60,720,2520,27720,360360,720720,1441440};historical=[]
    for c in archive['results']['track_47_r1_all10B_mesh172_204_and_pole_tail']['cells_60']:
        if c['B'] in Bset and c['n']==81 and c['generator'] in ('cubicBSpline','fejerTent'):
            margin=F(c['certified_margin']['num'],c['certified_margin']['den']);tail=F(c['arch_tail_used_ticks_1e18'],10**18)
            historical.append({'B':c['B'],'generator':c['generator'],'archived_margin_after_tail':rat(margin),'archived_tail':rat(tail),'archived_tail_vs_certified_prefix_floor_upper':rat(tail/(margin+tail))})
    assert len(historical)==16
    return {'boole':boole(),'symbol_receiver_demo':{'lags':[rat(x) for x in lags],'gershgorin':rat(g),'bernstein_symbol_floor':rat(floor),'scope':'synthetic exact signed Toeplitz example, NOT physical Weil'},'schur_model_min_pivot':rat(min(ms)),'historical_n81_cells':historical,'physical_lag_interval_data_available':False,'new_physical_weil_ladder_executed':False,'uniform_all_B_symbolic_closure':False,'reason':'Companion contains final spectral receipts but no raw lag enclosures or full numerical raster evaluator. No new physical Gershgorin/Schur margin inferred from certified PD receipts.'}
