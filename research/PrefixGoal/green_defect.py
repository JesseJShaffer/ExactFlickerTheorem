"""Exact upper-half-disk controls and certified upper bounds for the three log-integral defects."""
from fractions import Fraction as Q
from math import ceil
import json
from zero_free_sector import log_bounds
from uniform_jensen_disks import pi_lower

def sub(a,b):
    return a[0]-b[0],a[1]-b[1]

def conj(z):
    return z[0],-z[1]

def norm(z):
    return z[0]**2+z[1]**2

def mirror_ratio(a,z):
    return norm(sub(a,conj(z)))/norm(sub(a,z))

def half_disk_chart(z,r):
    d=norm(z)
    return -z[0]/r-r*z[0]/d,-z[1]/r+r*z[1]/d

def controls():
    a=Q(1),Q(1)
    z=Q(-2),Q(1)
    full=mirror_ratio(a,z)
    assert full==Q(13,9)
    # exp(2E) for double conjugate roots plus any number of real roots.
    center=(Q(-4),Q(0))
    assert mirror_ratio(a,center)==1 and full**2==Q(169,81)
    # C(v)=1+i(1+v)/(1-v). The circle mean of a linear-factor log is the
    # log of its larger coefficient magnitude; the denominator mean is zero.
    for roots in ((center,), (z,conj(z)), (center,z,conj(z),z,conj(z))):
        circle_mean_square=base_square=upper_product=Q(1)
        for rho in roots:
            n0=norm(sub(a,rho));n1=norm(sub(conj(a),rho))
            circle_mean_square*=max(n0,n1);base_square*=n0
            if rho[1]>0:upper_product*=mirror_ratio(a,rho)
        assert circle_mean_square/base_square==upper_product

    finite=[]
    for r in (3,4,8,16,64,256):
        g=mirror_ratio(half_disk_chart(a,r),half_disk_chart(z,r))
        assert 1<g<full and (not finite or finite[-1]<g)
        finite.append(g)
    # A pair escaping vertically can carry negligible defect.
    for n in (16,32,64,128):
        q=(Q(-n),Q(n,2))
        assert 1<mirror_ratio(a,q)<1+Q(2,n)
    return dict(upper_zero=['-2','1'],full_exp_2D=str(full),double_zero_exp_2D=str(full**2),
                disk_radii=[3,4,8,16,64,256],disk_exp_2D=[str(x) for x in finite])

def upper(q,t):
    lp=pi_lower()
    l,u=log_bounds(q*t)
    assert l>15 and t>=8_000_000
    assert log_bounds(q*(t+2)/7)[0]>Q(1567,1000)
    # For all t' >= t the two count errors are bounded by 2 log(qt').
    assert Q(1038,10000)+Q(2573,10000)+Q(93675,10000)/15<2
    assert Q(22737,100000)/2+1+Q(1,8*15)<2
    # Stieltjes integral of t^-3 dN_+. Use the explicit main term and both endpoint errors.
    main=(log_bounds(q*t/(2*lp))[1]+Q(1,2))/(4*lp*t**2)
    eps=(4*u+Q(2,3))/t**3
    coarse=3*(u+Q(1,2))/(2*t**2)
    assert 0<main+eps<coarse
    scale=10**35
    return dict(q=q,height=str(t),scale=scale,upper_coarse=ceil(coarse*scale),
                upper_count_main_and_error=ceil((main+eps)*scale))

def main():
    print(json.dumps(dict(controls=controls(),height_bounds=[upper(q,t) for q,t in (
         (1,Q(3*10**12)),(4,Q(25_000_000)),(12,Q(10**8,12)))],
         exact_controls='1.00',literature_and_paper_application='0.98',zero_defect='0.00'),indent=2,sort_keys=True))

if __name__=='__main__':main()
