"""Exact Book I and III rational brackets, including the original fixed-point receiver."""
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent
D=1451
Q=1<<56
T=4096
CONDUCTORS=(1007,1187,1307,1451,1619,1723)


def trial_primes(maximum):
    sieve=bytearray(maximum+1)
    for p in range(2,isqrt(maximum)+1):
        if not sieve[p]:
            sieve[p*p::p]=b'\1'*((maximum-p*p)//p+1)
    return tuple(p for p in range(2,maximum+1) if not sieve[p])


def stratified():
    lower,upper=D**2,D**3
    primes=trial_primes(isqrt(upper))
    sample=[]
    for i in range(1000):
        lo=lower+1+(upper-lower)*i//1000
        hi=lower+(upper-lower)*(i+1)//1000
        n=(lo+hi)//2
        n+=1-n%2
        while n<=hi:
            if all(n%p for p in primes if p*p<=n):
                break
            n+=2
        assert lo<=n<=hi and all(n%p for p in primes if p*p<=n)
        sample.append(n)
    assert len(set(sample))==1000
    return sample


def inverse_table():
    return tuple((isqrt(Q*Q*T//(T+i)), isqrt(Q*Q*T//(2*(T+i)))) for i in range(T))


def taylor(n,table):
    k=n.bit_length()-1
    base=1<<k
    idx=(n-base)*T//base
    anchor=base*(T+idx)
    t=F(n*T-anchor,anchor)
    assert 0<=t<F(1,T)
    initial=table[idx][k%2]
    scale=1<<(k//2)
    # Binomial terms decrease. Degree four is an upper and degree five a lower.
    upper=1-t/2+3*t**2/8-5*t**3/16+35*t**4/128
    lower=upper-63*t**5/256
    pair=(initial*lower/(Q*scale),(initial+1)*upper/(Q*scale))
    ft=t.numerator*Q//t.denominator
    f2=ft*ft//Q;f3=f2*ft//Q;f4=f3*ft//Q
    corr=Q-ft//2+3*f2//8-5*f3//16+35*f4//128
    center=F(initial*corr//Q,Q*scale)
    # Outward allowance is verified directly by squaring for every sampled input.
    e=F(8,Q*scale)
    assert (center-e)**2*n<=1<=(center+e)**2*n
    assert pair[0]**2*n<=1<=pair[1]**2*n
    return pair,center,e


def bits(width):
    if not width:
        return 'exact'
    u=width.numerator;d=width.denominator
    b=d.bit_length()-u.bit_length()
    if (u<<max(b,0))>(d<<max(-b,0)):
        b-=1
    return b


def square(n,table):
    a=isqrt(n);u=n-a*a
    x=F(a)
    for _ in range(3):
        x=(x+F(n)/x)/2
    y=F(n)/x
    assert y*y<=n<=x*x and ((y*y==n)==(u==0))
    yinv,xinv=1/x,1/y
    t,center,e=taylor(n,table)
    assert max(t[0],yinv)<=min(t[1],xinv)
    assert max(center-e,yinv)<=min(center+e,xinv)
    x1=F(2*a*a+u,2*a)
    assert x1-F(n)/x1==F(u*u,2*a*(2*a*a+u))<=F(1,a)
    return dict(n=n,seed=a,root=[str(y),str(x)],reciprocal=[str(yinv),str(xinv)],
                width=str(x-y),guaranteed_root_bits=bits(x-y),guaranteed_recip_bits=bits(xinv-yinv),
                taylor_reciprocal=[str(v) for v in t],bank_fixed_center=str(center),bank_allowance=str(e))


def floor_cube(x):
    lo=0;hi=1
    while hi**3<=x:
        hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**3<=x:lo=mid
        else:hi=mid
    return lo


def cube(M):
    m=floor_cube(M);d1=M-m**3;d2=(m+1)**3-M
    t=d1/(d1+d2)
    r=m+(m+1)*d1/((m+1)*d1+m*d2)
    assert r==m+(m+1)*t/(m+t)
    err=(r**3-M)
    assert err*(m+t)**3==t*(1-t)*(m**3*(2*t-1)+(3*m*m+3*m+1)*t*t)
    assert abs(err)<=2
    h=r*(r**3+2*M)/(2*r**3+M)
    residual=h**3-M
    assert residual==err**3*(r**3+M)/(2*r**3+M)**3
    lo=max(F(m),h-max(F(0),residual)/(3*m*m))
    hi=min(F(m+1),h-min(F(0),residual)/(3*m*m))
    assert lo**3<=M<=hi**3 and hi-lo<=F(128,81*m**8)
    assert lo.numerator//lo.denominator==hi.numerator//hi.denominator==m
    return dict(M=str(M),floor=m,bookIII=str(r),halley=str(h),interval=[str(lo),str(hi)],width=str(hi-lo),accuracy_bits=bits(hi-lo))


def main():
    sample=stratified();table=inverse_table()
    rows=[square(n,table) for n in [D*D,*sample,D**3]]
    cubes=[{'family':'dyadic_U_over_2','N':n,**cube(F(n*n+2*n,2))} for n in [1<<k for k in range(5,16)]]
    for d in CONDUCTORS:
        cubes.append({'family':'conductor_cube','D':d,**cube(F(d**3))})
        cubes.append({'family':'conductor_cube_over_2','D':d,**cube(F(d**3,2))})
    out={'evidence_class':'CERTIFIED_FINITE','D':D,'sample_rule':'Pven prime at or after stratum midpoint; ascending 1000 equal-address strata',
         'taylor_knots':len(table),'scale_bits':56,'updates':3,'overlap_rows':len(rows),'square_rows':rows,'cube_rows':cubes}
    (HERE/'receipt.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
