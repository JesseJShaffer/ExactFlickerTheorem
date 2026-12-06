"""Directed archimedean terms for quadratic and totally complex quartic fields."""
from fractions import Fraction as F
from functools import lru_cache
from mpmath import iv

iv.dps=38
def number(x):
    if hasattr(x,'_mpi_'): return x
    if isinstance(x,F):return iv.mpf(x.numerator)/x.denominator
    return iv.mpf(x)
def span(x,y):return iv.mpf([number(x).a,number(y).b])
def exact_end(x,i):
    sg,m,e,_=x._mpi_[i]
    return (-1 if sg else 1)*F(m)*(F(2)**e)
def box(x,scale=10**15):
    x=number(x)
    a,b=(exact_end(x,i)*scale for i in (0,1))
    return [a.numerator//a.denominator,-((-b.numerator)//b.denominator)]

# B_2 through B_18. For positive real x the signed remainder in either
# expansion is bounded by the first unused term (Euler summation / Binet).
BERN=tuple(map(F,('1/6','-1/30','1/42','-1/30','5/66','-691/2730','7/6','-3617/510','43867/798')))
@lru_cache(maxsize=40000)
def special(s):
    s=number(s);u=s+12
    psi=iv.ln(u)-1/(2*u);tri=1/u+1/(2*u**2)
    for k,b in enumerate(BERN[:-1],1):
        term=number(b)/u**(2*k)
        psi-=term/(2*k);tri+=term/u
    k=len(BERN);rem=number(BERN[-1])/u**(2*k)
    psi+=span(-rem/(2*k),0);tri+=span(0,rem/u)
    for j in range(12):
        inv=1/(s+j)
        psi-=inv;tri+=inv*inv
    return psi,tri
@lru_cache(maxsize=100)
def constant(D):
    if isinstance(D,tuple):
        return iv.ln(number(D[0])*D[1]/(4*iv.pi**2)),2
    return iv.ln(number(D)/(4*iv.pi**2))/2,1
def arch_poles(D,sigma):
    s=number(sigma);l,r=[exact_end(s,i) for i in (0,1)]
    pl,tl=special(l);pr,tr=special(r)
    psi=span(pl,pr);tri=span(tr,tl)
    c,g=constant(D);j=1/(s-1);k=1/s
    a1=j+k+c+g*psi
    return a1,a1+(s-number(F(1,2)))*(j*j+k*k-g*tri)
@lru_cache(maxsize=4096)
def verify_special(s,M=192):
    """Independent absolutely convergent psi difference / decreasing integral tails."""
    z=number(s);p=-iv.euler;v=iv.mpf(0)
    for j in range(M):
        p+=1/number(1+j)-1/(z+j);v+=1/(z+j)**2
    p+=iv.ln((M+z)/(M+1))+span(0,(z-1)/((M+1)*(M+z)))
    v+=1/(M+z)+span(0,1/(M+z)**2)
    a,b=special(s)
    assert a in p and b in v

def log_rational(x):
    """Rational atanh series with a geometric bound; dyadic range reduction."""
    def core(v):
        t=(v-1)/(v+1);power=t;s=F(0)
        for k in range(52):
            s+=2*power/(2*k+1);power*=t*t
        return s,s+2*power/((105)*(1-t*t))
    x=F(x);k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<F(2)**k:k-=1
    a,b=core(x/(F(2)**k));c,d=core(F(2))
    return (a+k*c,b+k*d) if k>=0 else (a+k*d,b+k*c)
def verify_constant(d):
    def atan_inverse(n):
        p=F(1,n);s=F(0)
        for k in range(32):
            s+=p/(2*k+1);p=-p/(n*n)
        return s,s+p/65
    l,u=atan_inverse(5);L,U=atan_inverse(239)
    pi_low,pi_high=16*l-4*U,16*u-4*L
    scale=10**42
    pi_low=F(pi_low.numerator*scale//pi_low.denominator,scale);pi_high=F(-((-pi_high.numerator*scale)//pi_high.denominator),scale)
    lower,upper=log_rational(F(d)/(4*pi_high**2))[0]/2,log_rational(F(d)/(4*pi_low**2))[1]/2
    v=constant(d)[0];assert exact_end(v,0)<=upper and exact_end(v,1)>=lower
    assert upper-lower<F(1,10**30)
