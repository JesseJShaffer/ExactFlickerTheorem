"""Independent integer and rational spot checks for displayed irrational quantities."""
from fractions import Fraction as F
from math import isqrt
from prices import log_interval,SCALE
def series(a,b):
    z=F(a-b,a+b);assert 0<=z<=F(1,3)
    n=48;v=sum((2*z**(2*i+1)/(2*i+1) for i in range(n)),F())
    return v,v+2*z**(2*n+1)/((2*n+1)*(1-z*z))
def audit():
    lo2,hi2=series(2,1)
    for a,b in ((1,1),(2,1),(3,1),(97,1),(128,1),(1024,1),(32768**2+1,32768**2),(32768*32770,32768**2),(1073741823,32768)):
        k=0
        while 2**(k+1)*b<=a:k+=1
        lo,hi=series(a,b<<k)
        l,h=log_interval(a,b)
        assert F(l,SCALE)<=lo+k*lo2<=hi+k*hi2<=F(h,SCALE)
    for n in (8,32,66,86,140):
        s=1<<n;t=isqrt(2*s*s)
        assert t*t<2*s*s<(t+1)**2
        u,v=1,1
        while v<s*4:
            assert abs(u*u-2*v*v)==1
            u,v=u+2*v,u+v
        # Consecutive Pell convergents lie on opposite sides of sqrt(2).
        a,b=u+2*v,u+v
        assert (a*a-2*b*b)*(u*u-2*v*v)==-1
        assert F(t,s)<min(F(a,b),F(u,v))<=max(F(a,b),F(u,v))<F(t+1,s)
    for n in (32,128,256,1024,8192,32768):
        assert isqrt(n*n-1)==n-1 and isqrt(n*n)==isqrt(n*(n+2))==n and isqrt(n*(n+2)+1)==n+1
if __name__=='__main__':audit()
