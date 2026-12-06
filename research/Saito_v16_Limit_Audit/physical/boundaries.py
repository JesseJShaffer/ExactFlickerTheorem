"""Deliberate counterfactuals for precision, cube thresholds, and a new wheel."""
import json,sys
from fractions import Fraction as F
from math import sqrt,isqrt,gcd
from pathlib import Path

def count_general_wheel(n,w,d=1):
    if min(n,w,d)<1:raise ValueError('Positive integer arguments required.')
    if gcd(d,w)>1:return 0
    rem=w;ds=[(1,1)];k=2
    while k*k<=rem:
        if rem%k==0:
            ds.extend([(t*k,-a) for t,a in ds])
            while rem%k==0:rem//=k
        k+=1
    if rem>1:ds.extend([(t*rem,-a) for t,a in ds])
    return sum(sign*((n*(n+2))//(f*d)-n*n//(f*d))for f,sign in ds)
def sqrt_newton(x):
    t=1<<((x.bit_length()+1)//2)
    while True:
        s=(t+x//t)//2
        if s>=t:return t
        t=s
def main(root,dest):
    sys.path.insert(0,str(root/'gears'))
    from common import count as archived
    wheels=[]
    for w in (2,6,30,210,2310,30030,17,34,17*17*2,19*23):
        n=128;changed=0
        for d in range(1,2*n+1):
            explicit=sum(gcd(m,w)==1 and m%d==0 for m in range(n*n+1,n*(n+2)+1))
            assert count_general_wheel(n,w,d)==explicit
            changed+=archived(n,w,d)!=explicit
        wheels.append(dict(W=w,archived=archived(n,w),direct=count_general_wheel(n,w),changed_rows_among_256=changed))
    s=[]
    for bits in (8,32,53,66,86,140,256):
        scale=1<<bits
        x=2*scale*scale;u=sqrt_newton(x)
        assert u*u<x<(u+1)**2 and u==isqrt(x)
        a,b=1,1
        while b<4*scale:a,b=a+2*b,a+b
        c,d=a+2*b,a+b
        assert (a*a-2*b*b)*(c*c-2*d*d)==-1
        assert all(F(u,scale)<z<F(u+1,scale)for z in (F(a,b),F(c,d)))
        s.append(dict(bits=bits,binary64_floor_minus_exact=int(sqrt(2)*scale)-u))
    n=2**27
    assert isqrt(n*n-1)==n-1 and int(sqrt(n*n-1))==n
    r=103;L=1045**2;U=1045*1047;assert L<r**3<=U
    dest.write_text(json.dumps({'wheel':wheels,'sqrt2':s,'binary64_endpoint_example':{'n':n,'radicand':n*n-1,'correct_isqrt':n-1,'binary64_floor':n},'cube_boundary':[L,r**3,U]},indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
