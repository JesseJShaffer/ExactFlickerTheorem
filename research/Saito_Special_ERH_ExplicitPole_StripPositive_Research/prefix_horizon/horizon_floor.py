"""Independent floor of both all-split K2 ceilings by Euler transformation of eta.

For the jth initial finite difference A_j(z) of n**(-z), the Laplace
integral is int_0^inf u**(z-1) exp(-u)(1-exp(-u))**j du / Gamma(z).
Summing A_j(z)/2**(j+1) gives eta(z) by a geometric series. Write
z=x+iy with x>=1, |y|<=1/10. The gamma product yields

  Gamma(x)/|Gamma(x+iy)| = prod_{k>=0}(1+y²/(x+k)²)**(1/2)
                          <= exp(y² * (x**(-2)+1/x)/2) < 2.

Thus |A_j(z)|<2 uniformly. Cauchy's coefficient inequality on the
disk centered at s with radius 1/10 bounds the kth omitted Taylor
coefficient after N terms by 2*10**k/2**N. All finite differences below
are outward intervals. For each boundary the independent envelope uses
W = -(log zeta)' + a(log zeta)'', evaluated using zeta=eta/(1-2**(1-s)).
The shared monotonicity argument for optimizing the envelope in a is
recorded separately in HYBRID_AND_HORIZON.md.
"""
import argparse,json
from fractions import Fraction as F
from pathlib import Path
from mpmath.ctx_iv import MPIntervalContext
iv=MPIntervalContext();iv.dps=110
N=152
def num(a):
    a=F(a)
    return iv.mpf(a.numerator)/a.denominator
def end(x,i):
    sg,m,e,_=x._mpi_[i]
    return (-1 if sg else 1)*F(m)*F(2)**e
def ticks(v,n):
    a,b=end(v,0)*n,end(v,1)*n
    return [a.numerator//a.denominator,-((-b.numerator)//b.denominator)]
def symmetric(r):return iv.mpf([-1,1])*r
def eta_jet(s):
    """Scaled derivatives through order 2 with a uniform complex-disk tail bound."""
    lo,hi=end(s,0),end(s,1)
    assert 1<=lo-F(1,10) and hi<=2
    jet=[[],[],[]]
    for j in range(1,N+1):
        log=iv.ln(j)
        base=iv.exp(-s*log)
        for k,coeff in enumerate((1,-log,log**2/2)):
            jet[k].append(base*coeff)
    result=[]
    for k,row in enumerate(jet):
        total=num(0);scale=2
        while row:
            total+=row[0]/scale
            row=[a-b for a,b in zip(row,row[1:])]
            scale*=2
        # For |z-s|<=1/10 the gamma product bounds
        # |Delta^j n^(-z)| at n=1 by exp(Im(z)^2) < 2.
        # Cauchy's inequality bounds the kth Taylor coefficient of the tail.
        result.append(total+symmetric(num(F(2*10**k,2**N))))
    return result
def psi(s):
    """Shift to s+128, with the first omitted Bernoulli term enclosing each remainder."""
    x=s+128
    p=iv.ln(x)-1/(2*x)
    t=1/x+1/(2*x*x)
    coeff=list(map(F,('1/6','-1/30','1/42','-1/30','5/66','-691/2730','7/6','-3617/510','43867/798')))
    for k,b in enumerate(coeff[:-1],1):
        z=num(b)/x**(2*k)
        p-=z/(2*k);t+=z/x
    rem=num(coeff[-1])/x**18
    p+=iv.mpf([-1,0])*rem/18;t+=iv.mpf([0,1])*rem/x
    for i in range(128):
        h=1/(s+i);p-=h;t+=h*h
    return p,t
def at(a,name):
    s=a+num(F(1,2))
    y0,y1,y2=eta_jet(s)
    log2=iv.ln(2)
    q=iv.exp((1-s)*log2)
    # log zeta = log eta - log(1-2^(1-s)).
    mean=-(y1/y0-q*log2/(1-q))
    var=2*y2/y0-(y1/y0)**2+q*log2**2/(1-q)+(q*log2/(1-q))**2
    assert mean.a>0 and var.a>0
    p,t=psi(s)
    arch=1/(s-1)+1/s-iv.ln(2*iv.pi)+p+a*(1/(s-1)**2+1/s**2-t)
    logd=2*(4/a-arch+2*(mean+a*var))
    d=iv.exp(logd)
    lo,hi=end(d,0),end(d,1)
    floor=lo.numerator//lo.denominator
    assert floor<=lo<=hi<floor+1
    return {'boundary':name,'log_ceiling_1e34':ticks(logd,10**34),
            'ceiling_1e8':ticks(d,10**8),'floor':floor}
def run():
    return {'evidence_class':'CERTIFIED_FINITE','eta_terms':N,'series_disk_radius':'1/10',
            'rows':[at(iv.sqrt(num(F(1,2))),'1/sqrt(2)'),at(num(F(7072,10000)),'7072/10000')]}
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    p=Path(__file__).with_name('horizon_floor.json')
    content=(json.dumps(run(),sort_keys=True,separators=(',',':'))+'\n').encode()
    if args.write:p.write_bytes(content)
    else:assert p.read_bytes()==content
