"""Directed Euler–Maclaurin jets for the model conductor thresholds."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,comb,prod
from pathlib import Path
import argparse,json
from mpmath.ctx_iv import MPIntervalContext
from sympy import bernoulli

iv=MPIntervalContext();iv.dps=75
def I(v):
    if hasattr(v,'_mpi_'):return v
    q=F(v);return iv.mpf(q.numerator)/q.denominator
def pm(v):return iv.mpf([-1,1])*v
def endpoint(v,i):
    s,m,e,_=v._mpi_[i];return F((-1 if s else 1)*m)*F(2)**e
def ticks(v,K=10**15):
    q=endpoint(v,0)*K;r=endpoint(v,1)*K
    return [q.__floor__(),r.__ceil__()]
B=[F(bernoulli(2*k)) for k in range(1,19)]
def conv(a,b):return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]
@lru_cache(None)
def log(n):return iv.ln(n)
def logZ(s,j):
    """Returns signed moments sum Λ(n)log(n)^k n^-s for k=0..j."""
    n=48;M=16;d=j+2
    out=[I(0)]*d
    for h in range(1,n):
        v=iv.exp(-s*log(h));r=I(1)
        for k in range(d):
            out[k]+=v*r;r*=-log(h)/(k+1)
    ex=[iv.exp(-s*log(n))*(-log(n))**k/factorial(k) for k in range(d)]
    integ=conv(ex,[(-1)**k/(s-1)**(k+1) for k in range(d)])
    out=[h+n*j+e/2 for h,j,e in zip(out,integ,ex)]
    rise=[I(1)]+[I(0)]*(d-1)
    for k in range(1,2*M+1):
        rise=[r*(s+k-1)+(rise[i-1] if i else 0) for i,r in enumerate(rise)]
        if k%2:
            corr=conv(rise,ex);coef=I(B[(k-1)//2])/(factorial(k+1)*n**k)
            out=[v+coef*w for v,w in zip(out,corr)]
    err=conv(rise,conv([abs(x)for x in ex],[1/(s+2*M-1)**(k+1) for k in range(d)]))
    fac=I(abs(B[M-1]))/(factorial(2*M)*n**(2*M-1))
    zz=[v+pm(t*fac) for v,t in zip(out,err)]
    rat=[]
    for k in range(j+1):
        rat.append((-(k+1)*zz[k+1]-sum(rat[i]*zz[k-i] for i in range(k)))/zz[0])
    return [(-1)**k*factorial(k)*v for k,v in enumerate(rat)]

def polygamma(s,d):
    # Differentiate Binet's integral for psi. Truncation after r Bernoulli terms
    # has magnitude at most the first omitted term, also after differentiation.
    n=64;x=s+n
    p=iv.ln(x) if d==0 else (-1)**(d-1)*factorial(d-1)/x**d
    p-=(-1)**d*factorial(d)/(2*x**(1+d))
    for k,b in enumerate(B[:14],1):
        p-=I(b)*(-1)**d*prod(range(2*k,2*k+d))/(2*k*x**(2*k+d))
    k=15
    p+=pm(I(abs(B[k-1]))*prod(range(2*k,2*k+d))/(2*k*x**(2*k+d)))
    return p-sum((-1)**d*factorial(d)/(s+i)**(d+1) for i in range(n))

def poly(a,m):
    cs={1:[1],2:[1,1],3:[1,1,F(1,3)],4:[1,1,F(2,5),F(1,15)]}[m]
    T={1:1,2:2,3:F(8,3),4:F(16,5)}[m]
    s=a+I('1/2');H=I(T)/a;pole=2*I(T)*a**(2*m-1)/(a*a-I('1/4'))**m
    mono=logZ(s,m-1)
    S=sum(I(c)*a**j*v for j,(c,v) in enumerate(zip(cs,mono)))
    A=sum(I(c)*(-a)**j*polygamma(s,j) for j,c in enumerate(cs))
    return H,pole,A,S

def boxrows(name,H,pole,A,S):
    out={}
    for model,mult in [('average_split',1),('all_split',2)]:
        v=mult*S-pole-A+iv.ln(2*iv.pi)
        out[model]={}
        for role,count in [('central',1),('pair',2)]:
            q=2*(count*H+v);d=iv.exp(q);lo,hi=ticks(d,1)
            assert hi==lo+1,(name,model,role,ticks(d),d)
            out[model][role]=dict(integer_floor=lo,log_D_times_1e15=ticks(q))
    return {'family':name,**out}

def main():
    half=I('1/2');a2=iv.sqrt(half);a4=iv.sqrt(1+a2)
    rows=[boxrows(name,*poly(a,m))for name,a,m in [('K2',a2,2),('K3',I(1),3),('K4',a4,4)]]
    A=2*iv.catalan-iv.euler-1-2*iv.ln(2);supply=I(0)
    for j in range(47):supply+=2*logZ(I(2*j+1)+half,1)[1]
    # For s>=8, sum_n>=2 (ln n)^2/n^s <= 4 * 2^-s (first term + integral).
    supply+=iv.mpf([0,1])*16*iv.exp(-(I(95)+half)*iv.ln(2))
    rows.append(boxrows('USINH',iv.pi**2/4,iv.pi**2,A,supply))
    residual=-2*iv.euler
    for j in range(1,65):residual+=2*(-1)**j*logZ(I(1+j),0)[0]
    residual+=pm(I(16)/2**66)
    for name,H,A,res in [('K1_limit',I(2),-iv.euler,-iv.euler-1),
                         ('SECH1_limit',iv.pi,-iv.euler-iv.ln(2),residual)]:
        r=boxrows(name,H,I(0),A,res);r['all_split']={'pair':'diverges','central':'diverges'}
        rows.append(r)
    mixtures=[]
    for q in json.loads(Path(__file__).with_name('mixing.json').read_text())['mixing']:
        a=I(q['a']);mu=I(F(q['mu_lower_ticks'],10**6))
        data=[(1-mu)*v+mu*w for v,w in zip(poly(a,2),poly(a,3))]
        mixtures.append(boxrows(q['a'],*data))
    assert rows[0]['all_split']['pair']['integer_floor']==564643855407881813776498
    return dict(evidence_class='CERTIFIED_FINITE',scope='boundary rays and sampled sharp admissible mixtures; infinite arithmetic models',families=rows,mixtures=mixtures)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path,nargs='?',default=Path(__file__).with_name('ceilings.json'))
    args=p.parse_args();args.output.write_text(json.dumps(main(),sort_keys=True,indent=2)+'\n')
