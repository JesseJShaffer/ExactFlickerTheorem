"""Rational physical theta packet and critical/boundary margins. Use python3 -B."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import json
from math import comb, factorial, gcd, isqrt, lcm
from pathlib import Path

HERE=Path(__file__).resolve().parent
B=1<<720
PANELS=1024
ORDER=64
K=72
FAMS=('xi','chi4','chi12')
CONDUCTORS=(1,4,12)
# Include only the physical source head through the first missing cube in each family.
M=(8,27,125)
SCALE=1<<600


def ce(a,b):
    return -((-a)//b)


def enc(x):
    return (json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode()


def mul(x,y):
    # Used for nonnegative intervals.
    return (x[0]*y[0]//B,ce(x[1]*y[1],B))


def pibox():
    def at(n):
        a=sum((F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(162)),F())
        return a,a+F(1,325*n**325)
    x,y=at(5);v,w=at(239)
    return (((16*x-4*w)*B).__floor__(),
            ((16*y-4*v)*B).__ceil__())


def exp_pt(x):  # input integer units; handle the nonpositive sign by reciprocal first
    if x<0:
        # exp(-y/2^n) first inverted and then squared. A vanishing lower bound is valid.
        lo,hi=exp_pt(-x)
        return B*B//hi,ce(B*B,lo)
    shift=max(0,(x<<10).bit_length()-B.bit_length()+1)
    den=1<<shift
    tlo=x//den;thi=ce(x,den)
    vl=vh=al=ah=B
    for k in range(1,67):
        al=al*tlo//(B*k);ah=ce(ah*thi,B*k)
        vl+=al;vh+=ah
    vh+=2*ce(ah*thi,67*B)
    for _ in range(shift):vl=vl*vl//B;vh=ce(vh*vh,B)
    return vl,vh


def expint(lo,hi):
    return exp_pt(lo)[0],exp_pt(hi)[1]


def source_profiles():
    """Return binary address/grid and cube onset checks, independent of moment signs."""
    rows=[]
    for q,m0 in zip(CONDUCTORS,M):
        sources=[]
        for m in range(1,m0+1):
            if gcd(m,q)>1:continue
            rem=m;fac=[]
            for p in range(2,isqrt(m)+1):
                if p*p>rem:break
                if rem%p==0:
                    e=0
                    while not rem%p:rem//=p;e+=1
                    fac.append((p,e))
            if rem>1:fac.append((rem,1))
            owner=next((p for p,e in fac if e>=3),None)
            assert (owner is not None)==(m==m0)
            d=fac[0][0] if fac else 1
            t,r=divmod(m,12);tu,rr=divmod(m,d)
            assert 12*t+r==d*tu+rr==m
            sign=1 if q==1 or (q==4 and m%4==1) or(q==12 and m%12 in (1,11)) else -1
            sources.append([m,t,r,d,tu,rr,owner,sign])
        rows.append(sources)
    return rows


def rational_nodes():
    from moment_certificates import interpolatory_weights
    ws=interpolatory_weights(ORDER);den=lcm(*(w.denominator for w in ws))
    return [int(w*den) for w in ws],den,sum(map(abs,ws))


def run_moments():
    ws,den,amplitude=rational_nodes()
    N=PANELS*(ORDER-1); pi=pibox()
    # Natural powers of e^(u/2) and e^(2u) follow the exact physical node before rounding.
    step=expint(2*B//N,ce(2*B,N))
    half=(B,B); source=source_profiles()
    accum=[[[0,0] for _ in range(K+1)] for _ in FAMS]
    # Commit separate first P_M and finite core via an absolute integral error on u>=0.
    for i in range(N+1):
        X=mul(mul(half,half),mul(half,half));z=mul(pi,X);z=(z[0]//12,ce(z[1],12))
        # z may be large, skip all such rows under the same pointwise cutoff.
        values=[[0,0] for _ in FAMS]
        if z[0]<512*B:
            gauss=expint(-z[1],-z[0])
            g=gauss;difference=mul(mul(gauss,gauss),gauss);step2=mul(gauss,gauss)
            for m in range(1,126):
                sq=m*m
                if z[0]*sq>=512*B:break
                h12=mul(half,g)
                if m%2 and m%3:
                    c=4 if m%12 in (1,11) else -4
                    v=(c*h12[0],c*h12[1]);values[2][0]+=min(v);values[2][1]+=max(v)
                if m%2 and m<=M[1]:
                    c=(4 if m%4==1 else -4)*m
                    v=mul(mul(h12,h12),h12)
                    values[1][0]+=min(c*v[0],c*v[1]);values[1][1]+=max(c*v[0],c*v[1])
                if m<=M[0]:
                    x=(12*sq*z[0],12*sq*z[1])
                    poly=mul(x,(4*x[0]-6*B,4*x[1]-6*B))
                    g2=mul(g,g);g4=mul(g2,g2);g12=mul(mul(g4,g4),g4)
                    v=mul(mul(poly,g12),half);values[0][0]+=2*v[0];values[0][1]+=2*v[1]
                g=mul(g,difference);difference=mul(difference,step2)
            # Every address >M[0] or >M[1] is debited analytically, not silently included.
        w=ws[i%(ORDER-1)] if i%(ORDER-1) else ws[0]*(1 if i==0 or i==N else 2)
        uu=16*i*i*B//(N*N),ce(16*i*i*B,N*N);power=(B,B)
        for k in range(K+1):
            wl=w*power[0];wh=w*power[1]
            for j,(a,b) in enumerate(values):
                lo=min(a*wl,b*wl,a*wh,b*wh)//B;hi=ce(max(a*wl,b*wl,a*wh,b*wh),B)
                accum[j][k][0]+=lo;accum[j][k][1]+=hi
            power=mul(power,uu)
        half=mul(half,step)
    # |Phi-Packet| <= (1/16)|first cube| on the actual positive arm.
    # More conservatively, bound the entire tail above M by a family-specific constant.
    # For X0=pi*M^2/q, every source amplitude after the first is at most
    # 4(m/M)^4 times its real-u=0 *envelope* times exp[-(m^2-M^2)pi/q].
    # exp(2u)>=1+2u allows explicit moment integration and avoids the 4^(2k) loss.
    moments={}
    for f,(q,m0) in enumerate(zip(CONDUCTORS,M)):
        X0=F(pi[0],B)*m0*m0/q
        u0=F(exp_pt(-int(X0*B))[1],B)
        ratio=F(4,3)*(1+F(1,m0))**4*F(exp_pt(-int(F(pi[0],B)*(2*m0+1)/q*B))[1],B)
        assert ratio<F(1,16)
        a=8*(F(pi[1],B)*m0*m0)**2 if q==1 else 4*(m0 if q==4 else 1)
        kappa=F(9,2) if q==1 else F(3,2) if q==4 else F(1,2)
        moment=[]
        for k in range(K+1):
            quad=4*(1<<30)*5**(2*k)*F(16,PANELS)**ORDER*(1+amplitude)/(1-F(16,PANELS))
            trunc=F(1,1<<175)+4*4**(2*k)*F(1,1<<480)*(1+amplitude)
            # Bound the absent one-sided tail moments independently of quadrature.
            missing=a*u0*ratio/(1-ratio)*factorial(2*k)/(2*X0-kappa)**(2*k+1)
            lo,hi=[F(4*x,PANELS*den*B) for x in accum[f][k]]
            err=quad+trunc
            gamma=F(factorial(k),factorial(2*k))
            moment.append([((lo-err)*gamma*SCALE).__floor__(),((hi+err)*gamma*SCALE).__ceil__(),
                           (missing*gamma*SCALE).__ceil__()])
        moments[FAMS[f]]=moment
    return moments


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    mo=run_moments()
    data=dict(scale=SCALE,moments=mo,order=ORDER,panels=PANELS,addresses=source_profiles())
    raw=enc(data);path=HERE/'signed_lobe_packet.json'
    if args.check:assert raw==path.read_bytes()
    else:path.write_bytes(raw)
    print(path.name,len(raw),sha256(raw).hexdigest(),flush=True)

if __name__=='__main__':main()
