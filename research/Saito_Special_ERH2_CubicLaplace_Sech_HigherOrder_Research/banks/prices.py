"""Physical finite prefix prices. Integer interval arithmetic and a coarser native receiver."""
from functools import lru_cache,cache
from fractions import Fraction as Fr
from pathlib import Path
from ctypes import CDLL,c_int,c_int64,POINTER
import hashlib,subprocess,tempfile,os,json
from mpmath.ctx_iv import MPIntervalContext

HERE=Path(__file__).resolve().parent
Q=1<<84
NQ=1<<43
M=1<<70
J=12
IV=MPIntervalContext();IV.dps=60
ZERO=(0,0)
ONE=(Q,Q)
def ceil(n,d):return -((-n)//d)
def pair(x):
    sign,m,e,_=x
    return Fr(-m if sign else m)*(Fr(2)**e)
def ivticks(x):
    l,h=(pair(t)*Q for t in x._mpi_)
    return l.__floor__(),h.__ceil__()
def fx(v):
    v=Fr(v);return v.numerator*Q//v.denominator,ceil(v.numerator*Q,v.denominator)
def rat(v):
    v=Fr(v);return IV.mpf(v.numerator)/v.denominator
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
    al,ah=a;bl,bh=b
    if al>=0:
        return ((al*bl if bl>=0 else ah*bl)//Q,ceil(ah*bh if bh>=0 else al*bh,Q))
    if ah<=0:return mul((-ah,-al),(-bh,-bl))
    if bl>=0:return al*bh//Q,ceil(ah*bh,Q)
    if bh<=0:return mul((-ah,-al),(-bh,-bl))
    return min(al*bh,ah*bl)//Q,ceil(max(al*bl,ah*bh),Q)
def inv(a):
    assert a[0]>0
    return Q*Q//a[1],ceil(Q*Q,a[0])
def cut(a,k):return a[0]//k,ceil(a[1],k)
def poly_mul(v,w):return [tuple(map(sum,zip(*(mul(v[k],w[j-k])for k in range(max(0,j-len(w)+1),min(len(v)-1,j)+1))))) for j in range(min(J+1,len(v)+len(w)-1))]
def expseq(rate):
    v=[ONE]
    for k in range(1,J+1):v.append(cut(mul(v[-1],rate),k))
    return v
def expminus(v):return ivticks(IV.exp(-rat(v)))
def pcoeff(fam):
    return {'K1':(1,), 'K2':(1,1),'K3':(1,1,Fr(1,3)),'K4':(1,1,Fr(2,5),Fr(1,15))}[fam]
def coefs(fam,a,start,end):
    a=Fr(a);s=a-Fr(1,2);assert a>=Fr(1,2);hyper=fam in ('SECH1','USINH')
    fac=fx(s/16);ef=expseq(fac)
    decay=expminus(s/16)
    H=expminus(s*(start+1)/16)
    if hyper:
        tw=expseq(fx(2*a/16));dece=expminus(2*a/16);E=expminus(2*a*(start+1)/16)
    result=[]
    # For Re(u) >= U-R/16 > 0, |exp(-s*u)| <= exp(-s*(U-R/16)).
    # A common contour radius of 8 leaves positive real part from the first occupied bin j=11.
    # Taylor coefficients |p_k|<=Mcontour/8^k. For 0<=v<=1 remainder after degree 11 is
    # <= Mcontour*v^12/[8^12*(1-1/8)].
    R=8
    Hmax=expminus(s*Fr(start+1-R,16))
    if hyper: Emax=expminus(2*a*Fr(start+1-R,16))
    for j in range(start,end+1):
        u=Fr(j+1,16);assert j+1>R
        if not hyper:
            coefficients=pcoeff(fam);pol=[ZERO]
            linear=[fx(a*u),fx(-a/16)]
            for d in reversed(coefficients):
                pol=poly_mul(pol,linear)
                pol[0]=add(pol[0],fx(d))
            pp=poly_mul(pol,ef)
            vals=[mul(H,el) for el in pp]
            mag=sum(Fr(v)*(a*(u+Fr(R,16)))**k for k,v in enumerate(coefficients))
            bound=mul(Hmax,fx(mag))[1]
        else:
            # e^(u/2)h(u) = 2 exp(-s*u) [a*u for USINH]/(1 +/- exp(-2au)).
            sign=-1 if fam=='USINH' else 1
            denominator=[mul(E,el)for el in tw]
            if sign<0:denominator=[(-b,-l) for l,b in denominator]
            denominator[0]=add(ONE,denominator[0]);rec=inv(denominator[0])
            numerator=ef if sign==1 else poly_mul(ef,[fx(a*u),fx(-a/16)])
            vals=[]
            for k in range(J):
                v=numerator[k]
                for h in range(1,k+1):v=sub(v,mul(denominator[h],vals[k-h]))
                vals.append(mul(v,rec))
            vals=[mul(add(H,H),el)for el in vals]
            bound=mul(add(Hmax,Hmax),inv(sub(ONE,Emax)))[1]
            if fam=='USINH':bound=mul((0,bound),fx(a*(u+Fr(R,16))))[1]
            E=mul(E,dece);Emax=mul(Emax,dece)
        err=ceil(bound*R,(R-1)*R**J)
        result.append(tuple(vals[:J])+((-err,err),))
        H=mul(H,decay);Hmax=mul(Hmax,decay)
    return result
@cache
def raw():return json.loads((HERE/'bank.json').read_bytes())
@cache
def native():
    src=HERE/'price_native.cpp';token=hashlib.sha256(src.read_bytes()).hexdigest()[:20]
    p=Path(tempfile.gettempdir())/('saito_erh2_price_'+token+'.so')
    if not p.exists():
        with tempfile.TemporaryDirectory() as t:
            temp=Path(t)/'price.so';subprocess.run(['c++','-O3','-std=c++17','-fPIC','-shared',str(src),'-o',str(temp)],check=True);os.replace(temp,p)
    f=CDLL(str(p)).reprice;f.argtypes=[c_int,c_int,POINTER(c_int64),POINTER(c_int64),POINTER(c_int64)];return f
@cache
def source(d,f,x):
    record=raw()['records'][f'{d},{f},{x}'];bins={};mh=[]
    for j,n,*m in record['moments']:
        edge=raw()['edges'][j]
        h=[v+(r+1)*n+ceil((M>>48)*n*64*(1+r*(j+1)),edge)for r,v in enumerate(m)]
        bins[j]=(m,h)
        for a,b in zip(m,h):mh.extend([a*NQ//M,ceil(b*NQ,M)])
    return bins,(c_int64*len(mh))(*mh)
@lru_cache(maxsize=80)
def ctables(fam,a):
    # All conductors use the same prime-weight-free coefficient polys.
    return coefs(fam,a,11,370)
@lru_cache(maxsize=150000)
def prime_bounds(D,f,X,family,a):
    if f and f<D:D,f=f,D
    a=Fr(a);bs,nm=source(D,f,X)
    tab=ctables(family,a);lo=hi=0;cc=[]
    for j,(m,h) in bs.items():
        c=tab[j-11]
        lo+=sum(v*(x if v>=0 else y)for (v,_),x,y in zip(c,m,h))
        hi+=sum(v*(y if v>=0 else x)for (_,v),x,y in zip(c,m,h))
        for l,u in c:cc.extend((l*NQ//Q,ceil(u*NQ,Q)))
    out=(c_int64*2)();native()(len(bs),J+1,nm,(c_int64*len(cc))(*cc),out)
    p,r=Fr(lo,Q*M),Fr(hi,Q*M);l,u=Fr(out[0],NQ),Fr(out[1],NQ)
    assert l<=p<=r<=u,(D,f,X,family,a)
    return p,r,l,u
@cache
def ap_data(D,f,X):
    import numpy as np
    bs,_=source(D,f,X)
    # A two-node estimate uses the exact first two moments, centered at their mean.
    u=[];m=[]
    for j,(v,h) in bs.items():
        mass=v[0]/M;u.append((j+1-v[1]/v[0])/16);m.append(mass)
    return np.array(u),np.array(m)
def approx_prime(D,f,X,family,a):
    import numpy as np
    u,m=ap_data(D,f,X);t=float(a)*u;e=np.exp(-(float(a)-.5)*u)
    if family=='SECH1':p=2/(1+np.exp(-2*t))
    elif family=='USINH':p=2*t/(-np.expm1(-2*t))
    elif family=='K1':p=1
    elif family=='K2':p=1+t
    elif family=='K3':p=1+t+t*t/3
    elif family=='K4':p=1+t+2*t*t/5+t**3/15
    else:raise ValueError(family)
    return float((m*e*p).sum())
