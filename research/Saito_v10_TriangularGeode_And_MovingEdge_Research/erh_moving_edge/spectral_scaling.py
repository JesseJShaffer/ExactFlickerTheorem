"""Analytic interval layer: Run 38 Basis A and the exact arch0 reference.

Discrete prime-power addresses are supplied separately by discrete.py. Integer
Bareiss pivots, rather than numerical eigenvalues, make every sign decision.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from math import comb,isqrt
import json,sys
from mpmath.ctx_iv import MPIntervalContext
from discrete import power_sources

HERE=Path(__file__).resolve().parent
iv=MPIntervalContext();iv.dps=65
S=1<<96
CONDUCTORS=(163,427,1007,1483,2683,4027,5923)
CS=((1,8),(1,6),(1,5),(1,4),(1,3))
ZERO=iv.mpf(0)

def floor_endpoint(t,bits=0):
    sign,man,exponent,_=t
    num=-man if sign else man
    shift=exponent+bits
    return num<<shift if shift>=0 else num//(1<<(-shift))

def endpoints(x,bits=96):
    a,b=x._mpi_
    lo=floor_endpoint(a,bits)
    sign,man,exponent,_=b;num=-man if sign else man;shift=exponent+bits
    hi=num<<shift if shift>=0 else -(-num//(1<<(-shift)))
    return lo,hi

def rational(x):return iv.mpf(x.numerator)/x.denominator

@lru_cache(None)
def spline(segment):
    out=[0]*8
    if not -4<=segment<4:return tuple(out)
    for j in range(segment+5):
        w=(-1 if j%2 else 1)*comb(8,j)
        for k in range(8):out[k]+=w*comb(7,k)*(4-j)**(7-k)
    return tuple(out)

def derivative(c,n):
    out=list(c)
    for _ in range(n):out=[i*out[i] for i in range(1,len(out))]
    return out+[0]*(8-len(out))

def shifted(c,a,b=1):
    """Coefficients of c(a+b*v), all arithmetic directed."""
    out=[ZERO]*8
    for k in range(8):
        for j in range(k+1):out[j]+=c[k]*comb(k,j)*a**(k-j)*b**j
    return out

def poly(c,x):
    out=ZERO
    for a in reversed(c):out=out*x+a
    return out

@lru_cache(None)
def quadrature(degree=24,panels=32):
    weights=[]
    for i in range(degree+1):
        p=[1];den=1
        for j in range(degree+1):
            if i==j:continue
            p=[-j*p[0]]+[p[k-1]-j*p[k] for k in range(1,len(p))]+[p[-1]]
            den*=i-j
        weights.append(sum((F(a*degree**k,(k+1)*den) for k,a in enumerate(p)),F()))
    assert sum(weights)==1
    full=[F()]*(degree*panels+1)
    for p in range(panels):
        for j,w in enumerate(weights):full[p*degree+j]+=w/panels
    ratio=F(2,panels)
    err=(1+sum(map(abs,weights)))*ratio**(degree+1)/(1-ratio)
    return [(rational(F(j,degree*panels)),rational(w)) for j,w in enumerate(full)],rational(err)

def kernels(h):
    assert endpoints(h,0)[0]>=0 and h.a>iv.mpf('0.1').b and h.b<1
    rows={}
    for segment in range(-4,4):
        c=spline(segment);c2=derivative(c,2);c4=derivative(c,4)
        rows[segment]=[(c4[j]/(h*h*h)-c2[j]/(2*h)+c[j]*h/16)/5040 for j in range(8)]
    def row(segment):return rows.get(segment,[ZERO]*8)
    return row

def kernel_value(x,row):
    lo=floor_endpoint(x._mpi_[0]);hi=floor_endpoint(x._mpi_[1]);vals=[]
    if lo<-4 or hi>=4:vals.append(ZERO)
    for segment in range(max(-4,lo),min(4,hi+1)):vals.append(poly(row(segment),x))
    return iv.mpf([min(v.a for v in vals),max(v.b for v in vals)]) if vals else ZERO

def arch_lags(h,row):
    nodes,error=quadrature()
    moment=[]
    for s in range(18):
        values=[ZERO]*8
        for v,w in nodes:
            if s==0 and v.a==0 and v.b==0:continue
            z=h*(s+v)/2
            base=2*h*iv.exp(-z)/(1-iv.exp(-2*z))
            power=iv.mpf(1)
            for j in range(8):
                if s or j>=2:values[j]+=w*base*power
                power*=v
        for j in range(8):
            if s==0 and j<2:continue
            major=F(3)*F(5,4)**(j-2) if s==0 else F(2)/(F(s)-F(1,4))*F(5,4)**j
            e=error*rational(major)
            values[j]+=iv.mpf([-e.b,e.b])
        moment.append(values)
    k0=[poly(row(k),iv.mpf(k)) if k<4 else ZERO for k in range(15)]
    out=[]
    for lag in range(15):
        value=ZERO
        for s in range(lag+4):
            cm=shifted(row(s-lag),s-lag)
            cp=shifted(row(s+lag),s+lag)
            c=[-(a+b)/2 for a,b in zip(cm,cp)];c[0]+=k0[lag]
            if s==0:
                assert c[0].a<=0<=c[0].b and c[1].a<=0<=c[1].b
                # Exact evenness and continuity make these identically zero.
                c[0]=ZERO;c[1]=ZERO
            value+=sum((c[j]*moment[s][j] for j in range(8)),ZERO)
        q=iv.exp(-(lag+4)*h/2)
        value+=k0[lag]*2*iv.log((1+q)/(1-q))
        out.append(value)
    return k0,out

def arithmetic_lags(h,d,row):
    cap=endpoints(iv.exp(18*h),0)[1]
    records,horizon=power_sources(cap,d)
    moments=[[ZERO]*8 for _ in range(18)];extra=[ZERO]*15
    counts={'split':0,'inert':0,'ramified':0,'prime_powers':len(records)}
    for p,a,n,chi,chiral in records:
        counts['split' if chi==1 else 'inert' if chi==-1 else 'ramified']+=1
        if chi==-1:continue
        lp=iv.log(p);u=a*lp;y=u/h
        s=floor_endpoint(y._mpi_[0]);su=floor_endpoint(y._mpi_[1])
        weight=(1+chi)*lp/iv.sqrt(n)
        if s!=su:
            for lag in range(15):extra[lag]-=weight*(kernel_value(lag-y,row)+kernel_value(lag+y,row))
        elif 0<=s<18:
            v=y-s;power=iv.mpf(1)
            for j in range(8):moments[s][j]+=weight*power;power*=v
    out=[]
    for lag in range(15):
        value=extra[lag]
        for s in range(18):
            cm=shifted(row(lag-s-1),lag-s,-1)
            cp=shifted(row(lag+s),lag+s)
            value-=sum(((a+b)*moments[s][j] for j,(a,b) in enumerate(zip(cm,cp))),ZERO)
        out.append(value)
    return out,horizon,counts

def integer_sectors(lags):
    def val(k):return lags[k]
    sectors=[]
    for even in (True,False):
        n=8 if even else 7;mat=[]
        for i in range(n):
            line=[]
            for j in range(n):
                if i==j==7:x=val(0)
                elif i==7:x=2*val(7-j)
                elif j==7:x=2*val(7-i)
                elif even:x=2*(val(abs(i-j))+val(14-i-j))
                else:x=2*(val(abs(i-j))-val(14-i-j))
                line.append(endpoints(x))
            mat.append(line)
        mid=[[(a+b)//2 for a,b in line] for line in mat]
        radius=[sum(max(mid[i][j]-a,b-mid[i][j]) for j,(a,b) in enumerate(line)) for i,line in enumerate(mat)]
        sectors.append((mid,radius))
    return sectors

def pd(matrix):
    a=[line[:] for line in matrix];previous=1
    for k in range(len(a)):
        pivot=a[k][k]
        if pivot<=0:return False
        if k==len(a)-1:return True
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                v=pivot*a[i][j]-a[i][k]*a[k][j]
                assert v%previous==0
                a[i][j]=v//previous;a[j][i]=a[i][j]
        previous=pivot
    return True

def rayleigh(W,D,bits=30):
    wm,wr=W;dm,dr=D;n=len(wm);scale=1<<bits
    assert pd([[dm[i][j]-(dr[i] if i==j else 0) for j in range(n)] for i in range(n)])
    def test(q,upper=False):
        mat=[[scale*wm[i][j]-q*dm[i][j]+((1 if upper else -1)*(scale*wr[i]+abs(q)*dr[i]) if i==j else 0)
              for j in range(n)] for i in range(n)]
        return pd(mat)
    lo=-scale;hi=scale
    while not test(lo):lo*=2
    while test(hi,True):hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if test(m):lo=m
        elif not test(m,True):hi=m
        else:break
    assert test(lo) and not test(hi,True)
    return [lo,hi]

def one(d,c=None,h_fixed=None):
    h=rational(F(*h_fixed)) if h_fixed else rational(F(*c))*iv.log(iv.log(d))
    row=kernels(h);g,arch=arch_lags(h,row);R,horizon,counts=arithmetic_lags(h,d,row)
    lift=2*iv.log(iv.pi)+2*iv.euler+4*iv.log(2)
    c0=iv.log(iv.mpf(d)/4)
    D=[c0*g[k]+arch[k] for k in range(15)]
    W=[(c0-lift)*g[k]+arch[k]+R[k] for k in range(15)]
    twoD=[2*D[k]-W[k] for k in range(15)]
    dd=integer_sectors(D);ww=integer_sectors(W);tt=integer_sectors(twoD)
    p=[rayleigh(ww[i],dd[i]) for i in range(2)]+[rayleigh(tt[i],dd[i]) for i in range(2)]
    denom=1<<30
    rho=[denom-min(x[1] for x in p),denom-min(x[0] for x in p)]
    return dict(D=d,evidence_class='owner_free_gram',c=list(c) if c else None,
                h_fixed=list(h_fixed) if h_fixed else None,h_dyadic96=list(endpoints(h)),
                horizon=horizon,prime_power_counts=counts,rayleigh_order=['W_even','W_odd','2DminusW_even','2DminusW_odd'],
                rayleigh_dyadic30=p,rho_dyadic30=rho,strict_contraction=rho[1]<denom,
                matrix_dyadic_scale=S,matrix_lags={'D':list(map(endpoints,D)),'W':list(map(endpoints,W))},
                arch_quadrature={'degree':24,'panels_per_limb':32,'complex_radius':'1/4','analytic_majorants_proved':True},
                all_sign_decisions='integer_Bareiss',normalization='Run38_D_kor_arch0')

def generate():
    checks=[]
    for d,h in ((163,(1,4)),(163,(1,2)),(427,(1,4)),(4027,(1,4)),(4027,(1,2))):
        checks.append(one(d,h_fixed=h));print('Spectral normalization',d,h,checks[-1]['rho_dyadic30'],flush=True)
    rows=[]
    for c in CS:
        for d in CONDUCTORS:
            rows.append(one(d,c=c));print('Spectral scaling',d,c,rows[-1]['rho_dyadic30'],flush=True)
            if '--write' in sys.argv:(HERE/'spectral_progress.json').write_text(json.dumps(dict(checks=checks,rows=rows),separators=(',',':'))+'\n')
    return dict(evidence_class='owner_free_gram',rayleigh_scale=1<<30,normalization_checks=checks,scaling_rows=rows,
                continuum_assertion=False,finite_bandwidth_scaling_only=True)

if __name__=='__main__':
    result=generate();p=HERE/'spectral_receipt.json'
    if '--write' in sys.argv:
        p.write_text(json.dumps(result,separators=(',',':'))+'\n');(HERE/'spectral_progress.json').unlink(missing_ok=True)
    else:assert result==json.loads(p.read_text())
