"""Finite real pair and central margin witnesses and continuous obstruction covers."""
from evaluate import *
from math import isqrt,exp,cos,pi,log
import json
from pathlib import Path
from prices import approx_prime
from scipy import special as sp
from scipy.optimize import minimize_scalar
import numpy as np

DS=[163,427,643,1007,1307,1451,1723,10007,20011,30011,50023,100003,100151]
FAMS=['K1','K2','K3','K4','USINH','SECH1']
MIX={F(a,100):F(b,10**6) for a,b in [(72,53357),(75,170177),(80,353817),(85,530441),(90,699498),(95,857453),(99,972939)]}
LOW={'K1':F(501,1000),'SECH1':F(501,1000),'K2':F(707106782,10**9),'K3':F(1),'K4':F(1306562965,10**9),'USINH':F(1)}
BOUND={'K1':F(1,2),'SECH1':F(1,2),'K2':F(70710678,10**8),'K3':F(1),'K4':F(130656296,10**8),'USINH':F(1)}
def field_parts(field):return field if isinstance(field,tuple) else (field,0)
def polys(f,a):
    if f=='K1':return [1]
    if f=='K2':return [1,a]
    if f=='K3':return [1,a,a*a/3]
    return [1,a,2*a*a/5,a**3/15]

@cache
def apt(): # real Gauss quadrature only proposes parameter values
    z,w=np.polynomial.legendre.leggauss(100)
    u=(z+1)*24
    return u,24*w*np.exp(-u/2)/(-np.expm1(-u))
@cache
def aparch(f,a):
    if f in ('K1','K2','K3','K4'):
        return sum(float(v)*(-1)**j*(sp.digamma(.5+a)if j==0 else sp.polygamma(j,.5+a))for j,v in enumerate(polys(f,a)))
    u,w=apt();t=a*u
    h=2*np.exp(-t)/(1+np.exp(-2*t)) if f=='SECH1' else 2*t*np.exp(-t)/(-np.expm1(-2*t))
    return -.5772156649015329-2*log(2)+float(((1-h)*w).sum())
def apH(f,a,x):
    if f=='USINH':return (pi*pi/(4*a))/cos(pi*x/(2*a))**2
    if f=='SECH1':return (pi/(2*a))/cos(pi*x/(2*a))
    k=int(f[1:]);return [1,2,8/3,16/5][k-1]*a**(2*k-1)/(a*a-x*x)**k
def apmargin(field,X,f,a,n):
    d,g=field_parts(field)
    c=log(d*g/(4*pi*pi)) if g else .5*log(d/(4*pi*pi))
    return n*apH(f,a,0)-2*apH(f,a,.5)-c-(2 if g else 1)*aparch(f,a)+approx_prime(d,g,X,f,a)

def parameter(field,X,f,n):
    l=float(LOW[f]);grid=sorted({l,min(1.01*l,7.9),*map(float,[k/20 for k in range(11,41)if k/20>l]),2.25,2.5,3,4,5,7,8})
    scores=[apmargin(field,X,f,v,n)for v in grid]
    j=max(range(len(grid)),key=scores.__getitem__)
    a,b=grid[max(0,j-1)],grid[min(j+1,len(grid)-1)]
    sol=minimize_scalar(lambda t:-apmargin(field,X,f,t,n),bounds=(a,b),method='bounded')
    p=max([float(sol.x),grid[j]],key=lambda u:apmargin(field,X,f,u,n))
    # Proposals use approximate trigonometry; the point and its gate are checked in Q.
    a=max(LOW[f],F(round(p*1000),1000))
    return a

def item(field,X,f,a,n):
    assert admission(f,a)
    return n*H(f,a)-budget(field,X,f,a)
def mix_margin(field,X,a,mu,n):
    return (1-N(mu))*(n*H('K2',a)-budget(field,X,'K2',a))+N(mu)*(n*H('K3',a)-budget(field,X,'K3',a))

def inspect(field,X,n):
    res={}
    for f in FAMS:
        a=parameter(field,X,f,n)
        opts=[(a,item(field,X,f,a,n))]
        if a!=LOW[f]:opts.append((LOW[f],item(field,X,f,LOW[f],n)))
        if f=='SECH1':
            if a!=F(3,4):opts.append((F(3,4),item(field,X,f,F(3,4),n)))
        aa,v=max(opts,key=lambda o:end(o[1],0));_,_,lo,hi=prime(field,X,f,aa)
        res[f]={'a':str(aa),'margin':box(v),'Cxx_width_debit':str(hi-lo)}
    mix=max(((a,mu,mix_margin(field,X,a,mu,n))for a,mu in MIX.items()),key=lambda z:end(z[2],0))
    _,_,lo2,hi2=prime(field,X,'K2',mix[0]);_,_,lo3,hi3=prime(field,X,'K3',mix[0])
    debit=(1-mix[1])*(hi2-lo2)+mix[1]*(hi3-lo3)
    res['K23']={'a':str(mix[0]),'mu':str(mix[1]),'margin':box(mix[2]),'Cxx_width_debit':str(debit)}
    res['cone']=max(res,key=lambda f:res[f]['margin'][0])
    return res

def finite():
    rows=[]
    for d in DS:
        cuts={d,isqrt(d**3),d*d} if d<=20011 else {isqrt(d**3),50000000,250000000}
        if d==10007:cuts.add(5000000)
        for X in sorted(cuts):
            row={'D':d,'X':X,'pair':inspect(d,X,2),'central':inspect(d,X,1)}
            row['K3_at_1']=[box(item(d,X,'K3',F(1),n)) for n in (1,2)]
            row['USINH_at_1']=[box(item(d,X,'USINH',F(1),n)) for n in (1,2)]
            rows.append(row)
    return rows

@cache
def base_upper(field,X,f,a,n):
    c,g=constant(field)
    p,r,j,k=prime(field,X,f,a)
    return n*H(f,a)-c-g*arch(f,a)+N(r+k-j)

def high_tail(field,X,f,a,n):
    # Pole >= 2H(0); bound the remaining (n-2)H(0) by its value at a.
    c,g=constant(field)
    p,r,j,k=prime(field,X,f,a)
    return max(0,n-2)*H(f,a)-c-g*arch(f,a)+N(r+k-j)

def cell_upper(field,X,f,l,r,n):
    return base_upper(field,X,f,l,n)-2*H(f,r,F(1,2))

def cover(field,X,f,n,maxdepth=21,ceiling=F(0)):
    start=BOUND[f] if f!='K23' else BOUND['K2']
    finish=F(8) if f!='K23' else F(1)
    if f!='K23':
        tail=end(high_tail(field,X,f,finish,n),1)
        assert tail<ceiling,(field,X,f,tail)
    else:tail=None
    accepted=[];missing=[]
    def segment(l,r,depth):
        if f=='K23':
            ms=[end(cell_upper(field,X,k,l,r,n),1)for k in ('K2','K3')]
            # All admissible mixture coefficients lie in [0,1].
            u=max(ms)
            if u>=0 and ms[1]>ms[0]:
                cap=mu_upper_cell(l,r)
                u=ms[0]+cap*(ms[1]-ms[0])
        else:u=end(cell_upper(field,X,f,l,r,n),1)
        if u<ceiling:
            accepted.append([str(l),str(r),int((u*10**9).__ceil__())]);return
        if depth>=maxdepth:
            missing.append([str(l),str(r),int((u*10**9).__ceil__())]);return
        m=(l+r)/2
        segment(l,m,depth+1);segment(m,r,depth+1)
    # The shared grid increases cross-field reuse of the expensive period prices.
    # First try broad common segments. Bisect only where a broad enclosure crosses zero.
    anchors=sorted({start,finish,*[F(k,4)for k in range(2,33)if start<F(k,4)<finish]})
    for a,b in zip(anchors,anchors[1:]):
        segment(a,b,0)
    return {'admissible_interval_cover':accepted,'unresolved':missing,'tail_upper':None if tail is None else int((tail*10**9).__ceil__())}

@cache
def mu_upper_cell(l,r):
    # At x=1/2, y=t², sign after clearing denominators:
    # (1-mu)3(U^4-y²)+mu*4 a² U(U²-3y)>=0.
    # Upper bounds on each coefficient across [l,r] give a necessary mixing inequality.
    m=(l+r)/2;out=F(1)
    for y in [F(k,40)for k in range(1,81)]:
        lo=l*l-F(1,4)+y;hi=r*r-F(1,4)+y
        A=3*(hi**4-y*y)
        term=hi*hi-3*y
        B=4*(r*r*hi if term>=0 else l*l*lo)*term
        if A>=0 and B<0:out=min(out,A/(A-B))
    return out

def dumps(obj):
    return json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n'
def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('mode',choices=('ladder','covers','hybrid'));a=p.parse_args()
    if a.mode=='ladder':
        rows=finite();(ROOT/'operators'/'ladder.json').write_text(dumps(dict(evidence_class='CERTIFIED_FINITE',ticks=10**9,rows=rows)))
    elif a.mode=='hybrid':
        d=10007;X=d*d;cut=F(12,25)
        r=json.loads((ROOT/'operators'/'ladder.json').read_text())['rows']
        entry=next(row for row in r if row['D']==d and row['X']==X)
        mixed=entry['central']['K23']
        assert mixed['margin'][0]>cut*10**9
        q=cover(d,X,'K3',1,ceiling=cut)
        assert not q['unresolved'] and max(u[2] for u in q['admissible_interval_cover'])<=cut*10**9
        data={'evidence_class':'CERTIFIED_FINITE','D':d,'X':X,'multiplicity':1,'ticks':10**9,
              'pure_family':'K3','all_parameters_ge':1,'rigorous_pure_upper':str(cut),'hybrid':mixed,'cover':q}
        (ROOT/'operators'/'hybrid_advantage.json').write_text(dumps(data))
    else:
        rows=json.loads((ROOT/'operators'/'ladder.json').read_text())['rows'];out=[]
        for d in DS:
            for n,label in [(1,'central'),(2,'pair')]:
                failed=[r for r in rows if r['D']==d and r[label][r[label]['cone']]['margin'][0]<=0]
                if not failed:continue
                r=max(failed,key=lambda z:z['X'])
                res={f:cover(d,r['X'],f,n)for f in FAMS+['K23']}
                out.append(dict(D=d,X=r['X'],multiplicity=n,families=res,covers_all_smaller=True))
        pair=(163,427);X=163*427
        res={f:cover(pair,X,f,4) for f in FAMS+['K23']}
        out.append(dict(D=list(pair),X=X,multiplicity=4,families=res,covers_all_smaller=True))
        (ROOT/'operators'/'covers.json').write_text(dumps(dict(evidence_class='CERTIFIED_FINITE',ticks=10**9,rows=out)))
if __name__=='__main__':main()
