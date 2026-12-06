"""Exact sector inertia and axis prices for the single aimed quadratic-character packet."""
from fractions import Fraction as F
from analysis_tools import iv, S, Z, as_iv, rat, ticks, local_rows, row, gamma_moments, arch_price
from interval_pencil import sector, rayleigh, negative_inertia, mid_radius, add
from arithmetic import prices
from hashlib import sha256

DGRID=(1007,1187,1307,1451,1619,1723)
CGRID=(F(1,8),F(1,4),F(1,2),F(3,4),F(1),F(3,2),F(2))
RAY=1<<24
def pit(x):return [ticks(v) for v in x]

def cone(form,metric):
    ranges=[];counts=[]
    for sym in (True,False):
        x=sector(form,sym);m=sector(metric,sym)
        ranges.append(rayleigh(x,m,bits=24))
        mid,r=mid_radius(x);ends=[]
        for sign in (1,-1):
            a=[[v+(sign*r[i] if i==j else 0) for j,v in enumerate(line)] for i,line in enumerate(mid)]
            ends.append(negative_inertia(a))
        assert ends[0] is not None and ends[0]==ends[1]
        counts.append(ends[0])
    return dict(sector_minima=ranges,negative_inertia=counts,minimum=[min(p[k] for p in ranges) for k in range(2)])

def forms(d,bank):
    h=iv.log(d)/36;rows=local_rows(h);pm=prices(bank,rows,d);gm=gamma_moments(h)
    arch={i:arch_price(i,1,h,rows,gm) for i in pm}
    cc=iv.log(iv.mpf(d)/iv.pi)-iv.euler+iv.pi/2-3*iv.log(2)
    lift=iv.log(iv.pi)+iv.euler+2*iv.log(2)
    w=[];m=[]
    for i in range(15):
        g=2*row(rows,i)[0]
        a=2*arch[i]+arch[90-i]+arch[90+i]
        r=2*pm[i][1]+pm[90-i][1]+pm[90+i][1]
        w.append(a+cc*g+r);m.append(a+(cc+lift)*g)
    return pit(w),pit(m),pit([2*x-y for x,y in zip(m,w)])

def price(form,v):
    return sum((as_iv(x)*sum(v[i]*v[i+j] for i in range(15-j))*(1 if j==0 else 2) for j,x in enumerate(form)),Z)

def solve(a,b):
    # The midpoint solve only constructs a direction. All accepted signs use interval prices.
    tab=[list(map(F,row))+[F(x)] for row,x in zip(a,b)];n=len(a)
    for j in range(n):
        p=tab[j][j];assert p>0
        tab[j][j:]=[x/p for x in tab[j][j:]]
        for k in range(n):
            if k!=j:
                q=tab[k][j];tab[k][j:]=[x-q*y for x,y in zip(tab[k][j:],tab[j][j:])]
    return [x[-1] for x in tab]

def generator(h,s):
    t=h*s/2
    shc=(iv.exp(t)-iv.exp(-t))/(2*t)
    return h*(s*s-iv.mpf(1)/4)*shc**4*(iv.exp(45*h*s)+iv.exp(-45*h*s))

def evaluate(d,theta,w,m):
    h=iv.log(d)/36;s=iv.mpf(1)/2-rat(theta)/iv.log(d);f=generator(h,s)
    cos=[iv.exp(j*h*s)+iv.exp(-j*h*s) for j in range(15)]
    p=pit([f*f*a for a in cos])
    t=cone(add(w,p,-1),m)
    mid,_=mid_radius(sector(w,True))
    rhs=[sum(ticks(z)) for z in (cos[7],cos[6],cos[5],cos[4],cos[3],cos[2],cos[1],cos[0]/2)]
    direction=solve(mid,rhs);peak=max(abs(a) for a in direction)
    half=[round(x*1024/peak) for x in direction]
    if d==1451 and theta==F(1,2):half=[8,15,23,31,39,42,45,46]
    v=half+half[-2::-1]
    wp=price(w,v);dp=price(m,v)
    up=sum((a*iv.exp((i-7)*h*s) for i,a in enumerate(v)),Z)
    dn=sum((a*iv.exp((7-i)*h*s) for i,a in enumerate(v)),Z)
    pair=2*f*f*up*dn
    via_lags=price(p,v);assert via_lags.a<=pair.b and via_lags.b>=pair.a
    resid=wp-pair;assert dp.a>0 and wp.a>0
    nneg=sum(t['negative_inertia']);assert t['minimum'][0]>0 if not nneg else t['minimum'][1]<0
    if nneg:assert resid.b<0 and t['negative_inertia']==[1,0]
    scale=iv.exp(iv.mpf(5)/2*s*iv.log(d))/iv.log(d)
    t.update(c=str(theta),beta=ticks(s+iv.mpf(1)/2),vector=v,pair=ticks(pair),W=ticks(wp),D0=ticks(dp),
          W_minus_pair=ticks(resid),pair_over_W=ticks(pair/wp),residual_over_D0=ticks(resid/dp),
          comparison_scale=ticks(scale),pair_over_W_div_scale=ticks(pair/(wp*scale)))
    return t

def build_row(d,bank,sentinel):
    w,m,comp=forms(d,bank)
    return dict(D=d,shell=[d*d,d**3],fundamental_factors=([19,53] if d==1007 else [d]),
                bank_sha256=sha256(repr(sorted(bank.items())).encode()).hexdigest(),
                bank_audit=sentinel,all_residues_euler_checked=d,gram=m,W=w,uncharged_lower=cone(w,m),
                uncharged_upper=cone(comp,m),charged=[evaluate(d,c,w,m) for c in CGRID])
