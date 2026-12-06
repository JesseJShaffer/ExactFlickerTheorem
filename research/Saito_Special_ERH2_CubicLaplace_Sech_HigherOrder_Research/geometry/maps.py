"""Certified components of the finite cone on vertical lines and real-pair slices."""
from fractions import Fraction as F
from pathlib import Path
from functools import cache
from math import isqrt, comb
import csv,json,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'operators'))
from evaluate import H,budget,N,box,end,admission
from sturm import TGRID as GRID,trim,primitive,add,mul,times,bands,union,sign_at

DS=(163,427,643,1007,1307,1451,1723,10007,20011,30011,50023,100003,100151)
PAIRS=((163,427),(163,1451),(427,643),(1007,1451),(1307,1723),(1451,1723),(10007,20011),(30011,50023))
AXIS=[F(k,100) for k in (50,55,65,75,85,95)]
TOLL=10**11
def params():
    grid={'K1':'.52 .58 .65 .75 1 1.5','K2':'.707107 .72 .75 .8 .9 1 1.2 1.5 2','K3':'1 1.02 1.05 1.1 1.2 1.35 1.5 1.75 2 2.5','K4':'1.306563 1.32 1.4 1.5 1.75 2 2.5 3','USINH':'1 1.02 1.05 1.1 1.2 1.35 1.5 1.75 2','SECH1':'.505 .525 .55 .575 .6 .65 .7 .75 .8 .9 1 1.25 1.5 2'}
    rays=[(f,F(a),F(0)) for f,v in grid.items()for a in v.split()]
    assert all(admission(f,a) for f,a,_ in rays)
    mix=json.loads((ROOT/'laws/mixing.json').read_text())
    for q in mix['mixing']:rays.append(('MIX23',F(q['a']),F(q['mu_lower_ticks'],10**6)))
    return rays
def weight(ray,x,t):
    f,a,m=ray
    if f=='MIX23':return N(1-m)*H('K2',a,x,t)+N(m)*H('K3',a,x,t)
    return H(f,a,x,t)
def charge(D,X,ray):
    f,a,m=ray
    if f=='MIX23':return N(1-m)*budget(D,X,'K2',a)+N(m)*budget(D,X,'K3',a)
    return budget(D,X,f,a)
def power(p,k):
    z=[1]
    for _ in range(k):z=mul(z,p)
    return z
@cache
def pieces(ray,x):
    f,a,mu=ray;u=[a*a-x*x,1];v=[0,4*x*x];j=add(mul(u,u),v)
    def part(n):
        num=add(*(times(mul(power(u,n-2*k),power(v,k)),(-1)**k*comb(n,2*k))for k in range(1+n//2)))
        return times(num,[0,a,2*a**3,F(8,3)*a**5,F(16,5)*a**7][n]),power(j,n)
    if f=='MIX23':
        n2,_=part(2);n3,d=part(3)
        return add(times(mul(n2,j),1-mu),times(n3,mu)),d
    return part(int(f[-1]))
def region(ray,x,rhs):
    m=2 if not x else 4
    if ray[0] in ('USINH','SECH1'):
        def signed(k):
            v=m*weight(ray,x,F(k,GRID))-N(rhs)
            return 1 if v.a>0 else -1 if v.b<0 else 0
        s0=signed(0)
        assert s0!=0,'Refine the uncertainty at the axis before certifying components.'
        if s0<0:return [],[]
        lo,hi=0,GRID
        while signed(hi)>0:hi*=2
        while hi-lo>1:
            mid=(lo+hi)//2
            if signed(mid)>0:lo=mid
            else:hi=mid
        assert signed(hi)<0
        return [(0,lo)],[(0,hi)]
    n,d=pieces(ray,x);p=primitive(add(times(n,m),times(d,-rhs)))
    for t in [F(0),F(3,8),F(4,5)]:
        lhs=m*weight(ray,x,t)-N(rhs)
        assert sign_at(p,t.numerator*t.numerator,t.denominator*t.denominator)==(1 if lhs.a>0 else -1 if lhs.b<0 else 0)
    return bands(p)
def parse_rays(D,X):
    rows=[]
    for ray in params():
        val=charge(D,X,ray);lo,hi=box(val,TOLL)
        # Round the safe budget outward again before isolating narrow endpoints.
        hi+=10000
        assert 0<lo<=hi
        rows.append((ray,F(hi,TOLL),[ray[0],str(ray[1]),str(ray[2]),lo,hi]))
    return rows
def upper_threshold(ray,rhs,b1):
    def ok(k):
        x=F(k,GRID)-F(1,2)
        return bool((2*weight(ray,x,0)+2*weight(ray,x if b1 is None else b1-F(1,2),0)-N(rhs)).a>0)
    l,h=GRID//2,GRID
    if ok(l):return l
    if not ok(h):return None
    while h-l>1:
        q=(l+h)//2
        if ok(q):h=q
        else:l=q
    return h
def group(sets):
    fs=sorted({z[0][0] for z in sets})
    return {f:[i for i,(r,_,_) in enumerate(sets) if r[0]==f] for f in fs}|{'CONE':list(range(len(sets)))}
def output(name,obj):
    (HERE/name).write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
def main():
    allr={};quads=[];reps=[];scsv=[];pcsv=[]
    for D in DS:
        X=D*D if D<=20011 else 50000000
        rs=parse_rays(D,X);key=f'{D}@{X}';allr[key]=[v for _,_,v in rs];groups=group(rs)
        for beta in AXIS:
            x=beta-F(1,2);ans=[region(ray,x,rhs)for ray,rhs,_ in rs];summary={}
            for f,ids in groups.items():
                pos=union(b for i in ids for b in ans[i][0]);out=union(b for i in ids for b in ans[i][1])
                chosen=next((i for i in ids if pos and ans[i][0] and ans[i][0][0][0]==0 and ans[i][0][0][1]==pos[0][1]),None)
                t=pos[0][1] if pos and pos[0][0]==0 else 0
                summary[f]=dict(inner=pos,outer=out,axis_lower_tick=t,endpoint_ray=chosen)
                scsv.append((D,X,str(beta),f,t,GRID,chosen if chosen is not None else ''))
            quads.append(dict(key=key,beta=str(beta),branches=summary,per_ray_inner=[v[0]for v in ans]))
    for D in PAIRS:
        x0=D[0]*D[1] if D[0]<10000 else 50000000
        for X in ([x0,min(isqrt(x0**3),25000000)] if D==(163,427) else [x0]):
            rs=parse_rays(D,X);key=f'{D[0]}_{D[1]}@{X}';allr[key]=[v for _,_,v in rs];groups=group(rs)
            for b1 in [None]+[F(v,100) for v in (51,55,65,75,85,95,99)]:
                tops=[upper_threshold(ray,rhs,b1)for ray,rhs,_ in rs];summ={}
                for f,ids in groups.items():
                    choices=[(tops[i],i) for i in ids if tops[i] is not None]
                    winner=min(choices)if choices else (None,None)
                    summ[f]=winner;pcsv.append((*D,X,'diagonal' if b1 is None else str(b1),f,*winner,GRID))
                reps.append(dict(key=key,beta1='diagonal'if b1 is None else str(b1),families=summ))
    output('maps.json',dict(evidence_class='CERTIFIED_FINITE',beta_ordinate_scale=GRID,budget_scale=TOLL,rays=allr,vertical=quads,repulsion=reps))
    for path,header,data in [('height_sections.csv',['D','X','beta','family','height_lower_tick','scale','ray'],scsv),('repulsion.csv',['D1','D2','X','beta1','family','beta2_upper_tick','ray','scale'],pcsv)]:
        with (HERE/path).open('w')as f:w=csv.writer(f,lineterminator='\n');w.writerow(header);w.writerows(data)
if __name__=='__main__':main()
