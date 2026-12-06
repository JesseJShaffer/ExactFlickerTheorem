"""Independent per-address reconstruction. Arguments: extracted v16 root, output JSON."""
import csv,json,subprocess,sys,tempfile
from collections import Counter
from decimal import Decimal,localcontext
from fractions import Fraction as F
from functools import cache
from math import gcd,prod,isqrt
from pathlib import Path

UNIT=10**60
@cache
def logbox(n):
    with localcontext() as ctx:
        ctx.prec=80
        # Decimal.ln is correctly rounded, absolute error <10^-77 for these positive integers.
        value=int(Decimal(n).ln()*UNIT)
    return value-1,value+2
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def minus(a,b):return a[0]-b[1],a[1]-b[0]
def scale(a,k):return a[0]*k,a[1]*k
def ratio(a,b):
    assert b[0]>0
    v=[F(x,y) for x in a for y in b]
    return min(v),max(v)
def ceil(x):return -(-x.numerator//x.denominator)
def inside(pair,scale_old,ref,unit=UNIT):
    assert F(pair[0],scale_old)<=F(ref[0],unit)<=F(ref[1],unit)<=F(pair[1],scale_old),(pair,ref)
def overlaps(pair,scale_old,ref,unit=UNIT):
    # Different correct enclosures may touch or only partly intersect at an exact integer.
    assert max(F(pair[0],scale_old),F(ref[0],unit))<=min(F(pair[1],scale_old),F(ref[1],unit))
def shape(d):
    k=2;factor=[];x=d
    while k*k<=x:
        while x%k==0:factor.append(k);x//=k
        k+=1
    if x>1:factor.append(x)
    return 0 if len(factor)==1 else 1 if len(set(factor))==1 else 2
def cuts(xs,pct):
    return xs[(len(xs)*pct+99)//100-1]
def closest(m,fs):
    divisors={1}
    for p in fs:divisors|={p*d for d in divisors}
    under=max(d for d in divisors if d*d<=m)
    return under,m//under
def main(root,out):
    load=lambda n:json.loads((root/'gears'/n).read_bytes())
    ph=load('physical.json');arch={r['N']:r for r in ph['rows']};A=ph['scale']
    fore=load('pillar_forecast.json');pre={r['N']:r for r in fore['rows']}
    S0=fore['scale']
    stage={};tail={}
    with (root/'gears/stages.csv').open() as f:
        for row in csv.DictReader(f):
            v={k:int(x) for k,x in row.items()};stage[v['N'],v['W'],v['r']]=v
    with (root/'gears/terminal_tail.csv').open() as f:
        for row in csv.DictReader(f):
            v={k:int(x) for k,x in row.items()};tail[v['N'],v['W'],v['m']]=v
    dyad={2**k for k in range(5,16)};fibs=[0,1]
    for _ in range(21):fibs.append(sum(fibs[-2:]))
    ns=sorted(dyad|set(fibs[11:23])|{216,900,30030});assert set(ns)==set(arch)
    shapes={d:shape(d) for d in range(2,max(ns)+1)}
    checks=Counter();samples=[];summary=[]
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'trial'
        subprocess.run(['c++','-O2','-std=c++17',str(Path(__file__).with_name('factors.cpp')),'-o',str(exe)],check=True)
        for n in ns:
            L=n*n;U=(n+1)**2-1
            data=subprocess.check_output([exe,str(n)],text=True)
            facts={}
            for line in data.splitlines():
                m,*fs=map(int,line.split());assert prod(fs)==m;facts[m]=fs
            assert sorted(facts)==list(range(L+1,U+1));checks['address_factorizations']+=len(facts)
            P=sum(len(v)==1 for v in facts.values())
            assert P==arch[n]['P']
            mx=Counter(m//fs[-1] for m,fs in facts.items() if len(fs)>1 and fs[-1]>n)
            assert dict(mx)=={int(k):v for k,v in pre[n]['mixed_counts'].items()}
            last={}
            for w in (2,6,30,210):
                q=pre[n]['pillars'][str(w)];pv=arch[n]['wheel'][str(w)]
                entries=[(m,fs)for m,fs in facts.items() if gcd(m,w)==1]
                M=len(entries);assert M==q['M']==pv['C'];rough={};T=Counter();H=Counter()
                ex=Counter();res=(0,0)
                for m,fs in entries:
                    ex.update(p for p in fs if p<=n)
                    T.update(p for p in set(fs) if p<=n)
                    if len(fs)>1:H[fs[0]]+=1;rough[m]=fs
                    if fs[-1]<=n:res=plus(res,minus(logbox(m),logbox(L)))
                assert ex=={int(k):v for k,v in q['head_exponents'].items()}
                K=(0,0)
                for p,e in ex.items():K=plus(K,scale(logbox(p),e))
                B=minus(scale(logbox(L),M),K);G=[(0,0)]*3;h=[(0,0)]*3
                for d in range(2,n+1):
                    if gcd(d,w)!=1:continue
                    j=shapes[d];c=2*n*UNIT;h[j]=plus(h[j],(c//d,-(-c//d)))
                    G[j]=plus(G[j],scale(minus(logbox(L),logbox(d)),mx[d]))
                gb=plus(plus(G[0],G[1]),G[2]);hb=plus(plus(h[0],h[1]),h[2])
                for key,re in [('K',K),('B',B),('G',gb),('H',hb)]:overlaps(q[key],S0,re)
                overlaps(pv['R_ticks'],A,res)
                c=[ratio(a,b) for a,b in zip(G,h) if b[0]]
                cl=max(p[0] for p in c);cu=max(p[1] for p in c)
                overlaps(q['cap_models']['Global']['common_C'],S0,(cl,cu),1)
                bounds=ratio((B[0]-cu*hb[1],B[1]-cl*hb[0]),logbox(L))
                recovered=[max(0,ceil(v))for v in bounds]
                assert recovered[0]==q['cap_models']['Global']['count_lower']
                if recovered[0]!=recovered[1]:
                    assert len(c)==1 and res==(0,0) and recovered[0]==P,(n,w,recovered)
                    checks['integer_boundary_global_exact_identity']+=1
                d0=ratio(minus(B,gb),logbox(L))
                assert ceil(d0[0])==P
                if ceil(d0[0])!=ceil(d0[1]):
                    assert res==(0,0)
                    checks['integer_boundary_individual_exact_identity']+=1
                overlaps((0,0),1,minus(plus(scale(logbox(L),P),gb),plus(B,res)))
                checks['global_pricing_cells']+=1
                if n==32768:last[w]={'P':P,'common_floor':recovered[0]}
                if 'stages' not in pv:continue
                hp=[d for d in range(2,n+1) if shapes[d]==0 and w%d]
                S=M
                for p in hp:
                    piv=stage.pop((n,w,p));prior=T[p]-H[p];a=S-H[p]
                    rebuilt=(M,T[p],M-S,prior,H[p],S,a,p*T[p]-M,p*prior-(M-S),p*H[p]-S,p*a)
                    assert rebuilt==tuple(piv[k]for k in ('C','T','B','prior_hits','H','S','S_after','phase_num','prior_num','delta_num','r_times_S_after'))
                    S=a;checks['stage_rows']+=1
                assert S==P
                owners=sorted(fs[0] for fs in rough.values());qs={str(k):cuts(owners,k)for k in (50,75,90,95,99)}
                assert qs==pv['quantiles']
                st=[[0,0],[0,0]];ties=[0,0];bad=[]
                for m,fs in rough.items():
                    p=fs[0];flags=[p>qs['90'],p**3>L]
                    if p==qs['90']:ties[0]+=len(fs)==2;ties[1]+=1
                    for j,flag in enumerate(flags):
                        if flag:st[j][0]+=int(len(fs)==2);st[j][1]+=1
                    if any(flags):
                        y,z=closest(m,fs)
                        tt=tail.pop((n,w,m));assert (y,z,p,len(fs),*map(int,flags))==tuple(tt[k]for k in ('Y_sq','Z_sq','least_prime','Omega','above_q90','above_N_two_thirds'))
                        checks['terminal_rows']+=1
                    assert not (flags[1] and len(fs)>2) or fs==[p,p,p]
                    if flags[0] and len(fs)>2 and len(bad)<2:bad.append([m,fs])
                assert st==pv['tail_semiprimes_over_total']
                summary.append(dict(N=n,W=w,q90=qs['90'],strict=st[0],inclusive=[a+b for a,b in zip(st[0],ties)],cube_cut=st[1],examples=bad))
            if last:samples.append(last)
    assert not stage and not tail
    output={'evidence':'direct physical integer divisions and independent decimal price enclosures','checks':checks,'largest':samples[0],'tails':summary}
    out.write_text(json.dumps(output,indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
