"""Small/all prime-head cap calibration with exact primal-dual repricing."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from hashlib import sha256
import gzip,json,zipfile
from functools import cache
from solver import geom,apply,check,np
from forecast import readw,primes
from math import isqrt
from reuse import bounds,embed_dual,embed_primal
from signs import exact as exact_sign,spath
exact_sign=cache(exact_sign)
HERE=Path(__file__).resolve().parent;BASE=HERE.parent;CERT=HERE/'certificates'
def path(c):return CERT/('_'.join(map(str,c))+'.gz')
def scope(F1,identity):
    rr={identity(r):F(r['min_P1']) for r in F1['grid_A'] if r['N']>=1024}
    price={tuple(r['case']):F(r['positive_lower'])for r in F1['positive_lower_only']}
    for p in sorted((HERE/'signs').glob('*.gz')):
        c=tuple(map(int,p.stem.split('_')));price[c]=exact_sign(c)
    for p in sorted(CERT.glob('*_0.gz')):
        c=tuple(map(int,p.stem.split('_')));d=geom(c);x,y=readw(p);assert check(d,x,y)
        rr[c]=sum(v*int(d[2][j]) for j,v in x.items())
    for n in (1024,2048,4096,8192,16384,32768):
        for w in (2,6):
            for o in (0,1):
                ks={4} if not o else set()
                for r in F1['first_zeros']:
                    if (r['N'],r['W'],r['collar'])==(n,w,('BUF','BUF+')[o]) and r['exact_first_zero'] is not None:ks.add(r['exact_first_zero'])
                for k in sorted(ks):
                    for l in range(4):
                        c=(n,w,0,l,o,k,0);lo,hi=bounds(c)
                        zs=[];ps=[]
                        for s,v in sorted({**price,**rr}.items()):
                            if s[:3]!=c[:3]:continue
                            a,b=bounds(s)
                            if not v and a>=lo and b<=hi and s[3]>=l:zs.append(s)
                            if v and a<=lo and b>=hi and s[3]<=l:ps.append(s)
                        assert not (ps and zs)
                        yield c,zs,ps
def archived(g):
    return json.loads(g.read(next(p for p in g.namelist() if p.endswith('/receipts/w1_tau.json'))))['rows']
@cache
def audit(c):
    x,y=readw(path(c));D=geom(c);assert check(D,x,y),(c,'price');assert -1 not in D[3]
    return sum((z*int(D[2][j]) for j,z in x.items()),F()),sha256(path(c).read_bytes()).hexdigest()
@cache
def law_mass(s,mode):
    n=s[0]
    p=path(s) if s[6] or path(s).exists() else BASE/'w1/certificates'/path(s).name
    x,_=readw(p);keys=geom(s)[3];cut=n if mode==2 else isqrt(2*n);pg=primes(n)
    assert all(int(keys[j])!=-1 for j in x)
    return sum((v for j,v in x.items() if 1< -int(keys[j])<=cut and -int(keys[j]) in pg),F())
def outward(c,zs,priced):
    n,w,_,l,o,k,mode=c;lo,hi=bounds(c)
    lb=F();lbref=None;valid_primal=list(zs)
    if spath(c).exists():lb=exact_sign(c);lbref=c
    for s in priced:
        if s[:3]!=c[:3]:continue
        a,b=bounds(s)
        if s[6]<=mode and s[3]<=l and a<=lo and hi<=b:
            v,_=audit(s)
            if v>lb:lb,lbref=v,s
        if s[3]>=l and lo<=a and b<=hi:valid_primal.append(s)
    if not valid_primal:return lb,lbref,None,None
    # Sort on geometry proximity and evaluate a few deterministic feasible laws.
    valid_primal=sorted(set(valid_primal),key=lambda s:(abs(s[3]-l),abs(s[5]-k),int(s[4]!=o),s))
    best=min((law_mass(s,mode),s) for s in valid_primal[:6])
    assert lb<=best[0]
    return lb,lbref,best[0],best[1]
def run_tau(F1,commit,dump,physical,identity):
    v18=next((BASE/'inputs').glob('*v18*.zip'))
    with zipfile.ZipFile(v18) as Z:history={(r['N'],r['W'],r['k']):r for r in archived(Z) if 'denominators' in r}
    rows=[];parity=0;high=[];cap_uppers=[];counts=defaultdict(int)
    paid=[tuple(map(int,p.stem.split('_'))) for p in sorted(CERT.glob('*_[12].gz'))]
    for c,zs,ps in scope(F1,identity):
        n,w,g,l,o,k,_=c;P,Sm=physical(n)
        ph={'small':Sm[w],'all':sum(r[1]for r in P[w].values())};assert min(ph.values())>0
        rec=dict(case=list(c),denominators=ph);rows.append(rec)
        if ps:
            rec.update(disposition='positive before adding any cap',source_positive_case=list(ps[0]));counts['positive_geometries']+=1;continue
        available=any(path((*c[:6],mode)).exists() for mode in (1,2))
        if not zs and not available:
            rec['disposition']='zero-face feasibility unresolved';counts['unresolved_zero_face']+=1;continue
        rec['disposition']='zero-prime face nonempty'
        if zs:rec['source_zero_case']=list(zs[-1])
        counts['zero_geometries']+=1
        for mode,label in ((1,'small'),(2,'all')):
            q=(*c[:6],mode);d=ph[label]
            if path(q).exists():
                mass,dig=audit(q);tau=mass/d;rec[label]=dict(mass=str(mass),ratio=str(tau),exact=True,witness=path(q).name,witness_sha256=dig)
                counts['exact_objectives']+=1;cap_uppers.append((tau,c,label))
                if not o and l==0 and (n,w,k) in history:
                    parent=history[n,w,k];assert F(parent[label]['lower'])==F(parent[label]['upper'])==tau and F(parent['denominators'][label])==d
                    rec[label]['v18_exact_parity']=True;parity+=1
                if tau>2:high.append((tau,c,label))
            else:
                lo,ls,hi,hs=outward(q,zs,paid)
                rec[label]=dict(exact=bool(hi is not None and hi==lo),mass_lower=str(lo),mass_upper=None if hi is None else str(hi),
                    ratio_lower=str(lo/d),ratio_upper=None if hi is None else str(hi/d),lower_source=None if ls is None else list(ls),upper_source=None if hs is None else list(hs))
                if hi is not None:cap_uppers.append((hi/d,c,label))
                if rec[label]['exact']:
                    rec[label]['mass']=str(lo);rec[label]['ratio']=str(lo/d);counts['exact_objectives']+=1
                    if lo/d>2:high.append((lo/d,c,label))
                else:counts['open_objectives']+=1
    dump('w1_tau.json',dict(evidence_class='RETROSPECTIVE_CONTROL',forecast_seal=commit,definition='min prime-head mass with P1=0 divided by matching physical mixed-semiprime mass, small h<=isqrt(2N) or all h<=N',scope='Union of BUF(4) and certified exact L0/L3 first-zero widths in each collar. Five unresolved L3 first-zero widths are listed in F1, outside this identified-geometry table.',
        counts=dict(counts),upper_ratios_checked=len(cap_uppers),all_recorded_upper_ratios_below_two=all(h<2 for h,c,l in cap_uppers),maximum_recorded_upper=dict(ratio=str(max(cap_uppers)[0]),case=list(max(cap_uppers)[1]),mode=max(cap_uppers)[2]),v18_matching_ratio_count=parity,strictly_above_two=len(high),largest_above_two=(dict(ratio=str(max(high)[0]),case=list(max(high)[1]),mode=max(high)[2]) if high else None),rows=rows))
