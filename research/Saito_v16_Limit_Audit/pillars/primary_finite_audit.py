"""Independently assemble and check native candidate bases at different true-log proxies.

The archive's generic rational arithmetic binary is used only to suggest rational vectors.
The checker multiplies both original and transposed matrices back using Python Fraction,
and tests the dual on every raw head-smooth integer through U.
"""
import argparse,json,math,subprocess,tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import cache
from pathlib import Path

from pillar_gears_audit import S,T,logint,shell,heron,groups,sieve,primes,factor,divisors,ceil

def transpose(cols):
    a=[{}for _ in cols]
    for j,col in enumerate(cols):
        for i,v in col.items():a[i][j]=v
    return a
def ratio(v):return f"{v.numerator:x}/{v.denominator:x}"
def vector(a,b,exe):
    n=len(a);assert len(b)==n
    lines=[str(n)]
    for row,bb in zip(a,b):lines.append(' '.join([str(len(row)),*(' '.join([str(j),ratio(v)])for j,v in row.items()),ratio(bb)]))
    proc=subprocess.run([str(exe)],input='\n'.join(lines),text=True,capture_output=True,check=True)
    def cast(z):
        u,_,v=z.partition('/');return F(int(u,16),int(v,16)if v else 1)
    x=[cast(s)for s in proc.stdout.splitlines()]
    assert len(x)==n and all(sum((v*x[j]for j,v in a[i].items()),F())==b[i] for i in range(n))
    return x
@cache
def dmeta(n,w):
    Q=2*n;U=n*(n+2)
    ds=[d for d in range(1,Q+1)if math.gcd(d,w)==1 and (d<=n or sieve(Q)[d]!=d)]
    sp=sieve(U);hp=[1]*(U+1);legal=[]
    for d in range(2,U+1):
        hp[d]=max(sp[d],hp[d//sp[d]])
        if hp[d]<=n and math.gcd(w,d)==1:legal.append(d)
    return ds,dict(zip(ds,range(len(ds)))),legal
@cache
def idx(d,n):
    return divisors(factor(d,n),2*n)
@cache
def price(d,n):
    lo,hi=logint(n*n);a,b=logint(d)
    return lo-b,hi-a
def one(n,w,fam,fixed,doc,expected,exe):
    ds,idxmap,legal=dmeta(n,w)
    mom,Blo,Bhi=shell(n,w);groups_sorted=sorted(groups(n,w,fam),key=min)
    raw={d:i for i,g in enumerate(groups_sorted) for d in g}
    H=[sum((F(2*n,d)for d in g),F())for g in groups_sorted]
    is_free=[fixed is None or all(sieve(n)[d]==d for d in g)for g in groups_sorted]
    s=len(ds);ng=len(H);size=s+1+ng
    eps=F(1,1<<94)
    eq=[mom[d] for d in ds]+[Bhi+4*eps]+[0 if free else fixed*h-2*eps for free,h in zip(is_free,H)]
    labels=[(t,int(d))for t,d in doc['basis']]
    assert len(set(labels))==size==len(labels)
    col=[]
    for tag,d in labels:
        if tag=='r':
            assert 0<=d<size;v={d:1}
        elif tag=='C':
            assert d==0;v={s+1+i:-h for i,h in enumerate(H)if is_free[i]}
        else:
            assert 1<d<=n*(n+2) and math.gcd(d,w)==1
            ff=factor(d,n);assert all(p<=n and p**e<=2*n for p,e in ff)
            v={idxmap[u]:1 for u in idx(d,n)}
            if tag=='x':
                c=F(price(d,n)[0],S);v.update({s:c,s+1+raw[d]:c})
            else:assert tag=='s'
        col.append(v)
    a=transpose(col);x=vector(a,eq,exe)
    assert all(q>=0 and not (q and t=='r' and d<=s)for q,(t,d)in zip(x,labels))
    masses={d:q for q,(t,d)in zip(x,labels)if t=='x' and q}
    gplus=[F(0)for _ in H];gsumlo=F(0)
    for d,amt in masses.items():
        lo,hi=price(d,n);gplus[raw[d]]+=amt*F(hi,S);gsumlo+=amt*F(lo,S)
    assert gsumlo>Bhi
    up=max(g/h for h,g,free in zip(H,gplus,is_free)if free)
    assert all(free or g<=fixed*h for h,g,free in zip(H,gplus,is_free))
    # For each x the legal smooth key d makes it possible to reduce the charge
    # exactly to B without changing incidence or increasing any cap.
    cost=[int(key==('C',0))for key in labels]
    y=vector(col,cost,exe)
    qd=[math.floor(yj*S)for yj in y[:s]]
    vv=math.floor(y[s]*S);ww=[max(0,math.floor(-u*S))for u in y[s+1:]]
    # The global maximum is evaluated directly on raw legal integers. O(U log Q).
    U=n*(n+2);score=[qd[0]]*(U+1)
    for d,coef in zip(ds[1:],qd[1:]):
        if coef:
            for j in range(d,U+1,d):score[j]+=coef
    worst=max(max(score[k]for k in legal)*S,0)
    for d,g in raw.items():
        net=vv-ww[g];lo,hi=price(d,n);worst=max(worst,score[d]*S+max(net*lo,net*hi))
    # Receivers require exact incidence and B. Positive possible column scores
    # cost at most the normalization mass times this global maximum.
    numer=sum(F(v,S)*mom[d]for d,v in zip(ds,qd))+min(F(vv,S)*Blo,F(vv,S)*Bhi)-F(worst,S*S)*mom[1]
    if fixed:numer-=sum(F(wt,S)*fixed*h for wt,h,free in zip(ww,H,is_free)if not free)
    den=sum(F(wt,S)*h for wt,h,free in zip(ww,H,is_free) if free);assert den>0
    lo=numer/den
    actual=[math.floor(lo*T),ceil(up*T)]
    assert actual==expected,(n,w,fam,str(fixed),actual,expected)
    return dict(family=fam,fixed=str(fixed)if fixed else None,tick_interval=actual)
def batch(inp):
    n,w,exe,root,r=inp; rows=[]
    for rec in r['cases']:
        if 'Cstar_ticks'not in rec:continue
        f=rec['family'];fx=F(rec['other'])if rec['other'] else None
        p=root/f"pillar_lp/witnesses/{n}_{w}_{f}_{'105' if fx else 'unit'}.json"
        rows.append(one(n,w,f,fx,json.loads(p.read_bytes()),rec['Cstar_ticks'],exe))
    return dict(N=n,W=w,case_count=len(rows),rows=rows)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('package',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--workers',type=int,default=2);args=ap.parse_args()
    root=args.package.resolve();rs=json.loads((root/'pillar_lp/prospective.json').read_bytes())['rows']
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'suggest';subprocess.run(['c++','-O3','-std=c++17',str(root/'pillar_lp/eliminate.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        job=[(r['N'],r['W'],exe,root,r)for r in rs if r['N']in(128,144,216,256,512,1024) and any('Cstar_ticks'in q for q in r['cases'])]
        with ProcessPoolExecutor(max_workers=args.workers)as pool:rows=list(pool.map(batch,job))
    assert sum(r['case_count']for r in rows)==78
    args.output.write_text(json.dumps({'primary_finite':rows,'rechecked_one_tick':78},indent=2,sort_keys=True)+'\n')
if __name__=='__main__':main()
