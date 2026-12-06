"""Exact binomial-basis divisor substitution and complete finite pointwise separation."""
from array import array
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import groupby
from math import comb,prod
from pathlib import Path
import json,os,struct,subprocess,tempfile
from geometry import FACES,HEAD
HERE=Path(__file__).resolve().parent
AB=[(t-b,b) for t in range(6) for b in range(t+1)]+[(6,0),(7,0)]


def C(n,k):
    return comb(n,k) if 0<=k<=n else 0


@cache
def features(l,t,h):
    return tuple(C(t,a-l)*C(h,b-t) for a,b in AB)


def shape(d):
    l=t=h=0
    for p in HEAD:
        e=0
        while d%p==0:e+=1;d//=p
        if e==1:l+=1
        if e>=2:t+=1;h+=e-2
    return (l,t,h) if d==1 else None


def lattice(n):
    U=n*n+2*n;rows=[]
    pref=1
    for r in range(len(HEAD)+1):
        if r:pref*=HEAD[r-1]
        v=pref;s=0
        while v<=U:
            if r or s:rows.append(((r,s),tuple(C(r,a)*C(s,b) for a,b in AB)))
            s+=1;v*=2
    return rows


def head_divisors(m):
    ds=[(1,0,0,0)]
    for p in HEAD:
        q=p
        prev=tuple(ds);e=1
        while m%q==0:
            ds.extend((d*q,l+int(e==1),t+int(e>=2),h+max(0,e-2)) for d,l,t,h in prev)
            q*=p;e+=1
    return ds


def prices(n):
    L=n*n;U=L+2*n;W=2*n
    denom=1
    facs={}
    for p in HEAD:
        pe=1;e=0
        while pe*p<=U:pe*=p;e+=1
        denom*=pe;facs[p]=e
    # Virtual full expansion caps each individual p-adic valuation at floor(log_p U).
    # Terms whose product exceeds the physical ceiling still have canonical charge.
    pools={(0,0,0): F(1)}
    for p,k in facs.items():
        nxt=defaultdict(F)
        for (l,t,h),v in pools.items():
            nxt[l,t,h]+=v
            if l+t>=7:continue
            nxt[l+1,t,h]+=v/p
            for j in range(2,k+1):
                key=(l,t+1,h+j-2)
                if l+t+1<=5:nxt[key]+=v/(p**j)
        pools=nxt
    full={key:[v,v] for key,v in pools.items()}
    counts=defaultdict(int);spec={}
    for m in range(L+1,U+1):
        for d,l,t,h in head_divisors(m):
            counts[d]+=1;spec[d]=(l,t,h)
    for d,hits in counts.items():
        key=spec[d]
        if key in full:full[key][1]+=abs(F(hits,W)-F(1,d))-F(1,d)
    split=defaultdict(lambda:[F(),F()])
    for d in range(1,W+1):
        key=shape(d)
        if key is None:continue
        q=F(1,d);gap=F(U//d-L//d,W)-q
        split[key][0]+=q;split[key][1]+=abs(gap)
    def collapse(book):
        out=defaultdict(lambda:[F(),F()])
        for key,(m,gap) in book.items():
            v=features(*key)
            if not any(v):continue
            out[v][0]+=m;out[v][1]+=gap
        return dict(sorted(out.items()))
    return {'full':collapse(full),'supported':collapse(split)}


def compile_profiles(binary):
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(HERE/'profiles.cpp'),'-o',str(binary)],check=True)


def rows_from(binary,n,dst):
    observed=subprocess.check_output([str(binary),str(n),str(dst)],text=True)
    # Independent, largest-prime recursion counts all possible head parts, including 1.
    U=n*n+2*n
    @cache
    def stats(k,b):
        if not k:return (1,1)
        n0=s0=0;p=HEAD[k-1];q=1
        while q<=b:
            h,total=stats(k-1,b//q)
            n0+=h;s0+=q*total;q*=p
        return n0,s0
    a=stats(len(HEAD),U)
    assert tuple(map(int,observed.split()))==a
    rows=read_rows(dst)
    for mark in rows[::max(1,len(rows)//70)]:
        vec=[0]*len(AB)
        for d,l,t,h in head_divisors(mark[0]):
            if d<=2*n:
                for j,v in enumerate(features(l,t,h)):vec[j]+=v
        assert vec==list(mark[1:])
    return rows,a


def read_rows(path):
    return list(struct.iter_unpack('<24i',path.read_bytes()))


def view(book,ii):
    p=defaultdict(lambda:[F(),F()])
    for a,(m,e) in book.items():
        v=tuple(a[i] for i in ii)
        if any(v):
            p[v][0]+=m;p[v][1]+=e
    return dict(sorted(p.items()))


def coordinates(degree,dimensions):
    return tuple(i for i,(a,b) in enumerate(AB) if a+b<=degree and (dimensions==2 or b==0))


def dot(x,y):
    return sum((a*b for a,b in zip(x,y) if a and b),0)


def cover(v):
    den=1
    for a in v:den*=F(F(a).denominator,den).numerator
    return [int(a*den) for a in v],den


def candidate_check(n,row,atoms,mat):
    ii=coordinates(row['degree'],row['dimensions'])
    cs=list(map(F,row['c']));x,den=cover(cs)
    assert len(cs)==len(ii) and cs[0]==1
    rows={tuple(v[i] for i in ii) for (r,s),v in lattice(n) if r or row.get('formal_lattice',True)}
    if row['scope']=='supported':
        rows.update(tuple(v[i+1] for i in ii) for v in atoms)
    assert max(dot(v,x) for v in rows)<=0
    basis=view(mat,ii)
    main=sum(m*dot(v,cs) for v,(m,e) in basis.items())
    loss=sum(e*abs(dot(v,cs)) for v,(m,e) in basis.items())
    physical=row['goal']=='physical'
    upper=[F() for i in ii]
    for v,(m,e) in basis.items():
        q=dot(v,cs)
        if physical:
            if q:sg=1 if q>0 else -1
            else:sg=F(row.get('zero_subgradient',{}).get(','.join(map(str,v)),-1))
            assert -1<=sg<=1
            price=m-sg*e
        else:price=m
        for j,z in enumerate(v):upper[j]+=z*price
    for vv,price in row['constraints']:
        v=tuple(vv);y=F(price)
        assert v in rows and y>=0 and dot(v,x)==0
        for j,z in enumerate(v):upper[j]-=z*y
    assert all(x==0 for x in upper[1:]) and upper[0]==(main-loss if physical else main)
    return {'degree':row['degree'],'dimensions':row['dimensions'],'scope':row['scope'],'goal':row['goal'],
            'verified_feasible_constraints':len(rows),'canonical':str(main),'physical_main_minus_l1':str(main-loss),
            'c':row['c'],'evidence_class':'CERTIFIED_FINITE','exact_optimum':str(upper[0])}


def fixed_faces(n,atoms,mats):
    ii=coordinates(7,1)
    ans={}
    for f,cc in FACES.items():
        cs=[F(cc[a],cc[0]) if a<len(cc) else F() for a,b in (AB[i] for i in ii)]
        x,den=cover(cs);record={}
        for scope in ('full','supported'):
            basis=view(mats[scope],ii)
            main=sum(m*dot(v,cs) for v,(m,e) in basis.items())
            loss=sum(e*abs(dot(v,cs)) for v,(m,e) in basis.items())
            hit=None;top=0;correction=F()
            if scope=='supported':
                for v in atoms:
                    row=[v[i+1] for i in ii];val=dot(row,x)
                    if val>top:top=val;hit=v[0]
                    if val>0:correction=max(correction,F(val,den*row[1]))
            safe=list(cs);safe[1]-=correction
            safe_main=sum(m*dot(v,safe) for v,(m,e) in basis.items())
            safe_loss=sum(e*abs(dot(v,safe)) for v,(m,e) in basis.items())
            record[scope]={'raw_canonical':str(main),'raw_main_minus_l1':str(main-loss),
                'pointwise_valid':not top,'max_false_score':str(F(top,den)),'witness_head_part':hit,
                'single_linear_repair':str(correction),'safe_canonical':str(safe_main),
                'safe_main_minus_l1':str(safe_main-safe_loss)}
        ans[f]=record
    return ans


def produce():
    results=[]
    with tempfile.TemporaryDirectory() as tmp:
        out=Path(tmp);binary=out/'profiles'
        compile_profiles(binary)
        for n in (256,1024,4096):
            atoms,checks=rows_from(binary,n,out/'qtable')
            mats=prices(n)
            proposals=json.loads((HERE/f'lp_{n}.txt').read_bytes())
            rows={}
            for key,row in proposals.items():
                rows[key]=candidate_check(n,row,atoms,mats[row['scope']])
            if n==256:
                # All realizable ranks are at most six, while the independent
                # canonical head law has positive sevenfold incidence.
                ii=coordinates(7,1)
                assert max(r for (r,s),_ in lattice(n))==6
                basis=view(mats['full'],ii)
                profit=sum(v[-1]*m for v,(m,e) in basis.items())
                assert profit>0
                rows['full/7/1/canonical']={'evidence_class':'PROVED_EXACT',
                    'status':'unbounded','feasible_base':'1-r','recession_direction':'choose(r,7)',
                    'canonical_gain_per_unit':str(profit)}
            assert len(rows)==28, (n,len(rows))
            results.append({'N':n,'Q':2*n,'head_ceiling':53,
                'source_parts_including_one':checks[0],'source_part_sum':checks[1],
                'different_projected_profiles':len(atoms),'literal_lattice_cells_excluding_origin':len(lattice(n)),
                'impossible_zero_species_cells':sum(r==0 for (r,s),_ in lattice(n)),
                'literal_1d_feasibility':'infeasible: (0,1) and normalization force 1<=0',
                'controls':fixed_faces(n,atoms,mats),'optima':rows})
    return {'evidence_class':'CERTIFIED_FINITE','rows':results}


if __name__=='__main__':
    (HERE/'w2c.json').write_text(json.dumps(produce(),sort_keys=True,separators=(',',':'))+'\n')
