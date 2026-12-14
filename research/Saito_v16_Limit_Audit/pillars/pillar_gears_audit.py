"""Independent v16 numerical audit. Pass extracted v16 package and output JSON. No v16 imports."""
import argparse, csv, json, math
from bisect import bisect_left, bisect_right
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import cache
from itertools import accumulate
from pathlib import Path

S = 1 << 150
T = 1 << 66
def ceil(x): return -((-x.numerator)//x.denominator)
def fmt(x,scale=9):
    return f"{Decimal(x.numerator)/Decimal(x.denominator):.{scale}f}"
@cache
def logint(d):
    # Decimal.ln is correctly rounded to nearest-even. A whole last unit on
    # either side also covers exact powers and the zero logarithm.
    with localcontext() as c:
        c.prec=76; z=Decimal(d).ln(); u=Decimal(1).scaleb(z.as_tuple().exponent)
        center=F(z)*S; rad=F(u)*S
    return math.floor(center-rad),ceil(center+rad)
@cache
def sieve(n):
    f=list(range(n+1))
    for p in range(2,math.isqrt(n)+1):
        if f[p]==p:
            for j in range(p*p,n+1,p):
                if f[j]==j:f[j]=p
    return f
@cache
def primes(n):
    f=sieve(n);return tuple(p for p in range(2,n+1) if f[p]==p)
@cache
def factor(x,n):
    k=x; f=[]
    for p in primes(n):
        if p*p>k:break
        if k%p==0:
            e=0
            while k%p==0:k//=p;e+=1
            f.append((p,e))
    if k>1:f.append((k,1))
    assert math.prod(p**e for p,e in f)==x
    return f
def divisors(f,q):
    ds=[1]
    for p,e in f:
        old=ds.copy(); v=p
        for _ in range(e):
            if v>q:break
            ds.extend(k*v for k in old if k*v<=q);v*=p
    return ds
@cache
def shell(n,w):
    q=2*n; L=n*n; vals=list(range(L+1,L+q+1)); fs=[[] for _ in vals]
    for p in primes(n):
        for i in range((-L-1)%p,q,p):
            e=0
            while vals[i]%p==0: vals[i]//=p;e+=1
            fs[i].append((p,e))
    charge=Counter();mom=Counter()
    for i,(large,pw) in enumerate(zip(vals,fs)):
        m=L+i+1
        if math.gcd(m,w)!=1:continue
        assert math.prod(p**e for p,e in pw)*large==m
        if large>1: assert large>n
        mom.update(divisors(pw,q))
        for p,e in pw:charge[p]+=e
    l0,l1=logint(L)
    lo=mom[1]*l0-sum(e*logint(p)[1] for p,e in charge.items())
    hi=mom[1]*l1-sum(e*logint(p)[0] for p,e in charge.items())
    assert 0<lo<=hi
    return mom,F(lo,S),F(hi,S)

@cache
def heron(ps,k):
    # Independent minimax search with exact integer harmonic numerators.
    common=math.prod(ps); pre=list(accumulate((common//p for p in ps),initial=0))
    m=len(ps);total=pre[-1]
    delta=lambda i,j: abs(k*(pre[j]-pre[i])-total)
    if k==3:
        # At fixed i, the maximum of the two remaining deviations is
        # minimized by splitting nearest the midpoint of their combined mass.
        scaled=[2*v for v in pre];best=None
        for i in range(1,m-1):
            t=bisect_left(scaled,pre[i]+total,i+1,m)
            for j in {max(i+1,min(m-1,t-1)),max(i+1,min(m-1,t))}:
                score=max(delta(0,i),delta(i,j),delta(j,m))
                if best is None or score<best:best=score
        # The native deterministic tie convention minimizes the last split,
        # then the earlier splits in reverse order.
        kk=[3*v for v in pre]
        for j in range(2,m):
            if delta(j,m)>best:continue
            a=bisect_left(kk,max(total-best,3*pre[j]-total-best),1,j)
            if a<j and max(delta(0,a),delta(a,j))<=best:
                cuts=[0,a,j,m];break
        else: raise ValueError('no optimum cuts')
    else:
        # Exact exhaustive last-split dynamic program for the small primary grids.
        assert m<200
        prev={0:(0,())}
        for r in range(k):
            cur={}
            for j in range(r+1,m-(k-r-1)+1):
                cur[j]=min((max(s,delta(i,j)),(i,*ct)) for i,(s,ct) in prev.items() if i<j)
            prev=cur
        best=prev[m][0]
        # Recover lexicographically first reversed cuts among *all* feasible splits
        # at the optimum, including dominated smaller intermediate widths.
        reach=[{0:()}]
        for r in range(k):
            b={}
            for j in range(r+1,m-(k-r-1)+1):
                for i,ct in reach[-1].items():
                    if i<j and delta(i,j)<=best: b[j]=ct+(i,);break
            reach.append(b)
        cuts=list(reach[-1][m]) + [m]
    assert max(delta(i,j)for i,j in zip(cuts,cuts[1:]))==best
    return tuple(tuple(ps[i:j])for i,j in zip(cuts,cuts[1:]))
@cache
def groups(n,w,kind):
    allow=[d for d in range(2,n+1) if math.gcd(d,w)==1]
    if kind in ('Dyad','Fib','Lucas'):
        if kind=='Dyad':edges=[1<<j for j in range(1,n.bit_length()+1)]
        else:
            seq=[0,1] if kind=='Fib' else [2,1]
            while seq[-1]<=n:seq.append(seq[-1]+seq[-2])
            edges=sorted(set(v for v in seq if v>=3)|{3})
        bins={}
        for d in allow:bins.setdefault(bisect_right(edges,d),[]).append(d)
        v=list(bins.values())
        if len(v)>1 and len(v[-1])<5:v[-2:]=[v[-2]+v[-1]]
    elif kind=='Charge':v=[allow]
    elif kind=='PW':v=[[d]for d in allow]
    else:
        ps=[p for p in primes(n) if math.gcd(w,p)==1];pows=set()
        for p in ps:
            j=p*p
            while j<=n:pows.add(j);j*=p
        parts=heron(tuple(ps),int(kind[5:])) if kind.startswith('Heron') else (ps,)
        v=list(parts)+[sorted(pows),sorted(set(allow)-set(ps)-pows)]
    assert sorted(d for z in v for d in z)==allow
    return tuple(tuple(row)for row in v if row)
@cache
def hvec(n,w,kind):
    return tuple(sum((F(2*n,d) for d in g),F()) for g in groups(n,w,kind))
def certified_witness(doc,families):
    n,w=doc['N'],doc['W'];Q=2*n;L=n*n;den=int(doc['den'],16)
    assert den>0
    rows,bl,bh=shell(n,w);counts=Counter();seen=set();mixed={};l0,l1=logint(L)
    for d,t,x in doc['atoms']:
        num=int(x,16)
        if (d,t) in seen or num<=0 or t not in ('m','s'):raise ValueError('atom')
        seen.add((d,t));f=factor(d,n)
        if not(1<d<=L+Q and math.gcd(w,d)==1 and all(p<=n and p**e<=Q for p,e in f)): raise ValueError('support')
        if t=='m':
            assert d<=n
            mixed[d]=num*(l0-logint(d)[1])
        for j in divisors(f,Q):counts[j]+=num
    if dict(counts)!={d:c*den for d,c in rows.items()}: raise ValueError('incidence')
    out={};shifts={}
    for kind in families:
        gs=groups(n,w,kind);hs=hvec(n,w,kind);H=sum(hs)
        supplied=[F(sum(mixed.get(d,0) for d in g),den*S) for g in gs]
        # Solve the piecewise min constraints independently via a binary search
        # over *integer* ticks, never via sorting water-filling breakpoints.
        def passes(t):
            return sum(min(a,F(t,T)*h)for h,a in zip(hs,supplied))>=bh
        hi=4*T
        while not passes(hi):hi*=2
        lo=0
        while hi>lo+1:
            mid=(lo+hi)//2
            if passes(mid):hi=mid
            else:lo=mid
        out[kind]=hi;shifts[kind]=min(a/h for a,h in zip(supplied,hs))-bh/H
    return out,shifts,{'atoms':len(seen),'nonzero_moment_rows':len(rows)}
def audit_post(root):
    post=root/'gearpost'
    cases=list(csv.DictReader((post/'comparison.csv').open()))
    eq={(int(q['N']),int(q['W']),q['family']):q for q in cases if q['resolution']=='exactly B/H'}
    tight={};records=[];muts={}
    for p in sorted([*post.glob('gearcert*.json'),*post.glob('refined*.dat'),*(post/'equality').glob('cert*.dat')]):
        d=json.loads(p.read_bytes());n,w=d['N'],d['W']
        fs=['Fib','Dyad','Lucas','Heron3']if p.suffix=='.json'else[d.get('family',p.stem.split('_')[-1])]
        uv,gap,meta=certified_witness(d,fs)
        records.append(dict(file=p.name,N=n,W=w,**meta,upper=uv,band_min_surplus={k:fmt(v)for k,v in gap.items()}))
        for k,u in uv.items():
            key=n,w,k
            if key in eq and gap[k]>0:
                H=sum(hvec(n,w,k));_,l,h=shell(n,w)
                assert int(eq[key]['Cstar_lower_ticks'])==math.floor(l*T/H) and int(eq[key]['Cstar_upper_ticks'])==ceil(h*T/H)
                eq[key]['independent']=True
            tight[key]=min(u,tight.get(key,u))
        if p.name=='refined_32768_6_Heron3.dat':
            ps=tuple([p for p in primes(n) if p>3]);q=heron(ps,3)
            muts['heron_primes_by_band']=[[len(b),b[0],b[-1]] for b in q]
            t=uv['Heron3'];muts['critical_upper_ticks']=t;muts['gap_below_two_ticks']=2*T-t
            d['atoms'][0][2]=hex(int(d['atoms'][0][2],16)+1)
            try:certified_witness(d,fs)
            except ValueError as exc:assert str(exc)=='incidence';muts['one_unit_numerator_mutation']='rejected on physical incidence'
            else:raise ValueError('mutant accepted')
    assert all('independent'in q for q in eq.values())
    stronger=[]
    for q in cases:
        key=int(q['N']),int(q['W']),q['family'];u=int(q['Cstar_upper_ticks'])
        if tight[key]>u:
            # The prospective 4096/W6 brackets predate the stored post-open pool.
            assert key[0:2]==(4096,6) and key[2]=='Heron3'
            stronger.append(list(key))
        l=int(q['Cstar_lower_ticks']);H=sum(hvec(*key));_,bl,bh=shell(*key[:2])
        assert l==math.floor(bl*T/H)
    return dict(records=records,W4_exactly_B_over_H=len(eq),conditional_4096_W6_uses_earlier_primal=stronger,
                best_post_upper_ticks=dict(('/'.join(map(str,k)),v)for k,v in tight.items()),controls=muts)

def rays(root):
    ans=[]
    for n in [128,144,216,256,512,1024]:
        for w in (2,6):
            j=json.loads((root/f'pillar_lp/witnesses/{n}_{w}_Charge_unit.json').read_bytes())
            if j['status']!='Infeasible':continue
            Q=2*n;L=n*n;U=L+Q;mom,bl,bh=shell(n,w)
            ds=[d for d in range(1,Q+1)if math.gcd(d,w)==1 and (d<=n or sieve(Q)[d]!=d)]
            ray={int(i):F(v)for i,v in j['ray'].items()};assert not any(v for i,v in ray.items() if i>len(ds))
            pvals={d:ray[i]for i,d in enumerate(ds)if i in ray};v=ray.get(len(ds),F())
            # Direct universe of all legal smooth *integers*, no clipped-profile enumeration.
            c=math.lcm(*(x.denominator for x in pvals.values()))
            paths=[0]*(U+1)
            for d,x in pvals.items():
                add=int(c*x)
                for y in range(d,U+1,d):paths[y]+=add
            fs=sieve(U);gpf=[1]*(U+1)
            for y in range(2,U+1):gpf[y]=max(fs[y],gpf[y//fs[y]])
            mx=max(paths[i] for i in range(2,U+1)if math.gcd(i,w)==1 and gpf[i]<=n)
            viol=F(mx,c)
            for d in range(2,n+1):
                if math.gcd(d,w)==1:
                    lo=F(logint(L)[0]-logint(d)[1],S);hi=F(logint(L)[1]-logint(d)[0],S)
                    viol=max(viol,F(paths[d],c)+max(v*lo,v*hi))
            right=sum(y*mom[d]for d,y in pvals.items())+min(v*bl,v*bh)
            gap=right-max(viol,0)*mom[1]
            assert gap>0
            ans.append(dict(N=n,W=w,charge_used=bool(v),smooth_integers=sum(math.gcd(i,w)==1 and gpf[i]<=n for i in range(2,U+1)),strict_gap_lower=fmt(gap)))
    assert len(ans)==6
    return ans
def main():
    ap=argparse.ArgumentParser();ap.add_argument('package',type=Path);ap.add_argument('output',type=Path);a=ap.parse_args()
    report={'post_gear':audit_post(a.package),'uncapped_rays':rays(a.package)}
    a.output.write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
