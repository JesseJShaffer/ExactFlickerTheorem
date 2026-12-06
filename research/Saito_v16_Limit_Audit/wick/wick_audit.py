"""Independent finite Wick audit, using only the archived data and the standard library."""
import argparse, base64, json, zlib
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from zipfile import ZipFile


def active(code):
    raw = zlib.decompress(base64.b85decode(code))
    return [i*8+k for i,byte in enumerate(raw) if byte for k in range(8) if byte & (1<<k)]


@cache
def factors(v):
    original=v
    ans=[]
    p=2
    while p*p<=v:
        if v%p==0:
            ans.append(p)
            while v%p==0:v//=p
        p=3 if p==2 else p+2
    if v>1:ans.append(v)
    return tuple(ans)


@cache
def sub(v):
    a=[1]
    for p in factors(v):
        a+= [k*p for k in a]
    assert a[-1]==v
    return a


@cache
def mu(v):
    assert prod(factors(v))==v
    return (-1)**len(factors(v))


@cache
def primes(n):
    return tuple(p for p in range(2,n+1) if factors(p)==(p,))


@cache
def seams(n,m):
    killed=Counter()
    for k in range(n+1,n+m):
        for d in sub(prod(factors(k))):killed[d]+=1
    return killed


def shape(n,r,mode):
    if mode=='W1':return n*n,[]
    if mode=='W0':return 1,[]
    if mode=='quintic':
        return r**5,[10*u**3*r**2 -15*u**4*r+6*u**5 for u in range(r,0,-1)]
    weights=[]
    # 4/3 times the cubic at scale R minus 1/3 times the cubic at scale 2R.
    def cubic(j,rad):
        u=max(0,rad-j)
        return 3*rad*u*u-2*u**3
    for j in range(2*r):
        weights.append(32*cubic(j,r)-cubic(j,2*r))
    return 24*r**3,weights


class Physical:
    def __init__(self,n,m,r,mode):
        self.n,self.m,self.mode=n,m,mode
        self.lo,self.hi=n*n,(n+m)**2
        self.peak,wing=shape(n,r,mode)
        self.skirt=wing
        self.pos=[max(0,v) for v in wing]
        self.neg=[max(0,-v) for v in wing]
        self.parts={}; self.transforms={}

    def hit(self,d):
        if d not in self.parts:
            lo,hi=self.lo,self.hi
            start=lo//d+1;stop=(hi-1)//d
            if self.mode=='W1':
                c=sum((j*d-lo)*(2*self.n-(j*d-lo)) for j in range(start,stop+1))
            else:
                c=(stop-start+1-seams(self.n,self.m)[d])*self.peak
            a=lo%d;b=(-hi)%d
            positive=sum(self.pos[a::d])+sum(self.pos[b::d])
            negative=sum(self.neg[a::d])+sum(self.neg[b::d])
            self.parts[d]=(c+positive-negative,positive,negative)
        return self.parts[d]

    def transform(self,d,which):
        key=d,which
        if key not in self.transforms:
            self.transforms[key]=sum(mu(d//k)*k*self.hit(k)[which] for k in sub(d))
        return self.transforms[key]


def score(polynomial,phys,which,upper=False,den=1):
    p=prod({q for d in polynomial for q in factors(d)})
    b=defaultdict(int);actual=0
    for d,coef in polynomial.items():
        actual+=coef*phys.hit(d)[which]
        a=coef*(p//d)
        for k in sub(d):b[k]+=a
    main=b[1]*phys.hit(1)[which]
    loss=sum(abs(u*phys.transform(k,which)) for k,u in b.items() if k!=1)
    assert sum(u*phys.transform(k,which) for k,u in b.items())==actual*p
    f=F(main+(loss if upper else -loss),p*den)
    return f,F(actual,den)


def signed(co):
    return {d:mu(d) for d in co}


def positive_sweep(poly,phys,ps):
    scale=prod(ps);b=defaultdict(int);main=loss=credit=0;by=defaultdict(list)
    for d in poly:by[max(factors(d),default=1)].append(d)
    values=[]
    for p in (1,)+ps:
        for d in by[p]:
            a=mu(d)*(scale//d)
            main+=a*phys.hit(1)[0]
            credit+=mu(d)*phys.hit(d)[2]
            for t in sub(d):
                old=b[t];b[t]+=a
                if t!=1:loss+=(abs(b[t])-abs(old))*abs(phys.transform(t,0))
        if p!=1:values.append(main-loss+scale*credit)
    return scale,values


def sos_weights(q):
    roots={d:prod(p-1 for p in factors(d)) for d in range(1,isqrt(q)+1)
           if prod(factors(d))==d}
    total=sum((F(1,v) for v in roots.values()),F())
    lam={d:mu(d)*d*sum((F(1,v) for j,v in roots.items() if j%d==0),F())/total for d in roots}
    den=lcm(*(v.denominator for v in lam.values()))
    pol=defaultdict(int)
    for d,v in lam.items():
        for e,u in lam.items():pol[lcm(d,e)]+=int(v*den)*int(u*den)
    assert max(pol)<=q
    return pol,den*den


class Tree:
    """Tabulate possible nodes by squarefree integer, then eliminate largest first."""
    def __init__(self,q,cap):
        self.q=q;self.ps=primes(cap);prior={p:(self.ps[i-1] if i else 1) for i,p in enumerate(self.ps)}
        nodes=[1];parents={};legal={1}
        for d in range(2,q+1):
            f=factors(d)
            if f[-1]>cap or prod(f)!=d:continue
            parent=d//f[0]
            if parent not in legal:continue
            if len(f)%2==0 and d*prior[f[0]]>q:continue
            nodes.append(d);legal.add(d);parents[d]=parent
        self.nodes=nodes;self.parents=parents
        self.primorial=prod(self.ps)
        self.divide={d:self.primorial//d for d in nodes}

    def maximize(self,objective,with_witness=False):
        values=objective.copy()
        take={1}
        for d in reversed(self.nodes[1:]):
            parent=self.parents[d]
            if mu(d)<0 or values[d]>0:
                take.add(d)
                if parent!=1:values[parent]+=values[d]
        s=values[1];prefix=[]
        for p in self.ps:
            s+=values[p];prefix.append(s)
        if with_witness:
            actual={1}
            for d in self.nodes[1:]:
                if self.parents[d] in actual and d in take:actual.add(d)
            return prefix,actual
        return prefix


def last_index(scores):
    i=max((i for i,x in enumerate(scores) if x>0),default=-1)
    assert i>=0
    return i


def cutoff(ps,i,cap):
    return ps[i+1]-1 if i+1<len(ps) else cap


def fraction_down(x,unit=10**6):
    return x.numerator*unit//x.denominator



def retrospective_wing(D,phys,trial,idx,wheel):
    # An actual clearing on the positive exterior must be paid by every valid upper.
    ps=D.ps;P=D.primorial
    fees=[0]*len(ps);rank={p:i for i,p in enumerate(ps)}
    lost=Counter();surv=0
    for j,v in enumerate(phys.pos):
        if not v:continue
        for m in (phys.lo-j,phys.hi+j):
            surv+=v;p=factors(m)[0]
            if p in rank:lost[p]+=v
    for i,p in enumerate(ps):
        surv-=lost[p];fees[i]=surv
    H={v:phys.hit(v) for v in D.nodes}
    cost={k:abs(phys.transform(k,0)) for d in D.nodes for k in sub(d)}
    def tangent(terms,index):
        head=ps[index];c=Counter()
        for v in terms:
            if max(factors(v),default=1)<=head:
                weight=mu(v)*D.divide[v]
                for k in sub(v):c[k]+=weight
        sl={k:(t>0)-(t<0) for k,t in c.items()}
        w={d:mu(d)*(D.divide[d]*(phys.hit(1)[0]-sum(sl.get(k,0)*cost[k] for k in sub(d) if k!=1))+P*H[d][2]) for d in D.nodes}
        upp,t=D.maximize(w,True)
        return [x-P*fee for x,fee in zip(upp,fees)],t
    vals=None
    for v in trial['lower'].values():
        # Start with the winning and next head and refine at the last open cutoff.
        terms=active(v)
        for it in range(4):
            pick=idx if not it else min(len(ps)-1,last_index(vals)+1)
            got,terms=tangent(terms,pick)
            vals=got if vals is None else [min(a,b) for a,b in zip(vals,got)]
    li=last_index(vals)
    exact_debit=sum(v for j,v in enumerate(phys.pos) for m in (phys.lo-j,phys.hi+j) if gcd(m,wheel)==1)
    signed,_=D.maximize({d:mu(d)*(H[d][0]+H[d][2]) for d in D.nodes},True)
    costs=[x-exact_debit for x in signed]
    si=last_index(costs)
    assert ps[si]>=max(factors(wheel))
    return dict(post_perfect_debit_centered_upper=cutoff(ps,li,8192),
                post_max_later_upper=str(F(max(vals[li+1:]),phys.peak*P)),
                signed_supported_wheel=wheel,modified_signed_cutoff=cutoff(ps,si,8192),
                modified_signed_winner_net=str(F(costs[si],phys.peak)))



def tiny_dp_check():
    # Enumerate literal subsets for an unrelated small physical shell, checking every
    # closure implication on the descending-prime ordering without any optimized DP.
    n,q,cap=11,22,11;t=Tree(q,cap);ps=t.ps
    all_candidates=[k for k in range(1,q+1) if prod(factors(k))==k and max(factors(k),default=1)<=cap]
    item={}
    for w in ('W0','W1'):
        h=Physical(n,1,0,w)
        score_at={v:mu(v)*h.hit(v)[0] for v in all_candidates}
        parents={v:v//min(factors(v)) for v in all_candidates if v>1}
        optimized=t.maximize({v:score_at[v] for v in t.nodes})
        count=0;best_per=[]
        for index,p in enumerate(ps):
            candidates=[v for v in all_candidates if max(factors(v),default=1)<=p and len(factors(v))>=2]
            required={1,*ps[:index+1]};best=None
            for mask in range(1<<len(candidates)):
                s=required|{v for j,v in enumerate(candidates) if mask&(1<<j)}
                if any(parents[v] not in s for v in s if v!=1):continue
                if any(v*k not in s for v in s if v>1 and mu(v)>0 for k in ps if k<min(factors(v))):continue
                val=sum(score_at[v] for v in s);count+=1
                best=val if best is None else max(best,val)
            assert best==optimized[index]
            best_per.append(best)
        item[w]=dict(legal_cases=count,winning_values=best_per)
    return item


def audit(archive):
    z=ZipFile(archive);prefix=next(s[:-len('chains.json')] for s in z.namelist() if s.endswith('/wick_chains/chains.json'))
    def read(n):return json.loads(z.read(prefix+n))
    rows=read('chains.json')['rows'];trials=read('trials.json')['rows']
    cert=read('plateau.json')['rows']
    native_tree=Tree(16384,8192);ps=native_tree.ps
    result={'native':{},'wings':[],'geometry':{},'tiny_explicit_subset_oracle':tiny_dp_check(),'counterfactuals':{}}
    counts=Counter();winchecks=0;netkeys=[]
    for row,trial in zip(rows,trials,strict=True):
        n,m,r,w=[row[key] for key in ('N','M','R','window')]
        phys=Physical(n,m,r,w);Q,head,cap=[row[key] for key in ('Q','witness_head','cap')]
        assert row['card']==sum(2*k for k in range(n,n+m))
        assert cap==min(isqrt((n+m)**2-1),Q)
        pset=primes(cap);idx=pset.index(head)
        assert cutoff(pset,idx,cap)==row['cutoff']
        lower=active(row['lower_support'])
        assert max(lower)<=Q and max(max(factors(d),default=1) for d in lower)<=head
        assert lower==[v for v in active(trial['lower'][row['core_choice']]) if max(factors(v),default=1)<=head]
        low,actual=score(signed(lower),phys,0)
        credit=sum(mu(d)*phys.hit(d)[2] for d in lower)
        fee=F(0)
        method=row['debit_choice']
        if method.startswith('wing_tree'):
            up=active(row['upper_witness'])
            assert max(up)<=Q and max(max(factors(d),default=1) for d in up)<=head
            fee,_=score(signed(up),phys,1,True)
        elif method=='wing_primorial_exact':
            wheel=prod(row['upper_witness'])
            assert wheel<=Q
            fee=sum(v for j,v in enumerate(phys.pos) for a in (phys.lo-j,phys.hi+j) if gcd(a,wheel)==1)
        else:assert method=='none'
        assert low/phys.peak==F(row['extended_lower']) and actual/phys.peak==F(row['signed_extended'])
        assert F(credit,phys.peak)==F(row['negative_credit']) and F(fee,phys.peak)==F(row['positive_debit'])
        net=(low+credit-fee)/phys.peak
        assert net==F(row['net'])>0
        counts[method]+=1;winchecks+=len(lower)
        if (n,m,r,w)==(8192,1,1024,'richardson'):
            forgotten=(low-fee)/phys.peak
            wrong=(low-credit-fee)/phys.peak
            assert wrong<forgotten<0<net
            result['counterfactuals']['negative_skirt_at_head_601']={
                'correct':str(net),'omit_credit':str(forgotten),'reverse_credit':str(wrong)}
        if n==987 and m==610:
            extra=((n+m)**2-n*n-1)-row['card']
            assert extra==609
            result['counterfactuals']['retain_internal_squares_on_F16_chain']={'surplus_slots':extra}

        if n!=8192 or m!=1:continue
        if not r:
            D=native_tree;A=1<<28;lim=None;witness=[]
            req=[name for name in z.namelist() if name.startswith(prefix+'tangent_'+w+'_') and name.endswith('.dat')]
            for name in req:
                slopes={int(k):v for k,v in json.loads(z.read(name)).items()}
                assert all(abs(v)<=A for v in slopes.values())
                o={d:mu(d)*D.divide[d]*(A*phys.hit(1)[0]-sum(slopes.get(k,0)*abs(phys.transform(k,0)) for k in sub(d) if k!=1)) for d in D.nodes}
                u=D.maximize(o)
                lim=u if lim is None else [min(x,y) for x,y in zip(lim,u)]
            best=last_index(lim);assert best==idx
            bound=F(max(lim[best+1:]),D.primorial*phys.peak*A)
            h=sha256()
            for x in lim:
                b=abs(x).to_bytes(max(1,(abs(x).bit_length()+7)//8),'big')
                h.update(bytes([int(x<0)]));h.update(len(b).to_bytes(4,'big'));h.update(b)
            receipt=next(v for v in cert if v['window']==w)
            assert bound==F(receipt['best_later_upper_count']) and h.hexdigest()==receipt['complete_slope_receiver_sha256']
            signedvals,signedtree=D.maximize({d:mu(d)*phys.hit(d)[0] for d in D.nodes},True)
            last=last_index(signedvals);at=ps[last]
            pol=signed(d for d in signedtree if max(factors(d),default=1)<=at)
            weights=[1 if w=='W0' else j*(2*n-j) for j in range(1,2*n+1)]
            vals=[0]*Q
            for d,v in pol.items():
                for j in range((-phys.lo-1)%d,Q,d):vals[j]+=v
            survivors=bytearray([1])*Q
            for p in ps[:last+1]:
                for j in range((-phys.lo-1)%p,Q,p):survivors[j]=0
            assert all(v<=t for v,t in zip(vals,survivors))
            assert sum(x*y for x,y in zip(vals,weights))==signedvals[last]
            result['native'][w]=dict(centered_cutoff=row['cutoff'],last_included=head,first_excluded=ps[idx+1],
                centered_winner_lower=str(net),first_forbidden_majorant=str(F(lim[idx+1],D.primorial*phys.peak*A)),
                maximum_later_majorant=str(bound),all_prefixes=len(ps),prefix_digest=h.hexdigest(),
                exact_signed_optimal_cutoff=cutoff(ps,last,cap),signed_last_prime=at,signed_next_prime=ps[last+1],
                signed_winner_integer=signedvals[last],signed_first_excluded_integer=signedvals[last+1],
                signed_max_later_integer=max(signedvals[last+1:]),peak=phys.peak,
                signed_witness_terms=len(pol),signed_slots_checked=Q)
        else:
            prices={}
            for name,code in trial['upper'].items():prices[name]=score(signed(active(code)),phys,1,True)[0]
            poly,den=sos_weights(Q);prices['wing_quadratic_sos']=score(poly,phys,1,True,den)[0]
            wheel=1
            for p in ps:
                if wheel*p>Q:break
                wheel*=p
            prices['wing_primorial_exact']=sum(v for j,v in enumerate(phys.pos) for a in (phys.lo-j,phys.hi+j) if gcd(a,wheel)==1)
            results={name:(0,F(-10**30)) for name in prices};minindex=bisect_right(ps,isqrt(Q))
            for code in trial['lower'].values():
                P,vals=positive_sweep(active(code),phys,ps)
                for name,fee in prices.items():
                    fee=F(fee)
                    vs=[v*fee.denominator-P*fee.numerator for v in vals]
                    assert (i:=last_index(vs))>=minindex
                    cut=cutoff(ps,i,cap);results[name]=max(results[name],(cut,F(vs[i],fee.denominator*P*phys.peak)))
            assert {k:v[0] for k,v in results.items()}==row['cutoffs_by_wing']
            assert max(results.values())==(row['cutoff'],net)
            result['wings'].append(dict(shape=w,R=r,cutoff=row['cutoff'],last_included=head,first_excluded=ps[idx+1],
                                       best_net=str(net),**retrospective_wing(native_tree,phys,trial,idx,wheel),methods={k:v[0] for k,v in results.items()}))
    result['geometry']=dict(verified=len(rows),winning_tree_terms_tested=winchecks,winning_debit_methods=dict(counts),
                             physical_winning_debit_net_comparisons=len(rows),tabulated_single_shell_lower_nodes=len(native_tree.nodes))
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('archive');p.add_argument('output');a=p.parse_args()
    results=audit(a.archive);Path(a.output).write_text(json.dumps(results,sort_keys=True,indent=2)+'\n')
