"""Supported root-pair polynomial and branch-dependent Buchstab order tests."""
from functools import cache
from fractions import Fraction as F
from itertools import permutations,combinations
from math import prod,comb
from forecast import execute,ROOT,dump,SHAPES
from chen import factors

def case(n):
    q=2*n;L=n*n;U=L+q
    native,trace=execute(n,1,q,q,trace=True)
    ps=[r[0] for r in trace]
    @cache
    def h(d):
        assert d<=q
        u=(-L-1)%d+1
        ts=range(u,q+1,d)
        return (len(ts),sum(n*min(t,q-t)for t in ts),sum(t*(q-t)for t in ts))
    # Every branch may independently order its first eight available seed
    # primes. A subset DP appends the last seed, avoiding factorial search.
    K=8
    @cache
    def small_order(d,sm,sg):
        if not sm:return (0,0,0),(None,None,None)
        ans=[None]*3;winner=[None]*3
        for p in sm:
            rem=tuple(x for x in sm if x!=p)
            prefix=small_order(d,rem,sg)[0]
            child=local(d*p,rem,K,-sg) if d*p<=q else (0,0,0)
            for k in range(3):
                value=prefix[k]+(max(0,child[k]) if sg==-1 else child[k])
                if ans[k] is None or value>ans[k]:ans[k]=value;winner[k]=p
        return tuple(ans),tuple(winner)
    @cache
    def local(d,small,large,sg):
        if sg==1 and d*max((*small,ps[large-1] if large>K else 1))>q:return (0,0,0)
        gain=small_order(d,small,sg)[0]
        score=[sg*v+a for v,a in zip(h(d),gain)]
        for j in range(K,large):
            if d*ps[j]>q:break
            v=local(d*ps[j],small,j,-sg)
            for k,a in enumerate(v):score[k]+=max(0,a) if sg==-1 else a
        return tuple(score)
    seeds=tuple(ps[:K])
    scores=list(local(1,seeds,K,1));z=[None]*3;last=[None]*3;nxt=[None]*3
    for j in range(K,len(ps)):
        p=ps[j];delta=local(p,seeds,j,-1)
        prev=scores[:];scores=[a+b for a,b in zip(scores,delta)]
        assert all(a<=0 for a in delta)
        for k,s in enumerate(scores):
            if z[k] is None and s<=0:z[k]=p-1;last[k]=prev[k];nxt[k]=s
        if all(a is not None for a in z):break
    def witness(d,small,large,sg,k):
        if sg==1 and d*max((*small,ps[large-1] if large>K else 1))>q:return {}
        terms={d:sg}
        def attach(a,sm,j):
            val=local(a,sm,j,-sg)[k]
            if sg==1 or val>0:
                child=witness(a,sm,j,-sg,k)
                assert terms.keys().isdisjoint(child)
                terms.update(child)
        for j in range(K,large):
            if d*ps[j]>q:break
            attach(d*ps[j],small,j)
        sm=small
        while sm:
            p=small_order(d,sm,sg)[1][k];sm=tuple(x for x in sm if x!=p)
            if d*p<=q:attach(d*p,sm,K)
        return terms
    witnesses=[]
    for k in range(3):
        j=next(i for i,p in enumerate(ps) if p>z[k])
        terms=witness(1,seeds,j,1,k)
        assert sum(s*h(t)[k]for t,s in terms.items())==last[k]
        witnesses.append(sorted(s*t for t,s in terms.items()))
    # An adaptive geode is used for the inner prefix only. All later
    # first-prime debits retain their original universal signed lower bounds.
    candidates=[]
    for degree in (3,5,7,9):
        m=(degree-1)//2
        for j in range(1,len(ps)):
            if prod(ps[max(0,j-degree):j])>q:break
            moments=[tuple(sum(h(prod(c))[k]for c in combinations(ps[:j],v))for k in range(3)) for v in range(min(j,degree)+1)]
            best=[None]*3;roots=[None]*3
            for a in combinations(range(2,15),m):
                if any(y==x+1 for x,y in zip(a,a[1:])):continue
                def G(r):return (1-r)*prod((r-b)*(r-b-1)for b in a)
                c=[sum((-1)**(j-t)*comb(j,t)*G(t)for t in range(j+1))for j in range(len(moments))]
                for k in range(3):
                    val=F(sum(ck*hk[k] for ck,hk in zip(c,moments)),G(0))
                    if best[k] is None or val>best[k]:best[k]=val;roots[k]=a
            candidates.append(dict(degree=degree,head=ps[j-1],roots=roots,
                                   delta=[str(v-x)for v,x in zip(best,trace[j-1][1:])]))
    g3=[]
    for k in range(3):
        win=max(candidates,key=lambda c:F(c['delta'][k]))
        gain=F(win['delta'][k])
        cutoff=next((p-1 for p,*scores0 in trace if p>win['head'] and scores0[k]+gain<=0),q)
        g3.append(dict(shape=SHAPES[k],degree=win['degree'],inner_head=win['head'],roots=win['roots'][k],
                       best_gain=str(gain),cutoff=cutoff))
    return dict(N=n,Q=q,local_order=[
        dict(shape=name,cutoff=z[k],last=last[k],next=nxt[k],signed_divisors=witnesses[k])
        for k,name in enumerate(SHAPES)],g3=g3,scanned_polynomial_prefixes=len(candidates),
        adaptive_order_seed_primes=ps[:K],g3_scope='All feasible initial head prefixes and degrees 3,5,7,9 with a<=14 and separated root pairs. Outer signed first-prime terms retained.',
        target_label_queries=0)
if __name__=='__main__':
    dump(ROOT/'receipts/wick_upgrades.json',dict(evidence_class='CERTIFIED_FINITE',rows=[case(n) for n in (1024,4096,8192)]))
