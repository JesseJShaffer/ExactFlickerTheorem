"""Disjoint multiplier species and exact contiguous harmonic minimax cuts."""
from bisect import bisect_left,bisect_right
from functools import cache
from itertools import accumulate
from math import prod
NAMES=('P2','P_pven','PP','Even_comp','Pven_comp')

@cache
def species(n):
    distinct=[0]*(n+1)
    for p in range(2,n+1):
        if distinct[p]:continue
        for d in range(p,n+1,p):distinct[d]+=1
    return tuple('' if d<2 else 'P2' if d==2 else 'P_pven' if distinct[d]==1 and all(d%p for p in range(2,1+int_root(d))) else 'PP' if distinct[d]==1 else 'Even_comp' if d%2==0 else 'Pven_comp' for d in range(n+1))

from math import isqrt as int_root

def path(prefix,k,width):
    """Reachability in k nonempty intervals with |k*bandmass-total|<=width."""
    m=len(prefix)-1;total=prefix[-1];prev=[0];parents=[]
    for group in range(k):
        par={};lo=hi=0
        for end in range(group+1,m-(k-1-group)+1):
            val=k*prefix[end]-total
            while lo<len(prev) and k*prefix[prev[lo]]<val-width:lo+=1
            if lo<len(prev) and prev[lo]<end and k*prefix[prev[lo]]<=val+width:
                par[end]=prev[lo]
        parents.append(par);prev=list(par)
        if not prev:return None
    if m not in parents[-1]:return None
    ends=[m]
    for par in reversed(parents):ends.append(par[ends[-1]])
    return tuple(reversed(ends))

@cache
def heron(ps,k):
    if not ps:return ()
    k=min(k,len(ps));D=prod(ps)
    P=list(accumulate((D//p for p in ps),initial=0))
    # Locate a small candidate set first on uniformly rounded 48-bit weights.
    scale=1<<48;A=list(accumulate((scale//p for p in ps),initial=0))
    lo=-1;hi=k*A[-1]
    while hi-lo>1:
        mid=(hi+lo)//2
        if path(A,k,mid) is None:lo=mid
        else:hi=mid
    tol=(k+1)*len(ps)
    lower=max(0,(hi-tol)*D//scale);upper=((hi+tol)*D+scale-1)//scale
    # The exact optimum equals an endpoint deviation for one contiguous part.
    # Every rounded-part deviation differs by at most (k+1)*len(ps)/scale.
    cand=set();scalar=[k*v for v in P];total=P[-1]
    for i,v in enumerate(scalar[:-1]):
        for low,high in [(v+total-upper,v+total-lower),(v+total+lower,v+total+upper)]:
            a=bisect_left(scalar,low,i+1);b=bisect_right(scalar,high,a)
            cand.update(abs(scalar[j]-v-total) for j in range(a,b))
    c=sorted(cand);a=-1;b=len(c)
    while b-a>1:
        mid=(a+b)//2
        if path(P,k,c[mid]) is None:a=mid
        else:b=mid
    assert b<len(c);ends=path(P,k,c[b]);assert path(P,k,c[b]-1) is None
    return tuple(tuple(ps[a:b]) for a,b in zip(ends,ends[1:]))


@cache
def partition(n,w,family):
    allowed=[d for d in range(2,n+1) if d%2 and (w!=6 or d%3)]
    classes=species(n)
    if family in ('Fib','Lucas','Dyad'):
        if family=='Dyad':
            cuts=[2]
            while cuts[-1]<=n: cuts.append(2*cuts[-1])
        else:
            a,b=(0,1) if family=='Fib' else (2,1)
            cuts=[3]
            while cuts[-1]<=n:
                a,b=b,a+b
                if b>cuts[-1]: cuts.append(b)
        bins=[[d for d in allowed if a<=d<b] for a,b in zip(cuts,cuts[1:])]
        bins=[z for z in bins if z]
        while len(bins)>1 and len(bins[-1])<5:
            bins[-2].extend(bins.pop())
        return {family+str(i):tuple(g) for i,g in enumerate(bins)}
    if family=='Charge': return {'all':tuple(allowed)}
    if family=='PW':return {str(d):(d,) for d in allowed}
    pp=tuple(d for d in allowed if classes[d]=='P_pven')
    cuts={p:i for i,g in enumerate(heron(pp,int(family[5:]))) for p in g} if family.startswith('Heron') else {}
    out={}
    for d in allowed:
        name=classes[d].replace('PP','PP_pven')
        if d in cuts:name+='_'+str(cuts[d])
        out.setdefault(name,[]).append(d)
    return {name:tuple(g) for name,g in out.items()}
