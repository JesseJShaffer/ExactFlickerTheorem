"""Exact two-dimensional support over unknown shared cofactor labels."""
from functools import cmp_to_key
from math import isqrt
from fractions import Fraction as F
from norm import q3,dot,sqhi
from prices import BITS,W

def add(v,w):return v[0]+w[0],v[1]+w[1]
def sub(v,w):return v[0]-w[0],v[1]-w[1]
def neg(v):return -v[0],-v[1]
def up(x):return -(-x.numerator//x.denominator)
def cmp(a,b):
    cross=a[0]*b[1]-a[1]*b[0]
    return (cross<0)-(cross>0)
def maximum(start,choices):
    base=start;edges=[]
    for v in choices:
        if v==(0,0):continue
        if v[1]<0 or v[1]==0 and v[0]<0:
            base=add(base,v);v=neg(v)
        edges.append(v)
    edges.sort(key=cmp_to_key(cmp));q=q3(*base)
    for op in (add,sub):
        for edge in edges:
            base=op(base,edge);q=max(q,q3(*base))
    return q
def test():
    from itertools import product
    for vectors in (((1,-2),(3,7),(-6,0),(5,-1),(0,3)),((2,2),(-3,-3),(0,0))):
        s=(5,-4)
        brute=max(q3(s[0]+sum(f*v[0] for f,v in zip(x,vectors)),s[1]+sum(f*v[1] for f,v in zip(x,vectors)))
                  for x in product((0,1),repeat=len(vectors)))
        assert maximum(s,vectors)==brute
        xs=[s[0]+sum(f*v[0] for f,v in zip(x,vectors)) for x in product((0,1),repeat=len(vectors))]
        assert signed_first(s,vectors)==[min(xs),max(xs)]
def signed_first(start,choices):
    return [start[0]+sum(min(0,w[0]) for w in choices),
            start[0]+sum(max(0,w[0]) for w in choices)]
def interval(first,width,denom):
    # Lower ticks are floor prices. Multiplying a tick uncertainty by w<0
    # places it only on the lower side, and by w>0 only on the upper side.
    return [(first[0]+width[0])//denom,-(-(first[1]+width[1])//denom)]
def price_error(a,b,ledger):
    lo=hi=0
    for r,w in enumerate(W):
        source=a['g'][r][ledger][2];target=b['g'][r][ledger][2]
        lo+=min(0,w)*target-max(0,w)*source
        hi+=max(0,w)*target-min(0,w)*source
    return lo,hi
def partial_labels(limit,bmax):
    table=bytearray(bmax+1)
    for p in range(2,limit+1):
        # Only primes at or below the named supplier are used.
        if table[p]!=0:continue
        for j in range(p*p,bmax+1,p):table[j]=1
    return table
def pair(a,b):
    maxb=max(a['head'][1],b['head'][1])
    stage=(0,11,31,97,149,211,307,397,432,433)
    zs=sorted(set(a['cofs'])|set(b['cofs']));empty=[0]*6
    fixed={}
    for k,unit in ((0,'unit'),(1,'bits')):
        slot=1+2*k
        diffs={x:sub(tuple(a['cofs'].get(x,empty)[slot:slot+2]),tuple(b['cofs'].get(x,empty)[slot:slot+2])) for x in zs}
        src=dot([a['g'][r][2][k] for r in range(6)])
        tar=dot([b['g'][r][2][k] for r in range(6)])
        prestep=sub(tar,src)
        truth=sub(dot([b['g'][r][1][k] for r in range(6)]),dot([a['g'][r][1][k] for r in range(6)]))
        denom=BITS if k else 1
        early=0 if not k else 2*sum(d['g'][r][2][2] for d in (a,b) for r in range(6))
        error=price_error(a,b,2) if k else (0,0)
        actual_error=price_error(a,b,1) if k else (0,0)
        actual_x=interval((truth[0],truth[0]),actual_error,denom)
        out=[]
        for lim in stage:
            table=partial_labels(lim,maxb);v=prestep;choices=[];survivors=0
            for x,w in diffs.items():
                if table[x]:continue
                if x<(lim+1)*(lim+1):
                    v=add(v,w);survivors+=1
                else:choices.append(w)
            proxy=signed_first(v,choices)
            assert proxy[0]<=truth[0]<=proxy[1]
            signed_x=interval(proxy,error,denom)
            assert signed_x[0]<=actual_x[0]<=actual_x[1]<=signed_x[1]
            q=maximum(v,choices)
            assert q>=q3(*truth)
            if not choices:assert v==truth
            out.append(dict(primes_through=lim,forced_prime_coordinates=survivors,
                      undecided_coordinates=len(choices),active_undecided_vectors=sum(w!=(0,0) for w in choices),
                      signed_x_range=signed_x,actual_signed_x_range=actual_x,
                      signed_x_surrogate_ticks=proxy,signed_x_price_error_ticks=error,
                      actual_signed_x_surrogate_ticks=truth[0],actual_signed_x_price_error_ticks=actual_error,
                      three_squared_farthest_radius=q,
                      lower_tick_surrogate_radius_ceiling=up(sqhi(F(q,3))/denom),
                      true_price_radius_ceiling=up((sqhi(F(q,3))+early)/denom)))
        fixed[unit]=out
    return fixed
