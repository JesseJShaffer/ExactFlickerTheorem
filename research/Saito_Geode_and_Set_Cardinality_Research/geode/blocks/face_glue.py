"""Join actual congruence faces before projecting signed Schur heights."""
from collections import defaultdict
from math import gcd, lcm


def components(bank, H):
    W = bank['period']
    if H < 1 or W < 1 or W % H or gcd(H, W // H) != 1:
        raise ValueError('H must be a coprime divisor of the period')
    N = {int(d):n for d,n in bank['numerators'].items()}
    if any(d < 1 or W % d for d in N) or sum(n * (W // d) for d,n in N.items()):
        raise ValueError('a centered divisor bank is required')
    T = W // H
    terms = defaultdict(dict)
    for d,n in N.items():
        a = gcd(H,d)
        terms[d//a][a] = n
    src = {}
    for b,weights in terms.items():
        slope = sum(n * (H // a) for a,n in weights.items())
        inv = pow(b,-1,H)
        phi = [T*(H*sum(n*(k//a) for a,n in weights.items())-slope*k) for k in range(H)]
        src[b]=([phi[(i*inv)%H] for i in range(H)], (T//b)*slope)
    return src


def partition(src,p,q,shape):
    if shape == 'single':
        return [[b] for b in src]
    if shape not in ('pair','triple','square'):
        raise ValueError('unknown face shape')
    groups = defaultdict(list)
    for b in src:
        if shape == 'pair':
            key = b // gcd(b,p)
        else:
            c = b // gcd(b,p*q)
            key = (c,shape=='triple' and b==p*q*c)
        groups[key].append(b)
    return list(groups.values())


def interval(src,cluster,H,P):
    c=gcd(*cluster)
    factors=[b//c for b in cluster]
    m=lcm(*factors)
    shared=gcd(P,c*m)
    width=H*shared
    lower=[[None]*shared for _ in range(H)]
    upper=[[None]*shared for _ in range(H)]
    factor_sum=sum(src[b][1] for b in cluster)
    # First eliminate v. For given r-z modulo H and c*v modulo shared,
    # its contribution is constant over the subsequent affine z interval.
    kernel_low={}
    kernel_high={}
    evaluated=0
    if shared==1 and all(gcd(factors[i],d)==1 for i in range(len(factors)) for d in factors[:i]):
        # Child lifts are independent after z is fixed. CRT makes every tuple attainable.
        kernel_low[0]=[0]*H
        kernel_high[0]=[0]*H
        for b,d in zip(cluster,factors):
            phi,slope=src[b]
            for t in range(H):
                vals=[phi[(t-c*v)%H]-slope*c*v for v in range(d)]
                kernel_low[0][t]+=min(vals)
                kernel_high[0][t]+=max(vals)
            evaluated+=H*d
    else:
        for v in range(m):
            lifts=[c*(v%f) for f in factors]
            delta=sum(src[b][1]*s for b,s in zip(cluster,lifts))
            kernel=[sum(src[b][0][(t-s)%H] for b,s in zip(cluster,lifts))-delta
                    for t in range(H)]
            h=(c*v)%shared
            if h not in kernel_low:
                kernel_low[h]=kernel.copy()
                kernel_high[h]=kernel.copy()
            else:
                kernel_low[h]=list(map(min,kernel_low[h],kernel))
                kernel_high[h]=list(map(max,kernel_high[h],kernel))
            evaluated+=H
    counted=0
    for z in range(min(c,width)):
        last=z+width*((c-1-z)//width)
        a,b=sorted((-factor_sum*z,-factor_sum*last))
        for h,low in kernel_low.items():
            s=(z+h)%shared
            high=kernel_high[h]
            for r in range(H):
                t=(r-z)%H
                v=low[t]+a
                old=lower[r][s]
                if old is None or v < old: lower[r][s]=v
                v=high[t]+b
                old=upper[r][s]
                if old is None or v > old: upper[r][s]=v
            counted+=H
    assert all(isinstance(z,int) for rows in (lower,upper) for row in rows for z in row)
    return lower,upper,counted,evaluated


def envelope(bank,H,p,q,shape,separator=1):
    W=bank['period']
    src=components(bank,H)
    if min(p,q)<2 or separator<1 or gcd(p,q)!=1 or (W//H)%(p*q) or (W//H)%separator:
        raise ValueError('invalid join factors or separator')
    clusters=partition(src,p,q,shape)
    lower=[[0]*separator for _ in range(H)]
    upper=[[0]*separator for _ in range(H)]
    count=kernel_terms=0
    for cluster in clusters:
        lo,hi,n,terms=interval(src,cluster,H,separator)
        count+=n
        kernel_terms+=terms
        g=len(lo[0])
        for r in range(H):
            for s in range(separator):
                lower[r][s]+=lo[r][s%g]
                upper[r][s]+=hi[r][s%g]
    return dict(numerator_lower=-((-min(min(row) for row in lower))//W),
                numerator_upper=max(max(row) for row in upper)//W,denominator=bank['denominator'],
                period=W,head=H,join_factors=[p,q],separator=separator,partition=shape,
                cluster_sizes={str(k):sum(len(x)==k for x in clusters) for k in sorted({len(x) for x in clusters})},
                affine_cells=count,conditional_kernel_evaluations=kernel_terms)
