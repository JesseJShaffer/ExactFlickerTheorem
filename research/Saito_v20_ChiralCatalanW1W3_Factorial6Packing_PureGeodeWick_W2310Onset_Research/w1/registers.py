"""Native raw prime valuations and least-owner chiral subrows, with row-span certificates."""
import math
import numpy as np

def register_basis(data,n,w):
    A,b,rows,keys,rails,meta=data
    L=n*n;U=L+2*n;mod=math.lcm(4,w)
    included=[]; pris=[p for p in range(3,min(60,n+1),2) if w%p and all(p%d for d in range(2,math.isqrt(p)+1))]
    row_lookup={}
    for i,(d,m,r) in enumerate(rows):
        if m and int(m)%mod==0:
            row_lookup.setdefault(int(d),{}).setdefault(int(m),[]).append((int(r),i))
    def row(d,lane):
        assert d*mod<=2*n
        covered=row_lookup.get(d,{})
        M=min(covered) if covered else 0
        chosen=[i for r,i in covered.get(M,[]) if r%4==lane]
        j=(-pow(d,-1,mod))%mod
        score=sum((U-d*((-r*j)%mod))//(d*mod)-
                  (L-d*((-r*j)%mod))//(d*mod)
                  for r in range(mod) if math.gcd(r,mod)==1 and r%4==lane)
        assert score==sum(int(b[i]) for i in chosen)
        direct=(np.abs(keys)%d==0)&(rails%4==lane)
        if not np.array_equal(np.asarray(A[chosen].sum(axis=0)).ravel(),direct.astype(int)):
            raise ValueError('register column differs from the physical divisor-and-rail signature')
        return score
    for lane in (1,3):
        prior=1;subs=[(1,1)]
        for p in pris:
            for e in (1,2,3,4,5):
                if p**e*mod>2*n:continue
                val=row(p**e,lane)
                included.append([lane,'v_at_least',p,e,val])
                if p**(e+1)*mod<=2*n:
                    included.append([lane,'v_exact',p,e,val-row(p**(e+1),lane)])
            if p*prior*mod<=2*n:
                val=sum(s*row(p*d,lane) for d,s in subs)
                included.append([lane,'first_owner_divisible',p,1,val])
                subs += [(d*p,-s) for d,s in subs]
                prior*=p
            else:prior=2*n+1
    return included
