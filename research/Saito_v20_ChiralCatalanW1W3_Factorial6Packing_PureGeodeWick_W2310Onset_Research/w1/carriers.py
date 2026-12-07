"""Reprice every independent moment with the physical wave/slot and quotient/remainder carriers."""
import numpy as np
from math import gcd,isqrt
def check(n,w,grid,b,rows):
    L=n*n;U=L+2*n;count=0;checked=0;maxraw=maxchiral=0
    for M,r in sorted(set(map(tuple,rows[:,1:].tolist()))):
        mask=(rows[:,1]==M)&(rows[:,2]==r);D=rows[mask,0].astype('i8')
        m=M or w
        allowed=[r] if M else [u for u in range(m) if gcd(m,u)==1]
        periods=D*m
        if grid or M:assert (periods<=2*n).all()
        maxraw=max(maxraw,int(periods.max()))
        if M:maxchiral=max(maxchiral,int(periods.max()))
        for e in (L,U):
            t_wave,r_slot=np.divmod(e,periods);u_cof,rem=np.divmod(e,D)
            assert np.all(t_wave*periods+r_slot==D*u_cof+rem)
            assert np.all((0<=rem)&(rem<D)&(r_slot>=0)&(r_slot<periods))
        lo=L//D;hi=U//D
        whole,tail=np.divmod(hi-lo,m);score=np.zeros(len(D),'i8')
        iv=np.array([pow(t,-1,m) if gcd(t,m)==1 else 0 for t in range(m)])
        for residue in allowed:
            z=(residue*iv[D%m])%m
            projected=whole+((z-lo-1)%m<tail)
            raw_residue=D*z
            direct=(U-raw_residue)//periods-(L-raw_residue)//periods
            assert np.array_equal(direct,projected)
            score+=projected;checked+=len(D)
        assert np.array_equal(score,b[mask]);count+=len(D)
    return {'rows':count,'quotient_residue_counts':checked,'carrier_endpoint_identities':2*count,
            'maximum_raw_period':maxraw,'maximum_chiral_period':maxchiral}

def independent_support(n,w,grid,l,side,k,data):
    """Cross-check atom enumeration, four-factor partitions and CSC semantics at a small scale."""
    A,b,c,keys,rails,defs,metadata=data;top,p2,match,legal=metadata
    L=n*n;Q=2*n
    lo=L if side else max(0,L-k*Q);hi=L+k*Q if side else L+(k+1)*Q
    # Independent multiplicative set expansion carries sorted factorizations
    # including repeated prime occurrences; no shell target is factorized.
    head=[p for p in range(2,n+1) if gcd(p,w)==1 and all(p%d for d in range(2,isqrt(p)+1))]
    products={1:()}
    for p in head:
        for v,factors in list(products.items()):
            u=v*p;fs=factors+(p,)
            while u<=hi:
                assert u not in products;products[u]=fs;u*=p;fs+=(p,)
    donors={s:f for s,f in products.items() if lo<s<=hi}
    assert len(donors)==legal
    assert sum(len(f)==2 for f in donors.values())==p2
    mcount=0
    for s,fs in donors.items():
        if len(fs)==4 and any(fs[0]*fs[j]<=n and s//(fs[0]*fs[j])<=n for j in range(1,4)):mcount+=1
    assert mcount==match
    ds,ms,rr=defs.T
    for j,(key,r) in enumerate(zip(keys,rails)):
        if key>0:assert int(key) in donors
        expected=(abs(key)%ds==0)&((ms==0)|(r%np.maximum(ms,1)==rr))
        assert np.array_equal(np.flatnonzero(expected),np.sort(A.indices[A.indptr[j]:A.indptr[j+1]]))
    return dict(all_legal_smooth_donors=legal,all_incidences=int(A.shape[0]*A.shape[1]),exact_matrix_nonzeros=int(A.nnz))
