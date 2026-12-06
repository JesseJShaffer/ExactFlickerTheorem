"""Cap matrix and a prospective interval for the native, unrestricted Rayleigh maximum."""
from caps import *
from math import gcd

def gram_cap(n,b,v,cap):
    s=Support(n);sf=squarefree(isqrt(s.Q),b)
    co={}
    for d in range(2,n+1):
        if gcd(d,b)!=1 or not cap[d]:continue
        l,h=ln(d);ll,lh=ln(s.l)
        inds=[i for i,j in enumerate(sf) if d%j==0]
        for i in inds:
            for j in inds:
                if j>i:break
                a,k=co.get((i,j),(0,0))
                co[i,j]=a+cap[d]*(ll-h),k+cap[d]*(lh-l)
    g0=[[co.get((max(i,j),min(i,j)),(0,0))[0] for j in range(len(sf))] for i in range(len(sf))]
    g1=[[co.get((max(i,j),min(i,j)),(0,0))[1] for j in range(len(sf))] for i in range(len(sf))]
    return sf,g0,g1

def lower_G_lambda1(gr):
    # All entries here are common lower-coefficient PSD atom sums.
    den=det([r[1:] for r in gr[1:]])
    num=det(gr)
    if not den or not num:
        idx=[]
        for j in range(1,len(gr)):
            test=idx+[j]
            if det([[gr[i][k] for k in test] for i in test])>0:idx=test
        den=det([[gr[i][k] for k in idx] for i in idx]);idx=[0]+idx
        num=det([[gr[i][k] for k in idx] for i in idx])
    assert num>0 and den>0
    return F(num,den*S)

def cap_std(n,b,cap):
    s=Support(n);den,w=fit(isqrt(2*n//b),b)
    weights=[0]*(n+1)
    for e,v in w.items():
        for j in range(e,n+1,e):weights[j]+=v
    ll,lh=ln(s.l)
    return F(sum(cap[d]*weights[d]**2*(lh-ln(d)[0]) for d in range(2,n+1) if gcd(d,b)==1),S*den**2)

def identifiability():
    # Construct an exact nonnegative primal on the *actual* raw count RHS, then switch
    # between two indistinguishable legal heads. Neither step visits shell addresses.
    from majorant import assemble
    from basis import solve_sparse
    import numpy as np
    from scipy.optimize import linprog
    n=128;s=Support(n)
    _,_,ids,_,a=assemble(n,'sym8')
    active=np.diff(a.tocsr().indptr)>0
    rhs=np.array([s.row(d) for d in range(1,2*n+1)])
    obj=np.zeros(len(ids));left=16473;right=18411;obj[ids.index(left)]=-1
    assert (a[:,ids.index(left)]!=a[:,ids.index(right)]).nnz==0
    idx=np.flatnonzero(linprog(obj,A_eq=a[active,:],b_eq=rhs[active],bounds=(0,None),method='highs-ds').x>1e-9)
    ab=a[active,:][:,idx].tocsr()
    rows=[{int(c):1 for c in ab.indices[ab.indptr[i]:ab.indptr[i+1]]} for i in range(ab.shape[0])]
    final=solve_sparse(rows,[int(v) for v in rhs[active]],len(idx))
    assert final and min(final)>0
    for i,row in enumerate(rows): assert sum(final[j] for j in row)==int(rhs[active][i])
    assert dict(zip([ids[j] for j in idx],final))[left]==2
    out={'N':n,'left':left,'right':right,'head_collar':'sym8','primal':[[ids[j],*pair(v)] for j,v in zip(idx,final)]}
    dump(ROOT/'selberg_w2'/'identifiability.json',out)
    return 'selberg_w2/identifiability.json'

def run(priced=None):
    witness=identifiability() if priced is None else "selberg_w2/identifiability.json";rows=[]
    for n in (128,256,512,1024,2048):
        v,s=caps(n)
        pcap=min(wheelcap(s,1,primes(n)),selbergcap(s,1))
        for b in (1,2,6,30):
            stdfile=f'selberg_w2/cells/N{n}-b{b}-buf1.json'
            source=json.loads((ROOT/stdfile).read_text()) if priced is None else priced[n,b]
            gstd=cap_std(n,b,v)
            sf,gr,_=gram_cap(n,b,None,v)
            gmin=lower_G_lambda1(gr)
            lo=F(int(source['B_safe_lower_ticks_2^-66']),T)/gstd
            upper=1+F(pcap*ln(s.l)[1],S)/gmin
            assert 0<lo<=upper
            rows.append({'N':n,'base':b,'squarefree_dimension':len(sf),'rho_lower_ticks_2^-66':str(ticks(lo)),
                         'rho_upper_ticks_2^-66':str(-ticks(-upper)),
                         'P_supported_upper':pcap,'max_period':s.max_period,'target_label_queries':s.target_label_queries,
                         'lower_uses_standard_weight_and_aggregate_majorant':stdfile,'cap_sha256':__import__('hashlib').sha256((','.join(map(str,v))+'\n').encode()).hexdigest()})
    dump(ROOT/'forecasts'/'F4.json',{'forecast':'F4','evidence_class':'PROSPECTIVE_SEALED','target_label_queries':0,
        'requested_exact_native_optimum':'not identified by the supplied allowed marginal model','indistinguishable_profiles':witness,
        'meaning':'Outward bounds on the unrestricted native ratio. Lower: harmonic standard vector evaluated with certified aggregate B. Upper: B<=G+P log(L)e1e1^t and exact minimum supported G lower at lambda1=1.',
        'rows':rows})
if __name__=='__main__':run()
