"""Complete head-pattern first failure and one-species supported repairs."""
from fractions import Fraction as F
from geometry import HEAD,FACES
def sums(a):
    n=len(a);step=1
    while step<n:
        for base in range(0,n,2*step):
            for j in range(base+step,base+2*step):a[j]+=a[j-step]
        step*=2
    return a
def produce():
    size=1<<len(HEAD);ds=[1]*size
    for k,p in enumerate(HEAD):
        for i in range(1<<k):ds[i+(1<<k)]=ds[i]*p
    hist=[]
    for n in (256,1024,4096):
        Q=2*n;U=n*(n+2)
        kinds=('P2','P_pven','PP','Even_comp','Pven_comp')
        pools={s:[0]*size for s in kinds}
        for m,d in enumerate(ds):
            if m and d<=Q:
                species=('P2' if m==1 else 'P_pven') if m.bit_count()==1 else ('Even_comp' if m&1 else 'Pven_comp')
                pools[species][m]=1
        for v in pools.values():sums(v)
        # Prime powers vanish on every squarefree head-part witness.
        for name,c in FACES.items():
            g=sums([c[m.bit_count()] if d<=Q and m.bit_count()<len(c) else 0 for m,d in enumerate(ds)])
            for domain in ('physical_ceiling','all_head_signatures'):
                ids=[m for m,d in enumerate(ds) if m and (domain=='all_head_signatures' or d<=U)]
                fails=[m for m in ids if g[m]>0];first=min(fails,key=ds.__getitem__)
                common=(size-1)
                for m in fails:common&=m
                corr={}
                for s,zz in pools.items():
                    miss=next((m for m in fails if zz[m]==0),None)
                    if miss is not None:corr[s]={'possible':False,'uncovered':ds[miss]};continue
                    j=max(fails,key=lambda m:F(g[m],zz[m]))
                    b=F(g[j],c[0]*zz[j])
                    assert all(g[m]*b.denominator<=c[0]*b.numerator*zz[m] for m in ids)
                    corr[s]={'possible':True,'coefficient':str(b),'tight_radical':ds[j]}
                peak=max(fails,key=lambda m:(g[m],-ds[m]))
                hist.append({'N':n,'Q':Q,'face':'G7_adapt' if name=='A5_37' else name,'domain':domain,
                  'nonempty_signatures':len(ids),'positive_signatures':len(fails),
                  'first':ds[first],'factorization':[p for j,p in enumerate(HEAD) if first>>j&1],
                  'first_excess_normalized':str(F(g[first],c[0])),
                  'max_excess_normalized':str(F(g[peak],c[0])),'first_peak_radical':ds[peak],
                  'common_dividing_primes':[p for j,p in enumerate(HEAD) if common>>j&1],'minimal_species_prices':corr})
    return hist
