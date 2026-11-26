"""Geometry and aggregate cofactor prime counts precede the composite-color audit."""
from b13_common import *
from b12_quantile import moment_floor
import base64,zlib,math
@functools.lru_cache(None)
def counts(x,M):
    ps=conductors(max(M,isqrt(x)),'native');a=np.zeros(M,np.int64)
    f=native('b13_residue_count').progression_pi;f.argtypes=[i64,i64,U,i64,I];f.restype=None
    f(x,M,ps,len(ps),a)
    return a
def unpack_band(b):
    raw=zlib.decompress(base64.b64decode(b['multiplicities_u32le']))
    assert sig(raw)==b['address_multiplicity_sha256']
    return np.frombuffer(raw,'<u4')
def source():
    return zip(sealed(B9,'t2'),sealed(B12,'t2a'),strict=True)
def terminal(s,r):
    return next((b,t) for t in r['bands'] if t['bank']=='dense' and t['group']=='terminal'
                for b in s['bands'] if b['bank']=='dense' and b['K']==t['K'])
def layouts(n):
    for M,d in ((30,0),(210,0),(6,1),(6,2),(6,3)):
        yield M,d,[(n*i//(1<<d),n*(i+1)//(1<<d)) for i in range(1<<d)]
def build():
    rows=[]
    for s,r in source():
        b,t=terminal(s,r);start=b['K']|1;end=t['end']
        n=(end-start+1)//2;vec=unpack_band(b);m=vec[:n].astype(np.int64)
        assert len(m)==n and not np.any(vec[n:]);banks=[]
        # Legacy hybrid uses its existing best grid for the whole shell. Also
        # retain the price of the same grid with this one dense band removed.
        prior=max(v for d,k,v in r['floors'])
        grids={(g['divisor'],g['k']):g['hybrid'] for g in t['grid']}
        rest=max(v-grids[d,k] for d,k,v in r['floors'])
        for M,d,parts in layouts(n):
            strata=[];fl=0
            for j,(l,h) in enumerate(parts):
                x=start+2*l;upper=start+2*h-1
                G=counts(upper,M)-counts(x-1,M)
                for i in range(min(h-l,M//2)):
                    rr=(x+2*i)%M;vals=m[l+i:h:M//2]
                    a=len(vals);g=int(G[rr]);N=int(vals.sum());L=int(vals@vals)
                    floor=moment_floor(a,g,N,L);fl+=floor
                    strata.append([j,rr,a,g,N,L,floor])
            assert sum(v[4] for v in strata)==t['N'] and sum(v[3] for v in strata)==t['G']
            banks.append(dict(mod=M,depth=d,split=fl,hybrid=max(t['floor'],fl),shell_floor=max(prior,rest+fl),
                              strata=strata))
        rows.append(dict(s=r['s'],scale=r['scale'],K=b['K'],end=end,band_floor=t['floor'],
                         B12_best_shell=prior,other_best=rest,profiles=banks))
    return rows
def audit(rows):
    import b9_t2
    from math import gcd
    high=max(s['end'] for s in rows)
    pc=primes(high,'audit',setup());truth=np.zeros(high+1,bool);truth[pc]=True
    actual=b9_t2.run('audit');res=[]
    for row,(src,prior),shell in zip(rows,source(),actual,strict=True):
        b,t=terminal(src,prior);start=b['K']|1;n=(row['end']-start+1)//2
        m=unpack_band(b)[:n].astype(np.int64);col=truth[start:start+2*n:2]
        coords=start+2*np.arange(n,dtype=np.int64)
        profiles=[];Q=int(m[~col].sum())
        for p,(M,d,parts) in zip(row['profiles'],layouts(n),strict=True):
            geom=Fraction();ener=Fraction();loc=[];measures=[];smooth=[0,0,0,0]
            for j,rr,a,g,N,L,floor in p['strata']:
                l,h=parts[j];skip=((rr-(start+2*l))%M)//2
                v=m[l+skip:h:M//2];colors=col[l+skip:h:M//2]
                c=v[~colors];q=int(c.sum());lc=int(c@c)
                assert (a,g,N,L)==(len(v),int(colors.sum()),int(v.sum()),int(v@v))
                assert floor<=N-q
                if N:
                    geom+=Fraction((a-g)*N,a);ener+=Fraction(lc*a,N)
                if q:loc.append((Fraction((a-g)*lc,q*q),j,rr))
                if gcd(rr,M)>1:
                    for k,num in enumerate((a-g,q,lc,N)):smooth[k]+=num
                measures.append([j,rr,a-g,q,lc])
            worst=max(loc,default=None)
            assert sum(v[3] for v in measures)==Q and p['hybrid']<=int(m[col].sum())
            assert p['shell_floor']<=shell['prime_count'] and shell['shell']==row['s']
            profiles.append(dict(mod=M,depth=d,weighted=str(geom*ener/Q**2) if Q else None,
                worst=[str(worst[0]),*worst[1:]] if worst else None,nonunit_composites_hits_L2_total=smooth,
                buckets=measures))
        # Exact coordinates and least prime factors for highest multiplicities.
        ids=np.flatnonzero((~col)&(m>0));ids=ids[np.lexsort((coords[ids],-m[ids]))[:8]]
        top=[]
        for i in ids:
            k=int(coords[i]);fac=next(int(p) for p in pc if k%int(p)==0)
            top.append([k,int(m[i]),fac])
        base=min((Fraction(g['geometric_weighted']),g['divisor'],g['k']) for g in t['grid'] if g['geometric_weighted'] is not None) if Q else None
        # Localize the Batch 12 d=64, k=8 diagnostic with independent colors.
        # Removing primes leaves composite counts and their moments invariant.
        ref=next(g for g in t['grid'] if g['divisor']==64 and g['k']==8)
        def sparse_stats(left,right):
            lo=(left-start)//2;hi=(right-start)//2
            sel=~col[lo:hi];v=m[lo:hi][sel];addr=coords[lo:hi][sel]
            count=len(v);active=int(np.count_nonzero(v));hits=int(v.sum());energy=int(v@v)
            return dict(left=left,right=right,composites=count,positive=active,hits=hits,L2=energy,
                        occupancy_factor=ratio(count,active),active_kappa=ratio(active*energy,hits*hits),
                        kappa=ratio(count*energy,hits*hits))
        candidates=[sparse_stats(l,h) for l,h in zip(ref['cuts'],ref['cuts'][1:])]
        local=max((a for a in candidates if a['hits']),key=lambda x:Fraction(x['kappa']),default=None)
        assert (local['kappa'] if local else None)==ref['worst_local']
        if local:
            l=(local['left']-start)//2;h=(local['right']-start)//2
            for mod in (30,210):
                sel=(~col[l:h])&(np.gcd(coords[l:h],mod)>1)
                v=m[l:h][sel]
                local['nonunits_'+str(mod)]=[len(v),int(np.count_nonzero(v)),int(v.sum()),int(v@v)]
        full=sparse_stats(start,start+2*n)
        res.append(dict(s=row['s'],scale=row['scale'],prime_count=shell['prime_count'],Q=Q,
            kappa=t['baseline'],sparsity=full,quantile_local=local,quantile_best=[str(base[0]),*base[1:]] if base else None,profiles=profiles,top=top))
    return dict(soundness_violations=0,shells=len(rows),strata=sum(len(p['buckets']) for s in res for p in s['profiles']),rows=res)
