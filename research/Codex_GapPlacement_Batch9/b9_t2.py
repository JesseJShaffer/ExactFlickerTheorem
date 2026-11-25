"""Guarded H1 cofactor multiplicities and physical shell gap audit."""
from b9_common import *
from b8_t1 import SCALES,setup,primes,plan,rs_band
from concurrent.futures import ThreadPoolExecutor
from math import isqrt
from hashlib import sha256

BLOCK=8_000_000
def bands(z,limit):
    # Batch 8 uses (z+1)*2**j in Regime 3. Keep the low regimes as a separate bank.
    K=z+1
    yield 1,K
    while K<=limit:
        yield K,2*K
        K*=2

def largest(previous,values,best):
    if not len(values):return previous,best
    gaps=np.diff(np.r_[previous,values]) if previous is not None else np.diff(values)
    if len(gaps):
        j=int(gaps.argmax())
        right=int(values[j+(previous is None)])
        if int(gaps[j])>best[0]:best=[int(gaps[j]),right-int(gaps[j]),right]
    return int(values[-1]),best

def measure(s,b,ps,co,lib,mode):
    lo,hi=s*s+1,(s+1)**2-1
    z,c=b['z'],b['c']
    limit=hi//(int(ps[np.searchsorted(ps,z,'right')])*int(ps[np.searchsorted(ps,c,'right')]))
    slots=(limit+1)//2
    counts=np.zeros((2,slots),np.uint32) if mode=='native' else None
    tot=np.zeros(21,np.int64); bins=np.zeros((20,2),np.int64)
    h=sha256(); last=None;best=[0,None,None];pi=0
    for a in range(lo|1,hi+1,2*BLOCK):
        end=min(hi,a+2*BLOCK-1)
        mask=np.empty((end-a)//2+1,np.uint8)
        if mode=='native':
            err=lib.edge_multiplicities(a,end,z,c,b['cap'],s*s,ps,len(ps),co,len(co)-1,mask,tot,bins,counts,slots)
            assert err==0,(s,a,err)
        else:
            lib.classical_segment(a,end,ps,len(ps),mask)
        h.update(np.packbits(mask).tobytes())
        pts=a+2*np.flatnonzero(mask);pi+=len(pts)
        last,best=largest(last,pts,best)
    base={'shell':s,'scale':b['S'],'prime_count':pi,'physical_mask_sha256':h.hexdigest(),
          'max_internal_gap':best,'gap_over_2s':ratio(best[0],2*s),'pi_s':int(ps.searchsorted(s,'right'))}
    if mode=='audit':return base
    T,A,B,P=map(int,tot[17:])
    assert T-A-B+P==pi==int(tot[16])
    base.update(T=T,A=A,B=B,P=P,residual_over_pi=ratio(P-(A+B-T),pi),bands=[])
    for tag,m,off in zip(('dense','sparse'),counts,(0,8)):
        reg=tot[off:off+8].reshape(4,2).tolist()
        base[tag+'_regimes']=reg
        assert reg[0]==reg[3]==[0,0]
        N0=P0=0
        for K,end in bands(z,limit):
            start=K|1
            a=(end-start+1)//2
            x=m[start//2:min(slots,(end|1)//2)].astype(np.int64)
            truth=co[start:start+2*len(x):2].astype(bool)
            G=int(ps.searchsorted(end,'left')-ps.searchsorted(start,'left'))-int(start<=2<end)
            N=int(x.sum());P1=int(x[truth].sum());Q=N-P1
            L=int(x@x);v=x[~truth];Lc=int(v@v)
            HG=np.bincount(x[truth]);HC=np.bincount(v)
            hist=lambda H,n:{str(j):int(y) for j,y in enumerate(H) if j and y}|{'0':int(n-sum(H[1:]))}
            ub=isqrt((a-G)*Lc)
            # Integer ceiling of a lower bound with a subtracted square root.
            dev=G*(a-G)*(a*L-N*N)
            floor=max(0,(G*N-isqrt(dev)+a-1)//a)
            assert Q<=ub and floor<=P1 and max(0,N-isqrt((a-G)*L))<=P1
            item=dict(bank=tag,K=K,end=end,a=a,G=G,N=N,P=P1,Q=Q,L2=L,L2_comp=Lc,
                      kappa_all=ratio(a*L,N*N),kappa_comp=ratio((a-G)*Lc,Q*Q),
                      CS_Q_upper=ub,all_second_moment_floor=max(0,N-isqrt((a-G)*L)),
                      variance_floor=floor,prime_hist=hist(HG,G),comp_hist=hist(HC,a-G),
                      address_multiplicity_sha256=hashlib.sha256(x.astype('<u4').tobytes()).hexdigest())
            if K>1:
                g,odd=rs_band(K)
                assert a==odd
                item['RS_model']=ratio(g*N,a)
                item['RS_overshoot']=int(g*N>a*P1)
                item['RS_all_L2_floor']=max(0,N-isqrt((a-g)*L))
            import base64,zlib
            item['multiplicities_u32le']=base64.b64encode(zlib.compress(x.astype('<u4').tobytes(),1)).decode()
            item['stored_odd_addresses']=len(x)
            base['bands'].append(item);N0+=N;P0+=P1 if K>z else 0
        assert N0==sum(v[0] for v in reg) and P0==sum(v[1] for v in reg)
    return base

def run(mode):
    configs=[plan(S,n) for S,n in SCALES]
    lib=setup()
    if mode=='native':
        ext=native('b9_shell')
        fn=ext.edge_multiplicities
        fn.argtypes=lib.edge_segment.argtypes+[array(np.uint32),i64];fn.restype=i64
        lib.edge_multiplicities=fn
    ps=primes(configs[-1]['last'],mode,lib)
    limit=max((b['last']**2)//(int(ps[ps.searchsorted(b['z'],'right')])*int(ps[ps.searchsorted(b['c'],'right')])) for b in configs)
    co=np.zeros(limit+1,np.uint8);co[ps[:ps.searchsorted(limit,'right')]]=1
    rows=[]
    for b in configs:
        with ThreadPoolExecutor(6) as pool:
            rows.extend(pool.map(lambda s:measure(s,b,ps,co,lib,mode),range(b['first'],b['last'])))
        print('Legendre',mode,b['S'],flush=True)
    return rows

def build():return run('native')
def audit(frozen):
    import base64,zlib
    from b8_t1 import quotient_fixture
    actual=run('audit')
    horizon=max(i['end'] for s in frozen for i in s['bands'])
    lib=setup();p=primes(horizon,'audit',lib);co=np.zeros(horizon+1,np.uint8);co[p]=1
    configs={S:plan(S,n) for S,n in SCALES};checked=fixtures=0
    for f,r in zip(frozen,actual,strict=True):
        assert all(r[k]==f[k] for k in r)
        assert sum(i['variance_floor'] for i in f['bands'] if i['K']>1)+f['T']-f['A']-f['B']<=r['prime_count']
        cfg=configs[f['scale']]
        if f['scale']<=100000 and f['shell']<cfg['first']+3:
            fixture=quotient_fixture(p,co,{'lo':f['shell']**2+1,'hi':(f['shell']+1)**2-1},cfg)
            assert fixture==(f['dense_regimes'],f['sparse_regimes'])
            fixtures+=1
        for i in f['bands']:
            m=np.frombuffer(zlib.decompress(base64.b64decode(i['multiplicities_u32le'])),dtype='<u4')
            assert len(m)==i['stored_odd_addresses'] and hashlib.sha256(m.tobytes()).hexdigest()==i['address_multiplicity_sha256']
            start=i['K']|1
            prime=co[start:start+2*len(m):2].astype(bool)
            assert int(m[prime].sum())==i['P'] and int(m[~prime].sum())==i['Q']
            mm=m.astype(np.int64); comp=mm[~prime]
            assert int(mm@mm)==i['L2'] and int(comp@comp)==i['L2_comp']
            assert ratio(i['a']*i['L2'],i['N']**2)==i['kappa_all']
            assert ratio((i['a']-i['G'])*i['L2_comp'],i['Q']**2)==i['kappa_comp']
            for mask,key,size in [(prime,'prime_hist',i['G']),(~prime,'comp_hist',i['a']-i['G'])]:
                h=np.bincount(m[mask]);hh={str(j):int(v) for j,v in enumerate(h) if j and v}
                hh['0']=size-sum(hh.values());assert hh==i[key]
            assert i['variance_floor']<=i['P'] and i['CS_Q_upper']>=i['Q']
            checked+=1
    return {'soundness_violations':0,'segmented_shell_masks':len(actual),'odd_sites':sum(r['shell'] for r in actual),
            'independent_lower_cofactor_histograms':checked,'direct_quotient_shell_fixtures':fixtures}
