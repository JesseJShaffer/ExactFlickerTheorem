from b13_common import *
from b12_budget import gap_gain
def legendre_audit(rows):
    from b13_batch import path
    import time
    digest=json.loads(path('t1depth','rebuild').read_bytes())['sha256']
    assert digest==(D/'t1depth_prospective.sha256').read_text().strip()
    extra={r['s']:r for r in sealed(D,'t1depth')}
    assert len(extra)==8
    verify_start=time.monotonic()
    legacy=json.loads((B12/'t2b_audit.json').read_bytes())
    assert legacy['soundness_violations']==0 and legacy['sha256']==(B12/'t2b_prospective.sha256').read_text().strip()
    old={r['s']:r for r in legacy['rows']}
    ps=primes(10**9+4,'audit',setup());lib=native('b13_audit')
    f=lib.audit_shell;f.argtypes=[i64,i64,U,i64,i64,I,i64,I,i64,i64,W,W,W,W];f.restype=i64
    out=[]
    for r in rows:
        first,n=lattice(r['lo'],r['hi'],2);s=r['s']
        p=ps[:ps.searchsorted(s,'right')]
        bands=r['variants'][0]['stages'];ends=np.asarray([v['hi'] for v in bands],np.int64)
        stage=np.zeros((len(ends),5),np.uint64);sums=np.zeros(5,np.uint64)
        edges=np.array(sorted(set(ends.tolist()+[v['Q'] for v in r['variants']])),np.int64)
        repeats=np.zeros(len(edges),np.uint64);max_d=22 if s in extra else 19
        while max_d>0 and (1<<(max_d-1))>max(2048,r['m']):max_d-=1
        occupied=np.zeros((max_d+1,len(ends)),np.uint64)
        assert f(first,n,p,len(p),r['z'],ends,len(ends),edges,len(edges),max_d,sums,stage,repeats,occupied)==0
        cum_repeats=repeats.cumsum().tolist()
        cum_raw=stage[:,0].cumsum().tolist()
        m,W0,gp,lp,phys=sums.tolist();assert m==r['m']==int(stage[:,1].sum())+W0
        gain=int(stage[:,3].sum())
        depths=[v for layer in extra.get(s,{}).get('levels',[]) for v in layer['variants']]
        for v in [*r['variants'],r['symbolic'],*depths]:
            peak=1
            for j,(h,(raw,k,C,G,delta)) in enumerate(zip(v['stages'],stage.tolist(),strict=True)):
                peak=max(peak,delta)
                assert peak<=h['D'] and C<=gap_gain(h['D']) and k<=raw<=h['raw']
                if 'gamma' in v:
                    e=int(edges.searchsorted(min(v['Q'],h['hi'])))
                    assert h['raw']==raw and h['capacity']==cum_raw[j]-cum_repeats[e]
                    assert h['certified']<=occupied[h['depth'],j]
                elif h['depth'] is not None:
                    assert h['certified']==occupied[h['depth'],j]
            assert gain<=v['optimal']
        if s in old:
            assert (W0,gp,gain)==(old[s]['actual_W'],old[s]['owner_GPF_hash'],old[s]['gain'])
        out.append(dict(s=s,m=m,primes=W0,gain=gain,GPF_hash=gp,LPF_hash=lp,physical_hash=phys,stages=stage.tolist(),repeat_edges=edges.tolist(),repeat_counts=repeats.tolist(),
                        occupied_by_depth=occupied.tolist()))
        if s==r['scale']:print('independent Legendre',s,flush=True)
    store(path('t1depth','audit'),encoded(dict(soundness_violations=0,byte_identical=True,sha256=digest,
        shells=len(extra),verified_stage_rows=sum(len(v['stages']) for r in extra.values() for d in r['levels'] for v in d['variants']),
        independent_owner_rows='t1_audit.json',timing='included in T1 audit')))
    return dict(soundness_violations=0,verification_seconds=time.monotonic()-verify_start,shells=len(out),odd_slots=sum(r['s'] for r in rows),rows=out)
