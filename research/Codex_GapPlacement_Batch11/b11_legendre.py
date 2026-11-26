"""All-phase single-arm greedy, seeded controls, and local excess."""
from b11_common import *
from b10_gap import lattice,run,masksha
from b10_t2b import jobs
from b8_t1 import primes,setup
import time
from concurrent.futures import ThreadPoolExecutor
def single_head(first,n,ps,z,mode):
    small=ps[:ps.searchsorted(z,'right')]
    if mode=='audit':
        head=np.empty(n,np.uint8)
        setup().classical_segment(first,first+2*n-2,ps,len(small),head)
        return head
    head=np.ones(n,np.uint8)
    for v in small[1:]:
        p=int(v);start=max(0,(p*p-first+1)//2);start+=(-(first+2*start)*pow(2,-1,p))%p
        head[start::p]=0
    return head
def local(lo,hi,idx,keep):
    first=lo|1;physical=first+2*idx;out=[]
    for level in range(5):
        cells=[]
        for j in range(1<<level):
            l=lo+((hi-lo+1)*j>>level);h=lo+((hi-lo+1)*(j+1)>>level)-1
            a,b=map(int,np.searchsorted(physical,[l,h+1]));m=b-a
            survivors=np.flatnonzero(keep[a:b])
            ds=np.diff(np.r_[-1,survivors,m]);E=int(ds@ds)
            cells.append([m,len(survivors),E-m-1,ratio(E-m-1,m*(m+1))])
        out.append(cells)
    return out
def one(job,ps):
    S,s,cfg=job;lo=s*s+1;hi=(s+1)**2-1;first,n=lattice(lo,hi,2);z=cfg['z']
    p=ps[:ps.searchsorted(s,'right')];head=single_head(first,n,p,z,'native');ids=np.flatnonzero(head)
    pinned=run(lo,hi,2,z,ps,depth=0);tot=pinned['totals']
    owner={k:tot[k] for k in ['distinct_lo','GPF_hash_lo','GPF_cards_lo','kill_lo','repeat_lo']}
    runs=[]
    fn=native('b11_single').single
    fn.argtypes=[i64,i64,array(np.uint32),i64,i64,i64,ctypes.c_uint64,array(np.uint8),array(np.uint8),array(np.uint32),array(np.int64)]
    fn.restype=i64
    for rule,seed in [(0,0),(2,17),(2,271),(2,65537),(1,0)]:
        live=np.empty(n,np.uint8);phases=np.zeros(len(p),np.uint32);meta=np.zeros(3,np.int64)
        rc=fn(first,n,p,len(p),z,rule,seed,head,live,phases,meta);assert rc==0,(s,rule,rc)
        g=local(lo,hi,ids,live[ids]);surv=int(meta[0]);assert g[0][0][1]==surv
        state=2*head-live;hs=masksha(state)
        if not rule:assert hs==pinned['mask_sha256'] and surv==tot['survivors']
        # Seeded phase histories reproduce from their seeds. Greedy decisions are stored up to collapse.
        start=int(p.searchsorted(z,'right'));active=int(meta[2])
        item=dict(rule=rule,seed=seed,m=len(ids),W=surv,ratio=ratio(surv,len(ids)),tiles=g,
                  collapse=int(meta[1]),active=active,mask=hs,phase_hash=sig(phases[start:start+active].tobytes()))
        if rule==1:item['phases']=blob(phases[start:start+active])
        runs.append(item)
    print('single-arm completed',s,flush=True)
    return dict(scale=S,s=s,z=z,owners=owner,runs=runs)
def build():
    ps=primes(10**8+4,'native',setup());items=list(jobs())
    workers=int(os.environ.get('B11_SHELL_WORKERS','3'))
    with ThreadPoolExecutor(workers) as pool:
        return list(pool.map(lambda j:one(j,ps),items))


def audit_one(job,ps,reference):
    S,s,cfg=job;lo=s*s+1;hi=(s+1)**2-1;start,n=lattice(lo,hi,2);z=cfg['z']
    assert (reference['scale'],reference['s'],reference['z'])==(S,s,z)
    p=ps[:ps.searchsorted(s,'right')];late=p[p>z]
    lab=setup();head=single_head(start,n,p,z,'audit');odd=np.flatnonzero(head)
    pinned_truth=np.empty(n,np.uint8);lab.classical_segment(start,start+2*n-2,p,len(p),pinned_truth)
    r=native('b11_phasecheck')
    r.random_residues.argtypes=[array(np.uint32),i64,ctypes.c_uint64,array(np.uint32)]
    r.random_residues.restype=None
    r.verify_phases.argtypes=[i64,i64,array(np.uint32),i64,array(np.uint32),array(np.uint8),i64,i64]
    r.verify_phases.restype=i64
    # Reconcile the full pinned LPF/GPF trace against independent reverse owners.
    f=native('b10_shell').audit_segment
    f.argtypes=[i64,i64,array(np.uint32),i64,i64,array(np.uint8),array(np.uint32),array(np.uint32),array(np.uint64)]
    f.restype=None
    raw=np.zeros(len(p),np.uint32);deaths=raw.copy();gp=np.zeros(1,np.uint64)
    for i in range(0,n,4_000_000):
        j=min(n,i+4_000_000)
        f(start+2*i,j-i,p,len(p),z,head[i:j],deaths,raw,gp)
    kills=int(deaths.sum());totalraw=int(raw.sum())
    assert reference['owners']==dict(distinct_lo=kills,kill_lo=kills,repeat_lo=totalraw-kills,
                                     GPF_cards_lo=kills,GPF_hash_lo=int(gp[0]))
    exact=check=0
    for q in reference['runs']:
        rule=q['rule'];active=q['active'];ps0=late[:active];values=np.zeros(active,np.uint32)
        if rule==2:r.random_residues(ps0,active,q['seed'],values)
        if rule==1:values=unblob(q['phases']).copy()
        assert sig(values.tobytes())==q['phase_hash']
        live=head.copy()
        if rule:
            explicit=int(rule==1 and S<=10000)
            removed=r.verify_phases(start,n,ps0,active,values,live,explicit,rule)
            assert removed==q['m']-q['W']
            exact+=explicit*active
        else:live=pinned_truth
        assert int(live.sum())==q['W'] and q['m']==len(odd)
        assert masksha(2*head-live)==q['mask'] and local(lo,hi,odd,live[odd])==q['tiles']
        assert q['collapse']==(int(ps0[-1]) if q['W']==0 else 0)
        assert q['collapse'] or active==len(late)
        check+=active
    if S==10000 and s==10000:
        assert one(job,ps)==reference
    print('single-arm audit',s,flush=True)
    return check,exact

def audit(rows):
    ps=primes(10**8+4,'audit',setup())
    with ThreadPoolExecutor(int(os.environ.get('B11_SHELL_WORKERS','3'))) as pool:
        totals=list(pool.map(lambda pair:audit_one(pair[0],ps,pair[1]),zip(jobs(),rows,strict=True)))
    return dict(soundness_violations=0,shells=len(rows),odd_addresses=sum(r['s'] for r in rows),
                phase_replays=sum(t[0] for t in totals),all_phase_scalar_maximum_checks=sum(t[1] for t in totals),
                deterministic_subset_shell=10000)
