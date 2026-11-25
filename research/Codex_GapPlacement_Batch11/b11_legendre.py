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

