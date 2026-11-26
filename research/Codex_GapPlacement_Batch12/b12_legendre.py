"""Shared head-occupancy caps and independent exact Legendre stage maxima."""
from b12_common import *
from b12_budget import envelope,exact_stages
from b10_t2b import jobs
from b10_gap import lattice,masksha
from b8_t1 import primes,setup
from concurrent.futures import ThreadPoolExecutor

def poolmap(fn,items):
    with ThreadPoolExecutor(3) as p:return list(p.map(fn,items))
def one(task,ps):
    S,s,b=task
    result=envelope(s*s+1,(s+1)**2-1,2,b['z'],ps[:ps.searchsorted(s,'right')])
    return dict(scale=S,s=s,**result)
def build():
    p=primes(10**8+4,'native',setup())
    return poolmap(lambda job:one(job,p),jobs())
def audit(rows):
    ps=primes(10**8+4,'audit',setup());parent=prior_audit(B11,'t2b')
    rev=native('b10_replay').reverse_field
    rev.argtypes=[i64,i64,U,i64,i64,B,U,U,W];rev.restype=None
    lab=setup()
    def check(r,old):
        lo,hi,s,z=[r[x] for x in ('lo','hi','s','z')]
        first,n=lattice(lo,hi,2);p=ps[:ps.searchsorted(s,'right')]
        state=np.empty(n,np.uint8);order=np.zeros(n,np.uint32)
        raw=np.zeros(len(p),np.uint32);gp=np.zeros(1,np.uint64);step=4_000_000
        for j in range(0,n,step):
            k=min(n,j+step);x=first+2*j;truth=np.empty(k-j,np.uint8)
            rev(x,k-j,p,len(p),z,state[j:k],order[j:k],raw,gp)
            lab.classical_segment(x,x+2*(k-j-1),p,len(p),truth)
            assert np.array_equal(truth,state[j:k]==1)
        assert old['s']==s and masksha(state)==old['runs'][0]['mask']
        assert int(gp[0])==old['owners']['GPF_hash_lo']
        x=exact_stages(state,order,p,r)
        assert x['gain']==old['runs'][0]['tiles'][0][0][2]
        for b,t in zip(r['bands'],x['stages'],strict=True):
            l,h=p.searchsorted([b['lo'],b['hi']],'right')
            assert int(raw[l:h].sum())==b['raw']
        return dict(s=s,owner_GPF_hash=int(gp[0]),owner_LPF_count=sum(b['kill'] for b in x['stages']),**x)
    results=poolmap(lambda v:check(*v),zip(rows,parent,strict=True))
    return dict(soundness_violations=0,shells=len(rows),odd_addresses=sum(v['s'] for v in rows),rows=results)

