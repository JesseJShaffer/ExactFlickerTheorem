"""Fixed-anchor factorial rungs with physical 420-stride energy cells."""
from b9_common import *
from b8_t2 import shape
from b8_crt import phases,exact,bounded,phase_energy,centers,CQ
from math import factorial,isqrt
from concurrent.futures import ThreadPoolExecutor

# Separate immutable foreign-function signature for concurrent GMP evaluations.
@functools.lru_cache(None)
def moment_function():
    return ctypes.CFUNCTYPE(i64,array(np.int64),i64,i64,array(np.uint32),i64,array(np.uint64))(
        ('conditional_pair_moment',native('b8_t2_moment')))

def contract(a,p,primes):
    buf=np.empty((3+2*p,2),np.uint64)
    assert moment_function()(a,len(a),p,primes,len(primes),buf)==0
    v=[int(lo)+(int(hi)<<64) for lo,hi in buf]
    return (v[0],v[1]),list(zip(v[3::2],v[4::2])),v[2]

import b8_crt
b8_crt.contract=contract
DELTA=5040
def geometry():
    for N in (10,11,12,13):
        A,V,L,R=shape(N,DELTA)
        m=N; i=0
        while True:
            H=m*factorial(N-1);end=m==N*(N+1)
            # Include the checkpoint itself and keep the promotion frame on its old bridge.
            first=H-DELTA+2 if end else H
            yield N,A,i,H,first,L,R
            if end or (N==13 and i==3):break
            m=min(N*(N+1),3*m//2);i+=1

def frame(g,mode):
    N,A,i,H,first,L,R=g
    E=np.arange(first,first+DELTA,2,dtype=np.int64)
    lo,hi=int(E[0])-R,int(E[-1])-L
    z=root(int(E[-1]),3)
    la,ga,ra,ta=owners(L,R,mode)
    lp,gp,raw,truth=owners(lo,hi,mode)
    donor=L+2*np.flatnonzero((la==0) if mode=='native' else ta)
    fn=native('b8_t2_kernel').reserve
    U,B,I=[array(x) for x in (np.uint32,np.uint8,np.int64)]
    fn.argtypes=[i64]*5+[U,B,B,i64,I,i64,I,i64,I,i64,I,I];fn.restype=i64
    O=np.zeros((len(E),12),np.int64);empty=np.empty(0,np.int64)
    assert fn(L,R,lo,hi,z,lp,raw,truth,int(mode=='audit'),donor,len(donor),E,len(E),empty,0,O,empty)==0
    assert np.array_equal(O[:,6]+O[:,9],O[:,8])
    meta=dict(N=N,A=A,rung=i,H=H,physical=[first,int(E[-1])],donor=[L,R],z=z,
              owner_sha256=[digest(la,ga,ra),digest(lp,gp,raw)],OMC=packed(O))
    return meta,E,O,donor

def build(gs=None):
    rows=[]
    for g in (geometry() if gs is None else gs):
        meta,E,O,bank=frame(g,'native')
        N,A,i,H,*_=g
        data=phases(bank,meta['z'],conductors(meta['z'],'native'),420)
        full=N==11 and i<=3
        args={int(e)%105:int(e) for e in E[:210]}
        def compute(e):
            return exact(data,e,bank) if full else (*bounded(data,e),None)
        with ThreadPoolExecutor(3 if full else 1) as pool:
            cache=dict(zip(args,pool.map(compute,args.values())))
        cells=[]
        for j in range(210):
            seq=O[j::210];es=seq[:,0];F=seq[:,8];W=seq[:,6]
            e=int(es[0]);am,bm,err=cache[e%105]
            c=centers(F);result=phase_energy(F,am,bm,es,data[0],c)
            ec=sum((int(v)-c)**2 for v in W);margin=c-isqrt(ec)
            assert margin<=min(W)
            item=dict(E0=e,**rail(e%12),c=c,energy=ec,margin=margin,W_min=int(min(W)),
                      error80=err,**result)
            cells.append(item)
        meta.update(cells=cells,method='GMP80' if full else 'directed collision enclosure')
        rows.append(meta)
        print('rung',N,i,H,min(x['margin'] for x in cells),flush=True)
    return rows

def audit(rows,gs=None):
    n=0
    for g,r in zip(geometry() if gs is None else gs,rows,strict=True):
        meta,E,O,_=frame(g,'audit');assert all(meta[k]==r[k] for k in meta)
        for j,x in enumerate(r['cells']):
            W=O[j::210,6]; c=x['c']
            assert x['energy']==sum((int(w)-c)**2 for w in W) and x['margin']<=int(W.min())
        n+=len(E)
    return dict(soundness_violations=0,segmented_frame_targets=n,stride420_cells=210*len(rows))
