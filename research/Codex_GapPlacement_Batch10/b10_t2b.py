from b10_gap import *
from b8_t1 import plan
SCALES=[(10**k,24) for k in range(4,8)]+[(10**8,8)]
def jobs():
    for S,n in SCALES:
        # The upper eight shells are the central eight of Batch 9's 24-shell ambient.
        b=plan(S,24)
        for s in range(S-n//2,S+n//2):yield S,s,b
def build():
    ps=primes(10**8+4,'native',setup());out=[]
    for S,s,b in jobs():
        lo=s*s+1;hi=(s+1)**2-1
        q=run(lo,hi,2,b['z'],ps,depth=4)
        out.append(dict(scale=S,s=s,lo=lo,hi=hi,burau=q))
        if s==S:print('single-arm Burau',S,flush=True)
    return out
def audit(data):
    lib=setup();ext=native('b10_shell');U=array(np.uint32);B=array(np.uint8)
    f=ext.audit_segment;f.argtypes=[i64,i64,U,i64,i64,B,U,U,array(np.uint64)];f.restype=None
    v=ext.verify_stream;v.argtypes=[B,i64,U,i64,U,U];v.restype=i64
    ps=primes(10**8+4,'audit',lib);odd=0
    for r in data:
        q=r['burau'];lo,hi=r['lo'],r['hi'];first,n=lattice(lo,hi,2)
        np0=int(ps.searchsorted(np.uint32(isqrt(hi)),'right'));head_end=int(ps.searchsorted(np.uint32(q['z']),'right'))
        d=np.zeros(np0,np.uint32);hits=d.copy();gp=np.zeros(1,np.uint64);state=np.empty(n,np.uint8);chunk=4_000_000
        for a in range(0,n,chunk):
            b=min(n,a+chunk);L=first+2*a;H=first+2*(b-1)
            head=np.empty(b-a,np.uint8);mask=np.empty_like(head)
            lib.classical_segment(L,H,ps,head_end,head);lib.classical_segment(L,H,ps,np0,mask)
            part=state[a:b];np.subtract(2*head,mask,out=part)
            f(L,b-a,ps,np0,q['z'],part,d,hits,gp)
        stream=np.frombuffer(zlib.decompress(base64.b64decode(q['stages'])),np.uint8)
        assert sig(stream)==q['stage_sha256'] and v(stream,len(stream),ps,np0,d,hits)==0
        assert int(gp[0])==q['totals']['GPF_hash_lo']
        assert masksha(state)==q['mask_sha256'] and tiles(state,first,2,lo,hi,4)==q['tiles']
        odd+=n
    return dict(soundness_violations=0,shells=len(data),odd_addresses=odd,stage_replay='reverse segmented LPF and all raw hits')
