"""Post-rebuild independent stage-gain and endpoint verification, including controls."""
from b10_gap import *
from b10_batch import TOPICS
import time
def compare(first,step,lo,hi,state,order,ps,q,hits=None):
    f=native('b10_replay').replay
    U,B,I=array(np.uint32),array(np.uint8),array(np.int64)
    f.argtypes=[i64]*5+[B,U,U,i64,B,i64,U,i64,I,i64];f.restype=i64
    data=np.frombuffer(zlib.decompress(base64.b64decode(q['stages'])),np.uint8)
    peaks=np.empty((max(1,min(len(ps),hi-lo+2)),3),np.int64)
    # Each strict increase spends at least one new unit of maximum gap; the smaller bound is valid too.
    empty=np.empty(0,np.uint32)
    n=f(first,len(state),step,lo-step,hi+step,state,order,ps,len(ps),data,len(data),
        hits if hits is not None else empty,int(hits is not None),peaks,len(peaks))
    assert n>=0,(lo,hi,n)
    if n:
        root=q['tiles'][0];assert list(peaks[n-1,1:])==[root[k]['V'][0] for k in ('index','physical')]
    return peaks[:n].tolist()
def extra():
    for t in TOPICS:
        a=json.loads((D/(t+'_audit.json')).read_bytes())
        with (D/(t+'_prospective.json')).open('rb') as f:
            assert a['byte_identical'] and a['soundness_violations']==0 and hashlib.file_digest(f,'sha256').hexdigest()==a['prospective_sha256']
    start=time.monotonic();tw=[];le=[]
    for i,r in enumerate(read('t1')):
        h=r['twin'];lo,hi=h['lo'],h['hi'];first,n=lattice(lo,hi,6)
        lp,gp,_,truth=owners(first,first+6*(n-1)+2,'audit');a,b=lp[::3],lp[1::3]
        ps=conductors(isqrt(hi),'audit');z=h['z4'];head=((a==0)|(a>z))&((b==0)|(b>z))
        pr=np.where(a==0,b,np.where(b==0,a,np.minimum(a,b)))
        win=(truth[::3]!=0)&(truth[1::3]!=0);state=2*head.astype(np.uint8)-win.astype(np.uint8)
        order=np.where(head & (pr!=0),ps.searchsorted(pr)+1,0).astype(np.uint32)
        results=[compare(first,6,lo,hi,state,order,ps,r['pinned'])]
        for q in r['controls']:
            idx=np.flatnonzero(head);x=first+idx*6;w=np.zeros(len(x),np.uint32)
            for row in stage_rows(q):
                p,phase=row[:2]
                match=((x>=p*p)&(x%p==phase))|((x+2>=p*p)&((x+2)%p==phase))
                if q['control']==1 and np.any(w==0):
                    alive=x[w==0];al=alive[alive>=p*p];ar=alive[alive+2>=p*p]+2
                    score=np.bincount(np.r_[al%p,ar%p],minlength=p)
                    assert int(score.argmax())==phase
                w[(w==0)&match]=int(ps.searchsorted(np.uint32(p)))+1
            order.fill(0);order[idx]=w;state=np.zeros(n,np.uint8);state[idx]=1+(w!=0).astype(np.uint8)
            results.append(compare(first,6,lo,hi,state,order,ps,q))
        tw.append(results)
    twins_time=time.monotonic()-start;t2=time.monotonic()
    from b10_t2a import SCALES
    history=json.loads((B9/'t2_prospective.json').read_bytes())
    parent=read('t2a');hmax=max(i['end'] for s in history for i in s['bands'])
    psmall=primes(hmax,'audit',setup());alphabet=np.zeros(hmax+1,np.uint8);alphabet[psmall]=1
    for r,orig in zip(parent,history,strict=True):
        last={'dense':0,'sparse':0}
        for i in orig['bands']:
            raw=zlib.decompress(base64.b64decode(i['multiplicities_u32le']));assert sig(raw)==i['address_multiplicity_sha256']
            m=np.frombuffer(raw,dtype='<u4').astype(np.int64);a=i['K']|1;cm=m[alphabet[a:a+2*len(m):2]==0]
            assert int(cm@cm)==i['L2_comp'] and int(m@m)==i['L2'] and int(cm.sum())==i['Q'] and int(m.sum())==i['N']
            idx=np.flatnonzero(m)
            if len(idx):last[i['bank']]=a+2*int(idx[-1])
        assert last=={k:v[1] for k,v in r['ceilings'].items()}
    ps=primes(10**8+4,'audit',setup());lib=native('b10_replay')
    rev=lib.reverse_field;rev.argtypes=[i64,i64,array(np.uint32),i64,i64,array(np.uint8),array(np.uint32),array(np.uint32),array(np.uint64)]
    rev.restype=None
    for r in read('t2b'):
        q=r['burau'];lo,hi=r['lo'],r['hi'];first,n=lattice(lo,hi,2);end=int(ps.searchsorted(np.uint32(isqrt(hi)),'right'))
        src=ps[:end];raw=np.zeros(end,np.uint32);gp=np.zeros(1,np.uint64);order=np.zeros(n,np.uint32);state=np.empty(n,np.uint8)
        for a in range(0,n,1_000_000):
            b=min(n,a+1_000_000);rev(first+2*a,b-a,src,end,q['z'],state[a:b],order[a:b],raw,gp)
        assert masksha(state)==q['mask_sha256'] and int(gp[0])==q['totals']['GPF_hash_lo']
        le.append(compare(first,2,lo,hi,state,order,src,q,raw))
    store(D/'stage_verification.json',encoded(dict(soundness_violations=0,twins=tw,legendre=le,
        twin_audit_seconds=round(twins_time,3),legendre_audit_seconds=round(time.monotonic()-t2,3),cofactor_maxima_checked=2*len(history))))
if __name__=='__main__':extra()
