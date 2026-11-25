from b10_common import *
from b8_t1 import setup,primes
PARAMS=['head','survivors','kill_lo','kill_hi','repeat_lo','repeat_hi','first_other_arm','gain_index',
        'gain_physical','distinct_lo','distinct_hi','GPF_hash_lo','GPF_hash_hi','reserved','collapse_p','GPF_cards_lo','GPF_cards_hi']
def metric(pts,lo,hi):
    gaps=np.diff(np.r_[np.int64(lo),pts,np.int64(hi)])
    assert len(gaps) and gaps.min()>0
    energy=int(gaps@gaps)
    return [int(gaps.max()),energy,energy-(hi-lo)]
def lattice(lo,hi,step):
    residue=5 if step==6 else 1
    first=lo+(residue-lo)%step;last=hi-(2 if step==6 else 0)
    return first,max(0,(last-first)//step+1)
def tiles(status,first,step,lo,hi,depth):
    head=np.flatnonzero(status)
    live=status[head]==1
    out=[]
    for lev in range(depth+1):
        for k in range(1<<lev):
            a=lo+((hi-lo+1)*k>>lev);b=lo+((hi-lo+1)*(k+1)>>lev)-1
            l=int(head.searchsorted((a-first+step-1)//step))
            h=int(head.searchsorted((b-first)//step,'right'))
            pts=first+step*head[l:h];keep=live[l:h];n=h-l;ids=np.arange(n,dtype=np.int64)
            t=dict(level=lev,tile=k,lo=a,hi=b,n=n,W=int(keep.sum()))
            for key,v,left,right in [('index',ids,-1,n),('physical',pts,a-step,b+step)]:
                R=([1,n+1,0] if key=='index' else metric(v,left,right))
                S=metric(v[~keep],left,right);V=metric(v[keep],left,right)
                D,E=R[:2];ds,es=S[:2]
                chord=(es-1)//E # ceil(es/E)-1
                assert chord<=t['W'] and (D>=ds or t['W']>0) and (E>=ds*ds or t['W']>0)
                t[key]=dict(R=R,S=S,V=V,gap_gate=D<ds,energy_gate=E<ds*ds,
                            D_R_over_D_S=ratio(D,ds),E_R_over_D_S2=ratio(E,ds*ds),H2_floor=chord)
            out.append(t)
    return out
@functools.lru_cache(None)
def api():
    lib=native('b10_burau')
    Ptr=ctypes.POINTER
    lib.ledger.argtypes=[i64]*6+[array(np.uint32),i64,i64,ctypes.c_uint64,array(np.uint8),array(np.uint64),
                                  Ptr(ctypes.c_void_p),Ptr(i64)]
    lib.ledger.restype=i64
    lib.release_ledger.argtypes=[ctypes.c_void_p];lib.release_ledger.restype=None
    return lib
def masksha(status):
    return [sig(np.packbits(status!=0).tobytes()),sig(np.packbits(status==1).tobytes())]
def run(lo,hi,step,z,ps,control=0,seed=0,depth=4):
    first,n=lattice(lo,hi,step);out=np.zeros(n,np.uint8);stats=np.zeros(len(PARAMS),np.uint64)
    ptr=ctypes.c_void_p();length=i64();fn=api()
    end=ps.searchsorted(isqrt(hi),'right')
    assert fn.ledger(first,n,step,lo-step,hi+step,z,ps,end,control,seed,out,stats,ctypes.byref(ptr),ctypes.byref(length))==0
    try:raw=ctypes.string_at(ptr,length.value)
    finally:fn.release_ledger(ptr)
    sums=dict(zip(PARAMS,map(int,stats)));tt=tiles(out,first,step,lo,hi,depth);t=tt[0];m=t['n']
    assert sums['gain_index']==t['index']['V'][2] and sums['gain_physical']==t['physical']['V'][1]-t['physical']['R'][1]
    assert sums['kill_lo']+sums['kill_hi']==m-t['W'] and sums['survivors']==t['W']
    assert sums['distinct_lo']+sums['distinct_hi']-sums['first_other_arm']==m-t['W']
    if not control:assert [sums['distinct_lo'],sums['distinct_hi']]==[sums['GPF_cards_lo'],sums['GPF_cards_hi']]
    return dict(totals=sums,tiles=tt,mask_sha256=masksha(out),stage_length=len(raw),stage_sha256=sig(raw),
                stages=base64.b64encode(zlib.compress(raw,5)).decode(),X_ratio=ratio(t['index']['V'][2],m*(m+1)),
                D_ratio=ratio(t['index']['V'][0],m),z=z,seed=seed,control=control)
def stage_rows(r):
    raw=zlib.decompress(base64.b64decode(r['stages']));assert sig(raw)==r['stage_sha256']
    p=0;row=[];v=shift=0
    for b in raw:
        v|=(b&127)<<shift
        if b>=128:shift+=7;continue
        row.append(v);v=shift=0
        if len(row)==11:
            p+=row[0];row[0]=p;yield row;row=[]
    assert not row and shift==0
