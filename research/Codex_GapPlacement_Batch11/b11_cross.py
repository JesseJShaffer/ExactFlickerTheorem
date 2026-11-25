"""Constructive bilateral H1 credits and exact G2.44 per-deletion budgets."""
from b11_common import *
from b10_gap import lattice,run,stage_rows,PARAMS
from b10_t1 import cases
from b9_t3 import compute
import base64,zlib
U=array(np.uint32);B=array(np.uint8);W=array(np.uint64);I=array(np.int64)
def perkill(first,n,lo,hi,z,ps):
    f=native('b11_burau').ledger
    f.argtypes=[i64]*6+[U,i64,i64,ctypes.c_uint64,B,W,ctypes.POINTER(ctypes.c_void_p),ctypes.POINTER(i64),W]
    f.restype=i64
    q=native('b11_burau');q.release_ledger.argtypes=[ctypes.c_void_p];q.release_ledger.restype=None
    out=np.zeros(n,np.uint8);stats=np.zeros(len(PARAMS),np.uint64)
    maxima=np.zeros(len(ps),np.uint64);ptr=ctypes.c_void_p();size=i64()
    assert f(first,n,6,lo-6,hi+6,z,ps,len(ps),0,0,out,stats,ctypes.byref(ptr),ctypes.byref(size),maxima)==0
    try:raw=ctypes.string_at(ptr,size.value)
    finally:q.release_ledger(ptr)
    return raw,maxima
def budget(raw,ps,maxima,z,m):
    q=dict(stages=base64.b64encode(zlib.compress(raw)).decode(),stage_sha256=sig(raw))
    rows=[]
    for r in stage_rows(q):
        p=r[0];c=int(maxima[ps.searchsorted(p)]);k=r[2]+r[3];gain=r[7]
        assert (c>0)==(k>0) and c<=gain<=k*c
        rows.append([p,k,c,gain,r[4]+r[5],r[6]])
    ceiling=m*(m+1);total=sum(r[3] for r in rows)
    upper=int(ps[-1]);a=z;bands=[]
    while a<upper:
        hi=min(2*a,upper);active=[r for r in rows if a<r[0]<=hi]
        k=sum(r[1] for r in active);c=max((r[2] for r in active),default=0)
        b=dict(lo=a,hi=hi,k=k,C=c,budget=k*c,gain=sum(r[3] for r in active),
               naive=(int(ps.searchsorted(hi,'right')-ps.searchsorted(a,'right'))*max((r[3] for r in active),default=0)),
               repeats=sum(r[4] for r in active),J=sum(r[5] for r in active))
        bands.append(b);a=hi
    splits=[]
    for b in bands[:-1]:
        left=[r for r in rows if r[0]<=b['hi']];right=rows[len(left):]
        cap=sum(sum(v[1] for v in r)*max((v[2] for v in r),default=0) for r in (left,right))
        splits.append([b['hi'],cap])
    naive=(len(ps)-int(ps.searchsorted(z,'right')))*max(r[3] for r in rows)
    dyadic=sum(b['budget'] for b in bands)
    assert total<ceiling and total<=dyadic
    return dict(ceiling=ceiling,gain=total,dyadic=dyadic,one_cut=splits,naive=naive,
                naive_dyadic=sum(b['naive'] for b in bands),bands=bands,stages=blob(np.asarray(rows,dtype='<i8')))
def has_mixed(x,lp,gp,z,c,cap):
    # On the fourth-root head there are at most three prime factors with multiplicity.
    # A mixed Regime-3 ray on a rough slot consumes exactly three factors.
    d=np.maximum(lp,1);g=np.maximum(gp,1);mid=x//d//g
    bd=np.zeros(len(x),bool);bs=bd.copy()
    for p,q,k in ((d,mid,g),(d,g,mid),(mid,g,d)):
        good=(p>z)&(p<=c)&(q>c)&(q<=x//q)&(k>z)&(k<(z+1)**2)
        bd|=good&(p*q<=cap);bs|=good&(p*q>cap)
    return bd,bs
def window(job,mode,pre=None):
    topic,tag,X,label,lo,hi=job
    f=compute((tag,X,label,lo,hi),mode);z=f['z4'];c=f['z'];base=f['without_J']
    cap0,cap1=band_geometry(c);cap=cap1-cap0+1
    first,n=lattice(lo,hi,6);x=first+6*np.arange(n,dtype=np.int64)
    lp,gp,raw,truth=owners(first,int(x[-1])+2,mode)
    a,b=lp[::3],lp[1::3];head=((a==0)|(a>z))&((b==0)|(b>z))
    x=x[head];ga=gp[::3][head];gb=gp[1::3][head];a=a[head];b=b[head]
    m=len(a);A=int(np.count_nonzero(a));B0=int(np.count_nonzero(b));J=int(np.count_nonzero((a!=0)&(b!=0)))
    assert J==f['H1']['J_both'] and m-A-B0==base
    qs=[];firstQ=None
    for power in (30,35,40,45):
        Q=root(X**power,100)
        small=int(((a>z)&(a<=Q)&(b>z)&(b<=Q)).sum())
        assert small<=J
        qs.append([power,Q,small,base+small])
        if base+small>0 and firstQ is None:firstQ=Q
    Ld,Ls=has_mixed(x,a,ga,z,c,cap);Rd,Rs=has_mixed(x+2,b,gb,z,c,cap)
    pair=[int((u&v).sum()) for u in (Ld,Ls) for v in (Rd,Rs)]
    mixed=int(((Ld|Ls)&(Rd|Rs)).sum())
    tiles=[]
    cuts=[j*m//32 for j in range(33)]
    for l,r in zip(cuts,cuts[1:]):
        tiles.append(max(0,int(np.count_nonzero(a[l:r]))+int(np.count_nonzero(b[l:r]))-int(r-l)))
    floor=max(0,A+B0-m);local=sum(tiles);assert floor<=local<=J and mixed<=J
    row=dict(X=X,place=tag,alpha=int(label),lo=lo,hi=hi,z=z,c=c,m=m,A=A,B=B0,J=J,H1_alone=base,
             H1_with_J=f['with_J'],omc=f['OMC'],owners=f['owner_sha256'],physical_rails=f['physical_rails'],
             signed_lanes=f['signed_image'],cutoffs=qs,first_positive_Q=firstQ,mixed=mixed,mixed_arms=pair,
             j_cov=ratio(J*m-A*B0,m),j_relative=ratio(J*m,A*B0),frechet=floor,partition_frechet=local)
    if label in ('60','65'):
        ps=conductors(isqrt(hi),mode)
        if mode=='native':
            buf,maxima=perkill(first,n,lo,hi,z,ps);row['budget']=budget(buf,ps,maxima,z,m)
        else:
            old=run(lo,hi,6,z,ps,depth=0)
            # Reverse-neighbor stack for individual gains using segmented Eratosthenes owners.
            from b10_gap import masksha
            al,br=lp[::3],lp[1::3];death=np.where(al==0,br,np.where(br==0,al,np.minimum(al,br)))
            order=np.where(head&(death>0),ps.searchsorted(death)+1,0).astype(np.uint32)
            state=2*head.astype(np.uint8)-(truth[::3].astype(bool)&truth[1::3].astype(bool)).astype(np.uint8)
            assert masksha(state)==old['mask_sha256']
            buf=zlib.decompress(base64.b64decode(old['stages']))
            f0=native('b11_replay').replay
            f0.argtypes=[i64]*5+[B,U,U,i64,B,i64,U,i64,I,i64,W];f0.restype=i64
            bf=np.frombuffer(buf,np.uint8);maxima=np.zeros(len(ps),np.uint64);peaks=np.zeros((len(ps),3),np.int64)
            assert f0(first,n,6,lo-6,hi+6,state,order,ps,len(ps),bf,len(bf),np.empty(0,np.uint32),0,peaks,len(ps),maxima)>=0
            row['budget']=budget(buf,ps,maxima,z,m)
    return row
def fine():return [j for j in cases() if j[0]=='T1b']
def build():return [window(j,'native') for j in fine()]
def audit(rows):
    assert [window(j,'audit') for j in fine()]==rows
    return dict(soundness_violations=0,windows=len(rows),per_kill_windows=sum('budget' in r for r in rows),
                checked_slots=sum(r['omc'][0] for r in rows))

