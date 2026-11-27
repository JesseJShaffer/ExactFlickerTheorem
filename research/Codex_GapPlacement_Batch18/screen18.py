"""Exhaustive class-number and inert-prefix screen over all negative fundamental discriminants."""
from core18 import *
from t2gen import factor
from functools import lru_cache

@lru_cache(maxsize=8)
def residues(p):
    chi=-np.ones(p,np.int8);s=np.arange(1,(p+1)//2,dtype=np.int64)
    chi[s*s%p]=1;chi[0]=0
    return chi

def character(d,ns):
    if d==1:return np.ones_like(ns,dtype=np.int8)
    odd=abs(d);prod=1;out=np.ones_like(ns,dtype=np.int8)
    for p,e in factor(odd):
        if p==2:continue
        assert e==1;prod*=p if p%4==1 else -p
        out*=residues(p)[ns%p]
    even=d//prod
    if even!=1:
        masks={-4:[0,1,0,-1],8:[0,1,0,-1,0,-1,0,1],-8:[0,1,0,1,0,-1,0,-1]}
        mask=np.array(masks[even],np.int8);out*=mask[ns%len(mask)]
    return out

def scan(cap=10**7):
    h=np.zeros(cap+1,np.int32);fn=kernel('b18_screen').class_numbers
    fn.argtypes=[ctypes.c_int,ctypes.c_void_p];fn.restype=None;fn(cap,h.ctypes.data)
    sf=np.ones(cap+1,bool);sf[0]=False
    for v in primes(math.isqrt(cap)):sf[int(v)**2::int(v)**2]=False
    a=np.arange(1,cap+1,dtype=np.int64)
    a=a[((a%4==3)&sf[1:])|((a%4==0)&np.isin(a//4%4,[1,2])&sf[a//4])]
    w=np.where(a==3,6,np.where(a==4,4,2))
    score=h[a].astype(np.int64)**2*10**10//(a*w*w)
    prefix=np.zeros(len(a),np.int32);pending=np.arange(len(a))
    for pv in primes(2003):
        p=int(pv);ch=np.array([0,1,0,-1,0,-1,0,1],np.int8)[(-a[pending])%8] if p==2 else residues(p)[(-a[pending])%p]
        prefix[pending[ch!=-1]]=p;pending=pending[ch==-1]
        if not len(pending):break
    assert not len(pending) and h[a].min()>0
    def ranked(ids,n):
        if len(ids)>n:
            cutoff=np.partition(score[ids],n-1)[n-1];ids=ids[score[ids]<=cutoff]
        return sorted(map(int,ids),key=lambda j:(Q(int(h[a[j]])**2,int(a[j]*w[j]**2)),int(a[j])))[:n]
    def desert(ids,n):
        chosen=[]
        for p in sorted(np.unique(prefix[ids]),reverse=True):
            chosen+=ranked(ids[prefix[ids]==p],n-len(chosen))
            if len(chosen)==n:break
        return chosen
    new=np.flatnonzero(a>485347);hi=np.flatnonzero(a>=9_000_000)
    selected={}
    for name,idx in [('small_L',ranked(new,32)),('inert_desert',desert(new,32)),('global_low',ranked(np.arange(len(a)),8)),('top_decile',ranked(hi,8)),('inert_reserve',desert(new,64))]:
        for j in idx:
            if name=='inert_reserve' and sum(d>485347 for d in selected)>=50:break
            selected.setdefault(int(a[j]),[]).append(name)
    for d in (163,10343,77683,85507,462883):selected.setdefault(d,[]).append('prior')
    records=[]
    for d,why in sorted(selected.items()):
        i=int(a.searchsorted(d));ps=primes(2003);ch=character(-d,ps.astype(np.int64))
        assert int(ps[np.flatnonzero(ch!=-1)[0]])==prefix[i]
        records.append(dict(D=d,h=int(h[d]),w=int(w[i]),P=int(prefix[i]),split=int(ps[np.flatnonzero(ch==1)[0]]),why=why))
    return dict(cap=cap,fundamental=len(a),reduced_digest=sha(h[a].astype('<i4').tobytes()),max_h=int(h[a].max()),
                desert_hist={int(p):int(n) for p,n in zip(*np.unique(prefix,return_counts=True))},records=records)

