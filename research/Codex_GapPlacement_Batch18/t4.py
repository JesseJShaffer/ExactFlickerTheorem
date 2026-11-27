"""Predict old-stock loss from a head and coarsened quotient/physical tail before reading new winners."""
from core18 import *
from balls16 import *
from t4gen import ladder
prior=past_module('t4run')
DEPENDENCIES=[B17/'t4run.py']
NATIVE=['b17_owner','b18_caps']
def run():
    oldrows={(z['N'],z['E'],z['A'],z['d']):z for z in old('t4')['rows']};rows=[];ladders=[]
    anchors=[]
    for rung in range(10,18):
        E0=math.factorial(rung);lo=10081;gap=(rung-1)*(rung-2)
        ps=primes(math.isqrt(E0+math.factorial(11)+10));part=ctypes.c_void_p;i=ctypes.c_int64
        own=kernel('b17_owner').owners;own.argtypes=[i,i,part,i,part];own.restype=None
        @functools.lru_cache(180)
        def owners(first,n):
            out=np.zeros(n,np.int64);own(first,n,ps.ctypes.data,len(ps),out.ctypes.data);return out
        prior.owners=owners;fn=kernel('b18_caps').caps;fn.argtypes=[i,i,i,i,part,part,i,part,part];fn.restype=None
        for c,A in ((8,840),(32,2310)):
            box=ends(c*iv.ln(I(E0))**2/A);assert math.ceil(box[0])==math.ceil(box[1]);W=A*math.ceil(box[0])
            for delta in range(0,12,2):
                E=E0+delta;a,w,_,base=prior.sheet(E,lo,W);common=np.asarray(w[gap//2:],np.uint8);H=int(common.sum());K=int(w[:gap//2].sum())
                anchors.append([rung,A,base])
                for d in (2,24,5040,2310,math.factorial(11)):
                    upper=E+d-(lo+gap);root2=math.isqrt(upper)
                    cuts=np.array([root(upper,3),root2//2,19*root2//20],np.int64);out=np.zeros((3,3),np.int64)
                    fn(E,d,lo+gap,len(common),common.ctypes.data,ps.ctypes.data,len(ps),cuts.ctypes.data,out.ctypes.data)
                    caps=[[int(y),int(h),int(u),int(v),ratio(h+v,H)] for y,(h,u,v) in zip(cuts,out)]
                    _,w1,upper_owner,nxt=prior.sheet(E+d,lo+gap,W);dest=w1[:-gap//2]
                    blk=common.astype(bool)&~dest;ret=common.astype(bool)&dest
                    R=int((~common.astype(bool)&dest).sum());J=int(w1[-gap//2:].sum())
                    b,cnt=np.unique(upper_owner[:-gap//2][blk],return_counts=True);B=int(blk.sum())
                    assert H-B==int(ret.sum()) and base['W']-K-B+R+J==nxt['W'] and all(d%int(p) for p in b)
                    for y,h,u,v,_ in caps:
                        assert h==int(cnt[b<=y].sum()) and B<=h+v<=h+u
                    if (rung-1,E,A,d) in oldrows:
                        o=oldrows[rung-1,E,A,d];assert [B,R,J,K]==[o[k] for k in ('B','R','J','K')]
                    rows.append(dict(n=rung,E=E,A=A,width=W,d=d,H=H,K=K,J=J,R=R,B=B,new=nxt['W'],retained=H-B,
                        blocking=ratio(B,H),caps=caps,owners=list(zip(map(int,b),map(int,cnt))),next_read=nxt))
        ladders.append([E0+2,ladder(E0+2,[5,7,11,13])])
    fixtures=old('t4')['fixtures']
    for f in fixtures:assert sum(r[-1] for r in f['tensor'])==len(f['physical'])
    return dict(rows=rows,old_sheets=anchors,ladders=ladders,tensor_fixtures_sha=sha(enc(fixtures)),twin=old('t4')['twin'])

