"""Physical twin windows, exact oriented energies and bilateral guarded H1."""
from b9_common import *
from b8_t3 import WHEEL,ALL4,COLS
from math import isqrt,factorial
from fractions import Fraction as Fr

def windows():
    for X in (10**6,10**7,10**8,10**9,10**10):
        widths={s*k:label for s in [isqrt(X)] for k,label in [(2,'2sqrt'),(10,'10sqrt'),(50,'50sqrt')]}
        for a in (55,60,65):widths[root(X**a,100)]='alpha'+str(a)
        widths[2000000]='fixed2M'
        shift=X
        for L,label in sorted(widths.items()):
            yield 'common_origin',X,label,X+1,X+L
            yield 'disjoint',X,label,shift+1,shift+L
            shift+=L
    ps=conductors(101000,'native').tolist()
    for q0 in (1000,10000,100000):
        start=int(np.searchsorted(ps,q0))
        for threshold in (4,10,20):
            p,q=next((p,q) for p,q in zip(ps[start:],ps[start+1:]) if q-p>=threshold)
            yield 'prime_square',q0,str(threshold),p*p+1,q*q-1
    for N in range(9,13):
        A=factorial(N);L=10*isqrt(A)
        yield 'factorial_whole',N,'10sqrt',A,A+L-1
        yield 'factorial_shadow',N,'r<=N',A,A+N
        yield 'factorial_interior',N,'r>N',A+N+1,A+L-1

def orient(z,seen,lp,ps,shift):
    F=len(seen)
    ps=ps[ps>z].astype(np.int64)
    loss=np.bincount(lp,minlength=int(ps[-1])+1) if len(ps) else []
    M=F-np.searchsorted(seen,ps*ps)
    header=ps+shift
    M-=((header>=ps*ps)&np.isin(header,seen)).astype(np.int64)
    B=Fr();V=Fr();profile=[]
    for p,n,h in zip(ps,M,loss[ps] if len(ps) and F else [0]*len(ps)):
        p,n,h=map(int,(p,n,h))
        if not n:assert not h;continue
        profile.append([p,n,h])
        B+=Fr(n,F*(p-1))
        delta=max(0,h*(p-1)-n)
        V+=Fr(delta*delta,n*F*(p-1))
    g=1-B
    safety=g*g/(B*V) if g>0 and B and V else None
    loss_count=int(np.count_nonzero(lp)); W=F-loss_count
    # floor(F*g-F*sqrt(BV)) is bounded tightly with integer scaling.
    if F:
        # The certificate W >= F*g - F*sqrt(B*V) yields an integer lower bound.
        # ceil((a-sqrt(b))/d) via floor(sqrt(b)) with a common denominator.
        a=F*g; r=F*F*B*V
        den=a.denominator*r.denominator
        num=int(a*den)
        floor=-((isqrt(int(r*den*den))-num)//den)
    else:floor=0
    assert floor<=W
    return dict(F=F,U=loss_count,W=W,margin=floor,B=str(B),Vplus=str(V),
                g=str(g),safety=str(safety) if safety is not None else None,
                safety_status='finite' if safety is not None else ('infinite' if F and g>0 and B*V==0 else 'empty_or_nonpositive'),
                profiles=packed(np.array(profile,dtype=np.int64).reshape(-1,3)))

def compute(geometry,mode):
    kind,X,label,lo,hi=geometry
    first=6*((lo+1+5)//6)-1
    last=6*((hi-1)//6)-1
    assert first>=lo and last+2<=hi
    n=max(0,(last-first)//6+1)
    # Empty shadow clips retain both endpoints and their physical desert.
    coords=np.arange(first,last+1,6,np.int64)
    lp,gp,raw,truth=owners(first,last+2,mode) if n else (
        np.zeros(0,np.uint32),np.zeros(0,np.int64),np.zeros(0,np.uint8),np.zeros(0,np.uint8))
    truthvals=(lp==0) if mode=='native' else truth.astype(bool)
    pl=truthvals[0::3];pr=truthvals[1::3]
    left=lp[0::3];right=lp[1::3]
    W=int((pl&pr).sum());p1=int(pl.sum());p2=int(pr.sum())
    twin=coords[pl&pr];ch=sum(1 if int(v)%4==1 else -1 for v in twin)
    boundaries=np.r_[lo-1,twin,hi+1]
    idx=int(np.diff(boundaries).argmax())
    desert=[int(boundaries[idx+1]-boundaries[idx]-1),int(boundaries[idx])+1,int(boundaries[idx+1])-1]
    h1=np.zeros(18,np.int64);lanes=np.zeros((30,12),np.int64)
    U,B,I=[array(x) for x in (np.uint32,np.uint8,np.int64)]
    fn=native('b8_t3_twin').twin
    fn.argtypes=[i64]*5+[U,I,B,ctypes.c_int,I,I];fn.restype=i64
    z=root(hi,3);z4=root(hi,4);a,b=band_geometry(z)
    assert fn(first,last,z4,z,b-a+1,lp,gp,truth,int(mode=='audit'),h1,lanes)==0
    v=dict(zip(ALL4,map(int,h1)))
    pd=v['P_dense_lo']+v['P_dense_hi'];sp=v['P_sparse_lo']+v['P_sparse_hi']
    start=v['T4']-sum(v[x+'_'+s] for s in ('lo','hi') for x in ('A','B'))
    deficit=v['lower_composites']+v['upper_composites']-v['T4']
    assert W==v['J_both']-deficit
    assert start+pd+sp+v['J_both']<=W
    ps=conductors(isqrt(hi),mode)
    ori={}
    for name,flags,peer,physical,shift in [('lower_PA',pl,right,coords+2,2),('upper_PA',pr,left,coords,-2)]:
        sel=flags&((peer==0)|(peer>z))
        ori[name]=orient(z,physical[sel],peer[sel],ps,shift)
        assert ori[name]['W']==W
    signed=sorted({(2+t*t)%30 for t in WHEEL})
    return dict(kind=kind,X=X,label=label,lo=lo,hi=hi,width=hi-lo+1,z=z,z4=z4,OMC=[n,p1,p2,p1-W,n-p1-p2+W,W,ch],
                J_ratio=ratio(v['J_both'],max(1,deficit)),deficit=deficit,without_J=start+pd+sp,
                with_J=start+pd+sp+v['J_both'],H1=v,desert=desert,orient=ori,
                squares_upper=int(lanes[:,5].sum()),physical_rails=lanes.tolist(),signed_image=signed,
                immune=len(set(WHEEL)-set(signed)),owner_sha256=digest(lp,gp,raw))
def build():
    return [compute(g,'native') for g in windows()]
def audit(frozen):
    n=0
    for f,g in zip(frozen,windows(),strict=True):
        r=compute(g,'audit');assert r==f
        n+=r['OMC'][0]
    return dict(soundness_violations=0,windows=len(frozen),segmented_slots=n)
