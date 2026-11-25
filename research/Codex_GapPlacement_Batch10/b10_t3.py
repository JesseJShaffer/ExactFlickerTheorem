"""Frozen upper window and exact carry-free slide convolution."""
from b10_common import *
from math import factorial,comb
from fractions import Fraction as Fr
from b9_t1a import shape,geometry
from b9_t1b import sums
I=array(np.int64);U=array(np.uint32);B=array(np.uint8)
@functools.lru_cache(None)
def api():
    lib=native('b10_slide')
    lib.product.argtypes=[B,i64,B,i64,i64,i64,U];lib.product.restype=i64
    lib.profile.argtypes=[i64,B,i64,i64,U,U,i64,U,i64,I];lib.profile.restype=None
    lib.sweep.argtypes=[I,i64,B,i64,i64,U,U,i64,U,i64,U,i64,i64,i64,I];lib.sweep.restype=None
    return lib
def field(lo,hi,mode):
    a=max(3,lo);lp,gp,raw,truth=owners(a,hi,mode)
    header=(lp==0).astype(np.uint8) if mode=='native' else truth
    sh=[sig(memoryview(x)) for x in (lp,gp,raw)]
    if lo==1:lp=np.r_[np.uint32(1),lp];header=np.r_[np.uint8(0),header]
    return lp,np.ascontiguousarray(header),sh
def product(pa,mask,n):
    out=np.empty(n,np.uint32)
    assert api().product(pa,len(pa),np.ascontiguousarray(mask,np.uint8),len(mask),len(mask)-1,n,out)==0
    return out
def bank(lp,upper,z):
    top=upper+2*(len(lp)-1);ps=conductors(isqrt(top),'native');ps=ps[ps>z]
    pos=np.flatnonzero((lp==0)|(lp>z));bs=(upper+pos*2).astype(np.uint32)
    ids=np.where(lp[pos],ps.searchsorted(lp[pos])+1,0).astype(np.uint32)
    return bs,ids,ps
def exact_profile(E,pa,lo,bs,ids,ps,lp,upper,z):
    h=np.zeros((len(ps),2),np.int64);last=lo+2*(len(pa)-1)
    api().profile(E,pa,lo,last,bs,ids,len(bs),ps,len(ps),h)
    F=int(((bs.astype(np.int64)>=E-last)&(bs<=E-lo)).sum()) if not len(ps) else int(h[0,0])
    # The least late conductor is below sqrt of every upper point on these carriers.
    assert int(ps[0])**2<=int(bs[0])
    q=ps.astype(np.int64);off=E-q
    sel=(q>=lo)&(q<=last)&(off>=upper)&(off<=upper+2*(len(lp)-1))&(off>=q*q)
    idx=np.flatnonzero(sel);r=lp[(off[idx]-upper)//2]
    h[idx,0]-=((r==0)|(r>z))
    res=int(h[E%ps==0,1].sum());terms=[[],[]]
    for p0,(n0,t0) in zip(ps,h):
        p,n,t=map(int,(p0,n0,t0))
        if E%p and n:
            terms[0].append(Fr(n,F*(p-1)));terms[1].append(Fr(max(0,t*(p-1)-n)**2,F*n*(p-1)))
    base,v=map(sums,terms);g=1-Fr(res,F)-base
    assert v>0 and base>0 and g>0
    W=F-int(h[:,1].sum());sf=g*g/(base*v)
    assert sf<=1 or W>0
    return dict(F=F,W=W,res=res,B=str(base),V=str(v),safety=str(sf),g=str(g),profile_sha256=sig(h.astype('<i8').tobytes()))
def interval(r):
    F,res,bl,bh,vl,vh=map(int,r);Q=1<<42
    g=Fr(F-res,F)
    return (max(Fr(),g-Fr(bh,Q))**2*Q*Q/(bh*vh),max(Fr(),g-Fr(bl,Q))**2*Q*Q/(bl*vl))
def omc(n,p,q,w,ch):return list(map(int,(n,p,q,p-w,n-p-q+w,w,ch)))
def direct(E,L,R,mode):
    upper=E-R;lo=max(1,L);lp,up,gh=field(upper,E-L,mode);_,pa,lh=field(lo,R,mode)
    z=root(E,3);bs,ids,ps=bank(lp,upper,z)
    ex=exact_profile(E,pa,lo,bs,ids,ps,lp,upper,z)
    win=pa&up[::-1];coords=lo+2*np.flatnonzero(win)
    ch=int((coords%4==1).sum()*2-len(coords)); assert ex['W']==len(coords)
    return dict(E=E,lower=[lo,R],upper=[upper,E-L],z=z,omc=omc(len(pa),pa.sum(),up.sum(),len(coords),ch),
                energy=ex,owners=[lh,gh],**rail(E%12))
def cover(N):
    rr=sorted((g[4],g[4]+5038) for g in geometry() if g[0]==N)
    out=[]
    for (l,h),(ll,hh) in zip(rr,rr[1:]):
        if h+2<ll:out.append([h+2,ll-2])
    return out
def seams(mode):
    out=[]
    for N in (10,11):
        A=factorial(N);end=factorial(N+1)
        _,_,L,R=shape(N,5040);_,_,l,r=shape(N+1,5040)
        gaps=cover(N)
        tests=[dict(role='first_after_B9_clip',gap=gap,record=direct(gap[0],L,R,mode)) for gap in gaps]
        for delta in (-12,-6,-2,0,2,6,12):
            for label,left,right in [('old',L,R),('promoted',l,r)]:
                tests.append(dict(role=label,offset=delta,record=direct(end+delta,left,right,mode)))
        out.append(dict(N=N,tests=tests))
    return out
def slide(N,mode):
    A=factorial(N);width=A//12;assert width%12==0
    upper=A-width+1;z=root(A,3);lp,um,gu=field(upper,A-1,mode);_,pa,gl=field(1,2*width-1,mode)
    bs,ids,ps=bank(lp,upper,z);n=width//2+1;half=width//2
    # Factor the two chirality channels before contraction.
    plus=pa.copy();plus[1::2]=0
    minus=pa.copy();minus[::2]=0
    pos=product(plus,um,n);neg=product(minus,um,n);del plus,minus
    witnesses=pos+neg;chi=pos.astype(np.int32)-neg.astype(np.int32);del pos,neg
    losses=product(pa,lp>z,n);F=witnesses+losses
    prefix=np.r_[np.uint32(0),np.cumsum(pa,dtype=np.uint32)]
    lower=prefix[half:half+n]-prefix[:n];up=int(um.sum())
    def record(delta):
        j=delta//2
        return dict(delta=delta,E=A+delta,omc=omc(half,lower[j],up,witnesses[j],chi[j]),F=int(F[j]),**rail((A+delta)%12))
    rails=[]
    for i in range(6):
        a=witnesses[i::6];j=i+6*int(a.argmin())
        rails.append(dict(**record(j*2),min_W=int(a.min()),targets=len(a)))
    # Directed comparisons select exact rational minimizers on the sampled carriers.
    # Every +12 lag is profiled at 10!. Larger frames use a deterministic 5040-lag grid and exact endpoint probes.
    stride=12 if N==10 else 5040
    main=set(range(0,width+1,stride))|{width}
    main.update(r['delta'] for r in rails)
    for x in (0,width//2,width):main.update(v for v in (x-12,x-6,x-2,x,x+2,x+6,x+12) if 0<=v<=width)
    shifts=sorted(main);es=np.asarray([A+x for x in shifts],np.int64);rows=np.zeros((len(es),6),np.int64)
    api().sweep(es,len(es),pa,1,2*width-1,bs,ids,len(bs),ps,len(ps),lp,upper,A-1,z,rows)
    assert np.array_equal(rows[:,0],F[(es-A)//2])
    ranges=[interval(r) for r in rows];upper_bound=min(x[1] for x in ranges)
    winners=[i for i,(l,h) in enumerate(ranges) if l<=upper_bound]
    chosen=set(winners)|{0,len(shifts)-1}
    details=[]
    for i in sorted(chosen):
        e=int(es[i]);q=exact_profile(e,pa,1,bs,ids,ps,lp,upper,z)
        assert q['W']==int(witnesses[(e-A)//2]) and ranges[i][0]<=Fr(q['safety'])<=ranges[i][1]
        details.append(dict(**record(e-A),energy=q))
    smin=min(Fr(r['energy']['safety']) for r in details)
    # All-lag upper envelope of ordered V_+ from disjoint LPF capacities and square-onset eligibility.
    fmin=int(F.min());fmax=int(F.max());tot=len(bs);upperH=np.bincount(ids,minlength=len(ps)+1)[1:]
    boundB=sums(Fr(1,int(p)-1) for p in ps)
    vmax=[]
    for p0,h0 in zip(ps,upperH):
        p,h=int(p0),int(h0);miss=int(bs.searchsorted(np.uint32(p*p)))
        norm=max(0,fmin-miss-1)
        if not h:continue
        # n>=actual hits outside resonance; positive-part energy increases with h and decreases with n.
        if norm>=h:vmax.append(Fr(max(0,h*(p-1)-norm)**2,fmin*norm*(p-1)))
        else:vmax.append(Fr(h*(p-2)**2,fmin*(p-1)))
    Vmax=sums(vmax)
    # Only lower donor a=p can carry a resonant loss; at most t distinct late divisors of E.
    t=0;prod=1
    for p0 in ps:
        prod*=int(p0)
        if prod>A+width:break
        t+=1
    gmin=1-boundB-Fr(t,fmin);global_lo=max(Fr(),gmin)**2/(boundB*Vmax)
    assert global_lo<=smin
    # Complete even-lag OMC census frozen by digest; +12 rows materialized in the receipt.
    return dict(N=N,A=A,width=width,z=z,upper=[upper,A-1],owners=[gl,gu],population=half,P_up=up,
        all_even=n,zero_count=int((witnesses==0).sum()),all_even_sha=[sig(x.astype('<i4').tobytes()) for x in (lower,witnesses,chi,F)],
        stride12=blob(np.ascontiguousarray(np.stack([lower[::6],witnesses[::6],chi[::6],F[::6]]),dtype='<i4')),
        rails=rails,endpoint=record(width),entry=record(0),energy_samples=len(es),sample_stride=stride,
        samples=blob(np.ascontiguousarray(np.column_stack([es-A,rows]),dtype='<i8')),exact_samples=details,
        min_sample_safety=str(smin),global_safety_lower=str(global_lo),gmin=str(gmin),Vmax=str(Vmax),Bmax=str(boundB),
        fmin=fmin,fmax=fmax,resonance_cap=t,first_outside_even=A+width+2,first_outside_stride12=A+width+12)
def build(mode='native'):
    rows=[]
    for N in (10,11,12):
        rows.append(slide(N,mode));print('zero reset',mode,N,flush=True)
    return dict(slides=rows,seams=seams(mode))
def audit(frozen):
    actual=build('audit');assert actual==frozen
    return dict(soundness_violations=0,even_targets=sum(r['all_even'] for r in actual['slides']),
                sampled_ordered_energies=sum(r['energy_samples'] for r in actual['slides']))
