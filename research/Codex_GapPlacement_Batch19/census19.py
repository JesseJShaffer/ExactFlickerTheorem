"""All-discriminant endpoint screen. A failed upper bound is refined at the physical D."""
from common19 import *
from boundary18 import tables,logs,LOGUNIT,UNIT
from balls16 import *
from screen18 import character
from probe_grh45_complete_primeex_iterated_tower_and_collar import compute_r_and_rPX,mobius_upto
SC=10**8

def weights(d,mesh,N,side):
    x=2*iv.pi/iv.sqrt(I(d));s=outer(iv.ln(x),LOGUNIT);log=logs(65536)[:N];n=np.arange(1,N+1)
    j=(log+s[0])*mesh//LOGUNIT if side else -((-(log+1+s[1])*mesh)//LOGUNIT)
    j=np.minimum(8*mesh+j,16*mesh)
    # Integer square root bounds and exact integer division around E_k/sqrt(n).
    inv=np.fromiter((math.isqrt(SC**2//i) for i in range(1,N+1)),np.int64)
    # Use Python integers before multiplication to avoid narrowing a weight.
    return np.array([np.asarray(-((-(inv.astype(object)+1)*tables(mesh)[k][1][j])//UNIT) if side else
              inv.astype(object)*tables(mesh)[k][0][j]//UNIT,np.int64) for k in (0,2)]).T.copy()
def extension(cap,selected):
    h=np.zeros(cap+1,np.int32);p=ctypes.c_void_p;i=ctypes.c_int
    fn=kernel('b19_screen').class_numbers;fn.argtypes=[i,p];fn.restype=None;fn(cap,h.ctypes.data)
    n=np.arange(cap+1,dtype=np.int64);sf=np.ones(cap+1,bool);sf[0]=False
    for v in primes(math.isqrt(cap)):sf[int(v)**2::int(v)**2]=False
    fund=np.asarray(((n%4==3)&sf)|((n%4==0)&np.isin(n//4%4,[1,2])&sf[n//4]),np.uint8)
    Nmax=math.ceil(ends(16*iv.sqrt(I(cap))/(2*iv.pi))[1]);lib=kernel('b19_census')
    lib.init_masks.argtypes=[i];lib.init_masks.restype=None;lib.init_masks(Nmax)
    fn=lib.census_bin;fn.argtypes=[i,i,i,p,p,p,p,p,ctypes.c_int64];fn.restype=None
    flags=np.zeros(cap+1,np.uint8);first=10**7+1;blocks=0
    while first<=cap:
        hi=min(cap,first+max(1,first//128));x=2*iv.pi/iv.sqrt(I(hi));N=math.ceil(ends(16/x)[1])
        wt=weights(hi,1024,N,True);t=2*iv.exp(-(N+1)*x)/(1-iv.exp(-x))
        base=2*iv.sqrt(I(2))/iv.sqrt(iv.sqrt(I(hi)))
        thresholds=np.array([outer(SC*base*(2**k),1)[0] for k in (0,2)],np.int64)
        fn(first,hi,N,wt.ctypes.data,thresholds.ctypes.data,h.ctypes.data,fund.ctypes.data,flags.ctypes.data,
           outer(t,SC)[1]);first=hi+1;blocks+=1
    suspects=np.flatnonzero(flags);details=[]
    print("Full-range endpoint upper screen sent",len(suspects),"conductors to point refinement",flush=True)
    from interval18 import logints,exactiv,Box,sqrtbox,expneg
    # Simultaneous directed point refinements. SC units in the divisor debit.
    def refine(ids,mesh):
        d=ids.astype(np.int64);x=2*exactiv(iv.pi)/sqrtbox(Box(d))
        N=np.ceil(32/x.l).astype(np.int64)+1;mx=int(N.max())
        ln=exactiv(iv.ln(2*iv.pi))-logints(d)/2
        bot=np.floor(ln.l*LOGUNIT).astype(np.int64);top=np.ceil(ln.u*LOGUNIT).astype(np.int64)
        ivals=np.array([math.isqrt(SC**2//j) for j in range(1,mx+1)],np.int64)
        ts=tables(mesh);table=np.column_stack([ts[k][j] for k in (0,2) for j in (0,1)])
        out=np.zeros((len(d),4),np.int64);pp=kernel('b19_point').point
        pp.argtypes=[i,i,p,p,p,p,p,p,p,i,p];pp.restype=None
        pp(mx,len(d),*(a.ctypes.data for a in (d,N,bot,top,logs(65536),ivals,table)),mesh,out.ctypes.data)
        tail=2*expneg(-Box(N+1)*x)/(1-expneg(-x))
        pref=exactiv(iv.sqrt(iv.pi)/2)*sqrtbox(x)
        w=np.where(d==3,6,np.where(d==4,4,2));L=2*exactiv(iv.pi)*Box(h[d])/(Box(w)*sqrtbox(Box(d)))
        result=[]
        for k in (0,2):
            m=2*Box(h[d])*2**k*(1-pref*(Box(out[:,k],out[:,k+1])/SC+Box(0,tail.u))/(L*2**k))
            result.append(np.column_stack((np.floor(m.l*1e9),np.ceil(m.u*1e9))).astype(np.int64))
        return np.column_stack(result)
    records={}
    pending=suspects
    for mesh in (1024,4096,16384):
        if not len(pending):break
        vals=refine(pending,mesh);nextids=[]
        for d,rr in zip(pending,vals):
            records[int(d)]=dict(D=int(d),flag=int(flags[d]),h=int(h[d]),mesh=mesh,M0=list(map(int,rr[:2])),M2=list(map(int,rr[2:])))
            if rr[0]<=0<=rr[1] or rr[2]<=0<=rr[3]:nextids.append(d)
        pending=np.array(nextids,dtype=np.int64)
    for d in pending:
        from cert19 import coefficients
        from balls16 import erfc_iv
        d=int(d);z=records[d];x=2*iv.pi/iv.sqrt(I(d))
        N=math.ceil(ends(40/x)[1]);rr=coefficients(d,N)
        debit=sum((int(rr[n])*erfc_iv(iv.sqrt(n*x))/iv.sqrt(I(n)) for n in range(1,N+1) if rr[n]),I(0))
        tail=2*iv.exp(-(N+1)*x)/(1-iv.exp(-x))
        w=6 if d==3 else 4 if d==4 else 2
        M=2*I(z['h'])-w*iv.sqrt(iv.sqrt(I(d))/2)*(debit+I([0,tail.b]))
        lo,hi=outer(M);a,b=z['M0'];z['M0']=[max(a,lo),min(b,hi)]
        assert z['M0'][0]<=z['M0'][1]
    details=list(records.values())
    counts=[int(((flags&bit)>0).sum()) for bit in (1,2)]
    for row in selected:
        for k,(lo,hi),v in row['boundary']['endpoints'][:2]:
            if hi<=0:assert flags[row['D']]&(1 if k==0 else 2)
    return dict(cap=cap,count=int(fund[10**7+1:].sum()),prior=10**7,blocks=blocks,flagged=counts,details=details,flags_digest=sha(flags.tobytes()))


if __name__=='__main__':run_mode('t3_census',lambda:extension(50_000_000,[]))
