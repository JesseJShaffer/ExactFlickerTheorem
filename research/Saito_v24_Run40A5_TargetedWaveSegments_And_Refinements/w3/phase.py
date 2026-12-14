"""Localized physical owner-period frames and fraction-free least-squares projections."""
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate
from math import isqrt, prod
from struct import pack
import numpy as np

CHANNELS=tuple((q,e) for q in (2,3,5,7,11,13) for e in (1,2))
BASE=[i for i,(q,e) in enumerate(CHANNELS) if q in (3,5,7)]
FAMILIES={'Q6':BASE,'Q12':list(range(12)),'R12':list(range(12,24)),
          'QR24':list(range(24)),'QR_interactions36':list(range(36))}


def bank(n):
    s=bytearray([1])*(n+1);s[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]


def factors(n):
    low=n*n;top=low+2*n
    rem=list(range(low+1,top+1));out=[[] for _ in rem]
    for p in bank(isqrt(top)):
        for j in range((-low-1)%p,len(rem),p):
            e=0
            while rem[j]%p==0:e+=1;rem[j]//=p
            out[j].append((p,e))
    for j,u in enumerate(rem):
        if u>1:out[j].append((u,1))
    return out


def cube(n):
    low=0;high=1
    while high*high*high<=n:high*=2
    while high-low>1:
        mid=(high+low)//2
        if mid*mid*mid<=n:low=mid
        else:high=mid
    return low


def segments(n,ps):
    w=1
    for p in ps:
        if p*w>n:break
        w*=p
    k=n*n//w+1
    return {'full':(n*n+1,n*n+2*n),'first_primorial':(k*w,(k+1)*w-1),
            'pronic':(n*(n+1)-2*isqrt(n),n*(n+1)+2*isqrt(n))}


def subsets(primes):
    v=[(1,1)]
    for p in primes:v.extend([(p*a,-t) for a,t in v])
    return v


def band(x):
    out=[]
    for q in (2,3,5,7,11,13):
        s=int(x%q==0)
        out.extend((q*s-1,q*int(x%(q*q)==0)-s))
    return out


def isolate(n,fs,first,last,own_lo,own_len):
    """Return row features, long residual, SC flag; aggregate only hits on this segment."""
    z=cube(n*n+2*n);base=n*n
    X=np.zeros((last-first+1,36),dtype=np.int64)
    y=np.zeros(len(X),dtype=np.int64);sc=np.zeros(len(X),dtype=bool)
    clear=short=primes=raw=raw_sc=physical_handoffs=0;proof=sha256()
    witnesses=[]
    for j,m in enumerate(range(first,last+1)):
        f=fs[m-base-1];head=[p for p,e in f if p<=z]
        owners=[p for p,e in f if z<p<=n]
        sc[j]=any(e>1 for p,e in f)
        clear+=not head
        primes+=len(f)==1 and f[0][1]==1
        ds=subsets(head)
        for p in owners:
            u_cof,rem=divmod(m,p);wave,slot=divmod(m,30030)
            assert rem==0 and 30030*wave+slot==p*u_cof+rem==m
            for d,sg in ds:
                k=p*d
                if k<=own_len:short+=sg;continue
                qd,rd=divmod(own_lo,d);quot,carry=divmod(qd,p);r=rd+d*carry
                assert (quot,r)==divmod(own_lo,k)
                assert quot+1==m//k and m%k==0
                if own_lo==base:
                    delta=2*n+1
                    qnext,rnext=divmod((n+1)*(n+1),k)
                    assert (quot+(r+delta)//k,(r+delta)%k)==(qnext,rnext)
                    assert ((-r)%k-delta)%k==(-rnext)%k
                    physical_handoffs+=1
                qmod=quot%p;rmod=r%p
                assert rmod==own_lo%p
                qb=band(qmod);rb=band(rmod)
                x=qb+rb+[a*b for a,b in zip(qb,rb)]
                X[j]+=x;y[j]+=sg;raw+=1;raw_sc+=int(sc[j])
                proof.update(pack('<10Q',m,p,d,wave,slot,u_cof,rem,quot,r,own_lo))
                if len(witnesses)<3:witnesses.append([m,p,d,wave,slot,u_cof,rem,quot,r,qmod,rmod,sg])
    assert clear-short-int(y.sum())==primes
    # Independent q²-stride short-subset reconstruction. Verify both SC support and signed residual.
    square=set()
    for q in bank(n):
        step=q*q;s=first+(-first)%step
        square.update(range(s,last+1,step))
    assert all(bool(sc[j])==(m in square) for j,m in enumerate(range(first,last+1)))
    alt={}
    for m in square:
        rem=m;divs=[]
        for q in PL_CACHE[n]:
            if q>rem//q:break
            if rem%q:continue
            divs.append(q)
            while rem%q==0:rem//=q
        if rem>1:divs.append(rem)
        h=[q for q in divs if q<=z]
        deficit=0
        for p in divs:
            if not z<p<=n:continue
            small={1:1} if p<=own_len else {}
            for q in h:small.update({k*q:-t for k,t in small.items() if k*q*p<=own_len})
            deficit+=int(not h)-sum(small.values())
        if deficit:alt[m]=deficit
    assert alt=={first+j:int(y[j]) for j in np.flatnonzero(sc & (y!=0))}
    meta=dict(interval=[first,last],quotient_wall=own_lo,period_cutoff=own_len,long_raw_hits=raw,clear=clear,short=short,
              raw_hits_SC=raw_sc,raw_hits_SF=raw-raw_sc,adjacent_quadratic_phase_handoffs=physical_handoffs,primes=primes,strict_max=clear-short-1,total_signed=int(y.sum()),SC_signed=sum(alt.values()),
              SF_signed=int(y.sum())-sum(alt.values()),nonzero=int(np.count_nonzero(y)),
              nonzero_SC=len(alt),nonzero_SF=int(np.count_nonzero(y))-len(alt),
              SC_square_stride_unique=len(square),long_period_carrier_sha256=proof.hexdigest(),witnesses=witnesses)
    return X,y,sc,meta


def eliminate(M,cols):
    """Positive pivots retain a basis; elimination carries both right-hand sides."""
    cols=cols.copy();n=len(cols);tab=[row.copy() for row in M];prev=1;dets=[];k=0
    while k<n:
        q=tab[k][k]
        if q==0:
            assert all(tab[i][k]==0 for i in range(k,n)) and all(v==0 for v in tab[k][k:])
            del cols[k];del tab[k]
            for row in tab:del row[k]
            n-=1;continue
        assert q>0
        for i in range(k+1,n):
            a=tab[i][k]
            for j in range(k+1,n+2):
                num=tab[i][j]*q-a*tab[k][j]
                v,r=divmod(num,prev);assert not r
                tab[i][j]=v
        prev=q;dets.append(q);k+=1
    result=[]
    for z in (n,n+1):
        sol=[Fraction(0)]*n
        for i in range(n-1,-1,-1):
            sol[i]=(Fraction(tab[i][z])-sum(tab[i][j]*sol[j] for j in range(i+1,n)))/tab[i][i]
        result.append(sol)
    return cols,dets,result


def bound(mean,rad):
    """floor(mean + sqrt(rad)) with both bracketing inequalities checked."""
    low=mean//1+isqrt(rad.numerator//rad.denominator)
    def below(n):
        return n<=mean or (n-mean)*(n-mean)<=rad
    while below(low+1):low+=1
    assert below(low) and not below(low+1)
    return low


def fit(moment,cols):
    # Moments in the order features, 1, signed response.
    total=moment[-1][-2];count=moment[-2][-2];norm=moment[-1][-1]
    table=[[moment[i][j] for j in cols]+[moment[i][-2],moment[i][-1]] for i in cols]
    inds,dets,(one,y)=eliminate(table,cols)
    dot=lambda a,b:sum(x*z for x,z in zip(a,b))
    sums=[moment[j][-2] for j in inds];cross=[moment[j][-1] for j in inds]
    c=dot(sums,y);a=count-dot(sums,one);b=norm-dot(cross,y)
    assert c==dot(cross,one) and a>=0 and b>=0 and (total-c)*(total-c)<=a*b
    upper=bound(Fraction(c),Fraction(a*b))
    return dict(rank=len(inds),columns=len(cols),pivots=inds,PD=len(cols)==len(inds),basis_determinant=dets[-1] if dets else 1,
                projected_upper=upper,projected_cross=str(c),residual_const_norm2=str(a),residual_response_norm2=str(b))


def check_schur(M,features,claimed):
    """Independent rational Gram-Schmidt Schur update, including both residual norms."""
    idx=features+[36,37]
    a=[[Fraction(M[i][j]) for j in idx] for i in idx]
    active=0
    for k in range(len(features)):
        pivot=a[k][k]
        if not pivot:
            assert all(not a[k][j] for j in range(k,len(a)))
            continue
        assert pivot>0
        active+=1
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                a[i][j]-=a[k][i]*a[k][j]/pivot
    cross=M[-1][-2]-a[-2][-1]
    assert active==claimed['rank'] and cross==Fraction(claimed['projected_cross'])
    assert a[-2][-2]==Fraction(claimed['residual_const_norm2']) and a[-1][-1]==Fraction(claimed['residual_response_norm2'])
    assert bound(cross,a[-2][-2]*a[-1][-1])==claimed['projected_upper']


def measure(X,y,sc,meta):
    results={}
    for scope,mask in (('all_rows',np.ones(len(y),dtype=bool)),('signed_support',y!=0)):
        seg={}
        for name,keep in (('pooled',mask),('sf',mask&~sc),('sc',mask&sc)):
            x=X[keep];v=y[keep]
            A=np.zeros((len(v),38),dtype=np.int64)
            A[:,:36]=x;A[:,36]=1;A[:,37]=v
            maxabs=max(1,int(np.abs(A).max())) if len(A) else 1
            assert len(A)*maxabs*maxabs<1<<63
            M=(A.T@A).tolist()
            fs={title:fit(M,idx) for title,idx in FAMILIES.items()}
            if meta['interval']==[1048577,1050624] and scope=='signed_support':
                for family,idx in FAMILIES.items():check_schur(M,idx,fs[family])
            raw=meta[{'pooled':'long_raw_hits','sf':'raw_hits_SF','sc':'raw_hits_SC'}[name]]
            assert (int(v.sum())-raw)%2==0
            for fitrow in fs.values():
                upper=fitrow['projected_upper']
                fitrow['parity_upper']=upper-(upper-raw)%2
                assert fitrow['parity_upper']>=int(v.sum())
            seg[name]=dict(rows=len(A),signed_sum=int(v.sum()),signed_L1=int(np.abs(v).sum()),response_energy=M[-1][-1],
                           upper_triangular_Gram_features_constant_response=[z for i,row in enumerate(M) for z in row[i:]],fits=fs)
        exact_sc=meta['SC_signed']
        for family in FAMILIES:
            sg=seg['sf']['fits'][family]
            sg['sf_upper_plus_exact_SC']=sg['projected_upper']+exact_sc
            sg['split_positive_margin']=meta['strict_max']+1-sg['sf_upper_plus_exact_SC']
            sg['sf_upper_plus_exact_SC_parity']=sg['parity_upper']+exact_sc
        results[scope]=seg
    return results

PL_CACHE={}
def run():
    frames=[]
    for n in (128,256,512,1024,2048,4096,8192,16384):
        fs=factors(n);ps=bank(n);PL_CACHE[n]=ps;by={}
        for family,(a,b) in segments(n,ps).items():
            semantics=[('shell_horizon',n*n,2*n)]
            if family!='full':semantics.append(('segment_horizon',a-1,b-a+1))
            for title,lo,width in semantics:
                X,y,sc,meta=isolate(n,fs,a,b,lo,width)
                by[family+'_'+title]=dict(meta=meta,results=measure(X,y,sc,meta))
        frames.append(dict(N=n,segments=by))
    f=frames[3]['segments']['full_shell_horizon'];m=f['meta'];s=f['results']['signed_support']
    assert (m['long_raw_hits'],s['pooled']['signed_L1'],m['total_signed'],m['nonzero_SC'],m['nonzero'],m['strict_max'])==(2133,269,13,98,227,161)
    assert s['pooled']['fits']['Q6']['projected_upper']==236
    return dict(frames=frames,channels=CHANNELS,feature_slices={'Q':[0,12],'R':[12,24],'same_channel_joint_products':[24,36]},families=FAMILIES)
