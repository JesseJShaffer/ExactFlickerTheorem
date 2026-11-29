from common15 import *
from b14_common import conductors
from collections import Counter
from b14_cofactor import species,SPECIES
import gmpy2
def fields(lo,n,z,owner_summary=True):
    p=conductors(math.isqrt(lo+2*n),'native');f=native('b15_slide').owners15
    i=ctypes.c_int64;ptr=ctypes.c_void_p;f.argtypes=[i,i,i,ptr,i,ptr,ptr,ptr];f.restype=None
    state=np.zeros(n,np.uint8);lp=np.zeros(int(p[-1])+1,np.int64);gp=np.zeros((lo+2*n)//(z+1)+2,np.int64)
    f(lo,n,z,p.ctypes.data,len(p),state.ctypes.data,lp.ctypes.data,gp.ctypes.data)
    assert int(lp.sum())==int(gp.sum())==np.count_nonzero((state==1)|(state==3))
    return state,[sha(v.astype('<i8',copy=False).tobytes()) for v in (lp,gp)] if owner_summary else []
def cubic(x):return root(int(x),3)
def omc(n,l,u,w):
    out=[n,l,u,l-w,n-l-u+w,w]
    assert min(out)>=0 and w+n==l+u+out[4];return out
def slide():
    A=math.factorial(13);L=A//24;z=cubic(A)
    lower,_=fields(1,2*L,math.isqrt(4*L))
    upper,h=fields(A-2*L+1,L,z)
    allrows=np.zeros((6,8),np.int64)
    fn=native('b15_slide').whole15;fn.argtypes=[ctypes.c_void_p]*2+[ctypes.c_int64,ctypes.c_void_p];fn.restype=None
    fn(lower.ctypes.data,upper.ctypes.data,L,allrows.ctypes.data)
    rails=[]
    for r,raw in enumerate(allrows.tolist()):
        n,l,u,w,pos,F,p2,sq=raw
        assert w==F-p2-sq
        rails.append(dict(E_mod12=2*r,omc=omc(n,l,u,w),F=F,U=p2+sq,P2=p2,SQA=sq,lower_chiral=[pos,w-pos]))
    # Certify every individual wide lag by inclusion of this fixed physical upper aperture.
    m=30030//2;end=upper[-m:];lags=L+1
    packed=lambda v:gmpy2.mpz.from_bytes(v.astype('<u2').tobytes(),'little')
    # Polynomial coefficient j+m-1 uses donor j+t and the absolute upper address A-2t-1.
    rough=packed(end!=2);debit=packed((end==1)|(end==3));assert len(end)<65536
    hashes=[hashlib.sha256() for _ in range(3)];minimum=[m]*6;minimum_at=[None]*6;totals=[[0]*3 for _ in range(6)]
    for a in range(0,lags,2**19):
        n=min(2**19,lags-a);x=packed(lower[a:a+n+m-1]==0)
        def corr(k):
            digits=(x*k)>>(16*(m-1))
            return np.frombuffer(digits.to_bytes(2*(n+m),'little'),'<u2',count=n)
        F,U=corr(rough),corr(debit);assert np.all(F>U);W=F-U
        for hashv,v in zip(hashes,(F,U,W)):hashv.update(v.tobytes())
        for r in range(6):
            off=(r-a)%6;idx=int(W[off::6].argmin());value=int(W[off+6*idx])
            if value<minimum[r]:minimum[r]=value;minimum_at[r]=A+2*(a+off+6*idx)
            for j,v in enumerate((F,U,W)):totals[r][j]+=int(v[off::6].sum())
    for r in range(6):assert all(x<=y for x,y in zip(totals[r],[rails[r]['F'],rails[r]['U'],rails[r]['omc'][-1]]))
    return dict(A=A,lags=lags,wide_upper=[A-2*L+1,A-1],wide_rails=rails,wide_LPF_GPF=h,
       source_fields=[sha(lower),sha(upper)],inner_upper=[A-2*m+1,A-1],per_lag_sha=[h.hexdigest() for h in hashes],
       inner_min=minimum,min_target=minimum_at,inner_rail_totals=totals)
def aperture(A,E,ul,width):
    ul|=1;uh=ul+width-2;ll=E-uh;z=cubic(uh);n=width//2
    low,_=fields(ll,n,math.isqrt(E-ul),False);high,_=fields(ul,n,z,False);high=high[::-1]
    donor=low==0;wins=donor&(high==0);rough=donor&(high!=2);hits=donor&((high==1)|(high==3))
    F=int(rough.sum());U=int(hits.sum());W=int(wins.sum());assert W==F-U
    # Minimum inclusive odd width at this fixed upper origin. Increasing the aperture preserves hits.
    idx=np.flatnonzero(wins[::-1]);first=int(idx[0]) if len(idx) else None
    return dict(A=A,E=E,ul=ul,width=width,F=F,U=U,W=W,first_width=2*(first+1) if first is not None else None,
                omc=omc(n,int(donor.sum()),int((high==0).sum()),W))
def fixtures(E):
    from probe_g250_g251_r14_legendre_goldbach_twin_upgrades import catalan_weight_q
    A=max(math.factorial(n) for n in range(2,11) if math.factorial(n)<=E)
    C=list(range(3,E//2+1,2));tensor=Counter();ownership=Counter();chiral=Counter();ph=hashlib.sha256()
    direct=Q(0);paired=Q(0);abel=Q(0);pref=0;sqf=0;twist=0
    count=Counter();transmission=[]
    coords=np.asarray(C,dtype=np.int64);table=np.zeros(E+1,np.uint32)
    for p in map(int,conductors(math.isqrt(E),'native')):
        slab=table[p*p::p];slab[slab==0]=p
    names=[SPECIES[i] for i in species(coords,table)[3]]
    contributions={name:[] for name in SPECIES}
    src=conductors(math.isqrt(E),'native').tolist()
    def transported_PA(t,r):
        n=t*A+r
        return n>=2 and all((t*A+r)//p-(t*A+r-1)//p==0 for p in src if p*p<=n)

    for a in C:
        u=E-a;tl,rl=divmod(a,A);te,re=divmod(E,A);tu,ru=divmod(u,A)
        assert tu==te-tl-(rl>re) and ru==(re-rl)%A
        l=factors(a);h=factors(u);lp=sum(l.values())==1;up=sum(h.values())==1;w=lp and up
        assert lp==transported_PA(tl,rl) and up==transported_PA(tu,ru)
        transmission.append([tl,rl,tu,ru,rl%12,rl%30,sorted(l.items()),sorted(h.items()),int(lp),int(up)])
        contributions[names[(a-3)//2]].append(a)
        for arm,n,t,r,fac in [('L',a,tl,rl,l),('U',u,tu,ru,h)]:
            for p,e in fac.items():
                for d in range(1,e+1):
                    m=p**d;delta=n//m-(n-1)//m;assert delta==1
                    if math.gcd(A,m)==1:
                        inv=pow(A,-1,m);phase=(-rl*inv+(E*inv if arm=='U' else 0))%m
                        assert tl%m==phase
                    ph.update(encode([arm,t,r,p,d]))
            y=math.prod(p**(e//2) for p,e in fac.items());b=math.prod(p for p,e in fac.items() if e%2)
            assert b*y*y==n
        if lp and not up:ownership[min(h),max(h)]+=1
        if E%12 in (4,10) and a%3 and u%3:assert math.isqrt(a)**2!=a and math.isqrt(u)**2!=u
        tensor[(tl,rl,tu,ru,int(lp),int(up))]+=1
        count['L']+=lp;count['U']+=up;count['W']+=w
        if w:chiral[(a%4,u%4)]+=1
        sq=max(h.values())==1;sqf+=sq;twist+=1 if sq else -1
        direct+=catalan_weight_q(a);paired+=catalan_weight_q(a)*catalan_weight_q(u)
        pref+=(1 if a%4==1 else -1);abel+=pref*(Q(1,a*a)-(Q(1,(a+2)**2) if a!=C[-1] else 0))
    assert direct==abel and twist+len(C)==2*sqf and sum(ownership.values())==count['L']-count['W']
    by_species={}
    for name,addresses in contributions.items():
        v=Q(0);signed=0;minimum=maximum=0;S=Q(0)
        for i,x in enumerate(addresses):
            signed+=1 if x%4==1 else -1;minimum=min(minimum,signed);maximum=max(maximum,signed)
            v+=signed*(Q(1,x*x)-(Q(1,addresses[i+1]**2) if i+1<len(addresses) else 0))
            S+=catalan_weight_q(x)
        den=addresses[0]**2 if addresses else 1
        assert v==S and Q(minimum,den)<=v<=Q(maximum,den)
        by_species[name]=[str(S),fraction(minimum,den),fraction(maximum,den),fraction(maximum-minimum,den)]
    return dict(C_s_X=by_species,tensor=transmission,E=E,A=A,W=count['W'],omc=omc(len(C),count['L'],count['U'],count['W']),
        squarefree_upper=sqf,modelB=twist,modelB_plus_base=twist+len(C),chiral=str(dict(chiral)),
        Cs=str(direct),abel_pincer=[str(Q(-1,9)),str(Q(0))],paired_catalan=str(paired),tensor_sha=sha(encode(sorted(tensor.items()))),pulse_sha=ph.hexdigest())
def run():
    seams=[];clips=[]
    for N in range(10,14):
        A=math.factorial(N);m=N;unit=A//N
        while m<N*(N+1):
            after=min(N*(N+1),3*m//2);H=after*unit
            if H>math.factorial(13):break
            for E in (H-2,H,H+2):
                r=aperture(A,E,E-30029,20000);seams.append(dict(m=m,after=after,tag='promotion' if after==N*(N+1) else 'interior',**r))
            m=after
        for hop in (0,1):
            for s in range(0,12,2):
                E=(A if not hop else 3*A//2+12)+s;ul=A//4+A*hop+1
                for width in (720,840,2310,4620,30030):clips.append(aperture(A,E,ul,width))
    from b9_t1a import geometry
    guarded=[]
    for N,A,i,H,first,L,R in geometry():
        if H>math.factorial(13):continue
        # A.7 old donor clip and first even immediately after the B9 2,520-lag run.
        E=first+5040
        # Fix the original donor bounds; the complement moves with E.
        n=(R-L)//2+1;ul=E-R
        rec=aperture(A,E,ul,2*n)
        rec.update(N=N,rung=i,H=H,old_clip=[first,E-2],donor=[L,R])
        guarded.append(rec)
    M=7
    ladder=[]
    for W in (6,30,210,2310):
        M=4*W;squares={x*x%M for x in range(M)};base=[x for x in range(1,M,6) if math.gcd(x,W)==1]
        ladder.append([M,len(base),sum(x in squares for x in base)])
    small=[fixtures(E) for E in (100,210,420,720,1000,2310)]
    return dict(slide=slide(),seams=seams,first_uncovered_B9=guarded,square_ladder=ladder,clips=clips,fixtures=small)
