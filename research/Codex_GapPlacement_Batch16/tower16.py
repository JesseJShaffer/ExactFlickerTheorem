from core16 import *
from balls16 import *
from probe_grh45_complete_primeex_iterated_tower_and_collar import compute_r_and_rPX,mobius_upto

SCALE=10**9
WEIGHT=10**6
@lru_cache(None)
def kernel_table(h):
    a=-8*h;b=8*h
    base=[outer(erfc_iv(iv.sqrt(iv.exp(pt(Q(j,h))))),SCALE) for j in range(a,b+1)]
    tables=[np.asarray(base,np.int64)]
    for k in range(1,6):
        v=tables[-1]
        # exp(-exp(8)) / exp(8)^k < 1/SCALE, valid for all initial orders.
        lower=np.r_[np.cumsum(v[1:,0][::-1])[::-1]//h,0]
        upper=np.r_[1+(np.cumsum(v[:-1,1][::-1])[::-1]+h-1)//h,1]
        tables.append(np.column_stack((lower,upper)))
    return tables

@lru_cache(None)
def offset(j,h):
    if j==1:return 0
    b=ends(iv.ln(I(j))*h);assert math.floor(b[0])==math.floor(b[1]);return math.floor(b[0])

def case(d,hn,h=64,raw=False,collar=False):
    unit=6 if d==3 else 4 if d==4 else 2
    L1=2*iv.pi*hn/(unit*iv.sqrt(I(d)));zeta=iv.pi**2/6
    norm=iv.sqrt(iv.pi)/2*(1 if raw else zeta)
    start=2*iv.pi/iv.sqrt(I(d));s0=iv.ln(start)
    j0=math.floor(ends(s0*h)[0]);end=3*h
    if j0>end:raise ValueError('tail-only domain')
    jj=np.arange(j0,end+1);nmax=math.ceil(ends(36/iv.exp(pt(Q(j0,h))))[1])
    rawr,rpx=compute_r_and_rPX(d,nmax,mobius_upto(nmax))
    coeff=rawr if raw else rpx
    tabs=kernel_table(h);out=[];sums=[]
    # Include log(x)=-log(4) for the B15 comparison even when v>1.
    jf=math.floor(ends(-iv.ln(I(4))*h)[0])
    indices=np.arange(min(jf,j0),end+1)
    if jf<j0:
        nmax=max(nmax,160);rawr,rpx=compute_r_and_rPX(d,nmax,mobius_upto(nmax));coeff=rawr if raw else rpx
    powers=[iv.exp(pt(Q(j,2*h))) for j in range(int(indices[0]),end+2)]
    lead=2*hn*(1 if raw else 1/zeta)
    for k,tab in enumerate(tabs):
        low=np.zeros(len(indices),np.int64);high=low.copy()
        maxsum=0
        for n,v in enumerate(coeff[1:],1):
            if not v:continue
            wl,wu=outer(I(v)/iv.sqrt(I(n)),WEIGHT);shift=offset(n,h)
            # Left endpoints bound entire cells above; right endpoints bound below.
            left=np.minimum(indices+shift+8*h,16*h)
            right=np.minimum(indices+shift+2+8*h,16*h)
            maxsum+=wu*int(tab[left[0],1])
            assert maxsum<2**63
            high+=wu*tab[left,1]
            lb=tab[right,0];low+=wl*lb
        # Certified uniform n-tail, even on the left of the first cell.
        xmin=iv.exp(pt(Q(int(indices[0]),h)))
        tail=2*iv.exp(-(nmax+1)*xmin)/(1-iv.exp(-xmin))
        assert ends((nmax+1)*xmin)[0]>1
        def bounds(i):
            mass=hull(Q(int(low[i]),SCALE*WEIGHT),Q(int(high[i]),SCALE*WEIGHT))+I([0,tail.b])
            return norm*I([powers[i].a,powers[i+1].b])*mass/(2**k)
        boxes=[bounds(i) for i in range(len(indices))]
        # Supremum over x>=start: fully included cells give lower witnesses.
        allbox=boxes[j0-int(indices[0]):]
        global_upper=max(ends(x)[1] for x in allbox)
        i=max(range(1,len(allbox)),key=lambda j:ends(allbox[j])[0])
        global_lower=ends(allbox[i])[0]
        # For x>=exp(3), tau(n)/sqrt(n)<=2, E_k<=exp(-nx)/(nx)^k.
        X=iv.exp(I(3))
        tailpeak=norm*2*iv.sqrt(X)*iv.exp(-X)/((1-iv.exp(-X))*(2*X)**k)
        global_upper=max(global_upper,ends(tailpeak)[1])
        sgn=lambda q:1 if ends(q)[0]>0 else (-1 if ends(q)[1]<0 else 0)
        gap=L1-hull(global_lower,global_upper)
        fixed=L1-boxes[jf-int(indices[0])]
        # M=2^k * lead * sqrt(v) * (L1-T)/L1.
        v=8*iv.pi/iv.sqrt(I(d));mfixed=2**k*lead*iv.sqrt(v)*fixed/L1
        out.append(dict(k=k,uniform_L1_minus_sup_nano=outer(gap),uniform_sign=sgn(gap),witness_logx_cell=[j0+i,j0+i+1,h],
            fixed_L1_margin_nano=outer(fixed),fixed_M_nano=outer(mfixed),fixed_sign=sgn(fixed)))
        if collar:
            # I_k= integral exp(alpha*t) M_k(exp(-t)) dt, alpha=1/4;
            # M_k=2^k lead exp(-t/2)(1-T_k/L1), so integrate positive T_k exactly bounded per cell.
            beta=I(1)/4;moment=I(0);prefix=[moment]
            for j,box in zip(range(j0,end+1),allbox):
                l=I(0) if j==j0 else pt(Q(j,h))-s0
                u=pt(Q(j+1,h))-s0
                moment+=box*(iv.exp(-beta*l)-iv.exp(-beta*u))/beta
                prefix.append(moment)
            u=pt(Q(end+1,h))-s0
            moment+=I([0,tailpeak.b])*iv.exp(-beta*u)/beta
            one=2**k*lead*(1/beta-moment/L1)
            transported=None
            if raw:
                cutoff=4096;mu=mobius_upto(cutoff);partial=I(0)
                for d1 in range(2,cutoff+1):
                    if not mu[d1]:continue
                    T=2*iv.ln(I(d1));j=math.floor(ends((s0+T)*h)[0])
                    assert math.floor(ends((s0+T)*h)[1])==j
                    if j>end:
                        mT=prefix[-1]+I([0,(tailpeak*iv.exp(-beta*u)/beta).b])
                    else:
                        l=I(0) if j==j0 else pt(Q(j,h))-s0
                        mT=prefix[j-j0]+allbox[j-j0]*(iv.exp(-beta*l)-iv.exp(-beta*T))/beta
                    val=2**k*lead*((1-iv.exp(-beta*T))/beta-mT/L1)
                    partial+=mu[d1]*val/(I(d1)*iv.sqrt(I(d1)))
                absolute=max(Q(1),global_upper/ends(L1)[0]-1)
                remainder=2**k*lead*pt(absolute)/beta*2/iv.sqrt(I(cutoff))
                transported=partial+I([-remainder.b,remainder.b])
            sums.append((one,transported))
    # tau<=Dirichlet zeta(3/2)^2<=9 and exp(-t)<=1/(e*t).
    safe=0
    while ends(9*norm/(iv.exp(I(1))*iv.sqrt(start)*2**safe))[1]>=ends(L1)[0]:safe+=1
    return dict(D=d,h=hn,grid=h,nmax=nmax,analytic_uniform_k=safe,orders=out),sums

def run():
    b=baseline('t5');tight={d:h for d,h in b['verified_class_sums']}
    ds=dict(tight);ds.update({3:1,4:1,163:1,10343:21,77683:22})
    # Obtain actual control class numbers by the exact character sum.
    from probe_grh45_complete_primeex_iterated_tower_and_collar import kron
    for d in (10343,77683):
        n=-sum(a*kron(d,a) for a in range(1,d));assert n%d==0;ds[d]=n//d
    rows=[]
    for d,hn in sorted(ds.items()):
        r,_=case(d,hn)
        for name in ('uniform_sign','fixed_sign'):
            if any(z[name]==0 for z in r['orders'][:3]):
                r,_=case(d,hn,256)
                break
        for key in ('uniform','fixed'):
            vals=[q[key+'_sign'] for q in r['orders']]
            r[key+'_minimal_k']=next((i for i,u in enumerate(vals) if u==1 and all(v==-1 for v in vals[:i])),None)
            r[key+'_certified_k']=next((i for i,u in enumerate(vals) if u==1),None)
        if d in tight:
            val=Q(next(v['MPX'] for v in b['comparisons'] if v['D']==d))
            l,u=r['orders'][0]['fixed_M_nano'];assert l<=val*10**9<=u
        rows.append(r)
    # Direct one-sided integrals of the raw and complete families; zeta(3/2)
    # enclosed using a finite Dirichlet sum and an integral-test remainder.
    z=sum((1/(I(n)*iv.sqrt(I(n))) for n in range(1,4097)),I(0))+I([ (2/iv.sqrt(I(4097))).a,(2/iv.sqrt(I(4096))).b ])
    _,px=case(163,1,128,collar=True);_,raw=case(163,1,128,raw=True,collar=True)
    collars=[]
    for i,((a,_),(b,c)) in enumerate(zip(px,raw)):
        observed=b/z-a
        assert ends(c)[0]<=ends(observed)[1] and ends(observed)[0]<=ends(c)[1]
        collars.append(dict(k=i,actual=outer(a),uncorrected=outer(b/z),collar=outer(observed),
            mobius_collar_with_infinite_remainder=outer(c),mobius_cutoff=4096))
    # All-order n=1 threshold at y=1/2 using the kernel enclosure.
    h=256 if kernel_table.cache_info().currsize>1 else 64
    j=math.floor(ends(-iv.ln(I(4))*h)[0]);crit=[]
    for k,t in enumerate(kernel_table(h)):
        v=hull(Q(int(t[j+1+8*h,0]),SCALE),Q(int(t[j+8*h,1]),SCALE))
        crit.append(outer(iv.pi**2/6*iv.sqrt(iv.pi)*v/(4*2**k)))
    return dict(cases=rows,one_term_critical_y_half_nano=crit,collars=collars)
