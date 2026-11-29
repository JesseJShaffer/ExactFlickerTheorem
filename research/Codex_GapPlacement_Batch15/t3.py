from common15 import *
from b8_t1 import setup, plan, SOURCE
from b14_cofactor import species,SPECIES
def run():
    s=10**9; cfg=plan(s,1)
    lib=native('b15_h1')
    up=np.ctypeslib.ndpointer(np.uint32,flags='C_CONTIGUOUS'); bp=np.ctypeslib.ndpointer(np.uint8,flags='C_CONTIGUOUS'); ip=np.ctypeslib.ndpointer(np.int64,flags='C_CONTIGUOUS')
    i=ctypes.c_int64
    lib.native_conductors.argtypes=[i,up,i,up];lib.native_conductors.restype=i
    seed=np.asarray(SOURCE(math.isqrt(s)),np.uint32)
    ps=np.empty(65_000_000,np.uint32);length=lib.native_conductors(s,seed,len(seed),ps);ps=ps[:length]
    z,c=cfg['z'],cfg['c'];lo=s*s+1;hi=(s+1)**2-1
    maxk=hi//(int(ps[ps.searchsorted(z,'right')])*int(ps[ps.searchsorted(c,'right')]))
    co=np.zeros(maxk+1,np.uint8);co[ps[:ps.searchsorted(maxk,'right')]]=1
    slots=(maxk+1)//2; counts=np.zeros((2,slots),np.uint32)
    totals=np.zeros(21,np.int64);bins=np.zeros((20,2),np.int64);h=hashlib.sha256()
    fn=lib.edge_multiplicities;fn.argtypes=[i]*6+[up,i,bp,i,bp,ip,ip,up,i];fn.restype=i
    for a in range(lo,hi+1,32_000_000):
        end=min(hi,a+31_999_999);mask=np.empty((end-a)//2+1,np.uint8)
        assert fn(a,end,z,c,cfg['cap'],s*s,ps,len(ps),co,maxk,mask,totals,bins,counts,slots)==0
        h.update(np.packbits(mask).tobytes())
    pi,T,A,B,P=map(int,totals[-5:]);assert pi==T-A-B+P
    occupied=np.flatnonzero(counts[0]);coords=2*occupied+1;K=z+1
    while 2*K<=coords[-1]:K*=2
    keep=coords>=K;ka=coords[keep];m=counts[0,occupied[keep]].astype(np.int64)
    field=np.zeros(int(ka[-1])+1,np.uint32)
    for p0 in ps[:ps.searchsorted(math.isqrt(len(field)),'right')]:
        p=int(p0);v=field[p*p::p];v[v==0]=p
    lp,gp,om,code,_=species(ka,field);prime=co[ka].astype(bool);assert np.array_equal(om==1,prime)
    residual=ka.copy();distinct=np.zeros(len(ka),int);maxdep=distinct.copy()
    while np.any(residual>1):
        alive=residual>1;p=np.where(alive,np.where(field[residual]>0,field[residual],residual),1)
        e=np.zeros(len(ka),int);hit=alive.copy()
        while hit.any():
            residual[hit]//=p[hit];e[hit]+=1;hit=alive&(residual%p==0)&(residual>1)
        distinct+=alive;maxdep=np.maximum(maxdep,e)
        cube=((e>=3)&(e%2==1)).astype(int)
        assert np.all(e==(e==1).astype(int)+2*(e//2-cube)+3*cube)
    # For each roughness cutoff and each observed distinct-contributor order,
    # compare the smallest actual composite with the first allowed prime product.
    korial=[]
    for cutoff in (2,3,5,7,11,13,17):
        first=int(ps.searchsorted(cutoff))
        for order in range(1,int(distinct.max())+1):
            mask=(~prime)&(lp>=cutoff)&(distinct==order)
            if np.any(mask):
                threshold=math.prod(map(int,ps[first:first+order]))
                minimum=int(ka[mask].min())
                assert minimum>=threshold
                korial.append([cutoff,order,threshold,minimum,int(mask.sum())])
    assert np.all(ka%lp==0) and np.all(ka%gp==0)
    def stats(mask):
        v=m[mask];return list(map(int,(len(v),v.sum(),v@v)))
    S=int(m.sum());V=int(m@m);a=len(m);g=int(prime.sum());C,Qc,L=stats(~prime)
    centered=max(0,-(-(g*S-math.isqrt(g*C*(a*V-S*S)))//a))
    unc=max(0,S-math.isqrt(C*V))
    assert max(centered,unc)<=S-Qc and C>0 and Qc>0
    # Euclidean bracket for independent support checks (including holes).
    from b14_cofactor import quotient_multiplicity
    picks=sorted(set([int(ka[0]),int(ka[-1]),*(int(x) for x in ka[::max(1,len(ka)//10)]),K|1,(K|1)+2]))
    for k in picks:assert quotient_multiplicity(k,lo,hi,cfg,ps)==counts[0,k//2]
    right=int(ka[-1]); prefix=K|1
    nc=(right-prefix)//2+1-int(co[prefix:right+1:2].sum())
    assert nc>=C and sum(v[0] for v in [stats(code==j) for j in range(14)])==a
    previous=json.loads((D14/'t1_prospective.json').read_bytes())
    assert pi==next(r['survivors'] for r in previous if r['s']==s)
    depth=[]
    for p in (2,3,5,7,11,13):
        before=C
        for e in range(1,5):
            count=int(np.sum((~prime)&(ka%p**e==0)));depth.append([p,e,count,p*count-before]);before=count
    return dict(korial_checks=korial,depthBandH=depth,C_trim_geometric=nc,kappa_trim_geometric=fraction(nc*L,Qc**2),geometric_pincer=pincer(nc*L,Qc**2),shell=s,config=cfg,middle_table=int(ps.searchsorted(c,'right')),pi=pi,H1=[T,A,B,P],sha=h.hexdigest(),K=K,last=int(ka[-1]),C_feas=C,Cplus=C,Q=Qc,L=L,kappa=fraction(C*L,Qc**2),pincer=pincer(C*L,Qc**2),centered=centered,uncentered=unc,actual=S-Qc,full_floor_centered=T-A-B+(P-(S-Qc))+centered,full_floor_uncentered=T-A-B+(P-(S-Qc))+unc,species={name:stats(code==j) for j,name in enumerate(SPECIES)},strata={f'{w}/{e}':stats((~prime)&(distinct==w)&(maxdep==e)) for w,e in sorted(set(zip(distinct[~prime],maxdep[~prime])))},quotient_checks=picks,owner_sha=[sha(v.astype('<u4').tobytes()) for v in (lp,gp)],multiplicity_sha=sha(counts.astype('<u4').tobytes()))
