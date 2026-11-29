from core16 import *
from collections import Counter

ANCHORS=(210,2310,4620,30030,60060)

def support_bounds(v):
    if not len(v):return [0,0,0,0,0]
    m=int(v.max());q=int(v.sum());l=int(v@v);d=l-q
    lo=max((q*q+l-1)//l,(q+m-1)//m,q-d//2)
    hi=q-(d+m-1)//m
    assert lo<=len(v)<=hi
    return [q,l,m,lo,hi]

def endpoint(s):
    hi=(s+1)**2-1;lo=s*s+1;c=root(hi,3);z=math.isqrt(math.isqrt((c+1)**3-1))
    budget=(c+1)**3-(c-1)*c*c-1
    seed=primes(c+10000);p0=int(seed[seed.searchsorted(z,'right')]);q0=int(seed[seed.searchsorted(c,'right')])
    upper=hi//(p0*q0)
    def enumerate_from(floor):
        src=primes(max(c+100,hi//(floor*p0)))
        pairs=Counter()
        for v in src[src.searchsorted(z,'right'):src.searchsorted(min(c,hi//(floor*q0)),'right')]:
            p=int(v);top=min(budget//p,hi//(floor*p))
            for u in src[src.searchsorted(c,'right'):src.searchsorted(top,'right')]:
                q=int(u);pq=p*q
                start=max(floor,(lo+pq-1)//pq,(q+p-1)//p)|1
                for k in range(start,hi//pq+1,2):pairs[k]+=1
        return pairs
    width=max(ANCHORS)
    while not (m:=enumerate_from(upper-width)):
        width*=2
        assert width<upper
    end=max(m);m=enumerate_from(end-max(ANCHORS)+1);out=[]
    for W in ANCHORS:
        f=(end-W+1)|1;ks=np.arange(f,end+1,2,dtype=np.int64)
        lp=odd_owners(f,len(ks),primes(math.isqrt(end)))
        weights=np.array([m.get(int(k),0) for k in ks],dtype=np.int64)
        pos=weights>0;comp=lp>0
        v=weights[pos&comp];g=int((pos&~comp).sum());C=len(v);G=int(comp.sum());Q1=int(v.sum());L=int(v@v)
        T=int(v.max(initial=0));coll=L-Q1;extra=Q1-C
        assert coll>=2*extra and coll<=T*extra and (Q1==0 or (Q1+T-1)//T<=C<=Q1)
        active=ratio(C*L,Q1**2);geom=ratio(G*L,Q1**2)
        if C:
            assert Q(active)==1+Q(C*L-Q1**2,Q1**2)
            assert Q(geom)==Q(G,C)*Q(active)
        # Exact structural upper bound for m(k) by the square-onset q interval
        # and by lattice coverage on the p,q hyperbola. Test every occupied k.
        upper_m=0;strata=Counter()
        for k0,v0 in zip(ks[pos],weights[pos]):
            k=int(k0);bound=exact=0
            for pv in seed[seed.searchsorted(z,'right'):seed.searchsorted(min(c,hi//(q0*k)),'right')]:
                p=int(pv);b=min(hi//(p*k),budget//p,p*k);a=max(c+1,(lo+p*k-1)//(p*k))
                if a>b:continue
                bound+=(b-(a|1))//2+1
                # Direct physical quotient membership check with square-onset primes.
                direct=primes(max(c+10000,hi//(f*p0)))
                exact+=int(direct.searchsorted(b,'right')-direct.searchsorted(a))
            assert exact==v0 and exact<=bound
            upper_m=max(upper_m,bound)
            rest=k;fac=[]
            for pn in seed[:seed.searchsorted(math.isqrt(k),'right')]:
                p=int(pn)
                if p*p>rest:break
                if rest%p==0:
                    fac.append(p)
                    while rest%p==0:rest//=p
            if rest>1:fac.append(rest)
            jj=seed.searchsorted(fac[0]);assert math.prod(map(int,seed[jj:jj+len(fac)]))<=k if jj+len(fac)<=len(seed) else len(fac)==1
            strata[len(fac)]+=1
        cm,pm=support_bounds(v),support_bounds(weights[pos&~comp])
        support_ratio=[ratio(cm[3],pm[4]),ratio(cm[4],pm[3])] if pm[3] else None
        N=Q1+pm[0];V=L+pm[1];a=g+C
        cf=max(0,-((math.isqrt(g*C*(a*V-N*N))-g*N)//a)) if a else 0
        uf=max(0,N-math.isqrt(C*V))
        assert max(cf,uf)<=pm[0]
        out.append(dict(prime_moments=pm,composite_moments=cm,active_ratio_pincer=support_ratio,
              PA_floor_centered=cf,PA_floor_uncentered=uf,W=W,end=end,Cplus=C,g_prime=g,Cgeom=G,Q=Q1,L=L,M=T,hyperbola_bound_on_support=upper_m,
              Cplus_over_g=ratio(C,g),mean=ratio(Q1,C),kappa=active,kappa_g=geom,residual=ratio((G-C)*L,Q1**2),
              exact_collisions=coll,omega=sorted(strata.items()),C_lower_by_moment=(Q1**2+L-1)//L if L else 0,
              pincer=[ratio(C*L*10**8//Q1**2,10**8),ratio(-(-C*L*10**8//Q1**2),10**8)] if Q1 else None))
    return dict(S=s,z=z,c=c,dense_cap=budget,rows=out)

def chart(s,arch):
    r=next(row for row in arch if row['s']==s)
    ps=primes(s);ends=np.array([j['hi'] for j in r['anchors'][0]['bands']],np.int64)
    width=r['anchors'][0]['bands'][0]['widths'][0]//2
    n=len(ends);out=np.zeros((5,4,n,4),np.uint64);stats=np.zeros(n+3,np.uint64)
    fn=kernel('b16_tiles').shell_tiles;i=ctypes.c_int64;a=ctypes.c_void_p
    fn.argtypes=[i,i,a,i,i,a,i,i,i,a,a];fn.restype=i
    first=r['lo']|1; count=(r['hi']-first)//2+1
    assert fn(first,count,ps.ctypes.data,len(ps),r['z'],ends.ctypes.data,n,width,0,out.ctypes.data,stats.ctypes.data)==0
    m=int(stats[-3]);assert r['m']==m and int(stats[-1])==0
    anchors=[]
    for A,v in zip(ANCHORS,out):
        stages=[dict(hi=int(h),raw=int(raw),D=int(v[:,j,0].min())) for j,(h,raw) in enumerate(zip(ends,stats))]
        opt=optimize(stages,m)
        if A in (210,4620):assert opt['ratio']==next(a for a in r['anchors'] if a['A']==A)['ratio']
        anchors.append(dict(A=A,stages=stages,**opt))
    return dict(S=s,m=m,anchors=anchors,minimizers=[a['A'] for a in anchors if a['optimal']==min(v['optimal'] for v in anchors)])

def run():
    legacy=read(B14/'t1_prospective.json')
    shells=[endpoint(10**i) for i in range(7,12)]
    hist=baseline('t1')
    for new,old in zip(shells[-2:],hist['whole_shell_endpoint']):
        for r,v in zip(new['rows'][1:],old['samples']):
            assert r['kappa']==v['active']['kappa_trim'] and r['kappa_g']==v['geometric_kappa']
    charts=[chart(s,legacy) for s in (10**7,99999996,999999996)]
    return dict(shells=shells,whole_shell_charts=charts,B15_deceleration=hist['B14_worst'],B15_full_H1=baseline('t3')['kappa'])
