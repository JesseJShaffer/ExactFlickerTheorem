"""Integer coefficient histograms and outward log-grid suffix integrals."""
from common20 import *
from interval18 import Box,exactiv,iv,I,pt,outer,ends,expneg,sqrtbox
from stress19 import normalized_tables
from screen18 import character
import gmpy2 as gp
from verify_cert import fundamental
SC=10**9; mesh=1024; orders=52
def histograms(D,physical,chars):
    x=2*iv.pi/iv.sqrt(I(D));N=math.ceil(ends(40/x)[1])
    n=np.arange(1,N+1,dtype=np.int64);U=1<<30
    root=np.sqrt((U*U)//n).astype(np.int64)
    assert np.all(root*root<=U*U//n) and np.all((root+1)**2>U*U//n)
    # Form thresholds then certify each transcendental floor via directed MPFR.
    xx=exactiv(x); lefts=np.arange(-13*mesh,4*mesh+1)
    def edge(j):
        with gp.context(precision=100,round=gp.RoundDown):pi_lo=gp.const_pi()
        with gp.context(precision=100,round=gp.RoundUp):pi_hi=gp.const_pi()
        with gp.context(precision=100,round=gp.RoundDown):
            l=gp.exp(gp.mpfr(int(j))/mesh)*gp.sqrt(D)/(2*pi_hi)
        with gp.context(precision=100,round=gp.RoundUp):
            u=gp.exp(gp.mpfr(int(j))/mesh)*gp.sqrt(D)/(2*pi_lo)
        assert int(l)==int(u)
        return min(N,int(l))
    edges=np.array([edge(j) for j in lefts],int)
    assert edges[0]==0 and edges[-1]==N
    idx=np.flatnonzero(edges[1:]>edges[:-1])
    starts=edges[idx]; bins=lefts[idx]+13*mesh
    fn=kernel('coefficients').media;p=ctypes.c_void_p;fn.argtypes=[ctypes.c_int,p,p,p];fn.restype=None
    raw=np.zeros(N+1,np.int32);px=raw.copy()
    ch=chars(N,physical);fn(N,ch.ctypes.data,raw.ctypes.data,px.ctypes.data)
    v=raw.copy(); groups=[]
    for label,pnew in [('ordinary',0),('W2',2),('W6',3),('W30',5),('W210',7),('PX',-1)]:
        if pnew>0:v[pnew*pnew::pnew*pnew]-=v[1:N//(pnew*pnew)+1].copy()
        if pnew<0:v=px
        assert np.all(v>=0)
        w=v[1:].astype(np.int64)*root
        assert int(w.max())*len(w)<2**63
        lo=np.add.reduceat(w,starts);hi=lo+np.add.reduceat(v[1:].astype(np.int64),starts)
        assert int(hi.max())<2**53
        groups.append((label,Box(lo,hi)/U))
    return x,N,bins,groups
def run():
    tab=normalized_tables(mesh,orders)
    rows=[]
    for size in (10**4,10**6,10**8,10**10,10**12):
      disc=size+3
      while not gp.is_prime(disc):disc+=4
      for D in (size,disc):
       for medium in ('inert','desert37','physical','split'):
        def chars(N,physical):
            n=np.arange(N+1,dtype=np.int64)
            if medium=='inert':return np.full(N+1,-1,np.int8)
            if medium=='split':return np.ones(N+1,np.int8)
            if medium=='desert37':return np.where(n<37,-1,np.where(n==37,0,1)).astype(np.int8)
            if D==disc:return character(-D,n) if D<10**8 else prime_chars(n,D)
            return np.where((n%2==0)|(n%5==0),0,np.where(n%4==1,1,-1)).astype(np.int8)
        x,N,bins,groups=histograms(D,D==disc,chars)

        # For J_0 the base kernel is exp(-z)/sqrt(pi*z), evaluated at both log-bin boundaries.
        zs=[np.array([float(gp.exp(gp.mpfr(int(b-13*mesh)+j)/mesh)) for b in bins]) for j in (0,1)]
        z=Box(np.nextafter(zs[0],0)*(1-1e-14),np.nextafter(zs[1],np.inf)*(1+1e-14))
        f=expneg(-z)/sqrtbox(exactiv(iv.pi)*z)
        suffix=exactiv(2*iv.exp(-(N+1)*x)/(1-iv.exp(-x)))
        pred={'log':1/iv.ln(I(D)),**{f'1/{k}':I(D)**pt(F(-1,k)) for k in (8,4,3)}}
        for label,weights in groups:
            wheel={'ordinary':1,'W2':2,'W6':6,'W30':30,'W210':210,'PX':0}[label]
            prod=iv.pi**2/6 if not wheel else pt(math.prod((F(p*p,p*p-1) for p in (2,3,5,7) if wheel%p==0),start=F(1)))
            c=exactiv(iv.sqrt(iv.pi*x)*prod/2);J=2*(weights*f).total()
            debts=[];collars=[]
            for lo,hi in tab:
                Fk=Box(lo[bins+1],hi[bins])/10**12
                v=(weights*Fk).total();J=J-2*v
                deb=(c*(v+Box(0,suffix.u))).ints(SC)
                mass=(c*(J+Box(0,(suffix/(exactiv((N+1)*x)-.5)).u))).ints(SC)
                assert mass[1]>=0 and deb[1]>=0
                debts.append([max(0,deb[0]),deb[1]]);collars.append([max(0,mass[0]),mass[1]])
            tests={}
            for key,L in pred.items():
                a,b=outer(L);possible=next((i for i,v in enumerate(debts) if v[0]<b),None)
                sure=next((i for i,v in enumerate(debts) if v[1]<a),None)
                assert sure is not None
                tests[key]=dict(L=[a,b],first_possible=possible,first_proved=sure,
                    ceil_c_interval=['0','0'] if sure==0 else [f'({sure-1})/log({D})',f'{sure}/log({D})'],
                    J=collars[sure])
            rows.append(dict(D=D,medium=medium,physical_fundamental=D==disc,label=label,N=N,tests=tests,critical=debts,J=collars))
        print('adaptive',D,medium,flush=True)
    return dict(scale=SC,orders=orders,rows=rows)
def prime_chars(n,d):
    p=history.primes(len(n)-1);v=np.zeros(len(n),np.int8)
    v[p]=np.fromiter((int(gp.kronecker(-d,int(j))) for j in p),np.int8,len(p))
    return v
if __name__=='__main__':save('t3_adaptive.json',run())
