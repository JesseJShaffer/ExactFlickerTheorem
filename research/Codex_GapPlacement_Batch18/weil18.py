"""Same-span repair and certified finite Toeplitz spectra on the native horizon ladder."""
from core18 import *
from interval18 import *
from weil_function18 import arch,g
from screen18 import character

HORIZONS=(30,210,720,900,27720,360360,720720,12252240)
UNIT=10**12

@lru_cache(None)
def atoms(big):
    cap=8886111 if big else 10000
    assert not big or cap>=math.ceil(ends(iv.exp(I(16)))[1])
    powers=[]
    for source in primes(cap):
        p=int(source);e=1;n=p
        while n<=cap:powers.append((n,p,e));n*=p;e+=1
    n,p,e=np.array(sorted(powers),np.int64).T
    x=logints(n)
    return n,p,e,x,2*x/(sqrtbox(Box(n))*Box(e))
@lru_cache(maxsize=24)
def arithmetic(shape,b,d,big):
    n,p,e,x,weight=atoms(big)
    assert ends(iv.ln(I(int(n[-1]))))[0]>Q(d)+Q(3,b) or big
    mask=(x.u>=d-3/b)&(x.l<=d+3/b)
    y=g(shape,x[mask],d,b)*weight[mask]
    return mask,y
def entries(shape,b,d,disc,big):
    n,p,e,lg,w=atoms(big);mask,y=arithmetic(shape,b,d,big);n=n[mask];p=p[mask];e=e[mask]
    chi=character(disc,p);ch=np.where(e%2,chi,chi**2)
    L=arch(shape,b,d,disc<0)+g(shape,0,d,b)*exactiv(iv.ln(I(abs(disc))))
    signed=y*Box(ch);out={}
    for H in HORIZONS:
        head=n<=H;v=signed[head].total();tail=signed[~head].total()
        split=[signed[head&(e%2==0)].total(),signed[head&(e==1)].total(),signed[head&(e%2==1)&(e>1)].total()]
        assert (v-sum(split,Box(0))).l<=0<=(v-sum(split,Box(0))).u
        # Filter plus same-atom correction, preserving the covariance before projection.
        channels=[]
        for k in (2,3):
            correction=k*signed[head&(e%k==0)].total()
            filtered=(signed[head]*Box(1-k*(e[head]%k==0))).total()
            test=v-filtered-correction;assert test.l<=0<=test.u
            channels.append(filtered.ints())
        out[H]=[(L-v).ints(),tail.ints(),(L-signed.total()).ints(),[z.ints() for z in split],channels]
    return out

def repair():
    oldrows=[a for a in old('t3')['weil']['rows'] if a['phase']=='undecided'];cache={};rows=[]
    for r in oldrows:
        shape=r['shape'];disc=r['disc'];d=float(Q(r['translation']));H=r['H']
        for j in (0.,d):
            key=(shape,j,disc)
            if key not in cache:cache[key]=entries(shape,1,j,disc,True)
        def lm(a,b):return [a[0]-max(abs(b[0]),abs(b[1])),a[1]-max(0,b[0],-b[1])]
        a,t,f,*_=cache[shape,0.,disc][H];b,u,h,*_=cache[shape,d,disc][H]
        prefix=lm(a,b);full=lm(f,h);norm=max(map(abs,t))+max(map(abs,u))
        # Correlated signed-tail eigenvectors (1,+/-1) diagonalize both matrices.
        directional=[[a[0]+(b[0] if s==1 else -b[1])-t[1]-(u[1] if s==1 else -u[0]),
                      a[1]+(b[1] if s==1 else -b[0])-t[0]-(u[0] if s==1 else -u[1])] for s in (1,-1)]
        assert r['full'][0]*1000<=full[1] and full[0]<=1000*r['full'][1]
        rows.append(dict(shape=shape,disc=disc,dt=str(Q(d)),H=H,original_full_nano=r['full'],prefix=prefix,C=norm,
                         full=full,full_positive=full[0]>0,margin=prefix[0]-norm,directions=directional))
    return rows

def positive_shift(a,shift):
    M=len(a);A=[[a[abs(i-j)]-shift*(i==j) for j in range(M)] for i in range(M)]
    prev=1
    for j in range(M):
        pivot=A[j][j]
        if pivot<=0:return False
        for i in range(j+1,M):
            col=A[i][j]
            for k in range(i,M):
                num=pivot*A[i][k]-col*A[j][k];A[k][i]=A[i][k]=num//prev
        prev=pivot
    return True

@lru_cache(None)
def cos_table():
    return np.array([outer(iv.cos(2*iv.pi*j/128),10**8) for j in range(128)],np.int64)
@lru_cache(maxsize=None)
def spectrum(pairs):
    M=len(pairs);a=[(l+u)//2 for l,u in pairs];r=[max(v-l,u-v) for v,(l,u) in zip(a,pairs)]
    def rowsum(v):return max(sum(v[abs(i-j)] for j in range(M)) for i in range(M))
    error=rowsum(r)
    numeric=np.array([[a[abs(i-j)]/UNIT for j in range(M)] for i in range(M)])
    values,vec=np.linalg.eigh(numeric)
    center=math.floor(float(values[0])*UNIT);delta=2
    while not positive_shift(a,center-delta):delta*=2
    low=center-delta-error
    x=list(map(int,np.rint(vec[:,0]*10**9)));den=sum(v*v for v in x)
    num=sum(a[abs(i-j)]*x[i]*x[j] for i in range(M) for j in range(M))
    ray=-((-num)//den)+error
    ger=a[0]-rowsum([0]+list(map(abs,a[1:])))-error
    table=cos_table();sample=min(a[0]*10**8+2*sum(c*int(table[(j*k)%128,0 if c>0 else 1]) for j,c in enumerate(a[1:],1)) for k in range(128))
    # Symbol Lipschitz on half a grid cell, 22/7 > pi.
    sym=sample//10**8-math.ceil(Q(44*sum(j*abs(c) for j,c in enumerate(a)),7*128))-error
    assert max(ger,sym,low)<=ray
    return dict(lower=max(ger,sym,low),upper=ray,gershgorin=ger,bochner=sym)
def run(champs):
    repair_rows=repair();frames=[]
    high=sorted([r for r in champs if r['D']>=9_000_000],key=lambda r:Q(r['h']**2,r['D']))[:3]
    for disc in [1,-4,12,-163,-462883]+[-r['D'] for r in high]:
        for shape in ('Fejer','Hann','Sonine','B3'):
            # Compare two widths on identical physical translates before selecting one.
            for b in (4,16):
                dt=Q(1,4);col=[entries(shape,b,float(j*dt),disc,False) for j in range(32)]
                for M in (2,4,8,16,32):
                    for H in HORIZONS:
                        rows=[j[H] for j in col[:M]]
                        lm=spectrum(tuple(tuple(v[0]) for v in rows));full=spectrum(tuple(tuple(v[2]) for v in rows))
                        tails=[max(map(abs,v[1])) for v in rows]
                        C=max(sum(tails[abs(i-j)] for j in range(M)) for i in range(M))
                        if Q(3,b)+(M-1)*dt<=ends(iv.ln(I(H)))[0]:assert C==0
                        frames.append(dict(disc=disc,shape=shape,b=b,dt=str(dt),M=M,H=H,C=C,prefix=lm,full=full,
                                   margin=lm['lower']-C,positive=full['lower']>0))
                # Every exponent and GRH8 channel is retained for reconstructing each Toeplitz frame.
                frames[-1]['columns']=col
    return dict(scale=UNIT,legacy=repair_rows,frames=frames)

