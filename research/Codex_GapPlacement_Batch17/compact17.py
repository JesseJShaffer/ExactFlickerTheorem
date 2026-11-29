"""Compact pole-eliminated Weil forms with certified quadrature and complete finite tails."""
from functools import lru_cache
from core17 import *
from balls16 import *
from theta17 import characters

HORIZONS=(27720,360360,720720,12252240)
GRID=512
MICRO=2**20
SCALE=10**9
SHAPES=('Fejer','Hann','Sonine')
OFFSETS=(Q(0),Q(1,2),Q(13))

@lru_cache(None)
def correlation(shape,i):
    """Unfiltered autocorrelation, evaluated at an exact lattice node."""
    x=pt(Q(abs(i),GRID))
    if abs(i)>=GRID:return I(0)
    if shape=='Fejer':
        return pt(Q(1,3))-2*x*x+2*x**3 if 2*abs(i)<=GRID else pt(Q(2,3))*(1-x)**3
    if shape=='Hann':
        return (1-x)*(2+iv.cos(2*iv.pi*x))/8+3*iv.sin(2*iv.pi*x)/(16*iv.pi)
    return pt(Q(8,15))*(1-5*x**2+5*x**3-x**5)

@lru_cache(None)
def kernel_values(shape,d,stretch):
    c=iv.exp(pt(Q(1,2*stretch)))+iv.exp(pt(Q(-1,2*stretch)))
    coeff=(I(1),-2*c,2+c*c,-2*c,I(1))
    radius=3*GRID//stretch
    base=[sum((v*correlation(shape,stretch*j-i*GRID) for i,v in zip(range(-2,3),coeff)),I(0))
          for j in range(radius+1)]
    def at(j):return base[abs(j)] if abs(j)<radius else I(0)
    shift=int(d*GRID)
    vals=[(at(i-shift)+at(i+shift))/2 for i in range(16*GRID+1)]
    norm2={'Fejer':pt(Q(1,3)),'Hann':pt(Q(3,8)),'Sonine':pt(Q(8,15))}[shape]*(2+c)**2
    deriv2={'Fejer':I(4),'Hann':iv.pi**2/2,'Sonine':pt(Q(16,3))}[shape]*(2+c)**2
    return [v/stretch for v in vals],norm2/stretch,deriv2*stretch

@lru_cache(None)
def arch_integral(shape,d,odd,stretch):
    g,norm,M=kernel_values(shape,d,stretch)
    a=pt(Q(3 if odd else 1,4));h=I(1)/GRID
    # At the first panel use evenness, Taylor's bound and 1-exp(-x)>=x exp(-x).
    first=M*iv.exp(2*h)*h*h/4
    v=I([-first.b,first.b])
    end=int((Q(3,stretch)+d)*GRID)
    def kr(j):
        x=pt(Q(j,GRID));return 2*iv.exp(-2*a*x)/(1-iv.exp(-2*x))
    prev=kr(1); interp=M*h*h/8
    for j in range(1,end):
        nxt=kr(j+1)
        low=min(g[j].a,g[j+1].a)-interp
        high=max(g[j].b,g[j+1].b)+interp
        v+=h*I([nxt.a,prev.b])*(g[0]-I([low.a,high.b]))
        prev=nxt
    T=pt(d+Q(3,stretch))
    leading=iv.exp(-2*a*T)/a
    v+=g[0]*I([leading.a,(leading/(1-iv.exp(-2*T))).b])
    psi=-iv.euler+(1 if odd else -1)*iv.pi/2-3*iv.ln(I(2))
    return v+g[0]*(psi-iv.ln(iv.pi))

@lru_cache(None)
def log_sources():
    cut=math.floor(ends(iv.exp(I(16)))[1])
    assert cut==math.floor(ends(iv.exp(I(16)))[0])
    rows=[]
    for v in primes(cut):
        p=int(v);n=p;e=1
        while n<=cut:
            rows.append((n,p,e))
            n*=p;e+=1
    rows.sort()
    n,p,e=np.array(rows,dtype=np.int64).T.copy()
    def logs(rounding):
        with gp.context(precision=92,round=rounding):
            return np.fromiter((int(gp.floor(gp.log(int(t))*MICRO)) for t in n),np.int64,len(n))
    j=logs(gp.RoundDown)
    assert np.array_equal(j,logs(gp.RoundUp))
    return n,p,e,j

@lru_cache(None)
def contributions(shape,d,stretch):
    n,p,e,logs=log_sources();g,V,M=kernel_values(shape,d,stretch)
    limit=16*GRID; coarse=MICRO//GRID
    table=np.array([outer(2*pt(Q(j,GRID))*iv.exp(-pt(Q(j,2*GRID)))*val,SCALE)
                    if val.a!=0 or val.b!=0 else [0,0] for j,val in enumerate(g)],np.int64)
    errors=np.zeros(limit,np.int64)
    for j in range(limit):
        if abs(Q(2*j+1,2*GRID)-d)>=Q(3,stretch)+Q(1,2*GRID):continue
        u=hull(Q(j,GRID),Q(j+1,GRID))
        B=2*iv.exp(-u/2)*(abs(u/4-1)*V+abs(2-u)*iv.sqrt(V*M)+u*M)
        errors[j]=outer(B/(8*GRID**2),SCALE)[1]
    j,t=divmod(logs,coarse)
    def interp(col,upper):
        a=table[j,col];b=table[j+1,col]
        x=(coarse-t)*a+t*b;y=x+b-a
        return -((-np.maximum(x,y))//coarse)+errors[j] if upper else np.minimum(x,y)//coarse-errors[j]
    low=interp(0,False)//e;high=-((-interp(1,True))//e)
    assert np.all(low<=high) and int(np.maximum(abs(low),abs(high)).max())*len(n)*6<2**63
    return low,high

def boxes(shape,d,disc,stretch):
    n,p,e,lg=log_sources();ch=characters(disc)
    cp=ch[p%len(ch)]
    sign=np.where(e%2,cp,cp**2)
    low,high=contributions(shape,d,stretch)
    l=np.where(sign==1,low,np.where(sign==-1,-high,0))
    u=np.where(sign==1,high,np.where(sign==-1,-low,0))
    g=kernel_values(shape,d,stretch)[0][0]
    arch=arch_integral(shape,d,disc<0,stretch)+g*iv.ln(I(abs(disc)))
    def sums(mask):return [int(l[mask].sum()),int(u[mask].sum())]
    def val(pair):return hull(Q(pair[0],SCALE),Q(pair[1],SCALE))
    parts={}
    for H in HORIZONS:
        head=n<=H; allp=sums(head);even=sums(head&(e%2==0));odd=sums(head&(e%2==1))
        assert [a+b for a,b in zip(even,odd)]==allp
        filters={}
        for k in (2,3):
            yes=sums(head&(e%k==0));no=sums(head&(e%k!=0))
            # Complementary symbolic coefficients on the same atom, before interval expansion.
            assert all(int((1-k*(t%k==0))+k*(t%k==0))==1 for t in np.unique(e))
            assert [a+b for a,b in zip(yes,no)]==allp
            filters[k]=arch-val(no)-(1-k)*val(yes)
        parts[H]=(arch-val(allp),val(sums(~head)),arch-val(even),arch-val(odd),filters,even,odd)
    return parts

def eig(a,b):return a-abs(b)
def run(tower):
    rows=[]
    for disc in [1,-4,12]+[-x['D'] for x in tower]:
        for shape in SHAPES:
            for stretch in (1,4):
                diag=boxes(shape,Q(0),disc,stretch)
                for original in OFFSETS[1:]:
                    d=original/stretch
                    off=boxes(shape,d,disc,stretch)
                    for H in HORIZONS:
                        a,t,ev,od,kg,e0,o0=diag[H];b,u,ef,of,kf,e1,o1=off[H]
                        lam=eig(a,b);tail=abs(t)+abs(u)
                        full=eig(a-t,b-u);
                        # Strict lower/upper tests use an outward upper bound for the tail operator norm.
                        lb,ub=ends(lam);C=ends(tail)[1]
                        phase='positive' if lb>C else ('negative_direction' if ub< -C else 'undecided')
                        assert (phase!='positive' or ends(full)[0]>0) and (phase!='negative_direction' or ends(full)[1]<0)
                        rows.append(dict(disc=disc,shape=shape,stretch=stretch,translation=str(d),H=H,lambda_prefix=outer(lam),
                              C_upper=outer(tail)[1],margin=outer(lam-pt(C)),full=outer(full),phase=phase,
                              even_only=outer(eig(ev,ef)),odd_only=outer(eig(od,of)),even_prime_entries=[e0,e1],odd_prime_entries=[o0,o1],
                              kfree={k:outer(eig(kg[k],kf[k])) for k in (2,3)}))
    return dict(scale=SCALE,grid=GRID,micro=MICRO,n_prime_powers=len(log_sources()[0]),rows=rows)

