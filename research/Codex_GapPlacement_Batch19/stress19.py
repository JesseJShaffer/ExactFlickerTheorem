"""Conditional critical L1 curves with the same kernel and three Euler media; no invented characters."""
from common19 import *
from interval18 import *
from boundary18 import zpoint
from cert19 import coefficients,grids,ceil,ceilroot,PILO,PIHI,PU,S,H,XUNIT
from t2gen import factor
def normalized_tables(h=1024,orders=32):
    indices=np.arange(-13*h,8*h+1);unit=10**12
    def endpoint(j,up):
        with gp.context(precision=100,round=gp.RoundDown if up else gp.RoundUp):z=gp.exp(gp.mpfr(int(j))/(2*h))
        with gp.context(precision=100,round=gp.RoundUp if up else gp.RoundDown):
            x=gp.erfc(z)*unit;return int(gp.ceil(x) if up else gp.floor(x))
    lo=np.array([endpoint(j,False) for j in indices],np.int64);hi=np.array([endpoint(j,True) for j in indices],np.int64);out=[]
    for k in range(orders):
        out.append((lo,hi))
        assert int(hi.max())*len(hi)<2**63
        lo=np.r_[np.cumsum(lo[1:][::-1])[::-1]//(2*h),0]
        hi=np.r_[1+(np.cumsum(hi[:-1][::-1])[::-1]+2*h-1)//(2*h),1]
    return out
def media(d,N):
    ns=np.arange(N+1,dtype=np.int64);ps=primes(N);out={}
    for name,P in [('split',2),('desert37_ramified',37),('inert',N+1),('physical',0)]:
        raw=np.ones(N+1,np.int64);px=raw.copy()
        for pv in ps:
            p=int(pv);ch=int(gp.kronecker(-d,p)) if name=='physical' else (-1 if p<P else 0 if name.startswith('desert') and p==P else 1)
            if ch==1:px[p::p]*=2
            elif ch==-1:px[p::p]=0
            else:px[p*p::p*p]=0
            n=p;j=1
            while n<=N:
                f=raw[n::n];keep=np.arange(1,len(f)+1)%p!=0
                if ch==1:f[keep]*=j+1
                elif ch==-1 and j%2:f[keep]=0
                n*=p;j+=1
            if name=='inert' and p*p>N:
                # Continue: prime terms above sqrt(N) are still inert.
                pass
        out[name]=(raw[1:],px[1:])
    return out
def rational_beyond():
    # A concrete three-point use of the order-four ray beyond 300 million.
    d=300000007
    while d%4!=3 or not gp.is_prime(d):d+=4
    # b^2+D = 4ac over reduced forms; vector counts retain the nonnegative-boundary convention.
    h=0
    for a in range(1,math.isqrt(d//3)+1):
        b=np.arange(d%2,a+1,2,dtype=np.int64);v=b*b+d;mask=(v%(4*a)==0)&(v>=4*a*a)
        h+=int((mask*(1+((b!=0)&(b!=a)&(v!=4*a*a)))).sum())
    sd=ceilroot(d*XUNIT**2);x=2*PILO*XUNIT**2//(PU*sd);N=ceil(40*XUNIT,x)
    rr=coefficients(d,N);g=grids(H);deb=[];margin=[]
    tail=ceil(2*S*(XUNIT+x),2**56*x);coeff=1+math.isqrt(math.isqrt((2*S)**4*d//4))
    for k in (0,2,4):
        v=sum(ceil(c*ceilroot(ceil(S*S,n))*g[k][1][math.isqrt(H*H*n*x//XUNIT)],S) for n,c in enumerate(rr) if n and c)
        deb.append(v);margin.append((2*h*S*S*2**k-coeff*(v+tail))//S)
    assert min(margin)>0
    return dict(D=d,h=h,scale=S,xlo=x,N=N,tail=tail,coeff=coeff,debit=deb,lower=margin)
def run():
    tab=normalized_tables();h=1024;rows=[]
    for size in (10**4,10**6,10**8,10**10):
        d=size+3
        while not gp.is_prime(d):d+=4
        x=2*iv.pi/iv.sqrt(I(d));N=math.ceil(ends(32/x)[1]);n=np.arange(1,N+1,dtype=np.int64)
        lz=logints(n)+exactiv(iv.ln(x))
        left=13*h+np.floor(lz.l*h).astype(int);right=13*h+np.ceil(lz.u*h).astype(int)
        assert left.min()>=0 and right.max()<len(tab[0][0])
        z=exactiv(x)*Box(n);norm=exactiv(iv.sqrt(iv.pi*x)/2);suffix=2*iv.exp(-(N+1)*x)/(1-iv.exp(-x))
        models={'1/log':1/iv.ln(I(d)),'quarter/log':1/(4*iv.ln(I(d))),'D^-1/8':I(d)**pt(Q(-1,8)),'D^-1/4':I(d)**pt(Q(-1,4)),'D^-1/3':I(d)**pt(Q(-1,3))}
        for name,pair in media(d,N).items():
          for label,r in zip(('ordinary','px'),pair):
            weights=Box(r)/sqrtbox(Box(n));c=norm*(exactiv(iv.pi**2/6) if label=='px' else 1)
            jmass=2*(weights*expneg(-z)/sqrtbox(exactiv(iv.pi)*z)).total()
            debits=[];jm=[]
            for k,(lo,hi) in enumerate(tab):
                F=Box(lo[right],hi[left])/10**12
                val=(weights*F).total();dl,du=(c*(val+Box(0,exactiv(suffix).u))).ints(10**9)
                debits.append([max(0,dl),du])
                jmass=jmass-2*val
                mass=c*(jmass+Box(0,exactiv(suffix/((N+1)*x-pt(Q(1,2)))).u));l,u=mass.ints(10**9)
                assert u>=0;jm.append([max(l,0),u])
            tests={}
            for key,L in models.items():
                l,u=outer(L);win=next((i for i,z in enumerate(debits) if z[1]<l),None)
                possible=next((i for i,z in enumerate(debits) if z[0]<u),None)
                tests[key]=dict(L=[l,u],first_possible=possible,first_certified=win,last_definite_failure=max((i for i,z in enumerate(debits) if z[0]>u),default=None),margin0=[l-debits[0][1],u-debits[0][0]],
                    classical_all_later=next(k for k in range(100) if ends(iv.sqrt(iv.pi)/2*(iv.pi**2/6 if label=='px' else 1)*zpoint(Q(3,2))**2/(iv.exp(I(1))*iv.sqrt(x)*2**k))[1]<ends(L)[0]))
            rows.append(dict(D=d,label=label,medium=name,N=N,critical=debits,Jmass=jm,tests=tests))
    return dict(rows=rows,beyond=rational_beyond())
if __name__=='__main__':run_mode('t3_stress',run)

