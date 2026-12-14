"""Post-opening zero-residual controls. Every invocation checks the seal."""
from receiver import *
from logs_v16 import log_interval,SCALE
from scipy.optimize import OptimizeWarning
import warnings
warnings.filterwarnings('ignore',category=OptimizeWarning)
sys.set_int_max_str_digits(0)

def seal():
    lines=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines();assert len(lines)==8
    for line in lines:
        digest,name=line.split();assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
@cache
def Bint(n,w):
    seal()
    c=wheel_terms(w);M=count(n,c,1);l,h=log_interval(n*n);lo=M*l;hi=M*h
    for p in range(2,n+1):
        if gcd(p,w)>1 or len(divisors(p))!=2:continue
        l,h=log_interval(p);v=p
        while v<=n*n+2*n:
            b=count(n,c,v);lo-=b*h;hi-=b*l;v*=p
    return lo,hi
@cache
def logprice(n,k):
    return log_interval(n*n,-k) if k<0 else (0,0)

def span(a,b,keys,fn,bl,bh,method='highs-ipm',tm=30):
    # Two sides give rational laws of the incidence polytope bracketing the
    # true log budget. We verify exact incidence, irrespective of solver flags.
    prices=[fn(int(k)) for k in keys]; cf=np.array([h/SCALE for l,h in prices])
    cost=np.zeros(len(keys));cost[0]=1
    aa=sparse.vstack((a,sparse.csr_matrix(cf[None,:])),format='csc')
    mid=(bl+bh)/(2*SCALE);eps=max(1e-6,mid*1e-10)
    endpoints=[];duals=[]
    for side in [-1,1]:
        r=linprog(cost,A_eq=aa,b_eq=np.append(b,mid+side*eps),bounds=(0,None),method=method,options={'time_limit':tm,'threads':1})
        if not r.success:return None
        vv=exact_active(a,b,r.x)
        if vv is None or any(t<0 for t in vv.values()):return None
        # Independent check of all incidence rows with exact arithmetic.
        if not incidence(a,b,vv):return None
        c0=sum(t*prices[j][0] for j,t in vv.items());c1=sum(t*prices[j][1] for j,t in vv.items())
        endpoints.append((c0,c1,vv.get(0,Fraction()),vv))
        ys=[int(Fraction(float(z))*QLOG//1) for z in r.eqlin.marginals]
        yy,lam=ys[:-1],ys[-1]
        worst=0
        for j,(lo,hi) in enumerate(prices):
            price=hi if lam>=0 else lo
            cand=(sum(yy[i] for i in a.indices[a.indptr[j]:a.indptr[j+1]])-(QLOG if j==0 else 0))*SCALE+lam*price
            worst=max(worst,cand)
        yy[0]-=(worst+SCALE-1)//SCALE
        bd=Fraction(sum(int(t)*y for t,y in zip(b,yy)),QLOG)+Fraction(lam*(bl if lam>=0 else bh),QLOG*SCALE)
        duals.append((max(bd,Fraction()),yy,lam))
    (al,ah,ax,law0),(zl,zh,zx,law1)=endpoints
    if not(ah<bl<=bh<zl):return None
    # Evaluate the endpoints of the interval containing the true convex mix.
    lam0=max(Fraction(),Fraction(bl-ah,zh-ah))
    lam1=min(Fraction(1),Fraction(bh-al,zl-al))
    ub=max(ax+(zx-ax)*v for v in [lam0,lam1])
    lb,yy,lam=max(duals,key=lambda z:z[0]);assert lb<=ub
    save=lambda x: {str(int(keys[j])):str(v) for j,v in x.items() if v}
    return {'lower':str(lb),'upper':str(ub),'down_tick66':str(lb*QLOG//1),'up_tick66':str(-(-ub*QLOG//1)),
        'x_lo':save(law0),'x_hi':save(law1),'y_ticks66':{str(i):str(t) for i,t in enumerate(yy) if t},'charge_dual_ticks66':str(lam)}

def incidence(a,b,law):
    if any(t<0 for t in law.values()):return False
    den=lcm(*(z.denominator for z in law.values()));r=[0]*len(b)
    for j,z in law.items():
        t=int(z*den)
        for i in a.indices[a.indptr[j]:a.indptr[j+1]]:r[i]+=t
    return all(v==int(t)*den for v,t in zip(r,b))

def one(n,w,kind,p):
    dest=BASE/'post';dest.mkdir(exist_ok=True);f=dest/f'{n}_{w}_{kind}_{p}.json'
    if f.exists():return
    l,h=Bint(n,w);a,b,rr,keys,nb=matrix(n,w,kind,p)
    obj=span(a,b,keys,lambda k:logprice(n,k),l,h)
    if obj:
        obj.update(N=n,W=w,universe=kind,parameter=p,evidence_class='RETROSPECTIVE_CONTROL',exact_B_interval=[str(Fraction(l,SCALE)),str(Fraction(h,SCALE))])
        f.write_text(json.dumps(obj,separators=(',',':'))+'\n')
if __name__=='__main__':
    seal()
    if len(sys.argv)>1:one(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
