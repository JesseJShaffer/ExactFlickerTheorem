"""Compare continuous classical/native optima and actual Tonelli debit for the same champions."""
from core18 import *
from interval18 import *
from boundary18 import zpoint,zeta_slope,tables,logs,UNIT,LOGUNIT,powers
from screen18 import character
from probe_grh45_complete_primeex_iterated_tower_and_collar import compute_r_and_rPX,mobius_upto
def zeta(x,unused):return float(gp.zeta(x))
def center(f):
    l=.5001;u=12.
    for j in range(44):
        a=(2*l+u)/3;b=(l+2*u)/3
        if f(a)<f(b):u=b
        else:l=a
    return (l+u)/2

def continuous(r):
    d,h,w=(r[k] for k in ('D','h','w'))
    pr=primes(251);cp=character(-d,pr.astype(np.int64));x=2*iv.pi/iv.sqrt(I(d))
    L=2*iv.pi*h/(w*iv.sqrt(I(d)));mu=zeta_slope();p=pr.astype(float)
    def density(q,native,px):
        base=zpoint(q+Q(1,2))**2
        if native:
            for pv,c in zip(pr,cp):
                if c!=1:
                    z=powers(q,int(pv));base*=(1-z)/(1+z) if c==-1 else 1-z
            if px:base/=zpoint(2*q+1)
        return base
    data={}
    for native in (False,True):
        for px in (False,True):
            name=('native_' if native else 'cl_')+('px' if px else 'o')
            data[name]=[]
            for mass in (False,True):
                if mass and not px:continue
                def ffloat(t,k):
                    s=t+.5;logF=2*math.log(zeta(s,1))
                    if native:
                        pp=p**(-s)
                        logF+=np.log1p(-pp[cp!=1]).sum()-np.log1p(pp[cp==-1]).sum()
                        if px:logF-=math.log(zeta(2*s,1))
                    return t*(math.log(t)-1)+(.5-t)*math.log(2*math.pi/math.sqrt(d))-k*math.log(2*t)+logF-(math.log(t-.5) if mass else 0)
                c=iv.sqrt(iv.pi)/2*(iv.pi**2/6 if px else 1)/L
                def value(l,u,k):
                    y=hull(l,u);F=I([density(u,native,px).a,density(l,native,px).b])
                    val=c*(y/iv.exp(I(1)))**y*F*x**(pt(Q(1,2))-y)/(2*y)**k
                    return val/((y-pt(Q(1,2)))*mu) if mass else val
                k=r['boundary']['bounds'][name][int(mass)][0]
                history=[]
                while k>=0:
                    z=center(lambda t:ffloat(t,k))
                    mid=Q(round(z*2**22),2**22);delta=Q(1,2**14)
                    # The optimizer supplies only the center. Strict bracket and monotone series
                    # bounds certify the global minimum independently, via log convexity.
                    while True:
                        l=mid-delta;u=mid+delta;assert l>Q(1,2)
                        cm=value(mid,mid,k)
                        if min(ends(value(l,l,k))[0],ends(value(u,u,k))[0])>ends(cm)[1]:break
                        delta*=2
                    bound=value(l,u,k)
                    lo=ends(bound)[0];up=ends(cm)[1]
                    history.append([k,str(l),str(u),outer(hull(lo,up))])
                    if lo>=1:break
                    if up>=1:  # Use supporting secants for a much tighter lower bound.
                        fl=value(l,l,k);fu=value(u,u,k)
                        left=cm+(cm-fl);right=cm+(cm-fu)
                        lo=min(ends(left)[0],ends(right)[0]);history[-1][-1]=outer(hull(lo,up))
                        if lo>=1:break
                        raise ArithmeticError('unresolved optimized depth boundary')
                    k-=1
                wins=[z[0] for z in history if z[-1][1]<10**9];assert wins
                data[name].append(dict(k=min(wins),tested=history))
    return data
def mass_debit(r):
    d,h,w=(r[k] for k in ('D','h','w'));x=2*iv.pi/iv.sqrt(I(d));L=2*iv.pi*h/(w*iv.sqrt(I(d)))
    nmax=math.ceil(ends(40/x)[1]);raw,px=compute_r_and_rPX(d,nmax,mobius_upto(nmax));n=np.flatnonzero(px[1:])+1
    weights=Box(np.asarray(px)[n])/sqrtbox(Box(n));mesh=1024;log=logs(32768)[n-1]
    l,u=outer(iv.ln(x),LOGUNIT)
    ix=8*mesh+(log+l)*mesh//LOGUNIT;iy=8*mesh-((-(log+1+u)*mesh)//LOGUNIT)
    tail=2*iv.exp(-(nmax+1)*x)/((1-iv.exp(-x))*((nmax+1)*x-pt(Q(1,2))))
    norm=exactiv(iv.pi**2/6*iv.sqrt(iv.pi*x)/(2*L));z=Box(n)*exactiv(x)
    mass=2*(weights*expneg(-z)/sqrtbox(exactiv(iv.pi)*z)).total()
    vals=[]
    for k,(lb,ub) in enumerate(tables(mesh)[:9]):
        EK=Box(lb[iy],ub[ix])/UNIT
        mass=mass-(2/(2**k))*(weights*EK).total()
        m=norm*(mass+Box(0,exactiv(tail).u))
        a,b=m.ints(10**9);vals.append([max(0,a),b])
    limit=outer(zeta_slope())[0];first=next((i for i,v in enumerate(vals) if v[1]<limit),None)
    return dict(masses=vals,threshold=limit,certified_from=first)
def masked_heads(r):
    # Exact all-prime k-free and mirrored projections on a common Abel prefix.
    N=32768;n=np.arange(N+1,dtype=np.int64);ch=character(-r['D'],n)
    ch[0]=0;out=[]
    for k in (2,3):
        free=np.ones(N+1,bool);free[0]=False
        for p in primes(root(N,k)):free[int(p)**k::int(p)**k]=False
        cl=ch*free;cr=ch*(~free);twist=cl-cr
        assert np.array_equal(2*cl,twist+ch)
        a=np.cumsum(ch);l=np.cumsum(cl);u=np.cumsum(cr)
        assert np.array_equal(l+u,a)
        summed=[0,0];strict=0
        for j in range(1,N+1,128):
            def primitive(y):
                b=y[j:j+128];return int(np.abs(len(b)*np.cumsum(b)-np.arange(1,len(b)+1)*int(b.sum())).max())
            v=primitive(a);s=primitive(l)+primitive(u)
            assert v<=s;strict+=v<s;summed[0]+=v;summed[1]+=s
        out.append(dict(k=k,length=N,prefixes=[int(a[-1]),int(l[-1]),int(u[-1]),int(twist.sum())],
                        primitive_sums=summed,strict_bins=strict))
    return out
def run():
    rows=read(D/'t3.json')['screen']['records']
    return [dict(D=r['D'],continuous=continuous(r),mass=mass_debit(r),full_mask_heads=masked_heads(r)) for r in rows]
if __name__=='__main__':
    import time,resource
    mode=sys.argv[1];assert mode in ('first','replay')
    start=time.time();c=time.process_time();v=enc(run());path=D/'t3_strength.json'
    if mode=='first':path.write_bytes(v)
    else:assert path.read_bytes()==v
    (D/f't3_strength_{mode}.json').write_bytes(enc(dict(sha256=sha(v),cpu=time.process_time()-c,wall=time.time()-start,start=start,end=time.time())))

