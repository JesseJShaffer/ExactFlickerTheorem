"""Optimized coefficient-majorants and endpoint certificates in the GRH48a normalization."""
from core18 import *
from balls16 import *
from tower17 import zpoint,zeta_slope
from probe_grh45_complete_primeex_iterated_tower_and_collar import compute_r_and_rPX,mobius_upto

UNIT=10**10
LOGUNIT=2**40
DELTAS=tuple(Q(v,4) for v in (3,4,5,6,7,8,9,10,12))
@lru_cache(None)
def logs(limit):
    out=[]
    for mode in (gp.RoundDown,gp.RoundUp):
        with gp.context(precision=100,round=mode):
            out.append(np.fromiter((int(gp.floor(gp.log(n)*LOGUNIT)) for n in range(1,limit+1)),np.int64,limit))
    assert np.array_equal(*out)
    return out[0]
@lru_cache(None)
def tables(mesh):
    j=np.arange(-8*mesh,8*mesh+1)
    def base(i,upper):
        with gp.context(precision=100,round=gp.RoundDown if upper else gp.RoundUp):
            arg=gp.exp(gp.mpfr(int(i))/(2*mesh))
        with gp.context(precision=100,round=gp.RoundUp if upper else gp.RoundDown):
            val=gp.erfc(arg)*UNIT
            return int(gp.ceil(val) if upper else gp.floor(val))
    lb=np.array([base(i,False) for i in j],np.int64);ub=np.array([base(i,True) for i in j],np.int64)
    out=[(lb,ub)]
    for k in range(1,18):
        assert int(ub.max())*len(ub)<2**63
        lb=np.r_[np.cumsum(lb[1:][::-1])[::-1]//mesh,0]
        ub=np.r_[1+(np.cumsum(ub[:-1][::-1])[::-1]+mesh-1)//mesh,1]
        out.append((lb,ub))
    return out

@lru_cache(None)
def powers(delta,p):
    return iv.exp(-pt(delta+Q(1,2))*iv.ln(I(p)))

def envelope(d,h,w,P,chi,pr):
    x=2*iv.pi/iv.sqrt(I(d));L=2*iv.pi*h/(w*iv.sqrt(I(d)));ref=zeta_slope()
    const=iv.sqrt(iv.pi)/2;Z=iv.pi**2/6
    bounds={s:[] for s in ('cl_o','cl_px','desert_o','desert_px','native_o','native_px')}
    families={}
    for delta in DELTAS:
        y=pt(delta);s=delta+Q(1,2);tau=zpoint(s)**2
        dt=iv.exp(y*(iv.ln(y)-1)+(pt(Q(1,2))-y)*iv.ln(x))*const/L
        terms={'cl_o':tau,'cl_px':tau}
        local=tau
        for p,c in zip(pr,chi):
            if c!=1:
                a=powers(delta,int(p))
                local*=(1-a)/(1+a) if c==-1 else (1-a)
        # All non-inert, split and ramified factors retained on the known prefix.
        terms['native_o']=local;terms['native_px']=local/zpoint(2*s)
        # For a wholly inert prefix, n<P ordinary mass at squares, PX only at n=1.
        if delta>1:
            tail=zpoint(Q(3,2))**2*iv.exp(-pt(delta-1)*iv.ln(I(P)))
            sq=sum((iv.exp(-pt(2*s)*iv.ln(I(i))) for i in range(1,math.isqrt(P-1)+1)),I(0))
            terms.update(desert_o=sq+tail,desert_px=1+tail)
        for name,f in terms.items():
            a=dt*f*(Z if name.endswith('px') else 1)
            bounds[name].append([str(delta),a])
        if delta==2:
            b=dt*Z*(1+I(9)/P)
            families['GRH47a_4k']=b
            families['classical_4k']=dt*Z*9
        if delta in (1,2):families['GRH48a_'+str(delta)]=dt*9
    def thresholds(entries):
        out=[]
        for which in (0,1):
            for k in range(40):
                v=min(((a/(2*pt(Q(y)))**k/(1 if not which else (pt(Q(y))-pt(Q(1,2)))*ref),y) for y,a in entries),key=lambda z:ends(z[0])[1])
                if ends(v[0])[1]<1:
                    out.append([k,v[1],outer(v[0])]);break
            else:raise AssertionError('increase depth search')
        return out
    choices={k:thresholds(v) for k,v in bounds.items()}
    leanK=next(K for K in range(16) if any(ends(families['GRH48a_'+str(t)]/(2*t)**(2*K+1))[1]<1 for t in (1,2)))
    return dict(bounds=choices,GRH47a=thresholds([('2',families['GRH47a_4k'])]),classical_9=thresholds([('2',families['classical_4k'])]),K=leanK)

def endpoints(row,mesh=1024):
    d,h,w,P=(row[v] for v in ('D','h','w','P'))
    from screen18 import character
    pr=primes(251);out=envelope(d,h,w,P,character(-d,pr.astype(np.int64)),pr)
    x=2*iv.pi/iv.sqrt(I(d));L=2*iv.pi*h/(w*iv.sqrt(I(d)))
    lim=math.ceil(ends(48/x)[1]);raw,px=compute_r_and_rPX(d,lim,mobius_upto(lim));assert max(raw)>=0 and min(raw)>=0
    log=logs(32768)[:lim];assert len(log)==lim
    sx=outer(iv.ln(x),LOGUNIT)
    left=(log+sx[0])*mesh//LOGUNIT+8*mesh;right=-((-(log+1+sx[1])*mesh)//LOGUNIT)+8*mesh
    assert min(left)>=0 and max(right)<16*mesh
    factor=iv.sqrt(iv.pi*x)/2/L
    tail=2*iv.exp(-(lim+1)*x)/(1-iv.exp(-x));orders=[]
    ns=np.flatnonzero(raw[1:])+1
    weights=[(int(i),math.isqrt(UNIT**2//int(i)),raw[int(i)]) for i in ns]
    for k in sorted(set([0,2]+list(range(0,2*out['K']+1,2)))):
        lb,ub=tables(mesh)[k]
        bot=sum(c*a*int(lb[left_i]) for i,a,c in weights for left_i in [right[i-1]])
        top=sum(c*(a+1)*int(ub[left[i-1]]) for i,a,c in weights)
        mass=hull(Q(bot,UNIT**2),Q(top,UNIT**2))+I([0,tail.b])
        M=2*h*2**k*(1-factor*mass/2**k)
        if k==0 and ends(M)[0]<=0<=ends(M)[1]:
            exact=sum((I(c)/iv.sqrt(I(i))*erfc_iv(iv.sqrt(i*x)) for i,a,c in weights),I(0))
            M=2*h*(1-factor*(exact+I([0,tail.b])))
        orders.append([k,outer(M),outer(M/(2*h*2**k))])
    if any(lo<=0<=hi for k,(lo,hi),v in orders) and mesh<4096:return endpoints(row,mesh*2)
    return dict(**out,mesh=mesh,L1=outer(L),endpoints=orders,gate=all(lo>0 if k==0 else lo>=0 for k,(lo,hi),v in orders))

