from core17 import *
from balls16 import *
from probe_grh45_complete_primeex_iterated_tower_and_collar import compute_r_and_rPX,mobius_upto
from tower16 import SCALE,WEIGHT,kernel_table,offset
from collections import Counter

@lru_cache(None)
def tables(h):
    rows=list(kernel_table(h))
    for k in range(6,9):
        r=rows[-1]
        rows.append(np.column_stack((np.r_[np.cumsum(r[1:,0][::-1])[::-1]//h,0],
                 np.r_[1+(np.cumsum(r[:-1,1][::-1])[::-1]+h-1)//h,1])))
    return rows

def zpoint(q):
    # Directed input bracketing is necessary for non-dyadic q since zeta decreases.
    def side(mode,inp):
        with gp.context(precision=160,round=inp):s=gp.mpfr(q.numerator)/q.denominator
        with gp.context(precision=160,round=mode):
            n,d=gp.zeta(s).as_integer_ratio()
            return Q(int(n),int(d))
    return hull(side(gp.RoundDown,gp.RoundUp),side(gp.RoundUp,gp.RoundDown))
zpoint=lru_cache(None)(zpoint)
def invz(q):return I(0) if q==1 else 1/zpoint(q)
def optimize_depth(x,L,c):
    # Convexity in delta. Strict interior improvement excludes both external tails.
    def logb(q,k):
        Z=zpoint(q+Q(1,2));y=pt(q)
        return iv.ln(c/L)+y*(iv.ln(y)-1)+2*iv.ln(Z)+(pt(Q(1,2))-y)*iv.ln(x)-k*iv.ln(2*y)
    out=[]
    for k in range(32):
        l=Q(513,1024);u=Q(16);center=Q(2)
        assert ends(logb(center,k))[1]<min(ends(logb(l,k))[0],ends(logb(u,k))[0])
        for _ in range(34):
            a=(2*l+u)/3;b=(l+2*u)/3
            v,w=logb(a,k),logb(b,k)
            if ends(v)[1]<ends(w)[0]:u=b
            elif ends(w)[1]<ends(v)[0]:l=a
            else:break
        y=hull(l,u)
        bound=iv.ln(c/L)+y*(iv.ln(y)-1)+2*iv.ln(I([zpoint(u+Q(1,2)).a,zpoint(l+Q(1,2)).b]))+(pt(Q(1,2))-y)*iv.ln(x)-k*iv.ln(2*y)
        a,b=outer(bound);out.append([k,*outer(y),a,b])
        if b<0:
            assert all(v[-2]>=0 for v in out[:-1])
            return out
    raise ValueError('optimum search bracket insufficient')
@lru_cache(None)
def weight(h,b0,b1):
    def col(beta,side):
        dt=iv.exp(-pt(beta)/h);v=I(1);arr=[]
        for _ in range(8*h):
            arr.append(outer(v,SCALE)[side]);v*=dt
        return arr
    lo=outer(1-iv.exp(-pt(b0)/h),SCALE)[0];hi=outer(1-iv.exp(-pt(b1)/h),SCALE)[1]
    return (np.array(col(b1,0),object)*lo,np.array(col(b0,1),object)*hi)
def pack(v):return [int(z) for z in outer(v)]
def channel(d,hnum,h,raw):
    x=2*iv.pi/iv.sqrt(I(d));L=iv.pi*hnum/iv.sqrt(I(d));c=iv.sqrt(iv.pi)/2*(1 if raw else iv.pi**2/6)
    T=8*h;nmax=math.ceil(ends(40/x)[1]);rr,px=compute_r_and_rPX(d,nmax,mobius_upto(nmax))
    coeff=rr if raw else px
    s=iv.ln(x)*h
    sel=[]
    for n,val in enumerate(coeff[1:],1):
        if val:
            pos=s+iv.ln(I(n))*h; floor=math.floor(ends(pos)[0]);assert floor==math.floor(ends(pos)[1])
            sel.append((floor,*outer(I(val)/iv.sqrt(I(n)),WEIGHT)))
    idx=np.arange(T);exp0=[iv.exp(pt(Q(i,2*h))) for i in range(T+1)]
    size=np.array([outer(c*iv.sqrt(x)*a/L,SCALE) for a in exp0],dtype=object)
    rtail=2*iv.exp(-(nmax+1)*x)/(1-iv.exp(-x))
    mats=[];data=[];lead=2*hnum*(1 if raw else 6/iv.pi**2)
    for k,tab in enumerate(tables(h)):
        lo=np.zeros(T,np.int64);hi=lo.copy();at0=0;mx=0
        for j,l,u in sel:
            ind=np.minimum(idx+j+8*h,16*h)
            hi+=u*tab[ind,1];lo+=l*tab[np.minimum(ind+2,16*h),0]
            at0+=l*int(tab[min(j+1+8*h,16*h),0]);mx+=u*int(tab[ind[0],1])
        assert mx<2**63
        den=WEIGHT*SCALE*2**k
        # B=T_k/L1. Quantize outward in units 1/SCALE.
        low=np.asarray(lo.astype(object)*size[:-1,0]//den,dtype=object)
        hi_mass=hi.astype(object)+math.ceil(ends(rtail)[1]*SCALE*WEIGHT)
        high=-((-hi_mass*size[1:,1])//den)
        X=x*iv.exp(I(8));tail=outer(c/L*2*iv.sqrt(X)*iv.exp(-X)/((1-iv.exp(-X))*(2*X)**k))[1]
        sup=max(max(high),tail);sup_lo=max(low)
        M0=hull(1-Q(int((-(-hi_mass[0]*size[0,1]//den))),SCALE),1-Q(int(at0*size[0,0]//den),SCALE))*lead*(2**k)
        data.append(dict(k=k,at_one=pack(M0),uniform_margin= [int(SCALE-sup),int(SCALE-sup_lo)]))
        mats.append((low,high,tail))
    return dict(orders=data,optimized=optimize_depth(x,L,c)),mats

def normint(mat,h,b0,b1):
    lo,hi,tail=mat;wl,wu=weight(h,b0,b1)
    lb=Q(int(lo@wl),SCALE**3);ub=Q(int(hi@wu),SCALE**3)+Q(tail,SCALE)
    return hull(1-ub,1-lb)
@lru_cache(None)
def zeta_slope():
    mean=sum((iv.ln(I(n))/n**2 for n in range(2,1025)),I(0))/(iv.pi**2/6)
    return 2*(1-iv.exp(-mean))

def core_mass(mat):
    # Integrated normalized debit on the mesh 0 <= t <= 8.
    lo,hi,unused=mat
    return hull(Q(int(sum(lo)),len(lo)//8*SCALE),Q(int(sum(hi)),len(hi)//8*SCALE))

def make(d,hnum,grid):
    raw,rdata=channel(d,hnum,grid,True);px,pdata=channel(d,hnum,grid,False)
    gate=lambda K: raw['orders'][0]['at_one'][0]>0 and all(raw['orders'][2*j]['at_one'][0]>=0 for j in range(K+1)) and raw['orders'][2*K+1]['uniform_margin'][0]>=0
    gates=[K for K in range(4) if gate(K)]
    collar=[]
    def trial(a,b,k):
        beta0=1-b;beta1=1-a
        v=normint(pdata[k],grid,beta0,beta1);u=normint(rdata[k],grid,beta0,beta1)
        if ends(v)[0]<=0<=ends(v)[1]:
            return dict(px=pack(v),ordinary=pack(u),signed=None,absolute_over_signed_PX=None)
        rec=iv.pi**2/6*I([invz(2*a).a,invz(2*b).b])*u/v-1
        # absolute numerator, signed denominator as requested.
        return dict(px=pack(v),ordinary=pack(u),signed=pack(rec),absolute_over_signed_PX=pack(abs(rec)*(1 if ends(v)[0]>0 else -1)))
    for k in range(9):
        cells=[]
        def add(a,b,depth):
            res=trial(a,b,k)
            if depth and res['signed'] is None:
                mid=(a+b)/2;add(a,mid,depth-1);add(mid,b,depth-1)
            else: cells.append([str(a),str(b),res])
        for j in range(16):add(Q(16+j,32),Q(17+j,32),2)
        pts={str(s):trial(s,s,k) for s in (Q(5,8),Q(3,4),Q(7,8))}
        # On t>=8 use the sharper exponential bound anchored at X. For X>=1,
        # sqrt(x) exp(-x) <= sqrt(X) exp(-X) exp(-(t-8)/2).
        X=2*iv.pi/iv.sqrt(I(d))*iv.exp(I(8));assert ends(X)[0]>=1
        m=core_mass(pdata[k])+I([0,pt(Q(2*pdata[k][2],SCALE)).b])
        collar.append(dict(k=k,cells=cells,points=pts,integrated_PX_debit=pack(m),
                     slope_lower=pack(zeta_slope())[0],whole_open_strip_negative=bool(ends(m)[1]<ends(zeta_slope())[0])))
    return dict(D=d,h=hnum,grid=grid,ordinary=raw,PX=px,gate_K=gates,collar=collar)

def run():
    old=old16('t3')['tower']['cases'];selected={r['D']:r for r in old if r['D'] not in (3,4)}
    out=[]
    for d,r in selected.items():
        v=make(d,r['h'],128)
        for key in ('ordinary','PX'):
            rec=v[key]['orders']
            for z in rec:
                if z['uniform_margin'][0]>0:assert z['at_one'][1]>0
        for k,a in enumerate(r['orders']):
            b=v['PX']['orders'][k]['uniform_margin']
            assert not (a['uniform_sign']==1 and b[1]<0 or a['uniform_sign']==-1 and b[0]>0)
        # The single n=1 term gives an independent strict dip test (RH-GUARD-27).
        y=pt(Q(1,2));j=math.floor(ends(iv.ln(y*y)*128)[0]);L=iv.pi*r['h']/iv.sqrt(I(d))
        dip=[]
        for k,tab in enumerate(tables(128)):
            Ek=hull(Q(int(tab[j+1+1024,0]),SCALE),Q(int(tab[j+1024,1]),SCALE))
            crit=iv.pi**2/6*iv.sqrt(iv.pi)/2*y*Ek/2**k
            dip.append(dict(k=k,threshold=outer(crit),guaranteed=bool(ends(L)[1]<ends(crit)[0] and ends(2*iv.pi/iv.sqrt(I(d))/y**2)[1]<1)))
            if dip[-1]['guaranteed']:assert v['PX']['orders'][k]['uniform_margin'][0]<0
        v['single_term_dip']=dip
        if d==163:
            for oldcell,newcell in zip(old16('t3')['tower']['collars'],v['collar']):
                it=oldcell['actual'];ct=oldcell['collar']
                if it[0]>0:
                    ref=hull(Q(ct[0],SCALE),Q(ct[1],SCALE))/hull(Q(it[0],SCALE),Q(it[1],SCALE))
                    a,b=newcell['points']['3/4']['signed']
                    assert ends(ref)[0]<=Q(b,SCALE) and Q(a,SCALE)<=ends(ref)[1]
        out.append(v)
    return out
