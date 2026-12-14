"""Infinite-type fractional allocation with directed finite Euler approximations."""
from math import isqrt
from functools import lru_cache
from shared import F,P,TAG,down,up,prod,local,rootup,pin,E0,first

GRID=40000
Q=10**9
K=16

class Model:
    def __init__(self,B,direction):
        self.B=B;self.direction=direction;self.scale=GRID
        rows={GRID:1};period=1;C=F(1)
        ceil=direction=='upper'
        for p in P:
            if p>B:break
            C*=F(p*(p-2),(p-1)**2);period*=p
            a={v:(p-1)*m for v,m in rows.items()}
            for v,m in rows.items():
                z=(v*(p-1)+(p-3 if ceil else 0))//(p-2)
                a[z]=a.get(z,0)+m
            rows=a
        zmap={}
        for a,m in rows.items():
            z=(a*C.numerator+(C.denominator-1 if ceil else 0))//C.denominator
            zmap[z]=zmap.get(z,0)+m
        self.period=period;self.cells=len(zmap);self.z=sorted(zmap,reverse=True)
        self.w=[zmap[k] for k in self.z]
        sw=[0];sz=[0]
        for z,m in zip(self.z,self.w):
            sw.append(sw[-1]+m);sz.append(sz[-1]+z*m)
        assert sw[-1]==period
        self.sw=sw;self.sz=sz
        self.tail_lower=1-sum((F(1,(p-1)**2) for p in P if p>B),F(1,40000))
        v=local(B)[0];self.spills={a:(rootup(v+a*a)-a)/2 for a in [F(0),F(1,500),F(1,250),F(3,500),F(1,100)]}
    def solve(self,m,s,t,a,upper=False,capacity=16):
        # Rates below use dyadic-like integer ticks; beneficial rounding is reversed for the feasible upper model.
        if not upper:
            t=up(t,Q);K0=up(capacity*(1+a),Q)
            M=down(m-capacity*self.spills[a],Q);S=up(s,Q)
            if M<=t:return F(0)
            # Every pin tested with positive gain has s*min(Z) >= tau: its poor share is feasible on all atoms.
            assert S*self.z[-1]>=t*GRID
        else:
            t=down(t,Q)
            # Use y=cu*(16 Z)+(1-cu)*tau per type, valid even on the infinite tail.
            # Tail has mean one; uniformly T>=tmin. A mark fraction respecting the weakest T gives a feasible construction.
            K0=capacity*Q;M=up(m,Q);S=down(s,Q)
            if M<=t:return F(0)
            assert S*self.z[-1]*self.tail_lower>=t*GRID
        den=self.period;sw=self.sw;sz=self.sz
        target=GRID*(M-t)*den
        # Unit room s z-t below, and in upper model enforce membership for every unresolved tail by raising the
        # artificial poor allowance to t/tail_min in the local mark limit. This leaves surplus at least s z-t/tail_min on average.
        adj=up(F(t)/self.tail_lower,1) if upper else t
        def room(i):return S*sz[i]-adj*GRID*sw[i]
        n=len(self.z);l=0;r=n
        if room(n)<target:raise ValueError('type supply below required mean')
        while l+1<r:
            mid=(l+r)//2
            if room(mid)>=target:r=mid
            else:l=mid
        self.boundary=self.z[l]
        # Supply-funded occupancy in each full grouped state. Lower model uses direct downward quantization
        # per atom, upper model the opposite. Grid-directed lower type and lower tail make the upper allocation feasible.
        count=0
        if t==0:
            frac=F(S,K0)*sw[l]
        else:
            for z,weight in zip(self.z[:l],self.w[:l]):
                num=weight*(S*z-adj*GRID)*Q;dd=K0*z-t*GRID
                count+=(num+(dd-1 if upper else 0))//dd
            frac=F(count,Q)
        frac+=F(target-room(l),K0*self.z[l]-t*GRID)
        return frac/den

def dual(lo,m,s,t,z0,K=16):
    # Dual of the exact all-type optimization. Curvature and centered Euler errors are evaluated conditionally at each finite type.
    G=GRID;VQ=10**16;Sq=10**8
    T=up(t,Q);S=up(s,Q);M=down(m,Q)
    if M<=T:return F(0)
    k=F(K*z0,G)-F(T,Q)
    if k<=0 or S*z0<T*G or S>=K*Q:return F(0)
    v=local(lo.B)[0];vv=up(v,VQ)
    acc=0;Z2=0
    for z,w in zip(lo.z,lo.w):
        dz=z-z0
        # F(z)=(s*z-t)*(1-k/(K*z-t))_+ on z>z0.
        f=0
        if dz>0:
            den=G*(K*Q*z-T*G)
            f=((S*z-T*G)*K*Q*dz+den-1)//den
        rem=isqrt(VQ*dz*dz+vv*z*z)+1-Sq*abs(dz)
        j=(S*rem+2*G*Sq-1)//(2*G*Sq)
        acc+=w*(f+j);Z2+=w*z*z
    curvature=K*(K-F(S,Q))*F(T,Q)*v*F(Z2,lo.period*G**2)/k**2
    return (F(M-T,Q)-F(acc,lo.period*Q)-curvature)/k

def max_mean(h,l,u,e):
    # Forward arm m1=A-B*d-C/d; reverse arm m2 is increasing on [w,1-w].
    w=2*h
    assert w*(1-e)>=4*e and 1-e*3>0
    A=(1+e)*w*(1-e)/h;B=e*(1+e)/h;C=4*e*w*(1-e)/h
    if l*l*B>=C:
        v=A-B*l-C/l
    elif u*u*B<=C:
        v=A-B*u-C/u
    else:
        scale=10**16;v=A-2*F(isqrt((B*C).numerator*scale**2//(B*C).denominator),scale)
    rev=first(w,u,h,e)/u
    return max(F(0),v,rev)

def optimize_width(hi,h,t,e):
    # Uniform upper on the actual extremal single-pin model, maximizing over ALL positive d. The upper is spatially constant on each grid interval.
    end=1-2*h;start=t*(1+h)/2
    knots={start,end}
    for i in range(1,65):knots.add(start+(end-start)*F(i,64))
    if not t and h==F(1,2000):
        knots.update(F(i,10000) for i in range(400,1001,10))
    ordered=sorted(d for d in knots if start<=d<=end)
    rows=[]
    for l,u in zip(ordered,ordered[1:]):
        m=max_mean(h,l,u,e);s=pin(h,u,e)[1];tau=t*(1+h)/u
        val=hi.solve(m,s,tau,F(0),True)
        rows.append((val,l,u))
    return rows
def widths(h,t):
    last=1-2*h
    if t: return sorted(set([last]+[last*F(i,20) for i in range(10,21)]))
    if h==F(1,6):return [last]+[F(i,100) for i in range(5,66,5)]
    return sorted(set([last]+[F(i,1000) for i in range(20,151,2)]))

def solve_at(lower,h,d,t,E,capacity=16):
    m,s=pin(h,d,E);tau=t*(1+h)/d
    ans,alpha=max((lower.solve(m,s,tau,a,capacity=capacity),a) for a in lower.spills)
    return ans,alpha

def compute(E):
    lower_models={};upper_models={};res=[];univ=[]
    for B in (43,59,73,97):
        lo=Model(B,'upper');hi=Model(B,'lower');lower_models[B]=lo;upper_models[B]=hi
        for h in (F(1,2000),F(1,6)):
            for t in (F(0),F(7,10)):
                vals=[]
                for d in widths(h,t):
                    if t and t*(1+h)/d>=2:continue
                    v,a=solve_at(lo,h,d,t,E);vals.append((v,d,a))
                v,d,a=max(vals)
                if not t and h==F(1,2000):
                    for j in range(max(1,int(d*10000)-25),int(d*10000)+26):
                        di=F(j,10000);w,b=solve_at(lo,h,di,t,E)
                        if w>v:v,d,a=w,di,b
                m,s=pin(h,d,E);tau=t*(1+h)/d
                upper=hi.solve(m,s,tau,F(0),True)
                assert upper>=v
                ref=hi.boundary
                dl,z=max((dual(lo,m,s,tau,ref+off),ref+off) for off in (-40,-10,0,10,40))
                if dl>upper:raise AssertionError('reversed all-type brackets')
                rr={}
                if B==97:
                    widths_proof=optimize_width(hi,h,t,E)
                    possible=[(l,u) for val,l,u in widths_proof if val>=max(v,dl)]
                    assert possible
                    hull=(min(x[0] for x in possible),max(x[1] for x in possible))
                    disc=max(i[0] for i in widths_proof)
                    if h==F(1,6):
                        assert (1-2*h)**2*(1+E)<=8*h*(1-E)
                        # Forward and reversed means increase; supply and poor cap decrease. Endpoint is optimal.
                        assert d==1-2*h
                        hull=(d,d);disc=upper
                    elif t:
                        # On the remaining interval the loss in mean per unit d is < 0.42. At any optimum
                        # at least 79% of the types have zero marks and can absorb more poor mass if d is lowered.
                        assert hull[0]>=F(95,100) and d==1-2*h
                        assert max_mean(h,F(95,100),d,E)<F(163,100)
                        assert E*(1+E)/h<F(42,100)
                        assert lo.tail_lower*prod(F(p*(p-2),(p-1)**2) for p in P if p<=lo.B)>F(65,100)
                        low_mass=1-(F(163,100)-t)/(4*F(13,10)-t*(1+h)/F(95,100))
                        assert low_mass*t*(1+h)>F(42,100)
                        hull=(d,d);disc=upper
                    else:
                        assert hull[0]>=F(5,100) and hull[1]<=F(9,100)
                        # On this interval the forward mean and its first upper-pin supply are active.
                        # The dual call price is between 0 and E[(Z-1.30)_+], because 3|M supplies half the mass.
                        # A directed finite conditional-moment evaluation prices the latter call.
                        z0=13*GRID//10
                        ell=dual(lo,F(2),F(4),F(0),z0)
                        call_hi=(F(2)-16*F(13,10)*ell)/4
                        low2=8*h*(1-E)/(1+E);high2=(8*h*(1-E)+16*h*call_hi)/(1+E)
                        D=10**9;L=F(isqrt((low2*D**2).numerator//(low2*D**2).denominator),D);U=rootup(high2,D)
                        hull=(max(hull[0],L),min(hull[1],U))
                        assert hull[0]<=d<=hull[1]
                    rr=dict(max_all_widths_upper_millionths=up(disc),possible_optimal_width_hull=list(map(str,hull)),
                         width_intervals_tested=len(widths_proof))
                res.append(dict(evidence_class=TAG,B=B,h=str(h),richness=str(t),pin=str(d),alpha=str(a),
                    strict_lower_millionths=max(0,up(v,10**6)-1),exact_computed_certificate=str(v),
                    upper_model_millionths=up(upper),feasible_model_certificate=str(upper),histogram_cells=lo.cells,all_type_dual_strict_lower_millionths=max(0,up(dl)-1),dual_certificate=str(dl),dual_threshold_z_ticks=z,**rr))
        # Extremal benchmark m=2,s=4; applies to represented at every pin width and even to simultaneous upper/lower arm pins.
        # Lower is at exactly the same parameters and certifies proximity to this stronger synthetic benchmark.
        ideal=max(lo.solve(F(2),F(4),F(0),a) for a in lo.spills)
        u=hi.solve(F(2),F(4),F(0),F(0),True)
        ref=hi.boundary
        dl=max(dual(lo,F(2),F(4),F(0),ref+off) for off in (-40,-10,0,10,40))
        # 3|M carries exactly one half of all pair supply at cost 1/12. Improve by transferring a full high-type cell.
        phigh=F(2,3*5*7*11*13*17)
        ratio=prod(F(p-1,p-2) for p in (5,7,11,13,17))/2
        plow=F(1,3)*prod(F(p-1,p) for p in (5,7,11,13,17))
        assert ratio>1 and phigh*ratio<plow
        u=min(u,F(1,12)-phigh*(ratio-1)/4)
        assert max(ideal,dl)<=u
        univ.append(dict(evidence_class=TAG,B=B,lower_millionths=down(ideal),upper_millionths=up(u),
            lower_exact=str(ideal),upper_exact=str(u),infinite_dual_lower_millionths=down(dl),dual_exact=str(dl)))
    # Fixed-pin sensitivity, including the hypothetical perfect prime prefix and a separate cap-constant experiment.
    pref=[]
    for rr in [r for r in res if r['B']==97]:
        h=F(rr['h']);d=F(rr['pin']);t=F(rr['richness'])
        for er,cap in ((E0,16),(E,16),(F(0),16),(E,15)):
            v,a=solve_at(lower_models[97],h,d,t,er,cap)
            m,s=pin(h,d,er);tau=t*(1+h)/d;upmod=upper_models[97]
            upmod.solve(m,s,tau,F(0),True,capacity=cap)
            dl=dual(lower_models[97],m,s,tau,upmod.boundary,K=cap)
            pref.append(dict(evidence_class=TAG,all_type_lower_millionths=max(0,up(dl)-1),scenario='hypothetical' if (not er or cap!=16) else 'proved_inputs',
                h=str(h),pin=str(d),richness=str(t),error=str(er),capacity=cap,strict_lower_millionths=max(0,up(v,10**6)-1)))
    return res,univ,pref
