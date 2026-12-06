"""Directed critical-strip symbol on the specified grid and the entire closed rectangle."""
from fractions import Fraction as F
from functools import lru_cache
from analysis_tools import iv, rat, ticks, as_iv, S, Z
from spectral import generator, price

UNIT=1<<55
def edge_iv(a,b):
    return iv.mpf([rat(a).a,rat(b).b])

class Transform:
    def __init__(self,d,vector):
        self.h=iv.log(d)/36
        assert len(vector)==15 and vector==vector[::-1]
        self.v=vector

    @lru_cache(maxsize=4096)
    def hyperbolic(self,lo,hi):
        a=edge_iv(lo,hi)*self.h
        values={}
        for m in (F(1,2),1,2,3,4,5,6,7,45):
            angle=a*rat(F(m));p=iv.exp(angle);q=iv.exp(-angle)
            values[m]=((p+q)/2,(p-q)/2)
        return values

    @lru_cache(maxsize=4096)
    def circular(self,lo,hi):
        t=edge_iv(lo,hi)*self.h
        return {m:(iv.cos(t*rat(F(m))),iv.sin(t*rat(F(m)))) for m in (F(1,2),1,2,3,4,5,6,7,45)}

    def evaluate(self,a,b,t,u,derivative=False):
        ha=self.hyperbolic(a,b);ct=self.circular(t,u)
        def ch(j):
            c,s=ct[j];x,y=ha[j];return iv.mpc(x*c,y*s)
        def sh(j):
            c,s=ct[j];x,y=ha[j];return iv.mpc(y*c,x*s)
        z=iv.mpc(edge_iv(a,b),edge_iv(t,u))
        if a==b==0 and t==u==0:
            value=self.h*self.h*sum(self.v)**2/4
            return (value,iv.mpc(0)) if derivative else value
        v=z*(self.h/2)
        ss=sh(F(1,2))/v
        fac=self.h*(z*z-iv.mpf(1)/4)
        lobe=2*ch(45)
        poly=sum((2*self.v[7+j]*ch(j) for j in range(1,8)),iv.mpc(self.v[7]))
        g=fac*ss**4*lobe*poly
        # Symmetry of the real packet gives H(z)=g(z)g(-z)=g(z)^2 identically.
        val=(g*g).real
        if not derivative:return val
        ds=self.h/2*(ch(F(1,2))-ss)/v
        dpoly=sum((2*self.v[7+j]*j*self.h*sh(j) for j in range(1,8)),iv.mpc(0))
        dg=2*self.h*z*ss**4*lobe*poly+fac*(4*ss**3*ds*lobe*poly+ss**4*(90*self.h*sh(45)*poly+lobe*dpoly))
        return val,2*g*dg

def continuum(tf,min_upper,U):
    # The real part is harmonic and nonconstant. Only the right and upper boundary
    # can attain the negative minimum as the left and lower edges are exact squares.
    candidates=[];counts=[0,0]
    def walk(edge,p,q):
        counts[edge]+=1
        coord=lambda x,y:(F(1,2),F(1,2),x,y) if edge==0 else (x,y,F(30),F(30))
        right=tf.evaluate(*coord(q,q));left=tf.evaluate(*coord(p,p));mid=(p+q)/2
        b,der=tf.evaluate(*coord(p,q),derivative=True)
        local=(der.real if edge else -der.imag)
        # First derivative with respect to the displayed 1D axis.
        lower=ticks(b,U)[0]
        if lower>min_upper[0]:return
        if local.a>0 or local.b<0:
            k,val=(p,left) if local.a>0 else (q,right)
            bounds=ticks(val,U);candidates.append((bounds[0],edge,k,k))
            min_upper[0]=min(min_upper[0],bounds[1]);return
        center=tf.evaluate(*coord(mid,mid))
        ci=ticks(center,U)
        min_upper[0]=min(min_upper[0],ci[1])
        radius=rat((q-p)/2)*abs(local)
        lower=max(lower,ticks(center-radius,U)[0])
        if lower>min_upper[0]:return
        # Enclose the continuum minimum to better than one part in 10^8.
        if (min_upper[0]-lower)*10**8<=max(U,abs(min_upper[0])):
            candidates.append((lower,edge,p,q));return
        assert q-p>F(1,1<<45)
        walk(edge,p,mid);walk(edge,mid,q)
    for j in range(600):walk(0,F(j,20),F(j+1,20))
    for j in range(20):walk(1,F(j,40),F(j+1,40))
    feasible=[(e,str(p),str(q)) for l,e,p,q in candidates if l<=min_upper[0]]
    assert feasible
    return {'minimum_ticks':[min(r[0] for r in candidates),min_upper[0]],'possible_boundary_segments':feasible,
            'boundary_subintervals_examined':counts,'axes':['sigma=1; t varies','t=30; sigma_minus_half varies']}

def chart(row,selected,write_grid):
    d=row['D'];v=selected['vector'];tf=Transform(d,v)
    grid=[];zero=[];ranking=[]
    for i in range(21):
        a=F(i,40);first=None
        for j in range(601):
            t=F(j,20);val=tf.evaluate(a,a,t,t)
            r=ticks(val,UNIT)
            if i==0:assert r[0]>=0
            assert r[0]>0 or r[1]<0 or (i==20 and j==0 and r==[0,0]), (i,j,r)
            if r[1]<0 and first is None:first=j
            ranking.append((r[1],r[0],i,j));grid.append((i,j,*r))
        zero.append(first)
    write_grid(d,grid)
    ranking.sort();b1,a1,mi,mj=ranking[0]
    assert all(a>b1 for _,a,_,_ in ranking[1:])
    minimum=[a1,b1]
    j0=next(i for i,vv in enumerate(zero) if vv is not None)
    c=continuum(tf,[b1],UNIT)
    # A triangular set of Fejer coefficients applied to this physical vector;
    # scaling by 8 is common, so both prices are compared in these units.
    tapered=[z*(8-abs(i-7)) for i,z in enumerate(v)]
    theta=F(selected['c']);h=iv.log(d)/36;s=iv.mpf(1)/2-rat(theta)/iv.log(d)
    g=generator(h,s);sump=sum((vv*iv.exp((i-7)*h*s) for i,vv in enumerate(tapered)),Z)
    pair=2*(g*sump)**2
    fw=price(row['W'],tapered);fm=price(row['gram'],tapered)
    fejer=Transform(d,tapered)
    # Re-test the first lobe and, if necessary, the rest of its sigma row.
    coord=None
    for j in range(601):
        value=fejer.evaluate(F(j0,40),F(j0,40),F(j,20),F(j,20))
        if value.b<0:coord=[j0,j,*ticks(value,UNIT)];break
    assert coord is not None
    margin=-as_iv(selected['W_minus_pair'])
    fundamental_time=iv.pi/(90*h)
    assert min(v)>0 and iv.cos(7*iv.pi/90).a>0
    return {'D':d,'c':str(theta),'v':v,
            'simple_zero_time_on_critical_line':ticks(fundamental_time),
            'infimum_sigma_for_continuum_negative_lobes':'1/2','point_count':len(grid),'ticks_denominator':UNIT,
            'first_negative_by_sigma_index':zero,'first_negative_sigma_t':[str(F(1,2)+F(j0,40)),str(F(zero[j0],20))],
            'grid_minimum_sigma_t':[str(F(1,2)+F(mi,40)),str(F(mj,20))],'grid_minimum_ticks':minimum,
            'grid_min_over_crossover':ticks(as_iv(minimum,UNIT)/margin,S),
            'continuum':c,'continuum_min_over_crossover':ticks(as_iv(c['minimum_ticks'],UNIT)/margin,S),
            'fejer_control':{'vector':tapered,'W_minus_P_over_D0':ticks((fw-pair)/fm,S),
                              'first_sampled_lobe_in_same_sigma_row':coord},
            'exponential_control':nonnegative_control(d,s)}

def nonnegative_control(d,s):
    # K(u)=exp(-4|u|), transform 8/(16-z²), Re(transform)>0 on the entire strip.
    # The quadratic gamma price is 2 int exp(-3u/2)(1+exp(-2u))du=40/21.
    cc=iv.log(iv.mpf(d)/iv.pi)-iv.euler+iv.pi/2-3*iv.log(2)
    charge=16/(16-s*s)
    error=rat(F(4,5))
    W=cc+rat(F(40,21))+iv.mpf([-error.b,error.b])
    assert (W-charge).a>0
    return {'kernel':'exp(-4*abs(u))','kernel_at_zero':1,'pair':ticks(charge),
            'arch_integral':'40/21','uniform_prime_sum_abs_upper':'4/5',
            'W':ticks(W),'W_minus_pair':ticks(W-charge)}
