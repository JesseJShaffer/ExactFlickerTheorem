"""Integer endpoint certificates. The verifier rebuilds the Gaussian and two suffix integrals by rational rectangles."""
from common19 import *
from functools import lru_cache
S=1<<84;H=16384;XUNIT=10**12
PILO=3141592653589793;PIHI=PILO+1;PU=10**15
def ceil(a,b):return -((-a)//b)
def ceilroot(a):return math.isqrt(a-1)+1
def prove_pi():
    def atan(u):
        t=sum((Q((-1)**j,(2*j+1)*u**(2*j+1)) for j in range(24)),Q(0))
        return t,t+Q(1,49*u**49)
    a,b=atan(5);c,d=atan(239)
    assert Q(PILO,PU)<16*a-4*d<=16*b-4*c<Q(PIHI,PU)
@lru_cache(3)
def grids(h):
    prove_pi()
    # Array element i encloses F_k((i/h)^2) in units of 1/S. Tail at z=8 < 1/S for all k.
    end=8*h
    def exponential(j):
        t=Q(j,h*h);v=1-t+t*t/2-t**3/6
        return math.floor(S*v),math.ceil(S*(v+t**4/24))
    dl,du=exponential(1);al,au=exponential(2)
    el=eu=S;ls=[];us=[]
    for i in range(end):
        ls.append(el);us.append(eu)
        el=el*dl//S;eu=ceil(eu*du,S)
        dl=dl*al//S;du=ceil(du*au,S)
    ls.append(el);us.append(eu)
    # 2/sqrt(pi), independently enclosed by integer square roots.
    c0=math.isqrt(4*S*S*PU//PIHI);c1=ceilroot(ceil(4*S*S*PU,PILO))
    lo=[0]*(end+1);hi=[0]*(end+1);hi[-1]=1
    for i in range(end-1,-1,-1):
        lo[i]=lo[i+1]+ls[i+1]*c0//(S*h)
        hi[i]=hi[i+1]+ceil(us[i]*c1,S*h)
    arr=[(lo,hi)]
    for k in range(1,5):
        l=[0]*(end+1);u=[0]*(end+1);u[-1]=1
        for i in range(end-1,0,-1):
            l[i]=l[i+1]+2*lo[i+1]//(i+1);u[i]=u[i+1]+ceil(2*hi[i],i)
        arr.append((l,u));lo,hi=l,u
    return arr
def coefficients(d,N):
    # Exact Kronecker symbol at prime sources, multiplicative ordinary coefficient.
    import gmpy2
    r=[1]*(N+1)
    for p0 in primes(N):
        p=int(p0);ch=int(gmpy2.kronecker(-d,p))
        if ch==0:continue
        power=p;e=1
        while power<=N:
            if ch==1:
                for i in range(power,N+1,power):
                    if (i//power)%p:r[i]*=e+1
            elif e%2:
                for i in range(power,N+1,power):
                    if (i//power)%p:r[i]=0
            power*=p;e+=1
    return r
@lru_cache(32)
def sources(N):return tuple(map(int,primes(N)))
def record(d,h,mesh=H):
    w=6 if d==3 else (4 if d==4 else 2)
    sd=ceilroot(d*XUNIT**2)
    x=2*PILO*XUNIT**2//(PU*sd)
    N=ceil(40*XUNIT,x);r=coefficients(d,N);t=grids(mesh)
    # r(n)/sqrt(n) <= 2. At Nx>=40 the geometric tail <= 2*2^-56*(1+1/x).
    tail=ceil(2*S*(XUNIT+x),2**56*x)
    deb=[0,0];lower=[0,0];xup=ceil(2*PIHI*XUNIT**2,PU*(sd-1))
    for n in range(1,N+1):
        if not r[n]:continue
        i=math.isqrt(mesh*mesh*n*x//XUNIT)
        j=ceilroot(ceil(mesh*mesh*n*xup,XUNIT))
        u=ceilroot(ceil(S*S,n));l=math.isqrt(S*S//n)
        for pos,k in enumerate((0,2)):
            deb[pos]+=ceil(r[n]*u*t[k][1][i],S)
            lower[pos]+=r[n]*l*t[k][0][j]//S
    # Lower/upper bound for the factor w * D^(1/4) / sqrt(2), obtained by fourth powers.
    coefflo=math.isqrt(math.isqrt((w*S)**4*d//4))
    coeffhi=coefflo+1
    margin=[(2*h*(2**k)*S*S-coeffhi*(z+tail))//S for k,z in zip((0,2),deb)]
    top=[ceil(2*h*(2**k)*S*S-coefflo*z,S) for k,z in zip((0,2),lower)]
    # Fixed delta=1 continuum depth. e>8/3, pi>3, sqrt(2)>7/5.
    K=0;a=ceilroot(math.isqrt(d**3*XUNIT**4)+1)
    while 9*w*a*15>=4*8*3*7*h*XUNIT*(2**(2*K+1)):K+=1
    assert x*1024>=XUNIT
    return [d,h,w,x,N,*deb,tail,coeffhi,K,*margin,*top,mesh]
def exact_fallback(d,h):
    row=record(d,h)
    for mesh in (2*H,4*H):
        if all(not (a<=0<=b) for a,b in zip(row[10:12],row[12:14])):break
        row=record(d,h,mesh)
    return dict(endpoints=[[k,[a*10**9//S,ceil(b*10**9,S)],None] for k,a,b in zip((0,2),row[10:12],row[12:14])])
def enumerate_cases():
    import gmpy2
    # Fundamental condition and reduced positive forms, with one representative per boundary.
    ds=[d for d in range(3,10001) if (d%4==3 or d%4==0 and d//4%4 in (1,2)) and all((d if d%4 else d//4)%(p*p) for p in range(2,math.isqrt(d if d%4 else d//4)+1))]
    hs=[0]*10001
    for a in range(1,math.isqrt(10000//3)+1):
        for b in range(a+1):
            for c in range(a,(10000+b*b)//(4*a)+1):
                hs[4*a*c-b*b]+=1 if not b or b==a or a==c else 2
    out={d:hs[d] for d in ds}
    for z in upstream('t3')['screen']['records']:
        if z['D'] in out:assert out[z['D']]==z['h']
        out[z['D']]=z['h']
    return out
def run():
    arr=grids(H);i=H//32
    clear=4*arr[2][0][i]-arr[4][1][i]
    assert clear>0
    records=[]
    for d,h in sorted(enumerate_cases().items()):
        z=record(d,h)
        if min(z[10:12])<=0:z=record(d,h,2*H)
        assert min(z[10:12])>0
        records.append(z)
    return dict(format='GRH48a.evenEndpoints.v1',receiver=dict(GRH50a='scalarKernelF_pointToRay_step_and_allEvenOrder_siegel_weld, third conjunct',GRH48a='universal_siegel_zero_finite_point_reduction_all_D',scalar_input='x_lower / x_scale >= ray numerator/denominator; use the certified crossing and the ray implication',endpoints='M0_lower/scale > 0 and M2_lower/scale >= 0',character='primitive odd quadratic Kronecker character for the fundamental discriminant -D; real lift, root number +1 and class-number formula required'),scale=S,x_scale=XUNIT,base_mesh=H,champions=[r['D'] for r in upstream('t3')['screen']['records']],coverage=10000,pi=[PILO,PIHI,PU],ray=[1,1024,clear],recipe=dict(gaussian='unit S; z_i=i/H. At 8 the upper bound is 1 unit at each order. Enclose exp(-t), t=1/H^2 or 2/H^2 by alternating degrees 3 and 4; use the linear first-difference and quadratic Gaussian recurrence. Divide products with floor/ceiling after every step.',F0='left/right Gaussian rectangles, weight 2/sqrt(pi); use pi bracket with Machin atan series 24 terms',suffix='left/right log rectangles from H*8 down to i=1: upper increment ceil(2*upper_previous[i]/i), lower floor(2*lower_previous[i+1]/(i+1))',debit='ordinary r at split/inert/ramified powers is e+1, even indicator, 1. Enclose inverse sqrt(n) by integer roots, use lower x and floor physical square-root index for the upper sum; see fields',tail='Nx>=40; tail=ceil(2*S*(1+1/xlo)/2^56)',margin='2*h*2^k - (w*D^(1/4)/sqrt(2))*(debit+tail); v=1; k=0,2',ray='F4(1/1024)<4 F2(1/1024) by the same rectangles plus positive suffix and decreasing ratio',depth='GRH48a delta=1. Use e>8/3, pi>3 and sqrt(2)>7/5 for 9*w*D^(3/4)/(4*e*pi*sqrt(2)*h)<2^(2*K+1).'),columns=['D','h','w','x_lower','N','debit0_upper','debit2_upper','tail_upper','multiplier_upper','K','M0_lower','M2_lower','M0_upper','M2_upper','mesh'],records=records)
if __name__=='__main__':run_mode('t3_lean_cert',run)

