"""Portable integer verifier for the three endpoint / scalar ray packets (stdlib only)."""
import json, math, sys
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
S=1<<84;X=10**12;PL=3141592653589793;PU=10**15
def ceil(a,b):return -(-a//b)
def up(n):return math.isqrt(n-1)+1
@lru_cache(4)
def primes(n):
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for p in range(2,math.isqrt(n)+1):
        if a[p]:a[p*p::p]=bytes((n-p*p)//p+1)
    return [i for i,v in enumerate(a) if v]
def fundamental(d):
    a=d if d%4==3 else d//4 if d%4==0 and d//4%4 in (1,2) else 0
    return a>0 and all(a%(p*p) for p in primes(math.isqrt(a)))
def rootmod(n,p):
    n%=p
    if n==0:return 0
    if pow(n,(p-1)//2,p)!=1:return None
    if p%4==3:return pow(n,(p+1)//4,p)
    h=p-1;s=0
    while h%2==0:h//=2;s+=1
    z=2
    while pow(z,(p-1)//2,p)==1:z+=1
    c=pow(z,h,p);y=pow(n,(h+1)//2,p);t=pow(n,h,p)
    while t!=1:
        v=t;i=0
        while v!=1:v=v*v%p;i+=1
        w=pow(c,1<<(s-i-1),p);c=w*w%p;y=y*w%p;t=t*c%p;s=i
    return y
def polynomial_factors(d,lim):
    bo=d%2
    vals=[((bo+2*j)**2+d)//4 for j in range(lim+1)]
    rr=vals.copy();fs=[[] for _ in vals]
    for p in primes(math.isqrt(vals[-1])):
        if p==2:roots=[j for j in (0,1) if ((bo+2*j)**2+d)//4%2==0]
        else:
            z=rootmod(-d,p)
            if z is None:continue
            roots=sorted({((v-bo)*((p+1)//2))%p for v in (z,-z)})
        for i in roots:
            for j in range(i,len(vals),p):
                e=0
                while rr[j]%p==0:e+=1;rr[j]//=p
                assert e
                fs[j].append((p,e))
    for j,m in enumerate(rr):
        if m>1:fs[j].append((m,1))
    return vals,fs
@lru_cache(180)
def classnumber(d):
    bo=d%2;lim=(math.isqrt(d//3)-bo)//2
    vals,fs=polynomial_factors(d,lim);h=0
    for j,(n,factors) in enumerate(zip(vals,fs)):
        b=bo+2*j;divs=[1]
        for p,e in factors:divs+=[v*p**i for v in divs for i in range(1,e+1)]
        for a in divs:
            if b<=a and a*a<=n:h+=1+int(0<b<a and a*a<n)
    return h
@lru_cache(3)
def tables(h,order):
    n=8*h
    def step(j):
        v=Q(j,h*h);f=1-v+v*v/2-v**3/6
        return math.floor(S*f),math.ceil(S*(f+v**4/24))
    dl,du=step(1);al,au=step(2);xl=xu=S;lb=[];ub=[]
    for i in range(n+1):
        lb.append(xl);ub.append(xu);xl,xu=xl*dl//S,ceil(xu*du,S);dl,du=dl*al//S,ceil(du*au,S)
    cl=math.isqrt(4*S*S*PU//(PL+1));cu=up(ceil(4*S*S*PU,PL))
    lo=[0]*(n+1);hi=[0]*n+[1]
    for i in reversed(range(n)):
        lo[i]=lo[i+1]+cl*lb[i+1]//(S*h);hi[i]=hi[i+1]+ceil(cu*ub[i],S*h)
    result=[(lo,hi)]
    for _ in range(order):
        v=[0]*(n+1);w=[0]*n+[1]
        for i in reversed(range(1,n)):
            v[i]=v[i+1]+2*lo[i+1]//(i+1);w[i]=w[i+1]+ceil(2*hi[i],i)
        lo,hi=v,w;result.append((lo,hi))
    return result
def coeff(d,n):
    r=[1]*(n+1)
    for p in primes(n):
        v=(0 if d%2==0 else 1 if -d%8 in (1,7) else -1) if p==2 else pow(-d%p,(p-1)//2,p)
        if v==0:continue
        split=v==1;power=p;e=1
        while power<=n:
            for j in range(power,n+1,power):
                if (j//power)%p:r[j]*=(e+1 if split else int(e%2==0))
            power*=p;e+=1
    return r
def setup(d):
    x=2*PL*X*X//(PU*up(d*X**2));N=ceil(40*X,x);w=6 if d==3 else 4 if d==4 else 2
    return x,N,ceil(2*S*(X+x),2**56*x),1+math.isqrt(math.isqrt((w*S)**4*d//4))
def endpoint(d,h,mesh,terms):
    x,N,tail,mult=setup(d)
    if mesh*mesh*x<X:return None
    grid=tables(mesh,4);debit=[0,0,0]
    for n,weight in terms:
        i=math.isqrt(mesh*mesh*n*x//X)
        for j,k in enumerate((0,2,4)):debit[j]+=ceil(weight*grid[k][1][i],S)
    lower=[(2*h*2**k*S*S-mult*(v+tail))//S for k,v in zip((0,2,4),debit)]
    return dict(D=d,h=h,mesh=mesh,xlo=x,N=N,tail=tail,mult=mult,debit=debit,lower=lower)
def minimal(d):
    h=classnumber(d);x,N,_,_=setup(d)
    terms=[(i,r*up(ceil(S*S,i))) for i,r in enumerate(coeff(d,N)) if i and r]
    for j in range(1,21):
        row=endpoint(d,h,2**j,terms)
        if row and min(row['lower'])>0:return row
    raise ArithmeticError(d)
def all_integer_minima(ids):
    # Scan a common mesh once for all surviving discriminants. At smaller meshes
    # reject an endpoint as soon as its partial upper debit exceeds its budget.
    cases={}
    for d in ids:
        h=classnumber(d);x,N,tail,mult=setup(d)
        terms=[(i,r*up(ceil(S*S,i))) for i,r in enumerate(coeff(d,N)) if i and r]
        limits=[(2*h*2**k*S*S-S)//mult-tail for k in (0,2,4)]
        cases[d]=(h,x,terms,limits)
    result={}
    for mesh in range(2,1<<16):
        active=[d for d in cases if d not in result and mesh*mesh*cases[d][1]>=X]
        if not active:
            if len(result)==len(cases):break
            continue
        end=8*mesh
        def step(j):
            a=Q(j,mesh*mesh)
            return math.ceil(S*(1-a+a*a/2-a**3/6+a**4/24))
        du,au=step(1),step(2);g=S
        e=[]
        for j in range(end):
            e.append(g);g=ceil(g*du,S);du=ceil(du*au,S)
        cu=up(ceil(4*S*S*PU,PL));col=[0]*end+[1]
        for j in reversed(range(end)):col[j]=col[j+1]+ceil(cu*e[j],S*mesh)
        prev=0
        for index,k in enumerate((0,2,4)):
            if not active:break
            while prev<k:
                w=[0]*end+[1]
                for j in reversed(range(1,end)):w[j]=w[j+1]+ceil(2*col[j],j)
                col=w;prev+=1
            passed=[]
            for d in active:
                h,x,terms,limits=cases[d];v=0
                for n,weight in terms:
                    v+=ceil(weight*col[math.isqrt(mesh*mesh*n*x//X)],S)
                    if v>limits[index]:break
                else:passed.append(d)
            active=passed
        for d in active:
            h,x,terms,limits=cases[d];row=endpoint(d,h,mesh,terms)
            assert row and min(row['lower'])>0
            result[d]=row
    assert len(result)==len(ids)
    return result
def ray():
    h=16384
    g=tables(h,6);i=h//256;v=4*g[4][0][i]-g[6][1][i]
    assert v>0
    return dict(x_num=1,x_den=65536,mesh=h,scaled_crossing_lower=v)
def receiver(records):
    mesh=16384;grid=tables(mesh,4);i=mesh//32
    pass2=4*grid[2][0][i]-grid[4][1][i];assert pass2>0
    headers=[];boundary=[]
    for row in records:
        d=row['D'];x=row['xlo'];headers.append(dict(D=d,S=S,X=X,pi_lo=PL,pi_hi=PL+1,base_mesh=row['mesh']))
        if 1024*x<X:
            xup=ceil(2*(PL+1)*X*X,PU*(up(d*X*X)-1))
            j=up(ceil(mesh*mesh*xup,X));k=math.isqrt(mesh*mesh*x//X)
            fail2=grid[4][0][j]-4*grid[2][1][k]
            assert fail2>0
            boundary.append(dict(D=d,F4_minus_4F2_lower=fail2,mesh=mesh,route='order-four'))
    return dict(headers=headers,order2_ray=[1,1024,mesh,pass2],order4_only=boundary,
      integer_fields=['D','S','X','pi_lo','pi_hi','base_mesh'],
      soundness='GRH51a Batch19RectCert.IsSound requires real endpoint bounds, the order-two crossing and character hypotheses')
def check(path):
    z=json.loads(Path(path).read_text());assert (z['scale'],z['x_scale'],z['pi'])==(S,X,[PL,PL+1,PU])
    def atan(p):
        a=sum((Q((-1)**j,(2*j+1)*p**(2*j+1)) for j in range(24)),Q());return a,a+Q(1,49*p**49)
    a,b=atan(5);c,d=atan(239);assert Q(PL,PU)<16*a-4*d<16*b-4*c<Q(PL+1,PU)
    assert z['ray']==ray()
    ids=[r['D'] for r in z['records']];assert ids==sorted(set(ids)) and ids
    assert z['orders']==[0,2,4]
    if z['kind']=='champions':
        import hashlib
        assert hashlib.sha256(','.join(map(str,ids)).encode()).hexdigest()=='cfdf302f043ded937b2fc183bfe545d22b6a00132717e06fe123ffa3812fa47c'
        assert z['grh51a']==receiver(z['records'])
        minima=all_integer_minima(ids)
    else:
        assert (z['kind']=='blocks' and z['blocks']==[[170000000,170000023],[299999984,300000015],[499999976,499999999]]) or (z['kind']=='deep_desert' and z['blocks']==[] and len(ids)==12)
        assert all(set(d for d in range(l,u+1) if fundamental(d))<=set(ids) for l,u in z['blocks'])
        minima={d:minimal(d) for d in ids}
    for row in z['records']:
        d=row['D'];assert fundamental(d) and row==minima[d] and row['xlo']*65536>=X
    return len(ids)
if __name__=='__main__':
    for p in sys.argv[1:]:print(p,check(p))
