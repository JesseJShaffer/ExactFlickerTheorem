"""Verify a Batch 19 integer certificate in an otherwise empty directory, using Python's standard library."""
import json,math,sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

def ceiling(n,d):return -(-n//d)
def uproot(n):return math.isqrt(n-1)+1

def check(file):
    z=json.loads(Path(file).read_text())
    S=z['scale'];X=z['x_scale'];pi0,pi1,pu=z['pi']
    assert (S,X,z['base_mesh'],z['coverage'])==(1<<84,10**12,16384,10000)
    def atan(p):
        lower=sum((Fraction((-1)**j,(2*j+1)*p**(2*j+1)) for j in range(24)),Fraction())
        return lower,lower+Fraction(1,49*p**49)
    a,b=atan(5);c,d=atan(239)
    assert Fraction(pi0,pu)<16*a-4*d<=16*b-4*c<Fraction(pi1,pu)
    @lru_cache(None)
    def tables(h):
        n=8*h
        def step(j):
            v=Fraction(j,h*h);f=1-v+v*v/2-v**3/6
            return math.floor(S*f),math.ceil(S*(f+v**4/24))
        dl,du=step(1);al,au=step(2);xl=xu=S;lb=[];ub=[]
        for i in range(n+1):
            lb.append(xl);ub.append(xu)
            xl,xu=xl*dl//S,ceiling(xu*du,S)
            dl,du=dl*al//S,ceiling(du*au,S)
        cl=math.isqrt(4*S*S*pu//pi1);cu=uproot(ceiling(4*S*S*pu,pi0))
        lo=[0]*(n+1);hi=[0]*n+[1]
        for i in reversed(range(n)):
            lo[i]=lo[i+1]+cl*lb[i+1]//(S*h);hi[i]=hi[i+1]+ceiling(cu*ub[i],S*h)
        result=[(lo,hi)]
        for _ in range(4):
            v=[0]*(n+1);w=[0]*n+[1]
            for i in reversed(range(1,n)):
                v[i]=v[i+1]+2*lo[i+1]//(i+1);w[i]=w[i+1]+ceiling(2*hi[i],i)
            lo,hi=v,w;result.append((lo,hi))
        return result
    def fundamental(d):
        a=d if d%4==3 else d//4 if d%4==0 and d//4%4 in (1,2) else 0
        return a>0 and all(a%(i*i) for i in range(2,math.isqrt(a)+1))
    def class_number(d):
        count=0
        for a in range(1,math.isqrt(d//3)+1):
            for b in range(d%2,a+1,2):
                n=d+b*b
                if n%(4*a)==0 and n>=4*a*a:count+=1+int(0<b<a and n>4*a*a)
        return count
    ids=[r[0] for r in z['records']]
    assert ids==sorted(set(z['champions'])|{d for d in range(3,z['coverage']+1) if fundamental(d)})
    assert len(set(z['champions']))==70 and len(ids)==3112
    base=z['base_mesh'];arr=tables(base)
    assert z['ray']==[1,1024,4*arr[2][0][base//32]-arr[4][1][base//32]] and z['ray'][2]>0
    Nmax=max(r[4] for r in z['records']);spf=list(range(Nmax+1))
    for p in range(2,math.isqrt(Nmax)+1):
        if spf[p]==p:
            for n in range(p*p,Nmax+1,p):
                if spf[n]==n:spf[n]=p
    for row in z['records']:
        d,h,w,x,N,b0,b2,tail,coef,K,lo0,lo2,hi0,hi2,mesh=row
        assert all(type(j)==int for j in row) and fundamental(d) and h==class_number(d)
        assert w==(6 if d==3 else 4 if d==4 else 2)
        sd=uproot(d*X*X);assert x==2*pi0*X**2//(pu*sd) and 1024*x>=X
        xup=ceiling(2*pi1*X**2,pu*(sd-1));assert N==ceiling(40*X,x)
        assert tail==ceiling(2*S*(X+x),2**56*x)
        assert (coef-1)**4<=((w*S)**4*d)//4<coef**4
        assert (4*8*3*7*h*X*2**(2*K+1))**4>(9*15*w*X)**4*d**3
        rr=[1]*(N+1);depth=[0]*(N+1);rest=[1]*(N+1);ch={};up=[0,0];low=[0,0];arr=tables(mesh)
        for n in range(1,N+1):
            if n>1:
                p=spf[n];v=n//p
                if p not in ch:
                    v0=pow(-d%p,(p-1)//2,p) if p!=2 else (0 if d%2==0 else 1 if (-d)%8 in (1,7) else -1)
                    ch[p]=(-1 if p!=2 and v0==p-1 else v0)
                depth[n],rest[n]=(depth[v]+1,rest[v]) if v>1 and spf[v]==p else (1,v)
                e=depth[n];rr[n]=rr[rest[n]]*(1+e if ch[p]==1 else 1 if ch[p]==0 else int(e%2==0))
            if rr[n]:
                i=math.isqrt(mesh**2*n*x//X);j=uproot(ceiling(mesh**2*n*xup,X))
                for index,k in enumerate((0,2)):
                    up[index]+=ceiling(rr[n]*uproot(ceiling(S*S,n))*arr[k][1][i],S)
                    low[index]+=rr[n]*math.isqrt(S*S//n)*arr[k][0][j]//S
        assert up==[b0,b2]
        for k,t,l,e,f in zip((0,2),up,low,(lo0,lo2),(hi0,hi2)):
            assert 0<e==(2*h*2**k*S**2-coef*(t+tail))//S
            assert f==ceiling(2*h*2**k*S**2-(coef-1)*l,S)
    return len(ids)
if __name__=='__main__':
    assert __debug__
    print('Validated',check(sys.argv[1]),'distinct rows, integer proof data and coverage.')

