"""Directed erfc debit at v=1; ordinary and square-removed PrimeEX coefficients."""
from native import *
from math import factorial
from mpmath import iv
import subprocess,tempfile
iv.prec=192
S=1<<112;DEC=10**9

def endpoint(t):
    sign,man,ex,_=t
    return (-1 if sign else 1)*Fraction(man)*(Fraction(2)**ex)
def bounds(v):return tuple(map(endpoint,v._mpi_))
def toiv(x):
    x=Fraction(x);return iv.mpf(x.numerator)/x.denominator
def fromq(a,b):return iv.mpf([toiv(a).a,toiv(b).b])
def enclose(v):
    lo,hi=bounds(v);return [lo.__mul__(DEC).__floor__(),hi.__mul__(DEC).__ceil__()]
def character(D,p):
    if p==2:return 0 if D%2==0 else (1 if D%8 in (1,7) else -1)
    r=(-D)%p
    if not r:return 0
    z=pow(r,(p-1)//2,p);assert z in (1,p-1);return 1 if z==1 else -1

def hclass(D):
    # Reduced primitive positive binary quadratic forms of discriminant -D.
    h=0
    for a in range(1,root(D//3)+1):
        for b in range(-a,a+1):
            if (b*b+D)%(4*a):continue
            c=(b*b+D)//(4*a)
            if c<a or ((abs(b)==a or a==c) and b<0):continue
            h+=1
    return h

def coeffs(D,bank,sz=20000):
    # Ordered GPF propagation with explicit precursor, quotient-shear, no sieve.
    chars={p:character(D,p) for p in bank if p<=sz};out=[(0,0)]*(sz+1);out[1]=(1,1);gpf=[0]*(sz+1);gpf[1]=1
    for p,ch in chars.items():
        pe=p;e=1;ov=1+ch
        while pe<=sz:
            pv=1+ch if e==1 else (2 if ch==1 else 0)
            if e>1:ov+=ch**e
            for m in range(1,sz//pe+1):
                if not 0<gpf[m]<p:continue
                n=pe*m;assert not gpf[n];a,b=out[m];out[n]=(a*pv,b*ov);gpf[n]=p
                assert decode(24,qrmul(24,grid(24,pe),grid(24,m)))==n
                assert witness(24,n,pe)[2:]==(m,0)
            pe*=p;e+=1
    assert all(gpf[1:]);assert all(0<=a<=b for a,b in out)
    rec=[0]*(sz+1)
    for j in range(1,root(sz)+1):
        for m in range(1,sz//(j*j)+1):rec[m*j*j]+=out[m][0]
    assert all(rec[n]==out[n][1] for n in range(1,sz+1))
    # independent coefficient recovery from factor records on sparse sample
    for n in range(1,sz+1,101):
        f=factor(n,bank);record(24,n,f);a=b=1
        for p,e in f:
            ch=chars[p];b*=sum(ch**j for j in range(e+1));a*=1+ch if e==1 else (2 if ch==1 else 0)
        assert out[n]==(a,b)
    return out

def debit(rows,k,col,mesh):
    if k==0:return fromq(Fraction(rows[0][col],S),Fraction(rows[0][col+1],S))
    de=S*mesh**k*factorial(k)
    l=sum(((i+1)**k-i**k)*rows[i+1][col] for i in range(len(rows)-1))
    h=sum(((i+1)**k-i**k)*rows[i][col+1] for i in range(len(rows)-1))
    tail=Fraction(4,2**512)*sum(Fraction(12**j,factorial(j)*512**(k-j)) for j in range(k))
    return fromq(Fraction(l,de),Fraction(h,de)+tail)

def run_erh(bank):
    out=[]
    ds=(100003,111763,222643,289963,656755,951043,991027,1333963,100007,120003,999983,1000003)
    with tempfile.TemporaryDirectory() as t:
        exe=str(Path(t)/'nodes');subprocess.run(['g++','-O3',str(ROOT/'erh_nodes.cpp'),'-o',exe,'-l:libmpfr.so.6','-lgmpxx','-lgmp'],check=True)
        for D in ds:
            mesh=32 if D==1333963 else 8
            f=factor(D,bank);assert D%4==3 and all(e==1 for _,e in f)
            h=hclass(D);assert h>0
            P=next(p for p in bank if character(D,p)==1);Pn=next(p for p in bank if character(D,p)!=-1)
            co=coeffs(D,bank);assert co[1]==(1,1)
            inp=''.join(f'{a} {b}\n' for a,b in co[1:]);rows=[list(map(int,s.split())) for s in subprocess.check_output([exe,str(D),str(mesh),'1'],input=inp,text=True).splitlines()];assert len(rows)==12*mesh+1
            pi=iv.pi;rt=iv.sqrt(D);x=2*pi/rt;zeta=pi**2/6;L1=pi*h/rt;fac=2*iv.sqrt(rt)/iv.sqrt(2);eu=iv.exp(1)
            rhs=9*iv.sqrt(pi)/2*(2/eu)**2/(x*iv.sqrt(x)*L1)
            K=next(k for k in range(20) if bounds(rhs)[1]<4**(2*k+1))
            ak0,ak1=bounds(2*iv.ln(D));ak=ak0.__ceil__();assert ak==ak1.__ceil__()
            cells={}
            for k in sorted({0,1,2,4,6,8,ak,*range(0,2*K+1,2)}):
                MP=2**(k+1)*h/zeta-fac*debit(rows,k,0,mesh);MO=2**(k+1)*h-fac*debit(rows,k,2,mesh)
                cells[str(k)]={'primeex':enclose(MP),'ordinary':enclose(MO)}
            even=[k for k in (0,2,4,6,8) if cells[str(k)]['primeex'][0]>0]
            positive=[k for k in even if k>0];tailclear=next((k for k in (0,2,4,6,8) if all(cells[str(j)]['primeex'][0]>0 for j in (0,2,4,6,8) if j>=k)),None)
            r={'D':D,'factors':f,'h':h,'first_noninert':Pn,'first_split':P,'mesh':mesh,'L1_ticks':enclose(L1),'rhs_ord_ticks':enclose(rhs),'K':K,'adaptive_k':ak,'values_ticks_1e9':cells,'ordinary_boundary_positive':all(cells[str(k)]['ordinary'][0]>0 for k in range(0,2*K+1,2)),'primeex_first_even':min(even) if even else None,'primeex_first_positive_even':min(positive) if positive else None,'primeex_tail_of_tested_even':tailclear}
            print('ERH',D,h,Pn,P,'K',K,'ordinary',r['ordinary_boundary_positive'],'PXeven',[cells[str(k)]['primeex'] for k in (0,2,4)],flush=True);out.append(r)
    save('erh',{'rows':out,'scale':DEC,'coefficient_parity_guard':'Unweighted LPF exact-depth even mass 1/(p+1) is not the PrimeEX weighted analytic mass; inert ordinary coefficients have only even depths, all positive inert powers disappear under square removal.','scope':'v=1 finite boundary plus ordinary cutoff inequality; no all-v or all-D certificate'})
