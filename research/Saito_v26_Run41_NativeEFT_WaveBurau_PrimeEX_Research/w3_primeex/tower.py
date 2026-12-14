"""Certified GRH45 series, GRH47a power majorant and GRH48a ordinary finite signs."""
from fractions import Fraction as F
from math import factorial,isqrt,gcd,lcm
from hashlib import sha256
from pathlib import Path
import subprocess
from mpmath import iv

iv.prec=192
HERE=Path(__file__).resolve().parent
S=1<<112
DEC=10**9

def endpoint(t):
    sign,man,ex,_=t
    return (-1 if sign else 1)*F(man)*(F(2)**ex)
def bounds(a):
    return tuple(map(endpoint,a._mpi_))
def enclosure(a):
    l,h=bounds(a)
    return [l.__mul__(DEC).__floor__(),h.__mul__(DEC).__ceil__()]
def toiv(q):
    q=F(q)
    return iv.mpf(q.numerator)/q.denominator
def fromq(l,h):
    return iv.mpf([toiv(l).a,toiv(h).b])

def primality(n):
    b=bytearray([1])*(n+1);b[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if b[p]:b[p*p::p]=bytes((n-p*p)//p+1)
    return b

def choose():
    b=primality(1000000)
    small=[p for p in range(3,300) if b[p]]
    def desert(d):
        if d%8!=3:return 2
        return next(p for p in small if pow((-d)%p,(p-1)//2,p)==1)
    rows=[(desert(d),d) for d in range(100003,1000001,4) if b[d]]
    top=sorted(rows,key=lambda r:(-r[0],r[1]))[:4]
    return [(desert(100003),100003),*top],len(rows)

def char_period(d):
    # d is a prime 3 modulo 4; chi_{-d}(n) = (n/d). The table includes n=0.
    c=bytearray(d)
    for n in range(1,(d+1)//2):c[n*n%d]=1
    return [0]+[2*k-1 for k in c[1:]]

def coeffs(c,sz=20000):
    ords=[0]*(sz+1)
    for j in range(1,sz+1):
        ch=c[j%len(c)]
        for m in range(j,sz+1,j):ords[m]+=ch
    # Möbius inversion r_D(n)=sum_{j²|n} r_PX(n/j²).
    px=ords.copy()
    for n in range(1,sz+1):
        for j in range(2,isqrt(sz//n)+1):px[n*j*j]-=px[n]
    assert all(0<=p<=o for p,o in zip(px,ords))
    return px,ords

def carrier_digest(px,ords,P):
    # Canonical #024: A_sq is squarefree, n=A_sq*T² and C=gcd(A_sq,T).
    # Freeze a 12-divisible anchor before pricing. Recover each coefficient
    # address from both #013 and #024 and carry their exact joint checksum.
    from struct import pack
    ceil=len(px)-1
    least=list(range(ceil+1))
    for j in range(2,isqrt(ceil)+1):
        if least[j]==j:
            for m in range(j*j,ceil+1,j):
                if least[m]==m:least[m]=j
    A=lcm(12,P);hasher=sha256();counts=[[0,0,0],[0,0,0]];sample=[]
    for n in range(1,ceil+1):
        a=t=1;m=n
        while m>1:
            p=least[m];e=0
            while m%p==0:m//=p;e+=1
            if e%2:a*=p
            t*=p**(e//2)
        C=gcd(a,t);R=a//C;S=t//C
        wave,r=divmod(n,A);d=least[n] if n>1 else 1;u,rem=divmod(n,d)
        assert wave*A+r==d*u+rem==R*S*S*C**3==a*t*t==n
        assert (a,t)==(R*C,S*C)
        row=[n,wave,r,d,u,rem,R,S,C,a,t,px[n],ords[n]]
        hasher.update(pack('<13I',*row))
        if n in {1,2,4,P,P*P,A-1,A,A+1,ceil}:sample.append(row)
        totals=counts[int(n>=A)];totals[0]+=1;totals[1]+=px[n];totals[2]+=ords[n]
    return {'A':A,'n_range':[1,ceil],'columns':['n','t_wave','r_slot','d','u_cof','rem','R','S','C','A_sq','T','r_PX','r_ordinary'],
            'head_tail_counts_and_weights':counts,'packed_little_endian_u32_sha256':hasher.hexdigest(),'sample':sample}
def debit(rows,k,col,mesh):
    if k==0:return fromq(F(rows[0][col],S),F(rows[0][col+1],S))
    # For decreasing S(u), integrate u^{k-1}/(k-1)! exactly over each mesh cell.
    de=S*mesh**k*factorial(k)
    l=sum(((i+1)**k-i**k)*rows[i+1][col] for i in range(len(rows)-1))
    h=sum(((i+1)**k-i**k)*rows[i][col+1] for i in range(len(rows)-1))
    # alpha(U)>512; exp(u-U)>=1+u-U; exp(-512)<2^-512.
    tail=F(4,2**512)*sum(F(12**j,factorial(j)*512**(k-j)) for j in range(k))
    return fromq(F(l,de),F(h,de)+tail)

def supremum(rows,mesh,fac,h,zeta,depth):
    # Price the full dimensionless debit on t=log(1/v)>=0. Monotonicity of
    # the unnormalized debit gives rigorous interval bounds on each slab.
    span=len(rows)-1
    exp_up=[(bounds(iv.exp(toiv(F(j,2*mesh))))[1]*S).__ceil__() for j in range(span+1)]
    exp_lo=[(bounds(iv.exp(toiv(F(j,2*mesh))))[0]*S).__floor__() for j in range(span+1)]
    result={}
    for k in range(depth+1):
        norm=S*S*mesh**k*factorial(k)
        weights=[(i+1)**k-i**k for i in range(span)]
        if k:
            upper_far=F(4,2**512)*sum(F(12**j,factorial(j)*512**(k-j)) for j in range(k))
        else:upper_far=F(4,2**512)
        ell=hi=0;witness=0;sum_upper=0;sum_lower=0
        for j in range(span):
            if k:
                yl=sum(weights[i]*rows[j+i+1][0] for i in range(span-j))
                yu=sum(weights[i]*rows[j+i][1] for i in range(span-j))
            else:yl=rows[j][0];yu=rows[j][1]
            cand=exp_lo[j]*yl
            if cand>ell:ell=cand;witness=j
            hi=max(hi,exp_up[j+1]*yu)
            sum_upper+=exp_up[j+1]*yu
            if j:sum_lower+=exp_lo[j-1]*yl
        # Beyond U, the complete normalized exponential majorant decreases:
        # E_k <= 4 exp(-512) exp(-512(t-U)) /512^k.
        upper=max(F(hi,norm)+upper_far*F(exp_up[-1],S),upper_far*F(exp_up[-1],S))
        coeff=zeta*fac/(2**(k+1)*h)
        mass_lower=F(sum_lower,norm*mesh)
        mass_upper=F(sum_upper,norm*mesh)+12*upper_far*F(exp_up[-1],S)+F(2,1023)*upper_far*F(exp_up[-1],S)
        result[k]={'Tonelli_debit_integral':enclosure(coeff*fromq(mass_lower,mass_upper)),
                   'inf_normalized_M':enclosure(1-coeff*fromq(F(ell,norm),upper)),
                   'upper_bound_witness_log_v_inverse':[witness,mesh]}
    return result

def iv_lt(a,b):
    return bounds(a)[1]<bounds(iv.mpf(b))[0]
def run_conductor(d,P,exe):
    c=char_period(d)
    neg=sum(i*z for i,z in enumerate(c))
    assert -neg%d==0
    h=-neg//d
    px,ords=coeffs(c)
    geometry=carrier_digest(px,ords,P)
    assert all(x==0 for x in px[2:P]) and px[P]==2
    assert all(c[j]==-1 for j in range(2,P) if primality(P)[j])
    inp=''.join(f'{p} {o}\n' for p,o in zip(px[1:],ords[1:]))
    pi=iv.pi;e=iv.exp(1);rt=iv.sqrt(d);x=2*pi/rt;zeta=pi**2/6;l1=pi*h/rt
    co=zeta*iv.sqrt(pi)/2*(2/e)**2*(1+toiv(F(9,P)))/(x*iv.sqrt(x)*l1)
    cod1=9*(iv.sqrt(pi)/2)/(e*l1*iv.sqrt(x))
    cod2=9*iv.sqrt(pi)/2*(2/e)**2/(x*iv.sqrt(x)*l1)
    first=next(k for k in range(30) if iv_lt(co,4**k))
    red=next(k for k in range(30) if iv_lt(cod1,2**(2*k+1)) or iv_lt(cod2,4**(2*k+1)))
    # For the GRH49a mass condition use mu=1/2 and compare b=zeta(2)/zeta(2sigma).
    # For sigma in (1/2,1), log(zeta(2sigma)/zeta(2)) >=
    # 2(1-sigma)*sum_{p<=19} log(p)/(p^2-1) > 2(1-sigma)/2.
    mu=toiv(F(1,2))
    finite_mu=sum(iv.ln(p)/(p*p-1) for p in (2,3,5,7,11,13,17,19))
    assert bounds(finite_mu)[0]>F(1,2)
    collar_k=next(k for k in range(30) if iv_lt((2*co/3)/4**k,2*(1-iv.exp(-mu))))
    dep={*range(13)}
    alo,ahi=bounds(2*iv.ln(d));ak=alo.__ceil__();assert ak==ahi.__ceil__()
    dep.add(ak)
    obcols=sorted({*range(0,2*red+1,2),2*red+1})
    grid={}
    for vden in (1,4):
        mesh=32
        lines=subprocess.check_output([str(exe),str(d),str(mesh),str(vden)],input=inp,text=True).splitlines()
        rows=[list(map(int,r.split())) for r in lines]
        assert len(rows)==12*mesh+1
        cells={}
        fac=2*iv.sqrt(rt)/iv.sqrt(2);vroot=1/iv.sqrt(vden)
        for k in sorted(dep|set(obcols)):
            Mpx=(2**(k+1)*h)*vroot/zeta - fac*debit(rows,k,0,mesh)
            Mord=(2**(k+1)*h)*vroot - fac*debit(rows,k,2,mesh)
            cells[k]={'PX_M':enclosure(Mpx),'ordinary_M':enclosure(Mord)}
        grid[vden]=cells
        if vden==1:all_v=supremum(rows,mesh,fac,h,zeta,first)
    boundary_ok=all(grid[1][k]['ordinary_M'][0]>0 for k in range(0,2*red+1,2))
    return {'D':d,'P_split':P,'class_number':h,'physical_addresses':geometry,'L1':enclosure(l1),'adaptive_k_ceil_2logD':ak,
            'all_k_zero_prefix_verified':True,'coefficient_at_first_split':px[P],
            'all_v_sharp_slab_certificates':all_v,'continuum_threshold_C':enclosure(co),'first_GRH47a_sufficient_k':first,
            'continuum_normalized_lower_at_first_k':enclosure(1-co/4**first),
            'continuum_normalized_lower_at_adaptive_k':enclosure(1-co/4**ak),
            'GRH49a_mu_fixed':'1/2','prime_log_mu_lower_sum':enclosure(finite_mu),
            'first_Tonelli_collar_mass_sufficient_k':collar_k,'first_direct_Tonelli_collar_k':next(k for k in sorted(all_v) if iv_lt(toiv(F(all_v[k]['Tonelli_debit_integral'][1],DEC)),2*(1-iv.exp(-mu)))),
            'collar_mass_upper_at_k':enclosure((2*co/3)/4**collar_k),
            'GRH48a_first_sufficient_K':red,'ordinary_boundary_indices':list(range(0,2*red+1,2)),
            'GRH48a_all_boundary_signs_strict':boundary_ok,'series_grid_by_v_denominator':grid}
