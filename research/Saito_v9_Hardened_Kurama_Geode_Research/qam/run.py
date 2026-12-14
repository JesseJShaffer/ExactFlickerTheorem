"""Fixed-support cubic-spline character charts. All decisions use directed integers."""
import argparse
import json
import subprocess
import tempfile
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt
from pathlib import Path

from intervals import DS,S,Z,iv,add,sub,scale,times,inv,exp,ln,constants,quadrature,ceil

HERE=Path(__file__).resolve().parent
LENGTHS=(6,9,12)
SHIFTS=(15,31,63)
NATIVE_SCALE=1024

def primes(n):
    hit=bytearray(n+1)
    for p in range(2,isqrt(n)+1):
        if not hit[p]:
            for x in range(p*p,n+1,p):hit[x]=1
    return [p for p in range(2,n+1) if not hit[p]]

def residues(d,source):
    table=[1]*d
    check=1
    for p in source:
        if p>d:break
        if d%p:continue
        check*=p
        local=[-1]*p;local[0]=0
        x,step=1,3
        for _ in range(p//2):local[x]=1;x=(x+step)%p;step+=2
        table=[v*local[i%p] for i,v in enumerate(table)]
    assert check==d
    return table

def raster():
    # The support is an integer in log space; frozen integer endpoints are verified
    # analytically only after the source and its dyadic order statistics exist.
    endpoints={6:403,9:8103,12:162754}
    max_target=endpoints[12];prime_bank_max=isqrt(max_target)
    assert isqrt(max_target)<=prime_bank_max
    ps=primes(max_target);tables=[residues(d,ps) for d in DS]
    addresses=[];unit={};ticks={};counts={}
    for p in ps:
        bits=(p**NATIVE_SCALE).bit_length()-1
        signs=[a[p%d] for a,d in zip(tables,DS)]
        x=p;e=1
        while x<=max_target:
            chi=[v**e for v in signs]
            for d in DS:
                A=30*d
                t,r=divmod(x,A);cof,rem=divmod(x,p)
                assert t*A+r==x and p*cof+rem==x and rem==0
            addresses.append((x,p,e,bits,chi));x*=p;e+=1
    carrier_count=len(addresses);assert carrier_count>0
    for L,top in endpoints.items():
        cells=[a for a in addresses if a[0]<=top];counts[L]=len(cells)
        unit[L]=[sum(a[4][j] for a in cells) for j in range(len(DS))]
        ticks[L]=[sum(a[3]*a[4][j] for a in cells) for j in range(len(DS))]
        lim=exp(iv(L));assert lim[0]//S==top==lim[1]//S
    return addresses,endpoints,dict(evidence_class='complete_census',carrier_count=carrier_count,
        max_target=max_target,prime_bank_max=prime_bank_max,source_primes=len(ps),
        full_carrier=True,prefix_cap_used=False,dyadic_order_scale=NATIVE_SCALE,
        power_counts=counts,signed_unit_totals=unit,signed_order_ticks=ticks)

def price_atoms(addresses):
    prices={};out=[]
    for n,p,e,bits,chars in addresses:
        if p not in prices:prices[p]=ln(iv(p))
        logp=prices[p]
        t=isqrt(n*S*S);w=times(logp,inv((t,t+(t*t!=n*S*S))))
        out.append((n,scale(logp,e),w,chars))
    return out

def prime_moments(atoms,top,h,limbs):
    mom=[[[[0,0] for _ in range(8)] for _ in range(limbs)] for d in DS]
    for n,logn,w,signs in atoms:
        if n>top:continue
        x=scale(logn,1/h);j=x[0]//S;assert j==x[1]//S and 0<=j<limbs
        u=sub(x,iv(j));powers=[]
        for k in range(8):powers.append(w);w=times(w,u)
        for t,c in enumerate(signs):
            if not c:continue
            row=mom[t][j]
            if c>0:
                for y,(l,r) in zip(row,powers):y[0]+=l;y[1]+=r
            else:
                for y,(l,r) in zip(row,powers):y[0]-=r;y[1]-=l
    return mom

@lru_cache(None)
def weights():
    nodes,err=quadrature(24,32)
    return tuple((v,w) for v,w in nodes),err

def arch_moments(h,limbs):
    nodes,err=weights();steps=len(nodes)-1
    step=exp(iv(-h/(2*steps)));z=iv(1);out=[]
    for j in range(limbs):
        sums=[[0,0] for _ in range(8)]
        for i,(v,w) in enumerate(nodes):
            if j==i==0:f=iv(1)
            else:
                z2=times(z,z);f=times(scale(times(z,z2),2*h),inv(sub(iv(1),times(z2,z2))))
                if j==0:f=scale(f,v)
            f=scale(f,w)
            for k in range(8):
                sums[k][0]+=f[0];sums[k][1]+=f[1]
                f=scale(f,v)
            if i<steps:z=times(z,step)
        out.append([(a-err,b+err) for a,b in sums])
    # z=e^(-L/2); tight independent endpoint avoids propagated interval inflation.
    z=exp(iv(-limbs*h/2));z2=times(z,z);ratio=times(z2,z2);u=times(z,z2);tail=Z
    for k in range(32):tail=add(tail,scale(u,F(4,4*k+3)));u=times(u,ratio)
    return out,(tail[0],tail[1]+times(scale(u,F(4,131)),inv(sub(iv(1),ratio)))[1])

@lru_cache(None)
def limb(s):
    if s<-4 or s>=4:return (F(0),)*8
    return tuple(F(comb(7,i)*sum((-1)**j*comb(8,j)*(s+4-j)**(7-i)
                 for j in range(s+5)),5040) for i in range(8))

def lags(atoms,L,M,top):
    n=M+3;h=F(L,n);mom=prime_moments(atoms,top,h,n);arch,tail=arch_moments(h,n)
    logd=[add(ln(iv(d)),constants()[0]) for d in DS]
    forms=[[] for d in DS]
    for k in range(M):
        base=h*limb(k)[0];ref=scale(tail,base)
        price=[Z]*len(DS)
        for j in range(n):
            co=[(v+w)*h/2 for v,w in zip(limb(j-k),limb(j+k))]
            minus=[-v for v in co];minus[0]+=base
            if j==0:
                assert not minus[0];minus=minus[1:]+[F(0)]
            for i,v in enumerate(minus):
                if v:ref=add(ref,scale(arch[j][i],v))
            for i,v in enumerate(co):
                if v:
                    for t in range(len(DS)):price[t]=add(price[t],scale(mom[t][j][i],-2*v))
        for t,conductor in enumerate(logd):forms[t].append((*add(ref,scale(conductor,base)),*price[t]))
    return forms

def cheb(m):
    seq=[[1],[1,1]]
    for _ in range(2,m+1):
        a=seq[-1];b=seq[-2];c=[0]*(len(a)+1)
        for i,x in enumerate(a):c[i]+=2*x;c[i+1]+=2*x
        for i,x in enumerate(b):c[i]-=x
        seq.append(c)
    return [[(1 if j==0 else 2)*v for v in row] for j,row in enumerate(seq)]

@lru_cache(None)
def convolution(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return tuple(c)

def response(M,entries,h):
    m=(M-1)//2;basis=cheb(m);poly=[(0,0)]*(2*m+1);it=iter(entries)
    for i,P in enumerate(basis):
        for j in range(i,m+1):
            lo,hi=next(it),next(it);mult=1 if i==j else 2
            coef=convolution(tuple(P),tuple(basis[j]))
            for k,a in enumerate(coef):
                assert a>0
                poly[k]=add(poly[k],(lo*a*mult,hi*a*mult))
    assert next(it,None) is None
    def horner(poly,x):
        ans=Z
        for c in reversed(poly):ans=add(c,times(ans,x))
        return ans
    def arguments(z):
        # t=cosh(hz)-1; u=sinh(hz/2)/(hz/2), 0<=hz<=1/3 in the grid.
        x=h*z;x2=x*x;t=F(0);u=F(1);power=F(1)
        for i in range(1,11):
            power*=x2;t+=power/factorial(2*i);u+=power/(4**i*factorial(2*i+1))
        tr=2*power*x2/factorial(22);ur=tr/F(4**11*23)
        return (iv(t)[0],iv(t+tr)[1]),(iv(u)[0],iv(u+ur)[1])
    def score(z):
        x,u=arguments(z)
        for _ in range(3):u=times(u,u)
        return scale(times(u,horner(poly,x)),2*h*h)
    end=score(F(1,2));center=score(F())
    deriv=[scale(w,i) for i,w in enumerate(poly) if i]
    top=arguments(F(1,2))[0][1]
    segments=1
    while segments<=16384:
        low=min(horner(deriv,(top*i//segments,ceil(top*(i+1),segments)))[0] for i in range(segments))
        if low>0:break
        segments*=2
    if segments>16384:raise ArithmeticError(('unresolved monotonicity',M,h))
    den=1<<24
    if center[0]>S:band=[den//2]*2
    elif end[1]<S:band=[]
    else:
        assert center[1]<S<end[0]
        a,b=0,den//2
        while b-a>1:
            j=(a+b)//2
            vlo,vhi=score(F(j,den))
            if vhi<S:a=j
            elif vlo>S:b=j
            else:raise ArithmeticError(('ambiguous crossing',M,h,j))
        band=[a+den//2,b+den//2]
    ticks=lambda w:[w[0]*den//S,ceil(w[1]*den,S)]
    return dict(beta_band_ticks_over_2pow24=band,score_at_half_ticks_over_2pow24=ticks(center),
                score_at_one_ticks_over_2pow24=ticks(end),strict_derivative_lower_scaled=low,
                derivative_segments=segments)

def compute():
    roster,endpoints,carrier=raster();atoms=price_atoms(roster)
    charts=[]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'charts'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'charts.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        for L in LENGTHS:
            for M in SHIFTS:
                forms=lags(atoms,L,M,endpoints[L]);h=F(L,M+3)
                batch=[]
                for D,lag in zip(DS,forms):
                    batch.append(f'{M} {D}');batch.extend(' '.join(map(str,v)) for v in lag)
                raw=subprocess.check_output([str(exe)],input='\n'.join(batch)+'\n',text=True)
                for line,D in zip(raw.splitlines(),DS,strict=True):
                    M0,D0,ea,eb,oa,ob,*entries=map(int,line.split());assert (M0,D0)==(M,D)
                    row=dict(evidence_class='complete_census',D=D,total_shifts=M,log_support=L,
                             h=str(h),sample_rate=str(1/h),all_four_positive_reference_and_full_sector_forms=True,
                             rho_even_ticks_over_4096=[ea,eb],rho_odd_ticks_over_4096=[oa,ob],
                             rho_bare_ticks_over_4096=[max(ea,oa),max(eb,ob)])
                    row.update(response(M,entries,h));charts.append(row)
                print(f'QAM L={L}, shifts={M}, all seven charts complete.',flush=True)
    reference=json.loads((HERE/'overlap.json').read_text())
    for d,h,even,odd,root,edge in reference['entries']:
        row=next(z for z in charts if (z['D'],z['h'],z['total_shifts'])==(d,h,15))
        assert row['rho_even_ticks_over_4096']==even and row['rho_odd_ticks_over_4096']==odd
        assert root==row['beta_band_ticks_over_2pow24']
        lo,hi=row['score_at_one_ticks_over_2pow24']
        assert lo*reference['denominator']<=edge[1]*(1<<24) and hi*reference['denominator']>=edge[0]*(1<<24)
    pairs=[(a,b) for a in charts for b in charts if a['D']==b['D'] and a['log_support']==b['log_support']
           and (a['total_shifts'],b['total_shifts']) in ((15,31),(31,63))]
    def count(test):return sum(test(a,b) for a,b in pairs)
    result=dict(evidence_class='complete_census',comparisons=len(pairs),
        strict_bare_increases=count(lambda a,b:a['rho_bare_ticks_over_4096'][1]<b['rho_bare_ticks_over_4096'][0]),
        strict_edge_increases=count(lambda a,b:a['score_at_one_ticks_over_2pow24'][1]<b['score_at_one_ticks_over_2pow24'][0]),
        complete_open_bands=sum(q['beta_band_ticks_over_2pow24']==[1<<23,1<<23] for q in charts),
        strict_bare_contractions=sum(q['rho_bare_ticks_over_4096'][1]<=4096 for q in charts),
        v71_cross_checks=len(reference['entries']))
    assert len(charts)==63 and len(pairs)==42
    from extreme import run as extreme_pair
    return dict(evidence_class='complete_census',carrier=carrier,charts=charts,summary=result,
                extreme_pair_constant=extreme_pair(limb(0)[0]))

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');opt=parser.parse_args()
    data=compute();out=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n';dest=HERE/'receipt.json'
    if opt.write:dest.write_text(out)
    else:assert dest.read_text()==out
    print('PASS 63 full raw entire-L charts, parity pivots, bare spectral radii and continuous even bands.')
