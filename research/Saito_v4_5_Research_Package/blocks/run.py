"""Zero-PNT species debit and sparse multibalance certificates. Run from any directory."""
from array import array
from fractions import Fraction as F
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
TICK = 10**6
NORM = 10**15
DIG = 1<<64

def ceildiv(x,y):
    return -(-x//y)

def fixed_hi(x,den):
    return F(ceildiv(x.numerator*den,x.denominator),den)

def fixed_lo(x,den):
    return F((x.numerator*den)//x.denominator,den)

def sqrt_hi(x,den=TICK):
    n = ceildiv(x.numerator*den**2,x.denominator)
    f = isqrt(n)
    return F(f+(f*f<n),den)

def log43():
    # log(4/3)=2 atanh(1/7)
    t=F(1,7)
    h=sum(2*t**(2*j+1)/(2*j+1) for j in range(72))
    return h,h+2*t**145/(145*(1-t*t))

def species_debit():
    deg=33
    ilo=sum(2*sum(F(1,k) for k in range(1,j+1,2))*F(1,3)**(j+1)/(j+1)
            for j in range(1,deg+1))
    ihi=ilo+3*F(1,3)**(deg+2)
    ml,mh=log43()
    low=[ml]
    high=[mh]
    for j in range(1,deg+1):
        low.append(F(1,j)-3*high[j-1])
        high.append(F(1,j)-3*low[j-1])
    assert min(low)>0
    # Moment of (u+v+w)^n on [0,1]^3 with density 1/((3+u)(3+v)(3+w)).
    def J(m):
        # Fixed-point outward rounding on inputs below avoids huge common denominators.
        v=F(0)
        for n in range(deg+1):
            mk=sum(comb(n,i)*comb(n-i,j)*m[i]*m[j]*m[n-i-j]
                   for i in range(n+1) for j in range(n-i+1))
            v+=mk/F(7**n)
        return F(16,42)*v
    l=J([fixed_lo(x,10**35) for x in low])
    u=J([fixed_hi(x,10**35) for x in high])
    u+=F(16,42)*high[0]**3*F(3,7)**(deg+1)/(1-F(3,7))
    eta=fixed_hi(2*ihi+u,10**10)
    return eta, dict(I=[str(fixed_lo(ilo,10**15)),str(fixed_hi(ihi,10**15))],
                     J=[str(fixed_lo(l,10**15)),str(fixed_hi(u,10**15))],
                     eta_lower=str(fixed_lo(2*ilo+l,10**10)),eta_upper=str(eta))

def head_mu(q):
    vals=array('b',[1])*(2*q+1); vals[0]=0
    sieve=bytearray(2*q+1)
    primes=[]
    for p in range(2,2*q+1):
        if sieve[p]:continue
        primes.append(p)
        for i in range(p,2*q+1,p):sieve[i]=1;vals[i]*=-1
        for i in range(p*p,2*q+1,p*p):vals[i]=0
    if q not in primes:raise ValueError('first excluded index must be prime')
    p=primes[primes.index(q)-1]
    targets=[q+1,(9*q+7)//8,(5*q+3)//4,(11*q+7)//8]
    divs=[]
    for t in targets:
        s=next(v for v in range(max(t,1+max(divs,default=q)),2*p+1)
               if v%2==0 and vals[v])
        assert q<s<=2*p
        divs.append(s)
    mu=vals[:q]
    tiny=sum((v*DIG)//d for d,v in enumerate(mu) if v)
    upper=tiny+sum(abs(i) for i in mu)
    return p,mu,divs,(F(tiny,DIG),F(upper,DIG))

def head_sigma(mu):
    q=len(mu)
    inv=[0]+[TICK//k for k in range(1,q)]
    ss=0
    for f in range(2,q):
        # Bound the squared head coefficient from above, in outward ticks squared.
        t=sum(v*i for v,i in zip(mu[f::f],inv[1:(q-1)//f+1]))
        ss+=(abs(t)+(q-1)//f)**2
    return sqrt_hi(F(ss,12*TICK*TICK))

def coeffs(s,weights,hl,hu):
    out=[]
    for d,a in zip(s,weights):
        aa,bb=sorted((-a*d*hl,-a*d*hu))
        l=(aa.numerator*TICK)//aa.denominator
        h=ceildiv(bb.numerator*TICK,bb.denominator)
        c=(l+h)//2
        out.append((c,max(c-l,h-c)))
    return out

def python_bins(q,end,mu,s,banks,resolution):
    # Exact standard-library fallback; platform-independent output.
    max_divisors=2*isqrt(end)+2
    jump=array('h' if max_divisors<32767 else 'q',[0])*end if max_divisors<2**63 else [0]*end
    for d,v in enumerate(mu):
        if v:
            for j in range(d,end,d):jump[j]+=v
    height=0
    for j in range(1,q):
        height+=jump[j]
        assert height==1
    nb=len(banks)
    extra=[0]*nb; err=[0]*nb
    updates={}
    for i,di in enumerate(s):
        for j in range(di,end,di):updates.setdefault(j,[]).append(i)
    lo=q
    while lo<end:
        hi=min(end,lo+max(1,lo//resolution))
        lows=[0]*nb; ups=[0]*nb
        for j in range(lo,hi):
            height+=jump[j]
            for i in updates.get(j,()):
                for k,b in enumerate(banks):
                    c,r=b[i]
                    extra[k]+=c;err[k]+=r
            base=(1-height)*TICK
            for k in range(nb):
                m=abs(base-extra[k]);lows[k]+=max(0,m-err[k]);ups[k]+=m+err[k]
        yield [lo,hi]+[x for pair in zip(lows,ups) for x in pair]
        lo=hi

def bins(q,end,mu,s,banks,exe,resolution):
    # Bound |height-j*sum_d mu(d)/d| by the number of active head terms.
    # The balancing part cancels the linear term. The rounded per-term error
    # is bounded by 2 radii per hit. Intermediate extra and base also guarded.
    count=sum(abs(v) for v in mu)
    max_c=max(sum(abs(c)+r for c,r in bank) for bank in banks)
    max_r=max(sum(r for _,r in bank) for bank in banks)
    per=(2+count)*TICK+max_c+2*max_r*(end//min(s)+1)
    harmonic_ceiling=(q.bit_length()+1)
    safe=(2*isqrt(end)+2<32767 and end*(q+2)<2**62 and
          (end*harmonic_ceiling+count+2)*TICK+max_c*end//min(s)<2**62 and
          per*(end//resolution+2)<2**62)
    if exe is None or not safe:
        return list(python_bins(q,end,mu,s,banks,resolution))
    words=[q,end,TICK,len(s),len(banks),resolution,*mu,*s]
    for bank in banks: words.extend(c for c,r in bank);words.extend(r for c,r in bank)
    data=' '.join(map(str,words))
    result=subprocess.run([str(exe)],input=data,text=True,check=True,stdout=subprocess.PIPE)
    return [list(map(int,x.split())) for x in result.stdout.splitlines()]

def candidates(full_grid):
    if full_grid:
        return [tuple(F(v,4) for v in (i,j,k,4-i-j-k))
                for i in range(5) for j in range(5-i) for k in range(5-i-j)]
    return [(F(1),F(0),F(0),F(0)),(F(1,2),F(1,2),F(0),F(0)),
            (F(1,3),F(1,3),F(1,3),F(0)),(F(1,4),)*4]

def block_data(c,e,eta):
    k=F(7,10)
    lam=c*c
    lo,hi=lam-1-(lam+1)*e,lam-1+(lam+1)*e
    net=lo-eta*hi
    b6=(lo-k*(lam-1)/2)/((8-k)*c*(c-1))
    return {k:str(v) for k,v in dict(c=c,prime_lower=lo,prime_upper=hi,net_lower=net,
            b6_shell_fraction=max(0,b6),strict_net_fraction=max(0,net/(8*c*(c-1)))).items()}

def make(q,end,grid,exe,resolution=512,selected=None):
    p,mu,s,head=head_mu(q)
    sigma=head_sigma(mu)
    weights=selected or candidates(grid)
    banks=[coeffs(s,w,*head) for w in weights]
    values=bins(q,end,mu,s,banks,exe,resolution)
    if q<=101 and exe: assert values==list(python_bins(q,end,mu,s,banks,resolution))
    front_lo=[0]*len(weights);front_hi=front_lo.copy(); last=q
    for lo,hi,*data in values:
        assert lo==last and hi==min(end,lo+max(1,lo//resolution)) and len(data)==2*len(weights)
        last=hi
        for k,(l,h) in enumerate(zip(data[::2],data[1::2])):
            front_lo[k]+=NORM*l//(TICK*(hi-1)*hi)
            front_hi[k]+=ceildiv(NORM*h,TICK*lo*(lo+1))
    assert last==end
    rows=[]
    for w,bank,lo,hi in zip(weights,banks,front_lo,front_hi):
        coef_mag=F(sum(abs(c)+r for c,r in bank),TICK)
        ab_mean=(abs((2+sum(mu))*TICK+sum(c for c,r in bank))+sum(r for c,r in bank))
        mean=F(ab_mean,2*TICK)
        fullsigma=sigma+coef_mag*sqrt_hi(F(1,12))
        dmax=max(d for d,v in zip(s,w) if v)
        envelope=mean+(sum(abs(v) for v in mu)+coef_mag)/2
        spectral=mean+fullsigma*sqrt_hi(8+F(dmax*dmax,end+1))
        split_spectral=mean+coef_mag/2+sigma*sqrt_hi(8+F((q-1)**2,end+1))
        tail=fixed_hi(min(envelope,spectral,split_spectral)/end,NORM)
        norm=F(hi,NORM)+tail
        rows.append(dict(weights=[str(v) for v in w],balance_support=sum(v!=0 for v in w),
                         front_lo=str(F(lo,NORM)),front_hi=str(F(hi,NORM)),
                         centred_tail=str(fixed_hi(envelope/end,NORM)),
                         spectral_tail=str(fixed_hi(spectral/end,NORM)),split_spectral_tail=str(fixed_hi(split_spectral/end,NORM)),norm_upper=str(norm)))
    return dict(head_prime=p,next_prime=q,balancing_divisors=s,end=end,
                resolution=resolution,head_sigma_upper=str(sigma),lower_upper_bins_sha256=sha256(json.dumps(values,separators=(',',':')).encode()).hexdigest(),
                grid='quarter simplex' if grid else 'equal initial supports',candidates=rows)

def build(exe):
    eta,sp=species_debit()
    rows=[make(101,10000,True,exe),make(2003,2003000,True,exe)]
    coarse=rows[-1]['candidates']
    best_coarse=min(F(a['norm_upper']) for a in coarse)
    survivors=[tuple(map(F,a['weights'])) for a in coarse if F(a['front_lo'])<=best_coarse]
    fine=make(2003,32048000,True,exe,resolution=8192,selected=survivors)
    rows.append(fine)
    champ=min(fine['candidates'],key=lambda a:F(a['norm_upper']))
    upper=F(champ['norm_upper'])
    others=[F(a['front_lo']) for a in fine['candidates'] if a is not champ]
    others.extend(F(a['front_lo']) for a in coarse if F(a['front_lo'])>best_coarse)
    assert upper < min(others)
    grid_winner=dict(weights=champ['weights'],upper=str(upper),all_other_lower=str(min(others)),
                     tested_quarter_simplex=len(coarse),fine_candidates=len(survivors))
    rows.extend([make(200003,64000000,False,exe),make(1000003,200000000,False,exe)])
    best=min(F(x['norm_upper']) for r in rows for x in r['candidates'])
    old=F(501626770109,500000000000000)
    ratios=[F(100019,100000),F(100021,100000),F(100022,100000),F(100023,100000),F(100024,100000),F(100030,100000),F(100038,100000),F(100040,100000),F(100045,100000),F(100049,100000),F(100060,100000),F(100080,100000),F(100099,100000),F(100189,100000),F(100190,100000)]
    return dict(species=sp,head_runs=rows,grid_winner=grid_winner,best_norm=str(best),
                results=[block_data(c,best,eta) for c in ratios],
                legacy_norm_with_refined_eta=[block_data(c,old,eta) for c in (F(100189,100000),F(10019,10000))])

def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument('--write',action='store_true')
    pa.add_argument('--python-only',action='store_true')
    args=pa.parse_args()
    with TemporaryDirectory() as tmp:
        cxx=None if args.python_only else shutil.which('g++') or shutil.which('clang++')
        exe=None
        if cxx:
            exe=Path(tmp)/'front'
            subprocess.run([cxx,'-O3','-std=c++17',str(HERE/'residual_front.cpp'),'-o',str(exe)],check=True)
        data=build(exe)
    dest=HERE/'receipt.json'
    if args.write:dest.write_text(json.dumps(data,indent=2)+'\n')
    else:assert data==json.loads(dest.read_text())
    print('Species integrals, multibalance fronts, spectral tails, and shell frequencies verified.')

if __name__=='__main__':main()
