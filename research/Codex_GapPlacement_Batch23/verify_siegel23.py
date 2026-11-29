"""Replay the Order2K certificate using integer quadrature and reduced-form arithmetic."""
import argparse
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
B22=HERE.parent/"Codex_GapPlacement_Batch22"
sys.path.insert(0,str(B22))
from verify_siegel22 import baseline, prime_value
S=baseline.S
X=baseline.X
W=1<<30
RUNG=(0,2,4,6,8)
LOW=1500000000000000
HIGH=LOW+1000000
ceil=baseline.ceil


@lru_cache(None)
def build():
    src=HERE/"siegel23_native.cpp"
    work=HERE/".work";work.mkdir(exist_ok=True)
    exe=work/("siegel_native_"+hashlib.sha256(src.read_bytes()).hexdigest()[:16])
    if not exe.exists():
        tmp=work/(exe.name+"."+str(os.getpid()))
        subprocess.run(["g++","-O3","-std=c++17",str(src),"-o",str(tmp)],check=True)
        tmp.replace(exe)
    return exe


def class_number(d):
    return int(subprocess.check_output([build(),"class",str(d)]))


def champion():
    primes=baseline.primes(1000)
    width=HIGH-LOW+1
    sf=bytearray(b'\1')*width
    for p in baseline.primes(math.isqrt(HIGH)):
        s=p*p;a=(-LOW)%s
        if a<width:sf[a::s]=bytes((width-1-a)//s+1)
    eligible=[]
    for d in range(LOW+(3-LOW)%8,HIGH+1,8):
        if sf[d-LOW]:
            first=next(p for p in primes if prime_value(d,p)!=-1)
            if first>29:eligible.append([d,first])
    top=max(f for _,f in eligible)
    ties=[[d,class_number(d)] for d,f in eligible if f==top]
    d,h=min(ties,key=lambda t:(Fraction(t[1]**2,t[0]),t[0]))
    return dict(window=[LOW,HIGH],required_inert_through=29,eligible=eligible,tied=ties,
                D=d,h=h,first_non_inert=top,character_at_first=prime_value(d,top))


def sieve_rows(d,n,mode):
    with subprocess.Popen([build(),mode,str(d),str(n)],stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            vals=line.split()
            yield vals[0],list(map(int,vals[1:]))
        if proc.wait():
            raise RuntimeError("Native segmented physical sieve failed")


def hermite_grid(mesh):
    """Lower and upper f_k(z²) on dyadic octaves, using integers exclusively."""
    Z=mesh*(1<<16)
    z=[(mesh+j)<<e for e in range(19) for j in range(mesh)]+[8*Z]
    assert z[0]*65536==Z and z[-2]<z[-1]
    smooth=1<<136
    def gaussian(v):
        # Taylor enclosure of exp(-u), 0<=u=z²/256<=1/4, then eight squarings.
        u=v*v
        den=Z*Z*256
        t=smooth;T=smooth;low=high=smooth
        for i in range(1,19):
            t=t*u//(den*i);T=ceil(T*u,den*i)
            if i%2:
                low-=T;high-=t
                if i==17:lb=low
            else:
                low+=t;high+=T
        low=lb
        for _ in range(8):
            low=low*low//smooth;high=ceil(high*high,smooth)
        return low,high
    gauss=[gaussian(v) for v in z]
    c=math.isqrt(4*S*S*baseline.PU//(baseline.PL+1))
    C=baseline.up(ceil(4*S*S*baseline.PU,baseline.PL))
    lo=[0]*len(z);hi=[0]*(len(z)-1)+[1]
    for i in range(len(z)-2,-1,-1):
        j=z[i+1]-z[i]
        # Integral of exp(-u²) on the physical cell. |g''|<=2.
        debit=ceil(C*j**3,6*Z**3)
        lo[i]=lo[i+1]+max(0,c*j*(gauss[i][0]+gauss[i+1][0])//(2*Z*smooth)-debit)
        hi[i]=hi[i+1]+ceil(C*j*(gauss[i][1]+gauss[i+1][1]),2*Z*smooth)+debit
    out={0:(lo,hi)}
    for k in range(1,11):
        a=[0]*len(z);b=[0]*(len(z)-1)+[1]
        for i in range(len(z)-2,-1,-1):
            gap=z[i+1]-z[i]
            a[i]=a[i+1]+gap*lo[i+1]//z[i+1]
            b[i]=b[i+1]+ceil(gap*hi[i],z[i])
        lo,hi=a,b
        if k%2==0:out[k]=(a,b)
    return z,Z,out


def packet(d,h):
    x,N,tail,mult=baseline.setup(d)
    upper_x=ceil(2*(baseline.PL+1)*X**2,baseline.PU*(baseline.up(d*X**2)-1))
    mesh=8192
    z,Z,grid=hermite_grid(mesh)
    def idx(n):
        return bisect_right(z,math.isqrt(n*x*Z**2//X))-1
    il=idx(1);right=math.isqrt(ceil(upper_x*Z**2,X))+1
    ir=bisect_right(z,right)
    scalar=[[k,grid[k][0][ir],grid[k][1][il]] for k in (2,4,6,8,10)]
    cmp=[[s[0],s[1]-t[2],s[2]-t[1]] for s,t in zip(scalar,scalar[1:])]
    if not all(hi<0 for _,_,hi in cmp[:3]) or cmp[3][1]<=0:
        raise ValueError(("Unresolved order-eight transition",cmp))
    debits=[0]*len(RUNG)
    hasher=hashlib.sha256(); head=None;rows=0;owners=[];owner_total=[0]*6
    for tag,v in sieve_rows(d,N,"endpoint"):
        if tag==b"H":head=v;continue
        if tag==b"O":
            owners.append(v)
            for j in range(6):owner_total[j]+=v[3+j]
            continue
        a,b,_,weight,*_=v
        assert a<=b and 1<=a<=N
        hasher.update(('%d,%d,%d\n'%(a,b,weight)).encode());rows+=1
        # A lower-edge monotone kernel gives an upper bound for the whole clipped bin.
        i=idx(a)
        assert i>=0
        for j,k in enumerate(RUNG):
            debits[j]+=ceil(weight*grid[k][1][i],W)
    assert head[:2]==owner_total[:2]
    margins=[list(divmod(2**k*(2*h*S*S-mult*(v+tail)),S)) for k,v in zip(RUNG,debits)]
    if min(t[0] for t in margins)<=0:
        raise ValueError(("Physical endpoint failure",margins))
    return dict(mesh=mesh,scale=S,normalized_scalar=scalar,
                signed_normalized_differences=cmp,selected_order=8,ordinary_orders=list(RUNG),
                endpoint_lower_quotient_remainder=margins,physical_x_bounds_scaled=[x,upper_x],
                x_scale=X,N=N,tail_upper=tail,mult_upper=mult,upper_normalized_debits=debits,
                weight_bits=30,owner_totals=owner_total,first_owner_count=len(owners),
                first_owner_sha256=hashlib.sha256(json.dumps(owners,separators=(',',':')).encode()).hexdigest(),
                physical_positive_coordinates=head,weight_bin_count=rows,weight_sha256=hasher.hexdigest())


def make():
    if not __debug__:raise RuntimeError("Assertions required")
    rec=champion();rec["packet"]=packet(rec["D"],rec["h"])
    return rec


def write(name,obj,replay):
    raw=(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
    dest=HERE/name
    if replay:
        if raw!=dest.read_bytes():raise ValueError("Replay mismatch: "+name)
    else:
        tmp=dest.with_name(dest.name+'.part')
        tmp.write_bytes(raw);tmp.replace(dest)
    print(name,hashlib.sha256(raw).hexdigest(),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--replay",action="store_true")
    args=parser.parse_args()
    write("siegel23_order8.json",make(),args.replay)
