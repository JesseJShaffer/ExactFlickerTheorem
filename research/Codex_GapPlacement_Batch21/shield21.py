from shared import *
from fractions import Fraction as F
from bisect import bisect_right
from itertools import accumulate
import ctypes
import subprocess
import numpy as np

DEN=10**18
W=6469693230
def primes(n):
    sieve=bytearray([1])*(n+1);sieve[:2]=bytes(2)
    for p in range(2,math.isqrt(n)+1):
        if sieve[p]:sieve[p*p::p]=bytes((n-p*p)//p+1)
    return [i for i,x in enumerate(sieve) if x]

def common_factors(n,ps):
    for p in ps:
        if p*p>n:break
        if n%p==0:
            yield p
            while n%p==0:n//=p
    if n>1:yield n

def stages(M,ps):
    bands=[];a=b=0;current=[]
    for p in ps[10:bisect_right(ps,math.isqrt(M))]:
        l=2*DEN//p;h=-(-2*DEN//p)
        if (b+h)*2>DEN:
            assert (a+l)*2>DEN  # greedy boundary is unambiguous
            bands.append((current,a,b));current=[];a=b=0
        a+=l;b+=h;current.append(p)
    if current:bands.append((current,a,b))
    return bands
def model(ps):
    # Directed fixed-point product for C2, with elementary telescopic tail.
    a=b=DEN
    for p in ps[1:]:
        k=(p-1)**2;a=a*(k-1)//k;b=-(-b*(k-1)//k)
    a=a*(ps[-1]-2)//(ps[-1]-1)
    def log(x):
        t=(x-1)/(x+1)
        lo=sum(2*t**(2*i+1)/(2*i+1) for i in range(30))
        return [lo,lo+2*t**61/(61*(1-t*t))]
    ls=log(F(2));ss=log(F(3,2));eta=F(6885,32768)
    def interval(v):return [math.floor(v[0]*DEN),math.ceil(v[1]*DEN)]
    factors=[interval([2*F(a,DEN)/(eta*(4*ls[1]-2)),2*F(b,DEN)/(eta*(4*ls[0]-2))]),
             interval([F(a,DEN)/(eta*(3*ss[1]-1)),F(b,DEN)/(eta*(3*ss[0]-1))])]
    return dict(C2=[a,b],safety=factors,scale=DEN)
def run():
    ps=primes(math.isqrt(2*W))
    src=HERE/'stages.cpp';lib=HERE/'stages.so'
    subprocess.run(['g++','-O3','-fopenmp','-fPIC','-shared',str(src),'-o',str(lib)],check=True)
    fn=ctypes.CDLL(str(lib)).ledger
    fn.argtypes=[ctypes.c_int64,ctypes.c_void_p,ctypes.c_void_p,ctypes.c_int,ctypes.c_int,ctypes.c_void_p];fn.restype=None
    anchors=[30,30030,9699690,W]
    local={A:[p for p in ps[:10] if p>2 and A%p==0] for A in anchors}
    base={A:math.prod((F(p-2,p-1) for p in pp),start=F(1)) for A,pp in local.items()}
    assert base[W]==F(6885,32768)
    shells=[(p*p,q*q-1) for p,q in zip(ps,ps[1:]) if 5<=p<=317]
    targets=sorted({x for shell in shells for x in shell}|{26,40,48,112,120,200000,1000000,10**7,10**8,W})
    residues={};rows=[]
    # All shell integers for the ratio, on every rail; exact endpoints separately for wave ledgers.
    for M in [*range(25,shells[-1][1]+1),*targets]:
        fs=frozenset(common_factors(M,ps))-{2}
        if fs not in residues:
            singular=math.prod((F(p-1,p-2) for p in fs),start=F(1))
            vals=[]
            for A,pp in local.items():
                eta=math.prod((F(p-2,p-1) for p in pp if p not in fs),start=F(1))
                excess=math.prod((F(p-2,p-1) for p in fs if p not in pp),start=F(1))
                assert eta/singular==base[A]*excess<=base[A]
                vals.append(str(eta))
            residues[fs]=vals
    for M in targets:
        stages2=stages(M,ps);pp=ps[1:bisect_right(ps,math.isqrt(2*M))]
        thresholds=[29,*[v[0][-1] for v in stages2]]
        size=len(thresholds)+2
        labels=np.array([sum(p>x for x in thresholds) for p in pp],np.uint8)
        source=np.array(pp,np.int32);bins=np.zeros((2,size,size),np.int64)
        fn(M,source.ctypes.data,labels.ctypes.data,len(pp),size,bins.ctypes.data)
        ledgers=[]
        for bank in bins:
            stages_out=[]
            for j in range(size-1):
                T=int(bank[j:,j:].sum());low=int(bank[j+1:,j:].sum());up=int(bank[j:,j+1:].sum());cc=int(bank[j,j])
                remaining=int(bank[j+1:,j+1:].sum())
                assert cc-(T-low-up)==remaining
                stages_out.append([T,low,up,cc,remaining])
            ledgers.append(stages_out)
        assert ledgers[0][0][0]==(M-2)//2
        fs=frozenset(common_factors(M,ps))-{2}
        rows.append(dict(M=M,eta=residues[fs],thresholds=thresholds,stages=[[v[0][0],v[0][-1],v[1],v[2]] for v in stages2],
            mass=[sum(v[k] for v in stages2) for k in (1,2)],ledger=ledgers))
    a=b=0;cross=None
    for p in ps[10:]:
        a+=2*DEN//p;b+=-(-2*DEN//p)
        if a>DEN:cross=p*p;break
        assert b<=DEN
    return dict(rows=rows,all_M=[25,shells[-1][1]],divisor_patterns=len(residues),first_mass_gt_one=cross,
        model=model(ps),wheel_coprime={A:str(v) for A,v in base.items()})
if __name__=='__main__':emit('shield',run())

