"""Cross-check the already measured cut, moving radius, and midpoint counts."""
from collections import Counter
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
from replay_polar import roots
from replay_powers import frozen, pulse, towers, subsets, LARGE

FIELDS = "N b c A P K G double mixed size_wrong size_read deleted even_twice early bases lag blocks".split()


def sweep():
    with tempfile.TemporaryDirectory(dir=HERE/".work") as tmp:
        exe=Path(tmp)/"cut"
        opt="-O2" if os.environ.get("PYTHONHASHSEED")=="17" else "-O3"
        subprocess.run(["g++","-std=c++17",opt,"-Wall","-Wextra","-Werror",
                        "cut_sweep.cpp","-o",exe],cwd=HERE,check=True,timeout=60)
        return subprocess.check_output([exe],cwd=HERE,timeout=220)


def by_address(n,ops,examples):
    L=n*n
    U=L+2*n
    tips={a**(2*j+1) for j,a in enumerate(roots(U),1)}
    bank=frozen(n)
    odd=[]
    for x in range(L+1,U+1):
        if pulse(2,x) or x in tips:
            if not pulse(2,x): odd.append(None)
            continue
        f=towers(x,bank)
        marks=[]
        for T in subsets(f):
            d=prod(a for p,a in T)
            if d<=n:
                assert pulse(d,x) and all(not pulse(p,x//d) for p,a in T)
                marks.append((d,max((a for p,a in T),default=1),len(T)))
        assert len(marks)==2**(len(f)-1)
        ops["unitary_grid_count"]+=1
        odd.append((x,f,marks))
    assert len(odd)==n
    powers=set()
    for p in bank:
        if p==2: continue
        d=p
        for _ in range(n.bit_length()):
            if d>n: break
            powers.add(d)
            d*=p
    def read(b,c):
        t=Counter(N=n,b=b,c=c,bases=sum(d>c for d in powers))
        labels=set()
        final=set()
        bits=[]
        for row in odd:
            if row is None or row[1][0][0]<=b:
                bits.append(0)
                continue
            x,f,marks=row
            bit=sum(a<=c for d,a,w in marks)%2
            short=sum(d<=c for d,a,w in marks)%2
            charged=[d for d,a,w in marks if w==1 and d>c]
            g=len(charged)
            assert g==sum(c<a<=n for p,a in f)
            prime=int(f==[(x,x)])
            bits.append(bit)
            t.update(A=1,P=prime,K=bit,G=g,double=g==2,mixed=g==1 and bit==0,
                     size_wrong=short!=bit,size_read=short,deleted=(bit-g)*(1-prime),
                     even_twice=2*(bit-g)*(len(f)%2==0))
            ops["cut_short_count"]+=1
            for d in charged:
                u=x//d
                M,y=(u+d)//2,(u-d)//2
                delta=M-n
                assert d in powers and d<=n<u and M-y==d and M+y==u and delta>=1
                assert x+y*y==M*M and 2*delta*u+x+(y-delta)**2==(n+2*delta)**2
                assert (M-y+1)*(M+y)==x+u
                if M-y<64: assert 2*sum(range(y,M+1))==x+u
                ops["trapezoid_restored"]+=1
                if x+2*d<=U:
                    assert y==isqrt(delta*(2*n+delta)-1)
                    assert 2*d*delta<(n-d+1)**2 and delta not in labels
                    labels.add(delta)
                    ops["return_top"]+=1
                    if n==210 and d>n//2:
                        examples["early_on_210"]=dict(N=n,W=30,wave=x//30,slot=x%30,
                             b=b,c=c,x=x,d=d,u=u,y=y,M=M,delta=delta,next_odd=x+2*d,blocks=f)
                else:
                    assert d not in final
                    final.add(d)
        k=n.bit_length()-2
        t["blocks"]=sum(sum(bits[i:i+k])%2 for i in range(0,n,k))
        t["lag"]=sum(sum(bits[i:i+k])%2 for i in range(n-k+1))
        t["early"]=len(labels)
        assert len(labels)+len(final)==t["G"]
        return [t[s] for s in FIELDS]
    return read


def main():
    raw=sweep()
    samples=[]
    total=Counter()
    ops=Counter()
    examples={}
    previous={}
    tested=[]
    for line in raw.splitlines():
        row=list(map(int,line.split()))
        assert len(row)==len(FIELDS)
        t=dict(zip(FIELDS,row))
        n,b,c=row[:3]
        if not tested or n!=tested[-1]:
            tested.append(n)
            previous={}
            z=roots(n*n+2*n)[0]
            read=by_address(n,ops,examples) if n<=110 or n in [207,210,568,1326,2310] else None
        if read:
            assert read(b,c)==row,(n,b,c,row,read(b,c))
            total["checked_independently"]+=1
        k=n.bit_length()-2
        r=n-c
        T=(r*r-1)//(2*(c+1))
        assert T>=0 and t["early"]<=T and t["G"]-t["early"]<=t["bases"]
        assert t["deleted"]<=0 and t["even_twice"]<=0
        assert t["K"]-t["G"]+2*t["double"]+t["mixed"]==t["P"]
        if b in previous:
            old=previous[b]
            gain=(t["K"]-t["G"])-(old["K"]-old["G"])
            assert c>old["c"] and 0<=gain<=2*(old["G"]-t["G"])
            ops["cut_total_step"]+=1
        previous[b]=t
        total.update(configs=1,deleted_positive=t["deleted"]>0,even_positive=t["even_twice"]>0)
        ops["return_price"]+=1
        if n*n+2*n < (c+1)**2*(b+1):
            assert t["K"]==t["P"]+t["G"]
            ops["cut_prime_exact"]+=1
        if b==2 and r==n//k+1:
            cap=t["bases"]+T
            assert t["K"]<=t["P"]+cap
            total.update(outer=1,outer_geometric=t["K"]>cap,outer_size_errors=t["size_wrong"],
                         outer_blocks=t["blocks"]>cap,outer_doubled=t["K"]>2*t["bases"])
            if k>=16:
                j=(k-1).bit_length()
                bound=((j+2)*(n+k)+2*n)//(k*k)
                assert t["K"]<=t["P"]+bound and t["P"]<=t["K"]
                ops["cut_count_interval"]+=1
                total.update(scaled_pass=t["K"]>bound)
                t["scale_cap"]=bound
        if n in [30,210,568,2310]+LARGE and b in {2,roots(n*n+2*n)[2] if n>=210 else 2}:
            if c in {z,max(z,n//(b+1)),n-n//k-1,n-n//(k+2),n-isqrt(n)}:
                samples.append(dict(t,room=T,base_plus_room=t["bases"]+T))
    assert tested==[*range(30,3501),*LARGE] and total["outer"]==len(tested)
    return dict(all_checks_ok=True,native_operator_receipts=ops,shells=len(tested),summary=total,
        controls="Delete primes or double even distinct support only. Size cutoff uses d<=c. Compare readings per address.",
        domain="30..3500 inclusive and LARGE samples. Screens and cuts are alternatives. Lag and aligned blocks are diagnostic only.",
        extra=LARGE,samples=samples,examples=examples,sweep_sha256=sha256(raw).hexdigest(),
        sources={s:sha256((HERE/s).read_bytes()).hexdigest() for s in
                 ("cut_sweep.cpp","../pulse_bank.hpp","../replay_powers.py","../replay_polar.py")})


if __name__=="__main__":
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(",",":")))
