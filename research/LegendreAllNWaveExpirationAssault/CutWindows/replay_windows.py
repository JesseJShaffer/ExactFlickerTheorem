"""Physical column traversal and a separate full species reconstruction."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"CrescentGrid"))
from replay_polar import roots
from replay_powers import frozen, pulse, towers, subsets, LARGE

FIELDS=("N k c bases G K P off split3 split4 rail clear clear_rail clear_label flat flat_errors "
        "deleted_rail deleted_clear doubled_rail twice_even_bits covered vacant").split()


def columns():
    with TemporaryDirectory(dir=HERE/".work") as tmp:
        exe=Path(tmp)/"columns"
        opt="-O2" if os.environ.get("PYTHONHASHSEED")=="17" else "-O3"
        subprocess.run(["g++","-std=c++17",opt,"-Wall","-Wextra","-Werror",
                        "windows.cpp","-o",exe],cwd=HERE,check=True,timeout=60)
        return subprocess.check_output([exe],cwd=HERE,timeout=165)


def address(n,ops,examples):
    L=n*n
    U=L+2*n
    k=n.bit_length()-2
    c=n-n//k-1
    tips={r**(2*j+1) for j,r in enumerate(roots(U),1) if r>=3}
    bank=frozen(n)
    bases=set()
    for p in bank[1:]:
        for j in range(1,n.bit_length()+1):
            a=p**j
            if a>n:break
            if a>c:bases.add(a)
    t=Counter(N=n,k=k,c=c,bases=len(bases))
    cond=defaultdict(Counter)
    blind=set()
    paid=set()
    by_lane=Counter()
    for i,x in enumerate(range(L+1+n%2,U+1,2)):
        block=i//k
        cell=(block,x%12 if x%3 else 0)
        # Full modular signature including nonunitary pairs for the blind mask.
        if any(pulse(d,x) for d in range(c+1,n+1)):
            blind.add(cell)
        if x in tips: continue
        F=towers(x,bank)
        digits=[prod(s) for s in subsets([b for p,b in F]) if prod(s)<=n]
        assert len(digits)*2==2**len(F)
        cmarks=[d for d in digits if all(a<=c or not pulse(a,d) for p,a in F)]
        flat=[d for d in digits if d<=c]
        late=[d for d in digits if d in bases]
        if late:paid.add(cell)
        prime=int(F==[(x,x)])
        bit=len(cmarks)%2
        assert bit==prime+len(late)
        assert all(pulse(d,x) for d in digits)
        assert cell in blind or (cmarks==flat and bit==prime)
        t.update(G=len(late),K=bit,P=prime,flat_errors=bit!=len(flat)%2,
                 twice_even_bits=2*bit*(len(F)%2==0))
        for lab in ["off","split3","split4","rail","flat","deleted_rail","doubled_rail"]:
            key={"off":0,"split3":x%3==2,"split4":x%4==1}.get(lab,cell[1])
            w=0 if lab=="deleted_rail" and prime else 1
            if lab=="doubled_rail":w=2*int(len(F)%2==0)
            cond[lab][block,key]+=w*(len(flat) if lab=="flat" else len(cmarks))
        ops["unitary_grid_count"]+=1
        ops["cut_short_count"]+=1
        if n<=142:
            ch=Q(1 if x%4==1 else -1,x*x)
            assert ch*bit==ch*(prime+len(late))
            ops["catalanWeightQ_"+str(x%4)]+=1
        if n==30 and 901<=x<=917:
            examples.append(dict(x=x,digits=sorted(digits),early=sorted(flat),low=sorted(cmarks),
                block=block,rail=cell[1],late=late,prime=prime,wave_slot_30=divmod(x,30),
                contacts=[[d,x//d] for d in digits],power_blocks=F))
        by_lane[cell]+=prime
    unclean={b for b,h in blind}
    for lab,values in cond.items():
        t[lab]=sum(v%2 for v in values.values())
    t["clear"]=sum(v%2 for (b,h),v in cond["off"].items() if b not in unclean)
    t["clear_rail"]=sum(v%2 for a,v in cond["flat"].items() if a not in blind)
    t["clear_label"]=sum(v%2 for a,v in cond["rail"].items() if a not in paid)
    t["deleted_clear"]=sum(v%2 for a,v in cond["deleted_rail"].items() if a not in blind)
    t["covered"]=len(unclean)
    t["vacant"]=sum(b not in unclean for b in range(n//k))
    for a,v in cond["flat"].items():
        if a not in blind:
            assert v%2==by_lane[a]%2
            ops["clear_column_read"]+=1
    return [t[x] for x in FIELDS]


def main():
    raw=columns()
    ns=list(range(30,3501))+LARGE
    fails=defaultdict(list)
    ops=Counter()
    total=Counter()
    samples=[]
    examples=[]
    margin={}
    for row,n in zip(raw.splitlines(),ns,strict=True):
        vals=list(map(int,row.split()))
        t=dict(zip(FIELDS,vals,strict=True))
        assert n==t["N"]
        k=n.bit_length()-2
        R=n//k+1
        c=n-R
        room=(R*R-1)//(2*(c+1))
        assert k==t["k"] and c==t["c"]
        assert t["K"]==t["P"]+t["G"] and t["G"]<=t["bases"]+room
        assert t["covered"]<=(R+1)//2+room
        assert t["vacant"]>=n//k-t["covered"]
        assert (k-2)*(n//k)<=2*(k-1)*t["vacant"]+2*k
        if n>=128:assert 4*t["vacant"]>=n//k
        if n<=230 or n in {568,1326,2310}:
            control=address(n,ops,examples)
            assert control==vals,(n,control,vals)
            total["independent_shells"]+=1
        assert t["clear"]<=t["clear_rail"]<=t["clear_label"]<=t["P"]
        assert t["off"]<=t["split3"]<=t["rail"]<=t["K"]
        assert t["deleted_rail"]<=t["G"] and t["deleted_clear"]==t["doubled_rail"]==0
        caps={"geometry":room+t["bases"],"unlabelled":room+(R+1)//2}
        if k>=16:
            caps["factorial"]=(((k-1).bit_length()+2)*(n+k)+2*n)//(k*k)
            total["scale_shells"]+=1
        for label,cap in caps.items():
            for field in ["off","split3","split4","rail"]:
                key=label+"_"+field
                a=t[field]-cap
                if a<=0:fails[key].append(n)
                margin[key]=min((a,n),margin.get(key,(a,n)))
        for field in ["clear","clear_rail"]:
            margin[field]=min((t[field],n),margin.get(field,(t[field],n)))
        ops.update(outer_cover=1,vacant_window_bound=1,rail_reading_floor=1)
        total.update(shells=1,positive=t["clear_rail"]>0,prime=t["P"],certified=t["clear_rail"],
                     coarse=t["clear"],flat_errors=t["flat_errors"])
        if t["off"]<=caps["geometry"] or n in LARGE+[210,568,1326,2310]:
            samples.append(dict(**t,prices=caps))
    return dict(all_checks_ok=True,native_operator_receipts=ops,summary=total,
        carriers="b=2, odd slots except odd-power tips. N=30..3500 and the nine listed extras.",
        extras=LARGE,controls="Deletion of P-1 or weight two on even distinct supports only, with physical late mask fixed.",
        off="Unsplit low bit in each k-slot window. Prices apply to the component cut only.",
        on="Two classes modulo three or #030 rails. clear_rail uses unlabelled geometric exclusion and d<=c.",
        worst_margin_N=margin,failures={k:dict(count=len(v),first=v[:23]) for k,v in fails.items()},
        examples=examples,samples=samples,sweep_sha256=sha256(raw).hexdigest(),
        sources={f:sha256((HERE/f).read_bytes()).hexdigest() for f in
                 ("windows.cpp","../CrescentGrid/pulse_bank.hpp","../CrescentGrid/replay_powers.py","../CrescentGrid/replay_polar.py")})


if __name__=="__main__":
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(",",":")))
