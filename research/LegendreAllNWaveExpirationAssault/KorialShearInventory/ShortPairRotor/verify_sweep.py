"""Recheck square-column and factor readings across the complete small interval."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from math import isqrt
import subprocess
import tempfile
from check_ladder import ladder
from check_square_grid import replay
from replay import cube_root

HERE = Path(__file__).resolve().parent


def digest(path):
    return sha256((HERE/path).read_bytes()).hexdigest()


def run(level):
    with tempfile.TemporaryDirectory(dir=HERE/".work") as dest:
        exe=Path(dest)/"grid"
        subprocess.run(["g++","-std=c++17",level,"-Wall","-Wextra","-Werror",
                        HERE/"grid_sweep.cpp","-o",exe],check=True,timeout=60)
        return subprocess.check_output([exe],timeout=150)



def compare(channels,n,prime_count,channels_A,old,stats,peaks,tally):
    assert len(channels)==42
    for j,m in enumerate((2,4,8)):
        for kind,sync in (("strip",0),("sync",1),("tensor3",0),("tensor",0)):
            off=14*j+7*sync
            B,D,F,Q,R,X3,X=channels[off:off+7]
            refund={"strip":0,"sync":0,"tensor3":X3,"tensor":X}[kind]
            assert 0<=X3<=X and 10*R<=3*(1<<60) and B>0
            removed=D-refund
            room=B-removed-F
            passed=room>0 and 10*room**2>3*Q
            measured=room>0 and (1<<60)*room**2>R*Q
            # The signed inventory is unchanged by removing only prime rows.
            assert room-prime_count<=0 or 10*(room-prime_count)**2<=3*Q
            ppm=((removed+F)*10**6+isqrt(3*Q*10**12//10))//B
            assert (ppm<10**6)==passed
            if kind=="tensor":
                # Report the exact-count cases separately. Keep the analytic
                # small-cost premise distinct from the finite test above.
                taper=stats.setdefault("cuts_"+str(m),Counter())
                taper["positive_residual"]+=int(Q>0)
                taper["zero_energy"]+=int(Q==0)
                taper["zero_energy_exact_count"]+=int(Q==0 and room==prime_count)
                taper["fully_discarded"]+=int(Q==F==0)
                taper["raw_small_cost"]+=int(50*(D+F)<=channels_A)
                taper["net_small_cost"]+=int(50*(D+F-X)<=channels_A)
                raw=B-D-F
                taper["corrected_miss_positive_residual"]+=int(
                    Q>0 and passed and (raw<=0 or 10*raw**2<=3*Q))
                assert room-isqrt(3*Q//10)<=prime_count
            stats[kind]+=int(passed)
            stats[kind+"_measured"]+=int(measured)
            tag=kind+"_M"+str(m)
            peaks[tag]=max(peaks.get(tag,(-1,0)),(ppm,n))
            if n in old:
                a=old[n]["physical"]["cuts"][j]
                assert a["M"]==m and a["tests"][kind][2:]==[B,removed,F,R,Q,1]
                tally["fold_python_rows"]+=1
        tally["paired_cuts"]+=1

def validate(first):
    tally=Counter()
    matched={c["n"]:c for c in json.loads((HERE/"receipt_square_grid.json").read_bytes())["rows"]}
    passes=[0]*4
    old={c["n"]:c for c in json.loads((HERE/"../BilateralRotorProbe/receipt_pivot.json").read_bytes())["rows"]}
    fold=Counter()
    peaks={}
    records=[]
    exact=[]
    for n,s in enumerate(first.splitlines(),1):
        k,b,z,size,unit,res,net,p,sq,j,s1,even,*channels=map(int,s.split())
        if n>=64:
            compare(channels,n,p,size,old,fold,peaks,tally)
        assert (n,cube_root(n),cube_root(n*n+2*n))==(k,b,z)
        floor=unit+res-net
        assert floor==p-j-s1 and floor-p<=0 and even<=0
        assert (floor>0)==(n!=7)
        if n in (1326,1331,4856,19708,20000):
            matched[n]=replay(n,tally,None)
            exact.append(ladder(matched[n],tally))
        if n in matched:
            case=matched[n]
            assert [unit,res,net+sq,sq,j,p,size]==case["physical"]
            for mode,control in [("delete",floor-p),("even",even)]:
                u,r,g,d=case[mode][:4]
                assert u+r+d-g==control
            tally["python_full_overlap"]+=1
        if n>=30:
            records.append((Fraction(floor,size),n))
            for mask in range(4):
                passes[mask]+=unit+res*(mask%2)>net+sq*(mask<2)
        tally["shells"]+=1
        tally["retained_addresses"]+=size
        tally["short_pairs"]+=j
        tally["singleton_charges"]+=s1
    assert tally["shells"]==20000 and tally["python_full_overlap"]>1024
    assert tally["paired_cuts"]==59811 and tally["fold_python_rows"]==3120
    frac,n=min(records)
    assert (frac,n)==(Fraction(9,607),1326)
    return dict(all_checks_ok=True,native_operator_receipts=tally,extra_rows=exact,
        bytes_sha256=sha256(first).hexdigest(),compared_flags=["-O2","-O3"],
        fold_passes=fold,fold_max_ppm_at=peaks,fold_control_passes=[0,0],
        passes_from_30=passes,zero_prime_control_passes=[0,0],
        pass_order=["raw","residual","square","both"],controls=["delete","even"],
        minimum_from_30=[n,frac.numerator,frac.denominator],nonpositive=[7])


def main():
    assert __debug__
    (HERE/".work").mkdir(exist_ok=True)
    paths=["fold_sweep.hpp","../BilateralRotorProbe/receipt_pivot.json","grid_sweep.cpp","verify_sweep.py","check_ladder.py","check_square_grid.py",
           "receipt_square_grid.json","../../replay.py"]
    pre={p:digest(p) for p in paths}
    assert pre[paths[1]]+"  receipt_pivot.json" in (HERE/"../BilateralRotorProbe/SHA256SUMS").read_text().splitlines()
    first=run("-O2")
    assert first==run("-O3")
    doc=validate(first)
    assert pre=={p:digest(p) for p in paths}
    doc["sources"]=pre
    print(json.dumps(doc,separators=(",",":"),sort_keys=True))


if __name__=="__main__":
    main()
