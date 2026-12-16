"""Consecutive-shell check of the signed formula and six progressively screened rules."""
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
import json
import os
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
SAMPLES=[30030,50000,100003,250007,510510,1000000,2000000]
METHODS=("both_selectors","u_only","orientation","first_pair","least_u_orientation","both_axes")
def run():
    with tempfile.TemporaryDirectory(dir=HERE/".work") as folder:
        exe=Path(folder)/"prefix"
        flag="-O2" if os.environ.get("PYTHONHASHSEED")=="17" else "-O3"
        subprocess.run(["g++","-std=c++17",flag,"-Wall","-Wextra","-Werror",
                        "prefix_sweep.cpp","-o",exe],cwd=HERE,check=True,timeout=60)
        return subprocess.check_output([exe],timeout=210)

def extremes(pairs):
    lo,hi=min(pairs),max(pairs)
    return {"min":[str(lo[0]),lo[1]],"max":[str(hi[0]),hi[1]]}

def read(raw):
    items=[]
    for line in raw.splitlines():
        nums=list(map(int,line.split()))
        assert len(nums)==54
        n,b,z,c,A,L,P,G,Y,R,dead,even=nums[:12]
        assert b**3<=n<(b+1)**3 and z**3<=n*n+2*n<(z+1)**3
        assert (z+1)*c**3<=n*n+2*n<(z+1)*(c+1)**3
        assert dead<=0 and even<=0
        runs={a:dict(zip(("first","twice_b","cube","full","none"),nums[12+5*i:17+5*i]))
              for i,a in enumerate(METHODS)}
        for a in METHODS:
            assert runs[a]["none"]==L-G and runs[a]["none"]<=runs[a]["full"]<=P
        assert runs["both_selectors"]["full"]==L-Y
        assert runs["both_axes"]["full"]==P
        main,grid,plain,fourth,l3,l4,l5,del0,even0,bonus,pos,neg=nums[-12:]
        assert pos-neg==grid and main-grid==plain+fourth
        assert main-grid+l3+l4+l5==P and del0==-(l3+l4+l5) and even0<=0
        assert bonus<=5*l5
        loss5=5*(l3+l4+l5)-bonus
        assert 0<=loss5<=20*(2*n//b-2*n//z+z-b)
        items.append(dict(n=n,b=b,z=z,c=c,A=A,supply=L,P=P,gross=G,projected=Y,radial=R,
             radial_delete=dead,radial_even=even,runs=runs,main=main,grid=grid,
             positive_grid_rows=pos,negative_grid_rows=neg,plain=plain,quartic=fourth,
             loss=[l3,l4,l5],signed=main-grid,signed_delete=del0,signed_even=even0,
             sharpened_times5=5*(main-grid)+bonus,sharpened_loss_times5=loss5,
             sharpened_delete_times5=5*del0+bonus,sharpened_even_times5=5*even0))
    assert [r["n"] for r in items]==[*range(30,20001),*SAMPLES]
    return items

def results(items):
    out={"shells":len(items),"addresses":sum(e["A"] for e in items)}
    for a in METHODS:
        out[a]={j:sum(e["runs"][a][j]>0 for e in items) for j in ("none","twice_b","cube","full")}
        out[a]["cut_over_b"]=extremes([(Fraction(e["runs"][a]["first"],e["b"]),e["n"])
                                        for e in items if e["runs"][a]["full"]>0])
    for a in ("signed","plain","sharpened_times5","signed_delete","signed_even",
              "sharpened_delete_times5","sharpened_even_times5"):
        out[a+"_pass"]=sum(e[a]>0 for e in items)
    assert all(e["main"]>0 for e in items)
    out["charge_ratio"]=extremes([(Fraction(e["grid"],e["main"]),e["n"]) for e in items])
    out["unsigned_row_ratio"]=extremes([(Fraction(e["positive_grid_rows"]+e["negative_grid_rows"],
                                                e["main"]),e["n"]) for e in items])
    out["sharpened_ratio"]=extremes([(Fraction(e["sharpened_times5"],5*e["P"]),e["n"]) for e in items])
    out["radial_pass"]=sum(e["supply"]>e["radial"] for e in items)
    return out

if __name__=="__main__":
    assert __debug__
    payload=run()
    readings=read(payload)
    print(json.dumps(dict(all_checks_ok=True,protocol="integer #171 / quotient pulse / PrimeEX",
          first=30,last=20000,extra=SAMPLES,
          native_operator_receipts={"axis_depth_linear":sum(e["A"] for e in readings),
              "signal_row":sum(e["A"] for e in readings),
              "signed_signal_conservation":len(readings),
              "fifth_price":sum(e["A"] for e in readings),
              "dual_count_exact":len(readings)},
          generated_stream_sha256=sha256(payload).hexdigest(),
          bank_sha256=sha256((HERE/"pulse_bank.hpp").read_bytes()).hexdigest(),
          cpp_sha256=sha256((HERE/"prefix_sweep.cpp").read_bytes()).hexdigest(),
          consecutive=results(readings[:-7]),all_samples=results(readings),
          cases=[r for r in readings if r["n"]<=501 or r["n"] in [1161,1326,2310,10000,20000,*SAMPLES]]),
          sort_keys=True,separators=(",",":")))
