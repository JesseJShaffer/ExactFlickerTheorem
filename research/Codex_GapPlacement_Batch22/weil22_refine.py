"""Bisect the quadrature panels of the zero-straddling Hann character comparison."""
from weil22_build import HERE, OLD, mp_spectrum, gmpy2
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from weil22_pivots import GRID, UNIT, PREC, eigencert, inverse_sobolev
from weil22_check import independent

def table(replay=False):
    work = HERE / ".work"
    work.mkdir(exist_ok=True)
    target = work / "weil22_mp_fine.cpp"
    exe = work / "weil22_mp_fine"
    code = (OLD / "weil_mp.cpp").read_text()
    for old,new in (
            ("k=-192;k<192","k=-384;k<384"),
            ("node.node/2)/64","node.node/2)/128"),
            ("node.weight/128","node.weight/256"),
            ("power(I(1)/8,16)","power(I(1)/16,16)"),
            ("l/16,1./64","l/32,1./128"),
            ("ldexp(1.,-42)","ldexp(1.,-48)"),
            ("mpfr_cmp_d(v.h,1e-23)","mpfr_cmp_d(v.h,1e-30)")):
        assert code.count(old)==1
        code=code.replace(old,new)
    target.write_text(code)
    subprocess.run(["g++","-O3","-std=c++17","-I"+str(Path(gmpy2.__file__).parent),str(target),
                    "-o",str(exe),"-l:libmpfr.so.6","-lgmp"],env=dict(os.environ,TMPDIR=str(work)),check=True)
    h,m,shape=12252240,512,"Hann"
    data=subprocess.check_output([exe,str(h),str(m),shape,"128"],input=mp_spectrum.gauss().encode())
    dst=HERE / "weil_columns" / "12252240_512_Hann_fine.tab"
    if replay: assert dst.read_bytes()==data
    else: dst.write_bytes(data)
    return data

def run(replay=False, from_columns=False):
    h,m,shape=12252240,512,"Hann"
    path=HERE / "weil_columns" / "12252240_512_Hann_fine.tab"
    data=path.read_bytes() if from_columns else table(replay)
    fine=[list(map(int,x.split())) for x in data.splitlines()]
    coarse=[list(map(int,x.split())) for x in (HERE / "weil_columns" / "12252240_512_Hann.tab").read_bytes().splitlines()]
    assert len(fine)==len(coarse)==m
    for a,b in zip(fine,coarse):
        assert len(a)==len(b)==10
        for j in range(0,10,2):
            assert max(a[j],b[j])<=min(a[j+1],b[j+1])
    _,count=independent(h,m,shape,fine)
    w=[r[4:6] for r in fine]
    g=[r[:2] for r in fine]
    eye=[[GRID,GRID]]+[[0,0]]*(m-1)
    sb=inverse_sobolev(m,3,g[0])
    results={k:eigencert(w,b) for k,b in (("gram_quotient",g),("sobolev_quotient",sb),("weil_eigenvalue",eye))}
    # A uniform ordinary lower bound and an integer Sobolev row upper bound
    # give a positive lower pivot even when the direct triangular filter is loose.
    old=results["sobolev_quotient"]
    cap=sb[0][1]+2*sum(max(abs(x),abs(y)) for x,y in sb[1:])
    lo_w=results["weil_eigenvalue"]["band"][0]
    transfer=lo_w*GRID//cap-1
    residual=lo_w*GRID-transfer*cap
    assert 0<transfer<old["band"][1] and residual>0
    results["sobolev_quotient"]=dict(band=[transfer,old["band"][1]],direct=old,
        min_pivot_numerator=residual*PREC**2, metric_max_upper_scaled=cap)
    out=dict(H=h,M=m,shape=shape,discriminant=-4,eigenvalue_scale=UNIT,gram_independent_count=count,
             spectra=results,sha256=hashlib.sha256(data).hexdigest())
    dest=HERE/"weil22_refined.json"
    receipt=(json.dumps(out,sort_keys=True,indent=2)+"\n").encode()
    if replay: assert dest.read_bytes()==receipt
    else: dest.write_bytes(receipt)
    print(dest.name,results,hashlib.sha256(receipt).hexdigest(),flush=True)

if __name__=="__main__":
    run("--replay" in sys.argv,"--from-columns" in sys.argv)
