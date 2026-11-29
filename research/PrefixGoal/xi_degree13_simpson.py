"""Exact P36 arithmetic for the five new ξ moments and fourteen Jensen signs."""
import argparse
import ast
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[1]
sys.path.insert(0,str(REPO/"Python"/"grh_stage10_research"))
import emit_grh15_xi_prefix_bands as fp
from emit_grh12_xi_deg4to8_cert import xi_m4_hi36_py

S=fp.P36
FRESH=(6,8,9,10,13)
KEPT=tuple(k for k in range(13) if k not in FRESH)


def panels(keys,blocks,panels_per_block,step,historical):
    """The shared theta node is evaluated once. Each bin closes on a physical endpoint."""
    assert step%2==0 and 8*panels_per_block<2**13 and step//2<=S//10
    width=2*panels_per_block*step
    lower={k:0 for k in keys};upper=lower.copy()
    e_step=fp.exp_pos36_small(step//2,step//2)
    sums=[]
    for t in range(blocks):
        a=t*width
        e_half=fp.exp_pos36_any(a//2,(a+1)//2)
        e_two=fp.exp_pos36_any(2*a,2*a)
        local=[[0,0] for _ in keys]
        for i in range(2*panels_per_block+1):
            addr=a+i*step
            weight=fp.simp_weight(panels_per_block,i)
            left,right=fp.xi_phi_node36_win(*e_half,*e_two,*e_step,i)
            if historical:
                # Match the historical vector recurrence's rounding at every multiplication.
                u2,v2=fp.lo_sq36(addr),fp.hi_sq36(addr)
                pl=ph=S
                powers={}
                for k in range(13):
                    if k in keys:powers[k]=(pl,ph)
                    pl=fp.lo_mul36(pl,u2);ph=fp.hi_mul36(ph,v2)
            else:
                powers={k:(fp.lo_pow36(8,addr,2*k),fp.hi_pow36(8,addr,2*k)) for k in keys}
            for (l,r),pair in zip(powers.values(),local):
                pair[0]+=weight*fp.lo_mul36(l,left)
                pair[1]+=weight*fp.hi_mul36(r,right)
        for k,(l,r) in zip(keys,local):
            lower[k]+=l*step//(3*S);upper[k]+=fp.ceil_div(r*step,3*S)
        sums.append(local)
    B=blocks*width
    e2B=fp.exp_pos36_any(2*B,2*B)
    xb=fp.lo_mul36(fp.PI_LO36,e2B[0])
    e45=fp.exp_pos36_any(9*B//2,(9*B+1)//2)[1]
    em=fp.exp_neg36_bracket(xb,xb+1)[1]
    e2tlo=fp.exp_pos36_any(S,S)[0]
    rows={}
    for k in keys:
        candidates=[]
        for u100 in range(50,125,5):
            u=u100*(S//100);l,r=fp.exp_pos36_any(2*u,2*u)
            twoA=2*fp.lo_mul36(fp.PI_LO36,l)
            expo=fp.hi_mul36(fp.PI_HI36,fp.hi_mul36(2*u-S,r))
            if twoA<=25*S//2 or expo>128*S:continue
            assert 2*k<256 and S//2<=u<=2*S and 7*fp.lo_mul36(fp.PI_LO36,e2tlo)//2>0
            m4=xi_m4_hi36_py(k,u,l,r,e2tlo)
            candidates.append((fp.xi_err_simp_hi36(m4,B,step),u100,m4))
        err,u100,m4=min(candidates)
        tail=fp.xi_err_right_hi36(k,B,1,1,xb,e45,em)
        rows[k]=dict(simpson=[lower[k],upper[k]],fourth_derivative_upper=m4,
                     error=err,right_tail=tail,tangent_hundredths=u100,
                     moment=[lower[k]-err,upper[k]+err+tail])
    return dict(windows=blocks,panels_per_window=panels_per_block,
                halfstep_p36=step,upper_limit_p36=B,raw_p36=rows,
                weighted_window_sums_sha256=hashlib.sha256(json.dumps(sums,separators=(',',':')).encode()).hexdigest())


def run():
    if not __debug__:raise RuntimeError("Integer guards require assertions")
    old=panels(KEPT,4,850,S//5000,True)
    source=REPO/"RiemannHypothesis"/"Research"/"XiRow0Deg9To12JensenTheorem.lean"
    hist=ast.literal_eval(re.search(r"def xi12_moms13 : List .*? := (\[.*?\])",source.read_text(),re.S)[1])
    assert len(hist)==13
    for k in KEPT:assert list(hist[k])==old["raw_p36"][k]["moment"]
    new=panels(FRESH,25,750,S//25000,False)
    moments=[(new if k in FRESH else old)["raw_p36"][k]["moment"] for k in range(14)]
    for k in FRESH[:-1]:assert hist[k][0]<moments[k][0]<=moments[k][1]<hist[k][1]
    nodes=json.loads((HERE/"finite_prefix_nodes.json").read_bytes())["rows"]["xi"]["13"]["nodes"]
    xs=[Fraction(n,q) for n,q in nodes]
    assert len(xs)==14 and all(a<b for a,b in zip(xs,xs[1:])) and xs[-1]<0
    # Two independently coded sign evaluations. The second scales the exact row by (26)!/P36.
    margins=[]
    omitted={k:[] for k in FRESH if k<13}
    for j,x in enumerate(xs):
        weights=[(-1)**(13-j)*math.comb(13,k)*math.factorial(k)*x**k/Fraction(math.factorial(2*k)*S) for k in range(14)]
        lows=[min(a*w,b*w) for w,(a,b) in zip(weights,moments)]
        val=sum(lows)
        assert val>0,(j,val)
        margins.append(str(val))
        p,q=-nodes[j][0],nodes[j][1]
        pos=neg=0
        for k,(lo,hi) in enumerate(moments):
            monomial=math.comb(13,k)*math.factorial(k)*(math.factorial(26)//math.factorial(2*k))*p**k*q**(13-k)
            if (13-j+k)%2:neg+=hi*monomial
            else:pos+=lo*monomial
        assert pos-neg==val*S*math.factorial(26)*q**13
        for k in omitted:
            if val-lows[k]+min(weights[k]*bound for bound in hist[k])<=0:
                omitted[k].append(j)
    assert all(omitted.values())
    receiver=(HERE/"XiSimpsonSigns.lean").read_text()
    for name,expected in (("rawBands",moments),("nodeMagnitudes",[(-n,q) for n,q in nodes])):
        body=re.search(r"def "+name+r" : List .*? :=\s*(\[.*?\])",receiver,re.S)
        assert body and list(map(tuple,ast.literal_eval(body[1])))==list(map(tuple,expected))
    return dict(scale=S,fresh_orders=FRESH,kept_orders=KEPT,retained_grid=old,
                refined_grid=new,nodes=nodes,signed_jensen_lower=margins,
                failed_node_indices_when_one_refinement_is_withdrawn=omitted)


def check_lean():
    """Kernel-check physical bands, all signs and the complete degree-13 triangle."""
    subprocess.run([sys.executable, "-B", str(HERE/"xi_kernel_windows.py")], check=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--lean-check",action="store_true")
    args=parser.parse_args()
    if args.lean_check:
        check_lean()
        sys.exit(0)
    data=(json.dumps(run(),sort_keys=True,indent=2)+"\n").encode()
    dst=HERE/"xi_degree13_simpson.json"
    if args.check:
        if dst.read_bytes()!=data:raise ValueError("P36 certificate replay differed")
    else:dst.write_bytes(data)
    print(dst.name,hashlib.sha256(data).hexdigest())
