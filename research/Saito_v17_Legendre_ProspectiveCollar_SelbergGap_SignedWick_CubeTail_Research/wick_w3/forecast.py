"""Seal the signed prime-prefix scores. Only divisor frequencies enter this file."""
import json
from decimal import Decimal, localcontext
from pathlib import Path
import subprocess
import tempfile
from hashlib import sha256

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
SHAPES=("W0","W1_tent","W2_quadratic_v16_W1")
BINARY=None

def binary():
    global BINARY
    if BINARY is None:
        name="saito_v17_wick_"+sha256((HERE/"wick.cpp").read_bytes()).hexdigest()[:20]
        BINARY=Path(tempfile.gettempdir())/name
        if not BINARY.exists():
            with tempfile.TemporaryDirectory() as td:
                temp=Path(td)/"receiver"
                subprocess.run(["g++","-O3","-std=c++17",str(HERE/"wick.cpp"),"-o",str(temp)],check=True)
                temp.replace(BINARY)
    return str(BINARY)

def execute(n,m,q,cap,wheel=1,center=False,trace=False):
    args=(n,m,q,cap,wheel,int(center),int(trace))
    output=subprocess.check_output([binary(),*map(str,args)],text=True)
    rows,prefix=[],[]
    for s in output.splitlines():
        fields=s.split()
        v=list(map(int,fields[1:]))
        if fields[0]=="R":
            k,z,a,b,cz,final=v
            rows.append(dict(shape=SHAPES[k],z=z,last_positive_units=a,first_nonpositive_units=b if z<cap else None,
                             head_score=final,centered_separable_z=cz if center else None))
        elif fields[0]=="P":prefix.append(v)
        elif fields[0]=="A":
            queries,period,nodes,labels=v
            assert labels==0 and period<=q
    return dict(N=n,M=m,Q=q,head_cap=cap,wheel=wheel,scope="SINGLE_SHELL" if m==1 else f"MULTI_SHELL_CHAIN({m})",
                shapes=rows,allowed_progression_queries=queries,largest_raw_period=period,tree_nodes=nodes,
                target_label_queries=labels),prefix

def logratio(n,z):
    # Decimal ln is specified to return correctly rounded HALF_EVEN.
    with localcontext() as c:
        c.prec=52
        top=Decimal(2*n).ln(); bot=Decimal(z).ln()
        lo=(top.next_minus()/bot.next_plus()).next_minus()
        hi=(top.next_plus()/bot.next_minus()).next_plus()
        return [str(lo),str(hi)]

def dump(path,obj):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(obj,sort_keys=True,separators=(",",":"))+"\n")

def f5():
    out=[]
    for n in [16384,32768,65536]:
        row,_=execute(n,1,2*n,2*n,center=True)
        for r in row["shapes"]:
            z=r["z"]
            r.update(s_enclosure=logratio(n,z),s_lt_3_over_2=(2*n)**2<z**3,
                     above_cube_boundary=z**3>n*n+2*n)
        out.append(row)
    return dict(id="F5",evidence_class="PROSPECTIVE_SEALED",target_label_queries=0,rows=out)

def horizons(n):
    confirmed={};trace=[]
    for m in range(1,n+1):
        q=2*m*n+m*m
        r,_=execute(n,m,q,n+m)
        scores=[s["head_score"] for s in r["shapes"]]
        trace.append([m,*scores])
        for k,(name,score) in enumerate(zip(SHAPES,scores)):
            if name not in confirmed and score>0:
                confirmed[name]=dict(M=m,head=n+m,score=score,Q=q,scope=r["scope"])
        if len(confirmed)==len(SHAPES):
            return dict(N=n,first=confirmed,exhaustive_integer_M_scores=trace,target_label_queries=0)
    raise RuntimeError("horizon unresolved")

def f6():
    return dict(id="F6",evidence_class="PROSPECTIVE_SEALED",target_label_queries=0,
                convention="global integer tent N min(u,H-u); quadratic u(H-u); H=(N+M)^2-1-N^2",
                rows=[horizons(n) for n in (2048,4096,8192)])
if __name__=="__main__":
    dump(ROOT/"forecasts/F5.json",f5())
    dump(ROOT/"forecasts/F6.json",f6())
