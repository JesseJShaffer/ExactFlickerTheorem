"""Compare fixed CarryStrip cuts, bilateral tests, and signed mixed-cell flows."""
from collections import Counter
import json
from fold import HERE, UNIT, load
from readout import channels, bill, result, weight, flow
from pair_test import tilted, projected
from whole import whole
from cross import scale_check


def cut(n,b,z,c,old,mode,rows):
    M=old[0]
    A,B=c["A"],c["B"]
    kept=[p for p in c["raw"] if p>2*M*(z if p>z else b)]
    removed=set(c["raw"]).difference(kept)
    def fee(key):
        return sum(c[key][p] for p in removed)
    D=fee("raw")
    core,res=bill(B,D,c["net"],kept,z,M)
    out={"strip":core}
    R,Q,F=core[5],core[6],core[4]
    if mode=="physical":
        assert (D,F,R,Q,core[0])==(old[1],old[4],old[5],old[6]+old[7],old[9])
    elif mode=="even":
        assert core[0]==old[10]
    for key in ("both","blind"):
        out[key]=bill(B+c["boost"],fee("raw_"+key),c[key],kept,z,M)[0]
    t,f=fee("o3"),fee("o4")
    assert D-t-f==fee("net")
    for name in ("positive","quadratic"):
        net={p:c["raw"][p]-c[name][p] for p in kept}
        out[name]=bill(B,D-fee(name),net,kept,z,M)[0]
        out[name+"_kept"]=bill(B,D,net,kept,z,M)[0]
    out["tensor3"]=result(B,D-t,F,R,Q)
    out["tensor"]=result(B,D-t-f,F,R,Q)
    out["unsigned"]=bill(B,D,c["raw"],kept,z,M)[0]
    if mode=="physical":
        assert out["unsigned"][0]==old[14]
    # The scalar conservation constraint fails for a raw rotor projection.
    qr=qs=0
    for p in kept:
        a0,a1,a2,a3=c["bins"][p]
        qr+=weight(p,z)*((a0-a2)**2+(a1-a3)**2)
        qs+=weight(p,z)*c["net"][p]**2
    edges=c["edges"]
    mix=edges[3]+edges[4]
    both=c["mirrors"]+mix
    keys=sorted(res)
    for name,links in (("mirror",c["mirrors"]),("mix3",edges[3]),("mix4",edges[4]),
                       ("mix",mix),("together",both),("adjacent",zip(keys,keys[1:]))):
        out[name]=flow(core,res,z,links)
    joint=out["together"]
    out["combined"]=result(B,D-t-f,F,R,joint[6],joint[7])
    oriented,flips,synced=tilted(n,rows,c,kept,removed,z,M)
    out.update(oriented)
    bad=projected(c,res,z,M,core)
    for name,v in out.items():
        if name not in ("both","blind","orient","orient_tensor","shift_tensor"):
            assert v[0]<=c["P"],(n,mode,name,v,c["P"])
        if mode!="physical":
            assert v[0]<=0,(n,mode,name,v)
    # Numerical proximity to the asymptotic ratio only. Test the two premises independently.
    uniform=[750*Q,(49*A+50*(B-A))**2,50*(D+F)<=A,10*R<=3*UNIT]
    return dict(M=M,tests=out,uniform=uniform,rotor_energy=qr,scalar_energy=qs,
                projected=bad,flips=flips,synchronized_pairs=synced)


def trial(row,tally):
    n=row["n"]
    b,z,T,rows,pairs,mixed,stats=load(n,tally)
    answer=dict(n=n,b=b,z=z,stats=stats)
    for mode in ("physical","delete","even"):
        c=channels(n,b,z,rows,pairs,mixed,mode,tally)
        recovery=[sum(c[tag].values()) for tag in ("positive","quadratic")]
        answer[mode]=dict(recovery=recovery,A=c["A"],C=c["B"]-c["A"],P=c["P"],pairs=c["pairs"],
            cross=c["cross"],whole=whole(c,z),cuts=[cut(n,b,z,c,o,mode,rows) for o in row["cuts"]])
        if mode=="physical":
            assert c["P"]==T["P"]
    tally["physical_shells"]+=1
    return answer


def prior():
    return json.loads((HERE.parent/"CarryStrip/receipt_strip.json").read_bytes())["rows"]


if __name__=="__main__":
    assert __debug__
    audit=Counter()
    checks=[trial(row,audit) for row in prior()]
    print(json.dumps(dict(all_checks_ok=True,scale=scale_check(),native_operator_receipts=audit,unit=UNIT,
        tests="margin pressure_ppm demand removed starts rate_num energy_num energy_scale_root".split(),
        uniform="numerator denominator cost_room rate_room".split(),rows=checks),
        separators=(",",":"),sort_keys=True))
