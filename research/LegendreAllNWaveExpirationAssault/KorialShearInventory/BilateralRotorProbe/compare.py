"""Exact decision and fixed-rate ablation. Run after verify_replay.py."""
from math import isqrt
from pathlib import Path
import json
import sys
from whole import report


def fixed(v):
    margin,ppm,B,D,F,R,Q,s=v
    assert R*10<=3*2**60
    pressure=((D+F)*10**6+isqrt(3*Q*10**12//(10*s*s)))//B
    assert (pressure<10**6)==(B>D+F and 10*s*s*(B-D-F)**2>3*Q)
    assert pressure>=ppm
    return pressure


def read(path):
    a=json.loads(path.read_bytes())
    assert a["all_checks_ok"] and a["unit"]==2**60
    trials=a["rows"]
    assert [t["n"] for t in trials]==[*range(64,320),510,1024,2310,10000,30030,100003,510510]
    for t in trials:
        a,c=t["physical"],t["delete"]
        assert a["C"]==c["C"] and a["A"]==c["A"]+a["P"]
        for name in ("signed","raw","joint","mirror","mixed","positive","quadratic"):
            assert a["whole"][name][3:]==c["whole"][name][3:]
    report(trials)
    for mode in ("physical","delete","even"):
        print("Carrier",mode)
        table=[(t["n"],d) for t in trials for d in t[mode]["cuts"]]
        assert len(table)==789
        for j in range(3):
            cuts=table[j::3]
            assert all(d['M']==2**(j+1) for _,d in cuts)
            raw=[d['uniform'] for _,d in cuts]
            bad=[(i,d['projected']) for i,d in cuts]
            print("M",2**(j+1),"unqualified shortcut below 1",sum(x<y for x,y,_,_ in raw),
                  "D+F room",sum(z for _,_,z,_ in raw),"rate room",sum(z for _,_,_,z in raw))
            print("Projected norm failures",sum(p["invalid_cs"] for _,p in bad),
                  "false floors",sum(p["overcounts"] for _,p in bad),
                  "first",next(((n,p["margin"]) for n,p in bad if p["overcounts"]),None))
            print("test  finite-pass  fixed-rate-pass  largest-fixed-ppm  N-at-max  last-finite-ppm  last-fixed-ppm")
            for key in sorted(cuts[-1][1]["tests"]):
                v=[(n,d["tests"][key]) for n,d in cuts]
                fixeds=[(fixed(u),n) for n,u in v]
                count=sum(u[0]>0 for _,u in v)
                paid=sum(f<10**6 for f,_ in fixeds)
                if mode!="physical":
                    assert count==paid==0
                print(key,count,paid,*max(fixeds),v[-1][1][1],fixeds[-1][0])
        if mode=="physical":
            for M in (2,4,8):
                sub=[d['tests'] for n,d in table if d['M']==M]
                print("M",M,"paired vs shuffled (ppm) lower/equal/higher",*(
                    sum(test(fixed(t["orient_tensor"]),fixed(t["shift_tensor"])) for t in sub)
                    for test in (int.__lt__,int.__eq__,int.__gt__)))
            for key in ("strip","tensor","together","combined","orient","orient_tensor"):
                print(key,"fixed-rate misses",[(n,d['M']) for n,d in table if fixed(d["tests"][key])>=10**6])
        print()


if __name__=="__main__":
    assert __debug__
    read(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("receipt_pivot.json"))
