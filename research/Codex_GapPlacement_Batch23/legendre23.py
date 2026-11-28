"""Whole-shell source-only rows with clipped-cell excess multiplicities."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction
import hashlib
import json
import math
import os
import subprocess
from native23 import OLD, WORK, build, receipt, source_path

ANCHORS=(30,60,210,420,840,2310)
def partitions(s):
    period=math.lcm(*ANCHORS)//2
    cuts=[0]+[i-(i+s*s//2)%period for i in range(6_500_000_000,s,6_500_000_000)]+[s]
    return [(s,a,b) for a,b in zip(cuts,cuts[1:])]

def main():
    exe=build("legendre23"); gaps=source_path()
    archive={r["S"]:r for r in json.loads((OLD/"legendre22.json").read_text())["rows"]}
    def scan(job):
        s,a,b=job
        raw=subprocess.check_output([exe,str(s),str(a),str(b-a),gaps])
        return job,raw
    jobs=[j for k in range(7,12) for j in partitions(10**k)]
    rows={}
    with ThreadPoolExecutor(max_workers=int(os.getenv("BATCH23_T1_WORKERS","4"))) as pool:
        futures=[pool.submit(scan,j) for j in jobs]
        for future in as_completed(futures):
            (s,a,b),raw=future.result()
            row=rows.setdefault(s,dict(owners=[[0]*5 for _ in range(2)],banks={},cells={},tiles=[]))
            row["tiles"].append([a,b,hashlib.sha256(raw).hexdigest()])
            for line in raw.decode().splitlines():
                tag,*v=line.split()
                if tag=="O":
                    target=row["owners"][int(v[0])]
                    for i,x in enumerate(v[1:]):target[i]+=int(x)
                elif tag=="B":
                    lane,h,T,Q=map(int,v);bank=row["banks"].setdefault(f"{1+2*lane}/{2<<h}",[0,0])
                    bank[0]+=T;bank[1]+=Q
                else:
                    assert tag=="H";A,l,h,tiles=map(int,v[:4])
                    counts={int(k):int(n) for k,n in (item.split(":") for item in v[4:])}
                    assert sum(counts.values())==tiles
                    row["cells"].setdefault(f"{A}/{1+2*l}/{2<<h}",Counter()).update(counts)
            print("shell tile",s,a,b,flush=True)
    for s,row in rows.items():
        assert row["owners"]==archive[s]["owners"] and sum(map(sum,row["owners"]))==s
        row["tiles"].sort()
        for key,hist in list(row["cells"].items()):
            A,l,h=map(int,key.split("/"));T,Q=row["banks"][f"{l}/{h}"]
            prime=row["owners"][l//2][0];floor=T-Q+sum(k*v for k,v in hist.items())
            total=((s+1)**2-2)//A-(s*s+1)//A+1
            assert sum(hist.values())==total and 0<=floor<=prime<=T
            if A in (210,840,2310) and h<=4:
                prior=archive[s]["charts"][f"{A}/{l}"]["sums"]
                assert floor==prior[2+(h==4)] and [T,Q]==prior[4+2*(h==4):6+2*(h==4)]
            row["cells"][key]=dict(hist=sorted(hist.items()),floor=floor,exact=prime,capture=str(Fraction(floor,prime)))
    receipt("legendre23",rows)
if __name__=="__main__": main()
