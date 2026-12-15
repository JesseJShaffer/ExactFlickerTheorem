"""Finite diagnostic for the signed owner price, with both ablations fixed in advance."""
from collections import Counter
from fractions import Fraction as Q
import json
from check_constants import constant_check
from paired_pressure import UP, control, record_rows, pair_read, tick_read, floor


def widths(n,data,base):
    b,s,z,T,cols,early,high,twin,bank,by_owner,by_slot,credit=data
    out={}
    for mode in ("early","fixed","twin"):
        charges={}
        for p,rows in cols.items():
            charges[p]=[((p+u)//2,(1-high[i])*(twin[i] if mode=="twin" else 1))
                        for u,i in rows if mode=="early" or i not in early]
        if mode=="early":
            w=sum((Q(1,p-1) for p in bank if s<p<=z),Q(0))
        else:
            w=max(sum((Q(1,p-1) for p,col in charges.items()
                       if sign*sum(f for _,f in col)>0),Q(0)) for sign in [-1,1])
        supply=T["parity_B"] if mode=="twin" else base["coupled"][mode]["supply"]
        out[mode]={}
        for div in (1,2,4):
            cost=loose=Q(0)
            for p,seq in charges.items():
                h=max(1,n//(div*p))
                v=tick_read(n,z,h,[seq],Q(1,p-1),None)
                area=Q((p-1)*v["occupied"],h*h)
                cost+=area*v["Q"]
                loose+=area*v["off"]
            lower=floor(supply,w*cost)
            if div==4:
                assert lower==base["coupled"][mode]["prime_floor"]
            if mode=="twin":
                assert lower==0
            else:
                assert lower<=T["P"]
            out[mode][str(div)]=dict(signed=lower,unsigned=floor(supply,w*loose))
    return out


def run():
    test=constant_check()
    empty=control()
    previous=json.loads((UP/"StrikeEnergySupply/receipt_strike.json").read_bytes())
    old={r["n"]:r for r in previous["rows"]}
    assert len(old)==72
    cases=sorted(set(range(64,320)) | set(old))
    totals=Counter()
    rows=[]
    for n in cases:
        data=record_rows(n,totals)
        b,s,z,T,cols,early,high,twin,bank,by_owner,by_slot,credit=data
        # Synthetic rows retain weights and have no physical-pair interpretation.
        shadow=pair_read(n,data,"twin",totals)
        direct=pair_read(n,data,"real",totals)
        ablated=pair_read(n,data,"unsigned",totals)
        assert direct["terminal"]["charge"]<=ablated["terminal"]["charge"]
        assert direct["terminal"]["floor"]>=ablated["terminal"]["floor"]
        assert shadow["terminal"]["floor"]<=0
        row=dict(n=n,b=b,s=s,z=z,P=T["P"],L=T["lift"],extra=credit["real"],
                 on=direct,off=ablated,twin=shadow)
        if n in old:
            assert T["P"]==old[n]["P"] and T["b_rows"]==old[n]["occupancy"]
            row["windows"]=widths(n,data,old[n])
        if n==80:
            witness=[]
            for i in by_owner[11]:
                x=n*n+i
                u=x//11
                witness.append([x,*divmod(x,30),u,11+u,1-high[i],int(i not in early)])
            assert [e[4] for e in witness]==[594,598,600,604,606]
            row["placed_11"]=witness
        if n==510510:
            assert 670000<=direct["terminal"]["ratio_ppm"]<670100
            assert 1672900<=shadow["terminal"]["ratio_ppm"]<1673000
        rows.append(row)
    summary={}
    for style in ["on","off","twin"]:
        scores=[r[style]["terminal"] for r in rows]
        peak=max(rows,key=lambda r:r[style]["terminal"]["ratio_ppm"])
        summary[style]=dict(floor_positive=sum(c["floor"]>0 for c in scores),
            price_under_one=sum(c["ratio_ppm"]<1000000 for c in scores),
            peak=[peak["n"],peak[style]["terminal"]["ratio_ppm"]])
    summary["widths"]={key:{str(d):sum(r["windows"][key][str(d)]["signed"]>0
        for r in rows if "windows" in r) for d in [1,2,4]} for key in ["early","fixed","twin"]}
    print(json.dumps(dict(count=len(rows),all_checks_ok=True,native_operator_receipts=totals,
        constant_check=test,control=empty,summary=summary,rows=rows),indent=2,sort_keys=True))


if __name__=="__main__":
    run()
