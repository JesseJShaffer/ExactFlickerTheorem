#!/usr/bin/env python3
"""Milestones 5 and 4. Run with python3 -B probe_growth.py OUT.json [tile width]."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

from growth_controls import audit_tight, geometry, rsc_key, trial_bank
from wide_clocks import root3
from probe_native_wave_turnover import prefix, unit_slots

HERE = Path(__file__).resolve().parent
GROUPS = ("all", "square_gap", "shell_first_marks")


def summary(table, total, heads):
    assert sorted(a for a in table if a>0)==heads
    seq = [table[a] for a in heads]
    for (n,m,t,f,s),(nn,mm,tt,ff,ss) in zip(seq,seq[1:]):
        assert n<=nn and m<=mm and s<=ss
    assert all((n==total)==(m>0)==(f==0) for n,m,t,f,s in table.values())
    y = next(a for a in heads if table[a][1]>0)
    assert y > heads[0]  # a failing smaller head certifies minimality
    prev = heads[heads.index(y)-1]
    return dict(count=total, y_min=y, predecessor=prev, min_margin=table[y][1],
                min_t=table[y][2], min_exact=seq[-1][1], EFT_OFF=table[-1][0],
                frozen_without_X=table[-2][0], frozen_with_X=seq[0][0],
                y37_count=table[37][0], y37_margin=table[37][1],
                by_head={str(a):table[a] for a in heads})


def parse_rows(text):
    scope,profiles,counts = {},[{} for _ in GROUPS],{}
    ends,flow = {},{}
    for line in text.splitlines():
        name,*words = line.split()
        a,b,*tail = map(int,words)
        if name=="s":
            scope[a]=(b,tail[0])
        elif name=="y":
            profiles[a][b]=tail
        elif name=="m":
            ends[rsc_key(a)]=[b,tail[0]]
        elif name=="f":
            flow.setdefault(rsc_key(a),{})[rsc_key(b)]=tail[0]
        else:
            assert name=="c"
            counts=dict(zip(("phi","last","live_waves","H","X","B","shifts"),[a,b,*tail],strict=True))
    return counts,scope,profiles,ends,flow


def evaluate(W,q,h,T,z,data,bank,counts):
    head,next_p = prefix(W,bank)
    heads=[p for p in bank if head[-1]<=p<=z]
    assert next_p==q and h<=q
    stats,scope,profile,ends,flow = parse_rows(data.decode())
    C,last = stats["phi"],stats["last"]
    assert last==T+h-1 and C==len(unit_slots(W,head))
    assert stats["shifts"]==T-1
    assert scope[0]==(T,1)
    first,gaps,selected = geometry(W,h,T,q)
    assert scope[1]==(gaps,first) and scope[2][0]==selected
    assert sum(k[0] for k in ends.values())==sum(k[1] for k in ends.values())==C
    row,col = Counter(),Counter()
    for a,vs in flow.items():
        for b,c in vs.items():
            row[a]+=c
            col[b]+=c
    assert sum(row.values())==C*(last-1)
    assert set(row)|set(col)==set(ends)
    for a,(start,end) in ends.items():
        assert row[a]+end==col[a]+start
    index_mass=row["P-1"]+ends["P-1"][1]
    assert stats["live_waves"]<=index_mass
    results={key:summary(profile[i],scope[i][0],heads) for i,key in enumerate(GROUPS)}
    for i,kind in enumerate(GROUPS):
        if i<2 or T == ((h+1)*(h+1)*q*q*W+3)//4:
            results[kind]["tight"]=audit_tight(W,h,z,profile[i],bank,counts)
    counts.update(wide_prime_balance=T, block_pure_turnover=T-1, indexedFlow=C*(last-1),
                  indexedRSC_rows=C*last, wave_trial_checks=last, square_gap_starts=gaps)
    return dict(W=W,next_prime=q,h=h,T=T,U=(T+h)*W-1,z=z,first_gap=first,
                tile_output_sha256=sha256(data).hexdigest(), wave_totals=stats,
                F47=dict(ends=ends,matrix=flow,births=col["P-1"]-flow["P-1"].get("P-1",0),
                         losses=row["P-1"]-flow["P-1"].get("P-1",0),P1=index_mass),
                **results)


def cases():
    for W,q in ((30,7),(210,11),(2310,13)):
        for h,b in ((2,2),(3,3),(3,2)):
            T=((b+1)*(b+1)*q*q*W+3)//4
            yield W,q,h,T,root3((T+h)*W-1),str(h)+("d" if b!=h else "")


def run(output,read):
    assert __debug__
    counts=Counter()
    bank=trial_bank(61000)
    results=[]
    for W,q,h,T,z,tag in cases():
        raw=read(W,h,T,z,tag)
        rec=evaluate(W,q,h,T,z,raw,bank,counts)
        rec["range_kind"]="same_as_dual" if tag=="3d" else "bypass"
        results.append(rec)
        print(W,tag,T,z,[(g,rec[g]["y_min"],rec[g]["min_margin"]) for g in GROUPS],flush=True)
    for a,b,c in zip(results[0::3],results[1::3],results[2::3]):
        assert a["z"]==c["z"] and a["T"]==c["T"]<b["T"]
        assert a["shell_first_marks"]["count"]==3*(a["next_prime"]-1)*a["W"]//2
        assert b["shell_first_marks"]["count"]==2*(b["next_prime"]-1)*b["W"]
    # Cross-check the previous W=210 dual discovery and the new W=210 triple endpoint.
    assert results[3]["all"]["y_min"]==37 and results[3]["all"]["EFT_OFF"]==563
    assert results[3]["T"]>=57173 and results[4]["T"]>=101597
    out=dict(all_checks_ok=True,native_operator_receipts=dict(counts),
             by_head_fields=["certified","min_margin","earliest_min_t","first_unresolved_or_0","sum_margin"],
             F47_end_fields=["first_wave","last_wave"],results=results)
    output.write_text(json.dumps(out,sort_keys=True,separators=(",",":"))+"\n")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    with TemporaryDirectory(prefix="jh-growth-") as d:
        exe=Path(d)/"scan"
        subprocess.run(["g++","-std=c++17","-Wall","-Wextra","-Werror","-O3",
                        HERE/"growth_scan.cpp","-o",exe],check=True)
        tile=sys.argv[2] if len(sys.argv)>2 else "1024"
        run(Path(sys.argv[1]),lambda W,h,T,z,tag: subprocess.check_output(
            [exe,str(W),str(h),str(T),str(z),tile]))

