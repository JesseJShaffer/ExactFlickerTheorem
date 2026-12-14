"""Run with python3 -B replay.py. Print one deterministic exact JSON receipt."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

from moments import Q, SCALE, TILTS, SEVEN, THREE, ticks, tables, cell, parent, lag
from tilt_interval import certificate
from wave_grid import (stages, rails, lift, physical, promoted, parent_reads,
                       addressed_event, cross_lag)

HERE = Path(__file__).resolve().parent
MISSION = "P4-TP-V352B-ZEROTAIL-TWOMERGE"
PINS = {
    "v3_51A_TwinPrimes_SignedTail_Survey3_Lab/receipt_v3_51A.json":
        "8ff755d195cfba96980f229ef68662b833709c4aabf48c7944167efbb599544d",
    "TwinGrowthAndResonanceLocks/receipt_growth.json":
        "e32a93bbd13eff0f3cd80f02f306ea81a2fd8c566c2f7bb96205ad80e23e4293",
    "TwinWakeAndBitmapRuns/receipt_twin_wake_bitmap.json":
        "e608e20a41f922d49439900a653e17b42b7a836a3b80850199e79c75c28f7c6f"
}


def reject(value):
    raise ValueError(value)


def reference(file):
    raw = (HERE.parent/file).read_bytes()
    assert sha256(raw).hexdigest()==PINS[file]
    result = json.loads(raw,parse_float=reject,parse_constant=reject)
    assert result["all_checks_ok"]
    return result


def encode(obj):
    if isinstance(obj,Q):
        return [obj.numerator,obj.denominator]
    raise TypeError(type(obj))


def fmt(x,n=10):
    s = int("1"+"0"*n)
    y = round(x*s)
    return ("-" if y<0 else "")+str(abs(y)//s)+"."+str(abs(y)%s).zfill(n)


def same(label,x,ref):
    n = len(ref.split(".")[1])
    assert fmt(x,n)==ref,(label,fmt(x,n),ref)


def joint(g,d=1):
    return Counter(zip(g,g[d:]+g[:d]))


def grid():
    # This evaluator never sees the survey or stored moments.
    bank = stages()
    assert bank[-1]==41
    base = bytes([1])
    cycles, masks, lag_data, logs = {}, {}, {}, []
    period = 1
    for p in bank:
        if p==41:
            break
        prior = period
        period *= p
        meta = dict(p=p,period=period,rails=sorted(rails(p)))
        if p<=23:
            before = base
            base, lengths = lift(base,p)
            assert sum(base)==period
            if p==5:
                cycles[p] = joint(base)
                continue
            c,b = physical(base,lengths)
            assert sum(c,Counter())==joint(base)
            if p>=17:
                counts = cross_lag(before,p,b)
                lag_data[p]=((joint(before,2),joint(before,3)),sum(b,Counter()),b)
                meta.update(buckets=[sum(h.values()) for h in b],lag_source_types=list(counts))
            if p==19:
                meta["physical_example"] = addressed_event(before,p)
            if p==23:
                # Compare the compressed engine with the entire explicit board.
                assert promoted(before,(p,),workers=1)[0]==c
        else:
            c,processing = promoted(base,tuple(q for q in bank if 23<q<=p))
            meta.update(processing)
        hist = sum(c,Counter())
        nx = sum(cycles[bank[bank.index(p)-1]].values())
        assert sum(hist.values())==(p-2)*nx
        assert sum(n*x for (x,y),n in hist.items())==period
        assert all(h==Counter({(y,x):n for (x,y),n in h.items()}) for h in c)
        cycles[p],masks[p]=hist,c
        meta.update(old_period=prior,channels=[sum(h.values()) for h in c])
        logs.append(meta)
    return bank,cycles,masks,lag_data,logs


def flags(v):
    o2,o3 = v["oldCh2"],v["oldCh3"]
    return dict(zero_tail_bypass_pass=v["D_no_tail"]>0,zoneR_signed_neg=v["zoneR_signed"]<0,
        T0_q00_clears=v["T0_q00"]<=v["cush_2_13"],T0_clears=v["T0"]<=v["cush_2_13"],
        zoneRPos_clears=v["zoneRPos"]<=v["cush_2_13"],delta_exact=v["delta_sup"]>=v["delta_sup_2merge"],
        sink_full_pass=o2+o3<=v["mshift_sq"],sink_2merge_lb_beats_23=v["sink_room"]>=0,
        sink_2merge_lb_beats_2=o2<=v["ms_2merge_lb"],dilution_beats_2=o2<=v["dilution"],
        dilution_beats_23=o2+o3<=v["dilution"],oldCh3_neg=o3<0,oldCh2_lt_inner=o2<v["oldCh2_inner"],
        bulk_plus_lag1_neg=v["bulk_plus_lag1"]<0,res_e_neg=v["res_e"]<0,
        res_e_beats_bulk=v["res_e"]+v["bulk_term"]<0,no_tail_contract_pass=v["D_no_tail"]>0)


def evaluate():
    bank,cycles,cols,lag_data,logs = grid()
    rows,lag_rows,outer,counts = [],[],[],{}
    assert SCALE == int("1"+"0"*20)*int("1"+"0"*20)
    period = bank[0]
    for u,p in zip(bank,bank[1:]):
        X = cycles[u]
        step = f"{u}->{p}"
        nx = sum(X.values())
        ny = nx*(p-2)
        read = parent_reads(X,period,p)
        counts[step] = dict(Ch2=sum(read[2].values()),isolated=sum(read[3].values()),
                            types=len(X),parent_count=nx)
        period *= p
        width = max(x+y for x,y in X)
        if p==41:
            # No child histogram assumed or inferred here.
            for theta in SEVEN:
                v = parent(X,p,read,ticks(theta*ny/period,width))
                ratio = v["res_e"]/v["bulk_term"]
                assert ratio<0
                outer.append(dict(theta=str(theta),ratio=ratio,ratio_dec=fmt(ratio),
                                  res_e=v["res_e"],bulk=v["bulk_term"],ratio_inner=v["R_Ch2_MX_cancelled"]))
            continue
        Y = cycles[p]
        assert cols[p][0]==read[0] and sum(cols[p][2].values())==counts[step]["Ch2"]
        cert = certificate(p,X,cols[p],read[3],period)
        counts[step]["interval"] = cert
        # Checkers can recover the forms from each four-channel histogram and X_5.
        counts[step]["child_histograms"] = [[[x,y,n] for (x,y),n in sorted(h.items()) if n]
                                            for h in cols[p]]
        table = tables(Y)
        width = max(width,len(table)-2)
        bp = p-2*min(rails(p))
        for theta in TILTS:
            g = ticks(theta*ny/period,width)
            v = cell(p,X,Y,cols[p],read,table,bp,g)
            for key,cost in cert["floored_bounds"].items():
                margin = {"noTail":v["D_no_tail"],"sink":v["sink_room"],"negative_cov":-v["CY"]}[key]
                assert margin>=cost*v["EY"]
            rows.append(dict(step=step,theta=str(theta),post17=u>=17,passes=flags(v),values=v))
            if p in lag_data and theta in THREE:
                out = lag(p,X,Y,*lag_data[p],g)
                lag_rows.append(dict(step=step,theta=str(theta),values=out))
    return cycles,logs,counts,rows,lag_rows,outer


def group(rows):
    return {k:sum(r['passes'][k] for r in rows) for k in rows[0]['passes']}


def compare(cycles,logs,counts,rows,lag_rows,outer):
    # All result variables already exist before the first reference file is opened.
    ref,archive,wake = map(reference,PINS)
    for h in wake["cyclic_stages"]:
        assert cycles[h["p"]]==Counter({(a,b):n for a,b,n in h["joint_gap_counts"]})
    assert len(wake["cyclic_stages"])==len(cycles)==10
    t1,t2,t3 = (ref[k] for k in sorted(ref) if k.startswith("track_"))
    for k,v in t2["exact_ch2_counts_all_10_steps"].items():
        assert counts[k]["Ch2"]==v
    assert len(counts)==len(t2["exact_ch2_counts_all_10_steps"])==10
    guard = t2["exact_full_period_37_to_41"]
    assert counts["37->41"]["isolated"]==guard["exact_2merge_count"]
    assert counts["37->41"]["Ch2"]==guard["exact_ch2_count"]==7982227671
    assert counts["31->37"]["Ch2"]==464897344
    idx = {(r["step"],r["theta"]):r["values"] for r in rows}
    assert len(idx)==len(rows)==len(archive["cells"])==126
    for r in archive["cells"]:
        v = idx["%s->%s"%tuple(r["lift"]),r["theta"]]
        names = dict(C_X="CX",C_Y="CY",E_X="EX",E_Y="EY",res_e_total="res_e")
        for name,q in r["exact"].items():
            test = v["D_no_tail"]+v["zoneRPos"] if name=="D" else v[names.get(name,name)]
            assert test==Q(q),(name,r["lift"],r["theta"])
        assert Q(r["T0"])==v["T0"]
    checks = 0
    for r in ref["exact_rational_spot_checks"]:
        v = idx[f'{r["p_old"]}->{r["p_new"]}',r["theta"]]
        for k,val in r.items():
            name = k.removesuffix("_exact_if_le23")
            if name in v and val is not None:
                assert v[name]==Q(*val),(name,r["theta"])
                checks += 1
    assert checks==216
    for track in (t1,t2,t3):
        for r in track["canonical_35_post17_cells"]:
            v = idx[r["step"],r["theta"]]
            o2,o3,ey,cush = (v[t] for t in ("oldCh2","oldCh3","EY","cush_2_13"))
            vals = dict(D_no_tail_over_EY=v["D_no_tail"]/ey,
                T0_over_cush=v["T0"]/cush,T0_q00_over_cush=v["T0_q00"]/cush,
                zoneR_signed_over_cush=v["zoneR_signed"]/cush,
                zoneRPos_over_cush=v["zoneRPos"]/cush,zoneRNeg_over_cush=v["zoneRNeg"]/cush,
                old23_over_ms_2merge_lb=(o2+o3)/v["ms_2merge_lb"],
                oldCh2_over_ms_2merge_lb=o2/v["ms_2merge_lb"],
                R_Ch2_MX_cancelled=v["R_Ch2_MX_cancelled"],ds_2merge_over_delta_sup=v["delta_sup_2merge"]/v["delta_sup"],
                Res_e_over_Bulk=v["res_e"]/v["bulk_term"],Bulk_plus_lag1_over_EY=v["bulk_plus_lag1"]/ey)
            for k in r.keys() & vals.keys():
                same(k,vals[k],r[k])
    lags = {(r["step"],r["theta"]):r["values"] for r in lag_rows}
    assert len(lags)==len(t3["exact_lag2_1step_recursion_13_to_23"])==9
    for r in t3["exact_lag2_1step_recursion_13_to_23"]:
        k = (r["step"],r["theta"])
        for key,x in lags[k].items():
            if key=="identity_error":
                assert x==0
            else:
                same(key,x/idx[k]["EY"],r[key+"_over_EY"])
    assert len(outer)==len(t3["exact_full_period_37_to_41_res_e"])==7
    for r,h in zip(outer,t3["exact_full_period_37_to_41_res_e"]):
        assert r["theta"]==h["theta"] and (r["ratio"] < -1)==h["Res_e_beats_Bulk"]
        same("Res_e/Bulk",r["ratio"],h["Res_e_over_Bulk"])
        same("ratio_inner",r["ratio_inner"],h["R_Ch2_MX_cancelled"])
    assert fmt(outer[-1]["ratio"],4)=="-0.8599"
    post = [r for r in rows if r["post17"]]
    all_flags,late = group(rows),group(post)
    for track in (t1,t2,t3):
        for tag,f in [("summary_post17_70_cells",late),("summary_all_126_cells",all_flags)]:
            if tag in track:
                for k in track[tag].keys() & f.keys():
                    assert f[k]==track[tag][k],(k,f[k],track[tag][k])
    assert len(post)==late["zero_tail_bypass_pass"]==late["sink_2merge_lb_beats_23"]==70
    assert all_flags["bulk_plus_lag1_neg"]==all_flags["zoneR_signed_neg"]==all_flags["delta_exact"]==126
    assert all_flags["T0_q00_clears"]==65
    assert (late["dilution_beats_23"],late["dilution_beats_2"])==(57,29)
    margin,step,theta = min((v["D_no_tail"]/v["EY"],k,t) for (k,t),v in idx.items()
                            if int(k.split("->")[0])>=17)
    sealed = t1["headline_extrema"]["zero_tail_bypass_min_D_no_tail_over_EY_70"]
    assert (step,theta)==(sealed["step"],sealed["theta"])
    same("minimum",margin,sealed["val"])
    return dict(all_126=all_flags,post17_70=late,spot_equalities=checks,
                min_post17=dict(step=step,theta=theta,ratio=margin,decimal=fmt(margin,12)),
                lag2_zero_errors=len(lags),ch2_count_errors=0)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    result = evaluate()
    totals = compare(*result)
    cycles,logs,counts,rows,lag_rows,outer = result
    receipt = dict(mission=MISSION,all_checks_ok=True,totals=totals,
        reference_sha256=PINS,counts=counts,lifts=logs,tilts=rows,lag2=lag_rows,guard_37_41=outer,
        X_5=[[x,y,n] for (x,y),n in sorted(cycles[5].items())],
        tilt_certificate=dict(tilt_limit=Q(13,20),grid_scale=SCALE,post17_lifts=5,
            noTail_over_EY_gt=Q(1,625),sink_room_over_EY_gt=Q(1,800),
            negative_child_cov_over_EY_gt=Q(1,100)),
        native_operator_receipts=dict(generated_lifts=len(counts),parent_types=sum(
            v["types"] for v in counts.values()),cyclic_lifts=len(logs),determinants=len(rows),
            bucket_tests=len(lag_rows),phase_board_counts=sum(sum(t["channels"]) for t in logs)))
    print(json.dumps(receipt,sort_keys=True,default=encode,allow_nan=False,indent=1))


if __name__=="__main__":
    main()
