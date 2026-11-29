"""Validate track receipts and publish the machine-readable index and custody record."""
import csv
import importlib.metadata
import json
import math
import resource
import platform
import time
from fractions import Fraction
from pathlib import Path

from common15 import D, R, encode, sha

if not __debug__:
    raise RuntimeError("Batch 15 requires Python assertions")

TRACKS = ("t1", "t2", "t3", "t4", "t5")


def collect_rows(data):
    rows = []

    def series(track, name, records):
        for key, value in records:
            rows.append((track, "C", name, str(key), encode(value).decode().strip()))

    one, two, three, four, five = (data[t] for t in TRACKS)
    series("t1", "B14 controls", one["B14_worst"].items())
    series("t1", "physical occupancy", ((f"{r['s']}/{r['first']}/{r['A']}", r) for r in one["rows"]))
    for r in one["whole_shell_endpoint"]:
        series("t1", "terminal cofactor strip", ((f"{r['s']}/{w['A']}", w) for w in r["samples"]))
    for r in two["windows"]:
        key = f"{r['X']}/{r['alpha']}/{r['place']}"
        series("t2", "window", [(key, {k:v for k,v in r.items() if k not in ("beta","grouped")})])
        series("t2", "beta,cut,J,210 floor,2310 floor", ((f"{key}/{v[0]}", v) for v in r["beta"]))
        series("t2", "grouped occupancy", ((f"{key}/{v['levels']}/{v['gamma']}", v) for v in r["grouped"]))
    for r in two["gate"]:
        key = f"{r['D']}/{r['q']}"
        series("t2", "Gate 4 carrier", [(key,{k:v for k,v in r.items() if k != "classes"})])
        series("t2", "Gate 4 residue", ((f"{key}/{a['r']}",a) for a in r["classes"]))
    series("t3", "full shell", [(three["shell"], {k:v for k,v in three.items()
           if k not in ("strata","species","korial_checks","depthBandH")})])
    for key in ("species","strata"):
        series("t3", key, three[key].items())
    series("t3", "rough korial minima", ((f"{a[0]}/{a[1]}", a) for a in three["korial_checks"]))
    series("t3", "depth band", ((f"{a[0]}/{a[1]}", a) for a in three["depthBandH"]))
    s = four["slide"]
    for i,r in enumerate(s["wide_rails"]):
        series("t4", "slide rail", [(2*i, dict(**r, inner_min=s["inner_min"][i],
             first_min_at=s["min_target"][i],inner_FUW=s["inner_rail_totals"][i]))])
    for key in ("clips","seams","first_uncovered_B9"):
        series("t4", key, ((f"{r['A']}/{r['E']}/{r['ul']}/{r['width']}",r) for r in four[key]))
    series("t4","A.8 square ladder", ((r[0],r) for r in four["square_ladder"]))
    for r in four["fixtures"]:
        series("t4","G2.51 fixture",[(r["E"],{k:v for k,v in r.items() if k!="tensor"})])
    series("t5","discriminant and transforms",((a[0],dict(h=a[1],L1=a[2],below_raw=a[3],**b))
        for a,b in zip(five["passes"],five["comparisons"],strict=True)))
    series("t5","matrix margin",((f"{a['B']}/{a['cut']}/{a['N']}/{a['t0']}/{a['dt']}/{a['k']}",a)
                                  for a in five["matrices"]))
    return rows


def checked_scope(data):
    a,b,c,d,e=(data[t] for t in TRACKS)
    shell_indices={10**10,10**11}
    assert len(a["rows"])==24 and {r["s"] for r in a["rows"]}==shell_indices
    ratios=[Fraction(r["ratio"]) for r in a["rows"]]
    for r in a["rows"]:
        assert Fraction(r["ratio"])==Fraction(r["K_m"])*Fraction(r["Cbar_over_m1"])<1
    for band in a["whole_shell_endpoint"]:
        for r in band["samples"]:
            active=r["active"]
            ratio=Fraction(r["geometric_kappa"])
            assert ratio==Fraction(r["geometric_C"],active["C"])*Fraction(active["kappa_trim"])
            lo,hi=map(Fraction,r["geometric_pincer"])
            assert lo<=ratio<=hi and hi-lo<=Fraction(1,10**8)
    assert len(b["windows"])==48
    assert all(len(r["beta"])==15 for r in b["windows"])
    assert len(b["gate"])==12
    for r in b["gate"]:
        assert len(r["classes"])==15 and r["global_pass"]
        assert sum(a["pa"] for a in r["classes"])==r["PA_PA"]
        assert sum(r["global_bound"]["hist"])==r["D"]
        for a0 in r["classes"]:
            assert a0["pa"]==a0["S"]+a0["bc"]-sum(a0[i] for i in ("il","ih","sl","sh"))
            assert a0["origin"]==a0["modelB"]==a0["S"] and sum(a0["hist"])==r["D"]
    assert c["middle_table"]>65535 and c["C_feas"]==c["Cplus"]
    assert [sum(v[i] for v in c["strata"].values()) for i in range(3)]==[c["Cplus"],c["Q"],c["L"]]
    assert Fraction(c["kappa_trim_geometric"])==Fraction(c["C_trim_geometric"],c["Cplus"])*Fraction(c["kappa"])
    assert c["pi"]==c["H1"][0]-sum(c["H1"][1:3])+c["H1"][3]
    assert c["full_floor_uncentered"]<=c["full_floor_centered"]<=c["pi"]
    assert all(row[2]<=row[3] for row in c["korial_checks"])
    for r in d["slide"]["wide_rails"]+d["seams"]+d["clips"]+d["first_uncovered_B9"]+d["fixtures"]:
        n,l,u,miss,cc,w=r["omc"]
        assert miss==l-w and w==l+u-n+cc
        if "F" in r: assert w==r["F"]-r["U"]
    assert all(r["E"]==r["old_clip"][1]+2 for r in d["first_uncovered_B9"])
    assert len(e["passes"])==len(e["comparisons"]) and [sum(a[3] for a in e["passes"]),len(e["passes"])]==e["counts"]
    assert all(a[0]==v["D"] for a,v in zip(e["passes"],e["comparisons"],strict=True))
    return dict(t1_charts=len(ratios),t1_local_ratio_range=list(map(str,(min(ratios),max(ratios)))),
        t2_beta_rows=48*15,t2_grouped_rows=sum(len(r["grouped"]) for r in b["windows"]),
        t2_gate_fibers=sum(len(r["classes"]) for r in b["gate"]),
        t2_gate_empty_split_prime_hypothesis=sum(not r["split_primes"] for r in b["gate"]),
        t2_gate_no_active_split_owner=sum(not r["SplitSmall"] for r in b["gate"]),
        t3_korial_strata=len(c["korial_checks"]), t3_prime_addresses=c["pi"],
        t4_individual_targets=d["slide"]["lags"],t4_rung_seams=len(d["seams"]),
        t4_first_uncovered=len(d["first_uncovered_B9"]), t4_local_apertures=len(d["clips"]),
        t5_eligible=e["eligible"],t5_requested_threshold_counts=e["counts"],
        t5_analytic_n1_threshold_counts=[sum(Fraction(r[2])<Fraction(x) for r in e["passes"]) for x in e["lambda4_thresholds"]],
        t5_negative_transform_counts={k:sum(Fraction(v[k])<0 for v in e["comparisons"]) for k in ("M1","M2","MPX")},
        t5_matrix_rows=len(e["matrices"]))


def physical_control(slide):
    """Independent segmented square-onset fields at all six binding targets."""
    import numpy as np
    max_source=math.isqrt(slide["A"])
    seeds=bytearray(b'\1')*(max_source+1)
    seeds[:2]=b'\0\0'
    for q in range(2,math.isqrt(max_source)+1):
        if seeds[q]:
            start=q*q
            seeds[start::q]=bytes((max_source-start)//q+1)
    primes=[q for q in range(3,len(seeds),2) if seeds[q]]
    def owners(first,last):
        out=np.zeros((last-first)//2+1,np.int32)
        for q in primes:
            if q*q>last:break
            k=max(q,(first+q-1)//q)|1
            segment=out[(q*k-first)//2::q]
            segment[segment==0]=q
        if first==1:out[0]=-1
        return out
    lo,hi=slide["inner_upper"]
    up=owners(lo,hi)
    z=round(slide["A"]**(1/3))
    while z**3>slide["A"]:z-=1
    assert z**3<=slide["A"]<(z+1)**3
    rows=[]
    for i,E in enumerate(slide["min_target"]):
        low=owners(E-hi,E-lo)[::-1]
        prime=(low==0)
        F=int(np.sum(prime&((up==0)|(up>z))))
        U=int(np.sum(prime&(up>z)))
        W=int(np.sum(prime&(up==0)))
        assert F-U==W==slide["inner_min"][i] and E%12==2*i
        rows.append([E,F,U,W])
    return rows


def whole_rail_control():
    """Compare the moving six-rail sums to literal (upper row, lag) enumeration."""
    from common15 import ctypes, native, np
    from t4 import cubic, fields
    A=5040; L=A//24
    lower,_=fields(1,2*L,math.isqrt(4*L),False)
    upper,_=fields(A-2*L+1,L,cubic(A),False)
    sums=np.zeros((6,8),np.int64)
    fn=native("b15_slide").whole15
    fn.argtypes=[ctypes.c_void_p,ctypes.c_void_p,ctypes.c_int64,ctypes.c_void_p]
    fn.restype=None
    fn(lower.ctypes.data,upper.ctypes.data,L,sums.ctypes.data)
    literal=np.zeros_like(sums)
    for j in range(L+1):
        for h,up in enumerate(upper):
            t=L-1-h
            l=lower[t+j]==0
            u=up==0
            win=l and u
            literal[j%6]+=np.array([1,l,u,win,win and (t+j)%2==0,
                l and up!=2,l and up==1,l and up==3],dtype=np.int64)
    assert np.array_equal(sums,literal)
    return dict(anchor=A,physical_rows=(L+1)*L,wide_rails=sums.tolist())


def discriminant_control(results):
    """Resolve both requested decimal comparisons by integer arithmetic."""
    from t5 import classes
    def atan_bounds(q):
        partial=sum((Fraction((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(10)),Fraction())
        return partial,partial+Fraction(1,21*q**21)
    low5,high5=atan_bounds(5);low239,high239=atan_bounds(239)
    lower=(16*low5-4*high239)**2;upper=(16*high5-4*low239)**2
    assert 631<64*lower<64*upper<632
    raw=Fraction("0.24732");num=raw.numerator**2;den=raw.denominator**2
    h,domain=classes(500000)
    kept=[];eligible=0
    for d0 in domain:
        d=int(d0)
        if d<632:continue
        eligible+=1
        square=int(h[d])**2
        # L1=h*pi/sqrt(D) for every eligible fundamental discriminant.
        raw1=square*den*upper.numerator<d*num*upper.denominator
        raw2=square*den*lower.numerator<d*num*lower.denominator
        px1=36*square*den*lower.denominator<d*num*lower.numerator
        px2=36*square*den*upper.denominator<d*num*upper.numerator
        assert raw1==raw2 and px1==px2
        if px1:kept.append((d,raw1))
    assert eligible==results["eligible"] and kept==[(a[0],a[3]) for a in results["passes"]]
    return dict(eligible=eligible,raw=sum(v for _,v in kept),primeex=len(kept),
                pi_squared_enclosure=list(map(str,(lower,upper))),method="Machin alternating rational bounds")


def main():
    spec=D/"prospective_batch15_spec.json"
    assert sha(spec.read_bytes())==(D/"prospective_batch15_spec.sha256").read_text().split()[0]
    data={};receipts={};spans=[]
    for track in TRACKS:
        p=D/(track+".json")
        output=p.read_bytes()
        data[track]=json.loads(output)
        assert encode(data[track])==output
        pair={}
        for attempt in ("first","replay"):
            file=D/f"{track}_{attempt}.json"
            r=json.loads(file.read_bytes())
            assert r["sha256"]==sha(output) and p.stat().st_mtime>=spec.stat().st_mtime
            pair[attempt]=r
            end=file.stat().st_mtime
            spans.append((end-r["wall"],end))
        receipts[track]=dict(byte_identical=True,**pair)
    def cpu():
        usage=resource.getrusage(resource.RUSAGE_CHILDREN)
        return time.process_time()+usage.ru_utime+usage.ru_stime
    from controls15 import check_h1_chart
    control_start=time.time();cpu_start=cpu()
    independent_h1=check_h1_chart(data["t3"])
    exact_thresholds=discriminant_control(data["t5"])
    control_end=time.time()
    control_extra=dict(cpu=cpu()-cpu_start,wall=control_end-control_start)
    spans.append((control_start,control_end))
    scope=checked_scope(data)
    cstart=cpu();wstart=time.time()
    checks=physical_control(data["t4"]["slide"])
    toy=whole_rail_control()
    end=time.time();extra=dict(cpu=cpu()-cstart,wall=end-wstart)
    spans.append((wstart,end))
    # Combined wall counts only the union of actively measured track intervals.
    merged=[]
    for start,end in sorted(spans):
        if merged and start<=merged[-1][1]: merged[-1][1]=max(end,merged[-1][1])
        else: merged.append([start,end])
    union=sum(end-start for start,end in merged)
    def seconds(key, subset):
        return sum(receipts[t][attempt][key] for t in subset for attempt in ("first","replay"))+extra[key]
    timing=dict(extra_goldbach_control=extra,extra_h1_and_threshold_controls=control_extra,all_cpu=seconds("cpu",TRACKS)+control_extra["cpu"],all_track_wall_summed=seconds("wall",TRACKS)+control_extra["wall"],
                observed_active_wall_union=union,goldbach_cpu=seconds("cpu",["t4"]),goldbach_wall=seconds("wall",["t4"]))
    timing["cpu_share"]=timing["goldbach_cpu"]/timing["all_cpu"]
    timing["wall_share_summed"]=timing["goldbach_wall"]/timing["all_track_wall_summed"]
    timing["wall_share_active_union"]=timing["goldbach_wall"]/union
    assert max(timing[k] for k in ("cpu_share","wall_share_summed","wall_share_active_union"))<.25
    summary=D/"batch15_summary.csv"
    rows=collect_rows(data)
    with summary.open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n");w.writerow(("track","tier","series","physical_key","values_json"));w.writerows(rows)
    with summary.open(newline="") as f:
        rdr=csv.DictReader(f)
        assert len([json.loads(v["values_json"]) for v in rdr])==len(rows)
    sources=list(D.glob("*.py"))+list(D.glob("*.cpp"))+[spec]
    historical=["research/Codex_GapPlacement_Batch14/t1_prospective.json","research/Codex_GapPlacement_Batch14/b14_legendre.py",
        "research/Codex_GapPlacement_Batch14/b14_twin.py","research/Codex_GapPlacement_Batch14/b14_cofactor.py",
        "research/Codex_GapPlacement_Batch13/b13_budget.py","research/Codex_GapPlacement_Batch13/b13_caps.cpp",
        "research/Codex_GapPlacement_Batch12/b12_budget.py","research/Codex_GapPlacement_Batch9/b9_t1a.py",
        "research/Codex_GapPlacement_Batch8/b8_t3_kernel.cpp","research/Codex_GapPlacement_Batch8/b8_t1.py",
        "Goldbach/Research/PairedContinuation/LegendreFTDMPrimorialPincerBridge.lean",
        "Goldbach/Research/PairedContinuation/GoldbachOMCCatalanSmoothFlickerPincerBridge.lean",
        "Goldbach/Research/PairedContinuation/PrimorialPkLimitsAndAllKReciprocityTower.lean",
        "Goldbach/Research/PairedContinuation/Mod12SquareImmunityAndF37.lean",
        "TwinPrimes/Research/Gate4Mod210InertSmallFrechetBridge.lean",
        "RiemannHypothesis/Research/CompletePrimeExMellinAndSplitDesertEngine.lean",
        "RiemannHypothesis/Research/AllDimWeilToeplitzSpectralAndSquarorialEngine.lean",
        "Python/grh_stage10_research/probe_grh34_s3_weil_toeplitz_all_dim.py",
        "Python/grh_stage10_research/probe_grh42_epstein_md_tower_and_primeex_dehydration.py",
        "Python/grh_stage10_research/probe_grh44_complete_primeex_mellin_split_desert.py"]
    sources.extend(R/p for p in historical)
    info=dict(batch=15,byte_identical=True,soundness_violations=0,tracks=receipts,
        prospective_sha256=sha(spec.read_bytes()),checks=scope,independent_binding_E_F_U_W=checks,timing=timing,
        independent_full_h1_shell=independent_h1,direct_small_full_slide=toy,exact_discriminant_threshold_control=exact_thresholds,
        timing_scope="Accepted first and full replay stages, including child CPU, plus the independent physical, threshold, and full-shell controls. Wall union uses receipt write time and elapsed duration; excludes idle periods.",
        summary_rows=len(rows),summary_sha256=sha(summary.read_bytes()),source_sha256={str(p.relative_to(R)):sha(p.read_bytes()) for p in sources},
        environment=dict(python=platform.python_version(),packages={n:importlib.metadata.version(n) for n in ("numpy","sympy","mpmath","gmpy2")}))
    (D/"batch15_audit.json").write_text(json.dumps(info,indent=2,sort_keys=True)+"\n")
    print(json.dumps(dict(summary_rows=len(rows),checks=scope,timing=timing),indent=2))

if __name__=="__main__":
    main()
