"""Generate and kernel-check small exact P36 window objects for the ξ degree-13 proof."""
import argparse
import hashlib
import json
import os
import subprocess
import re
import sys
from tempfile import TemporaryDirectory
from pathlib import Path
from time import monotonic
from xi_degree13_simpson import HERE, REPO, S, FRESH, KEPT, fp
PAIR="""private theorem combine {N fuel start len : ℕ} {g : ℕ → List ℕ} {vl vr : List ℕ}
    (h0 : (len == 0) = false) (h1 : (len == 1) = false)
    (hl : simpRangeVecSum N g fuel start (len / 2) = vl)
    (hr : simpRangeVecSum N g fuel (start + len / 2) (len - len / 2) = vr) :
    simpRangeVecSum N g (fuel+1) start len = vecAdd vl vr := by
  unfold simpRangeVecSum
  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
  rw [hl, hr]"""

SPECS={"Old":(4,850,S//5000,0,13),"New":(25,750,S//25000,6,8)}
PKG="XiGenerated"
LEVELS=11
LEAF=5


def grid(kind,t):
    W,N,step,ks,m=SPECS[kind]
    assert t<W and 2*N+1<=2**LEVELS and 8*N<8192
    start=t*2*N*step
    seed=(*fp.exp_pos36_any(start//2,(start+1)//2),*fp.exp_pos36_any(2*start,2*start),
          *fp.exp_pos36_small(step//2,step//2))
    args=(ks,m,start,step,1,1,*seed)
    vals=[fp.xi_band_packed36_win(*args,i) for i in range(2*N+1)]
    return N,args,vals


def source(kind,t):
    N,args,vals=grid(kind,t)
    tag=f"{kind}{t:02d}"
    lines=["module","public import RiemannHypothesis.Research.XiP36WindowNodeAndM4Engine",
           "set_option autoImplicit false",f"namespace XiGenerated.{tag}",
           "open ExactFlickerTheorem.RiemannHypothesis.Research",
           "open FixedPoint36SimpsonEngine XiP36WindowNodeAndM4Engine","@[expose] public section",
           "abbrev samples : ℕ → List ℕ := xiBandPacked36Win "+" ".join(map(str,args)),PAIR]
    def tree(fuel,off,length):
        if fuel==LEAF:
            total=[sum(fp.simp_weight(N,i)*vals[i][j] for i in range(off,off+length)) for j in range(len(vals[0]))]
            name="part"+str(off)
            lines.append(f"private theorem {name} : simpRangeVecSum {N} samples {fuel} {off} {length} = {total} := rfl")
            return name,total
        left,a=tree(fuel-1,off,length//2);right,b=tree(fuel-1,off+length//2,length-length//2)
        total=[x+y for x,y in zip(a,b)]
        return f"(combine rfl rfl {left} {right})",total
    expr,total=tree(LEVELS,0,2*N+1)
    lines.extend([f"def sums : List ℕ := {total}",
                  f"theorem verified : simpRangeVecSum {N} samples 11 0 {2*N+1} = sums := {expr}.trans rfl",
                  "end","#print axioms verified",f"end XiGenerated.{tag}"])
    return "\n".join(lines)+"\n",args,total


def validate_source(src):
    contents=src.read_text()
    banned=r"import all|\b(?:sorry|admit|omega|decide|native_decide|bv_decide|maxRecDepth|maxHeartbeats|axiom)\b"
    if (not contents.startswith("module\n") or "set_option autoImplicit false" not in contents
            or "@[expose] public section" not in contents or len(contents.splitlines())>=900
            or re.search(banned,contents)):
        raise ValueError("Source hygiene check failed: "+str(src))


def check_file(stage,rel,env,root=None):
    src=(root or stage)/rel
    if root is None or rel.parts[:2]==("research","PrefixGoal"):validate_source(src)
    dest=(stage/rel).with_suffix('.olean')
    dest.parent.mkdir(parents=True,exist_ok=True)
    before=monotonic()
    proc=subprocess.run(['lean','-R',str(root or stage),'-D','warningAsError=true','-o',str(dest),str(src)],
                        env=env,capture_output=True,text=True)
    if proc.returncode:raise RuntimeError(proc.stdout+"\n"+proc.stderr)
    if "#" + "print axioms" in src.read_text():
        audits=re.findall(r"depends on axioms: \[([^\]]*)\]",proc.stdout,re.S)
        empty_count=proc.stdout.count("does not depend on any axioms")
        if not audits and not empty_count:raise RuntimeError("Missing axiom audit: "+str(src))
        for result in audits:
            permitted={"propext","Classical.choice","Quot.sound"}
            if {item.strip() for item in result.split(",")}-permitted:raise RuntimeError("Axiom audit: "+result)
    print(f"{rel} checked in {monotonic()-before:.1f}s",flush=True)
    return proc.stdout


def stages(stage):
    version=subprocess.run(["lean","--version"],capture_output=True,text=True,check=True).stdout
    if "version 4.36.0," not in version:
        raise RuntimeError("Run from the pinned stable Lake workspace (Lean 4.36.0): "+version)
    env=dict(os.environ);paths=[Path(p).resolve() for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    if not any((p/'RiemannHypothesis/Research/XiRow0Deg9To12JensenTheorem.olean').is_file() for p in paths):
        raise RuntimeError('Use a compatible stable Lake environment')
    env['LEAN_PATH']=str(stage)+os.pathsep+env['LEAN_PATH']
    return env


def compile_windows(stage):
    env=stages(stage); folder=stage/PKG;folder.mkdir(parents=True,exist_ok=True)
    inputs={}
    for kind,(W,*_) in SPECS.items():
        for t in range(W):
            if (stage/'pause').exists():
                print('Paused between compiled windows.',flush=True)
                return None
            name=f'{kind}{t:02d}';text,params,vals=source(kind,t)
            rel=Path(PKG)/(name+'.lean');path=stage/rel
            if not path.exists() or path.read_text()!=text or not path.with_suffix('.olean').exists():
                path.write_text(text);check_file(stage,rel,env)
            inputs[name]=dict(params=params,sums=vals)
    (stage/'windows.json').write_text(json.dumps(inputs,sort_keys=True,separators=(',',':'))+'\n')
    return inputs


LOCAL_UNITS=("XiSimpsonWindowAssembly","XiSimpsonGridBounds","XiSimpsonMomentSeal","XiSimpsonErrorRows","XiSimpsonSigns")
CANONICAL_UNITS=("AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge",
                 "JensenDegreeDescentAndExhaustingDisksEngine")


def static_units(stage):
    env=stages(stage)
    rec=Path("RiemannHypothesis/Research")
    caches=[Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    stable=next(p for p in caches if (p/rec/"XiRow0Deg9To12JensenTheorem.olean").is_file())
    root=stage/rec
    root.mkdir(parents=True,exist_ok=True)
    for p in (stable/rec.parent).iterdir():
        if p.name!="Research" and not (root.parent/p.name).exists():
            (root.parent/p.name).symlink_to(p)
    for p in (stable/rec).iterdir():
        if p.name.split(".")[0] not in CANONICAL_UNITS and (".olean" in p.name or p.suffix==".ir"):
            if not (root/p.name).exists():(root/p.name).symlink_to(p)
    for unit,group in [(rec,CANONICAL_UNITS),(Path("research/PrefixGoal"),LOCAL_UNITS)]:
        for name in group:
            check_file(stage,unit/(name+".lean"),env,REPO)
    return env


def grid_proof(kind,inputs,data):
    W,N,step,ks,m=SPECS[kind]
    keys=KEPT if kind=="Old" else FRESH
    namespace=f"XiGenerated.{kind}Bounds"
    ns=[f"{kind}{i:02d}" for i in range(W)]
    head=["module","public import research.PrefixGoal.XiSimpsonGridBounds"]+[
        "public import XiGenerated."+name for name in ns]+[
        "set_option autoImplicit false","namespace "+namespace,
        "open ExactFlickerTheorem.Research.PrefixGoal.XiWindows",
        "open ExactFlickerTheorem.RiemannHypothesis.Research",
        "open FixedPoint36SimpsonEngine PolyaKernelAndXiMomentsBridge",
        "@[expose] public section",
        f"noncomputable abbrev h : ℝ := {step} / (P36 : ℝ)",
        f"noncomputable abbrev pt (w : ℕ) : ℝ := 2 * (w:ℝ) * {N} * h",
        "private def rows (w : ℕ) := (["+', '.join("XiGenerated."+i+".sums" for i in ns)+"] : List (List ℕ)).getD w []",
        f"noncomputable abbrev fn (r : ℕ) (u : ℝ) := u^(2*({ks}+r))*polyaKernelPhi u",
        f"private abbrev low (w r : ℕ) := windowLo (rows w) {step} r",
        f"private abbrev high (w r : ℕ) := windowHi (rows w) {step} ({m}+r)",
        f"private abbrev Bound (w r : ℕ) := (low w r:ℝ)/P36 ≤ compositeSimpsonAB (fn r) (pt w) (pt (w+1)) {N} ∧",
        f"  compositeSimpsonAB (fn r) (pt w) (pt (w+1)) {N} ≤ (high w r:ℝ)/P36"]
    for w,name in enumerate(ns):
        row=inputs[name]
        ks_,m_,a,_,_,_,*seeds=row["params"]
        assert (ks_,m_)==(ks,m)
        seedargs=" ".join(f"({key} := {val})" for key,val in zip(
            ("eA12L","eA12H","eA2L","eA2H","eL","eH"),seeds))
        head.extend([f"private theorem b{w} (r : ℕ) (hr : r < {m}) : Bound {w} r :=",
                 f"  checked_window (ks := {ks}) (N := {N}) (fuel := 11) (a := {a}) (half := {step//2})",
                 f"    (A := pt {w}) (B := pt ({w}+1)) (v := XiGenerated.{name}.sums) {seedargs}",
                 "    (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
                 "    (by norm_num [pt,h,P36]) (by norm_num [pt,h,P36]) (by norm_num [pt,h,P36])",
                 "    rfl (by norm_num [P36]) (by norm_num [P36]) (by norm_num [P36])",
                 f"    rfl rfl rfl XiGenerated.{name}.verified r hr"])
    head.extend([f"private theorem every (w : ℕ) (hw : w < {W}) (r : ℕ) (hr : r < {m}) : Bound w r := by",
                 "  interval_cases w"]+[f"  · exact b{w} r hr" for w in range(W)])
    for k in keys:
        entry=data["raw_p36"][str(k)]
        low,high=entry["moment"]
        l,u=entry["simpson"]
        r=k-ks
        b=W*2*N*step
        computed_l=sum(inputs[name]["sums"][r]*step//(3*S) for name in ns)
        computed_u=sum((inputs[name]["sums"][m+r]*step+3*S-1)//(3*S) for name in ns)
        if [computed_l,computed_u]!=[l,u]:raise ValueError((k,l,u,computed_l,computed_u))
        head.extend([f"theorem grid{k} : ({l}:ℝ)/P36 ≤ compositeSimpsonAB (fn {r}) 0 (pt {W}) ({W}*{N}) ∧",
          f"    compositeSimpsonAB (fn {r}) 0 (pt {W}) ({W}*{N}) ≤ ({u}:ℝ)/P36 :=",
          f"  join_bounds (fn {r}) {W} {N} h (by norm_num) (fun w => low w {r}) (fun w => high w {r})",
          f"    (l := {l}) (u := {u}) rfl rfl (fun w hw => every w hw {r} (by norm_num))"])
    head+=["end"]+[f"#print axioms grid{k}" for k in keys]+["end "+namespace]
    return "\n".join(head)+"\n"


def complete_proof(data):
    lines=["module","public import research.PrefixGoal.XiSimpsonSigns",
           "public import XiGenerated.OldBounds","public import XiGenerated.NewBounds",
           "public import research.PrefixGoal.XiSimpsonErrorRows",
           "set_option autoImplicit false","namespace ExactFlickerTheorem.Research.PrefixGoal.XiSimpson",
           "open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate",
           "open ExactFlickerTheorem.RiemannHypothesis.Research",
           "open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge",
           "open PolyaKernelAndXiMomentsBridge FixedPoint36SimpsonEngine",
           "open ExactFlickerTheorem.Research.PrefixGoal.XiWindows","@[expose] public section"]
    for k in range(14):
        kind="New" if k in FRESH else "Old"
        entry=data["refined_grid" if k in FRESH else "retained_grid"]["raw_p36"][str(k)]
        low,high=entry["moment"]
        l,u=entry["simpson"]
        W,N,step,_,_=SPECS[kind]
        b=W*2*N*step
        ut=entry["tangent_hundredths"]*(S//100)
        lines.extend([f"private theorem raw{k} : ({low}:ℝ)/P36 ≤ xiPolyaMoments {k} ∧ xiPolyaMoments {k} ≤ ({high}:ℝ)/P36 :=",
          f"  moment_seal (k := {k}) (N := {W}*{N}) (b := {b}) (step := {step}) (u := {ut})",
          f"    (l := {l}) (hi := {u}) (lower := {low}) (upper := {high}) (B := 2*({W}:ℝ)*{N}*({step}/(P36:ℝ)))",
          "    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)",
          "    (by norm_num [P36]) (by norm_num [P36]) rfl rfl",
          f"    margins{k}.1 margins{k}.2 XiGenerated.{kind}Bounds.grid{k}"])
    lines.extend(["theorem physicalBounds : PhysicalBounds := by","  intro k hk","  interval_cases k"])
    for k in range(14):
        kind="New" if k in FRESH else "Old"
        lines.append(f"  · exact raw{k}")
    lines+=["theorem row13 : IsHyperbolicRealPoly (jensenPoly Family.xi.gamma 13 0) :=",
            "  row13_of_bounds physicalBounds",
            "theorem triangle13 (d n : ℕ) (hDn : d+n ≤ 13) :",
            "    IsHyperbolicRealPoly (jensenPoly Family.xi.gamma d n) :=",
            "  triangle13_of_bounds physicalBounds d n hDn","end",
            "#print axioms physicalBounds","#print axioms row13","#print axioms triangle13",
            "end ExactFlickerTheorem.Research.PrefixGoal.XiSimpson"]
    return "\n".join(lines)+"\n"


def final_units(stage,env,inputs):
    data=json.loads((HERE/"xi_degree13_simpson.json").read_bytes())
    for kind,entry in [("Old","retained_grid"),("New","refined_grid")]:
        rel=Path(PKG)/(kind+"Bounds.lean")
        (stage/rel).write_text(grid_proof(kind,inputs,data[entry]))
        check_file(stage,rel,env)
    rel=Path("research/PrefixGoal/XiDegree13.lean")
    if (REPO/rel).read_text()!=complete_proof(data):raise ValueError("XiDegree13 source differs from its receipt")
    print(check_file(stage,rel,env,REPO),flush=True)


def replay_all(stage, env):
    window_modules = [
        f"{PKG}.{kind}{index:02d}"
        for kind, (window_count, *_) in SPECS.items()
        for index in range(window_count)
    ]
    names = ["research.PrefixGoal." + name for name in LOCAL_UNITS]
    names.extend(window_modules)
    names.extend([f"{PKG}.OldBounds", f"{PKG}.NewBounds", "research.PrefixGoal.XiDegree13"])
    for name in names:
        before = monotonic()
        subprocess.run(["leanchecker", "-v", name], check=True, env=env)
        print(f"{name} replayed in {monotonic() - before:.1f}s", flush=True)


def final_manifest(stage,env):
    names=[f"XiGenerated.{kind}{i:02d}" for kind,(w,*_) in SPECS.items() for i in range(w)]
    root="ExactFlickerTheorem.Research.PrefixGoal."
    results=[root+"XiSimpson."+unit for unit in ("physicalBounds","row13","triangle13")]
    for kind,keys in (("Old",KEPT),("New",FRESH)):
        results.extend(f"XiGenerated.{kind}Bounds.grid{k}" for k in keys)
    results.extend(n+".verified" for n in names)
    rel=Path(PKG)/"Inspection.lean"
    (stage/rel).write_text("module\npublic import research.PrefixGoal.XiDegree13\n"
          "set_option autoImplicit false\n@[expose] public section\nend\n"+
          "\n".join("#print axioms "+n for n in results)+"\n")
    output=check_file(stage,rel,env)
    pattern=r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    axioms={name:sorted(v.strip() for v in raw.split(",") if v.strip())
            for name,raw in re.findall(pattern,output,re.S)}
    if set(axioms)!=set(results):raise ValueError("Incomplete axiom inventory: "+str(set(results)-set(axioms)))
    sources=[stage/PKG/(n.split(".")[-1]+".lean") for n in names+["OldBounds","NewBounds"]]
    sources.extend(HERE/(n+".lean") for n in (*LOCAL_UNITS,"XiDegree13"))
    for source_path in sources:validate_source(source_path)
    hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    engines=(*CANONICAL_UNITS,"XiP36WindowNodeAndM4Engine","XiP36BandCertEngine",
             "XiP36NodeAndM4Engine","XiP36Deriv4AndTailBounds","FixedPoint36SimpsonEngine",
             "HigherDegJensenHyperbolicityBridge","PolyaKernelAndXiMomentsBridge")
    canonical={n:hashlib.sha256((REPO/"RiemannHypothesis/Research"/(n+".lean")).read_bytes()).hexdigest()
               for n in engines}
    scripts=[HERE/"xi_kernel_windows.py", HERE/"xi_degree13_simpson.py"]
    scripts.extend(REPO/"Python/grh_stage10_research"/file for file in
        ("emit_grh12_xi_deg4to8_cert.py","emit_grh15_xi_prefix_bands.py"))
    python_sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in scripts}
    manifest={"kernel":"leanprover/lean4:v4.36.0","orders":{"retained":list(KEPT),"refined":list(FRESH)},
        "windows":len(names),"k13_panels":25*750,"maximum_new_lean_lines":max(len(p.read_text().splitlines()) for p in sources),
        "standalone_replayed_units":len(sources),"raw_receipt_sha256":hashlib.sha256((HERE/"xi_degree13_simpson.json").read_bytes()).hexdigest(),
        "source_hashes":hashes,"python_source_hashes":python_sources,"canonical_source_hashes":canonical,"finite_theorems":{n:axioms[n] for n in results[:3]},
        "axioms_for_every_window":sorted({tuple(axioms[n+".verified"]) for n in names}),
        "axioms_for_every_grid_moment":sorted({tuple(axioms[n]) for n in results[3:17]}),
        "finite_verification_coverage":"1.00","unrestricted_verification_coverage":"0.00"}
    payload=(json.dumps(manifest,sort_keys=True,indent=2)+"\n").encode()
    target=HERE/"xi_degree13_kernel.json"
    if target.exists() and target.read_bytes()!=payload:raise ValueError("Kernel manifest mismatch")
    if not target.exists():target.write_bytes(payload)
    print(target.name,hashlib.sha256(payload).hexdigest(),flush=True)


def run(stage,phase):
    if phase in ("all","windows") and compile_windows(stage) is None:
        return
    if phase in ("all","support"):
        static_units(stage)
    env=stages(stage)
    if phase in ("all","closure"):
        inputs=json.loads((stage/"windows.json").read_bytes())
        final_units(stage,env,inputs)
    if phase in ("all","replay"):
        replay_all(stage,env)
        final_manifest(stage,env)
        subprocess.run([sys.executable, "-B", str(Path(__file__).resolve()), "--stage", str(stage),
                        "--phase", "manifest"], check=True)
    if phase == "manifest":
        if not (HERE/"xi_degree13_kernel.json").is_file():
            raise ValueError("Complete the replay before cross-checking its manifest")
        final_manifest(stage,env)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage",type=Path,help="Optional named build tree for phased commissioning")
    p.add_argument("--phase",choices=("all","windows","support","closure","replay","manifest"),default="all")
    args=p.parse_args()
    if args.phase != "all" and args.stage is None:
        p.error("A phased replay needs an explicit --stage directory")
    if args.stage:
        stage=args.stage.resolve()
        if stage.parent!=HERE or not stage.name.startswith(".xi-"):raise ValueError("Unexpected stage")
        run(stage,args.phase)
    else:
        with TemporaryDirectory(prefix=".xi-kernel-",dir=HERE) as tmp:
            run(Path(tmp),args.phase)
