#!/usr/bin/env python3
"""Rebuild in scratch, check two tile partitions, and compare tight heads to Lean."""
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from verify_checkpoint import command, prepare, HERE, ROOT, TOOLCHAIN, digest
from probe_growth import cases, run


def lean_checks(data, work, env):
    # Boundaries include exact left and right square coincidences.
    code = ["import JhRelayAnchors", "import JhHeadPromotion", "import JhFirstGap",
            "open ExactFlickerTheorem.Research.FirstWave"]
    expected = []
    for row in data["results"]:
        W,h,T,q,z = (row[k] for k in ("W","h","T","next_prime","z"))
        item = next(x for x in row["all"]["tight"] if "step" in x)
        t,prev,y = item["t"],*item["step"]
        args = f"{W} {t} {h} {q} {z}"
        code.append(f"#eval [gapStart {W} {h} {W*h//2}, headSupply {args}, "
                    f"headBill {args} {prev}, headBill {args} {y}, "
                    f"headSpill {args} {prev}, headSpill {args} {y}]")
        supply = item["S"]+item["X"]
        expected.append([row["first_gap"],supply,supply-item["before"],supply-item["after"],
                         item["P1"]-item["before"],item["P1"]-item["after"]])
    checks = 0
    for W,q in ((6,5),(30,7),(210,11),(2310,13)):
        for k in (2,3,4,5,2*q,3*q,4*q):
            for N in (k*W//2-1,k*W//2,k*W//2+1):
                pre = N*N//W+1
                code.append(f"#eval [markStart {W} {N}, markHeight {W} {N}]")
                expected.append([pre,(N+1)*(N+1)//W-pre])
                checks += 1
    result = command(["lean","-DwarningAsError=true","--stdin"],work,env,"\n".join(code)+"\n")
    assert [json.loads(line) for line in result.splitlines()]==expected, result
    return [f"Lean head and gap comparisons {len(data['results'])} / shell boundary comparisons {checks}",
            f"Lean evaluation SHA-256 {sha256(result.encode()).hexdigest()}",
            "Rows follow cases() order as first gap, supply, previous and winning bills, previous and winning spills",
            *[str(r) for r in expected[:len(data["results"])]]]


def build_probes(work, env):
    raw = {}
    for tile in (1024,641):
        exe = work/f"scan_{tile}"
        command(["g++","-std=c++17","-Wall","-Wextra","-Werror","-O3",
                 str(HERE/"growth_scan.cpp"),"-o",str(exe)],work,env)
        for W,q,h,T,z,tag in cases():
            args = [str(v) for v in (W,h,T,z,tile)]
            result = command([str(exe),*args],work,env)
            raw[tile,W,tag]=(result+"\n").encode()
            print("completed",tile,W,tag,flush=True)
    return raw


def verify(paired=None):
    if not __debug__:
        raise RuntimeError("Assertions required")
    env = dict(os.environ)
    env.update(ELAN_TOOLCHAIN=TOOLCHAIN,PYTHONDONTWRITEBYTECODE="1")
    env.pop("LEAN_PATH",None)
    with TemporaryDirectory(prefix="jh-growth-check-") as tmp:
        work=Path(tmp)
        if paired is None:
            paired=build_probes(work,env)
        out=[command(["lean","--version"],work,env),command(["g++","--version"],work,env).splitlines()[0]]
        for W,q,h,T,z,tag in cases():
            assert paired[1024,W,tag]==paired[641,W,tag]
        runs=[]
        for tile in (1024,641):
            f=work/f"growth{tile}.json"
            run(f,lambda W,h,T,z,tag:paired[tile,W,tag])
            runs.append(f.read_bytes())
        assert runs[0]==runs[1]
        out.append("Tile widths 1024 and 641 produced byte-identical tables and JSON")
        report=json.loads(runs[0])
        dest,*_=prepare(work)
        command(["lake","-d",str(work),"build","JhCheckpoint","--wfail"],work,env)
        env["LEAN_PATH"]=str(dest)
        out += lean_checks(report,work,env)
        (HERE/"receipt_growth.json").write_bytes(runs[0])
        for f in ("growth_grid.hpp","growth_scan.cpp","growth_controls.py","probe_growth.py",
                  "verify_growth.py","receipt_growth.json"):
            out.append(f"{digest(HERE/f)}  {f}")
        audit=ROOT/"Tracking/Build_Audits/audit_nff_research_lab.py"
        info=json.loads(command([sys.executable,"-B",str(audit),".","--mode","eft",
                                 "--require-receipt","--json"],HERE,env))
        assert info["passed"] and info["violation_count"]==0
        out.append(f"EFT audit {len(info['python_files_audited'])} Python files and "
                   f"{len(info['receipts_audited'])} receipts. Zero violations.")
        (HERE/"verification_M45.txt").write_text("\n".join(out)+"\n")
        print("\n".join(out))


if __name__=="__main__":
    verify()
