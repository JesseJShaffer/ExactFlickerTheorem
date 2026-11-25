#!/usr/bin/env python3
"""Reproduce four anchored residual diagnostics and three small full-wave scans.

Requires Python 3 and g++ with C++17 support. Peak process address space is
limited to 900 MiB and execution is pinned to one available core. The temporary
executable is removed after the JSON result has been saved beside this script.
"""

import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile
import time


def constrain_child():
    resource.setrlimit(resource.RLIMIT_AS, (900 * 1024**2, 900 * 1024**2))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def main():
    here = Path(__file__).resolve().parent
    root = here.parent
    cpp = Path(__file__).with_suffix(".cpp")
    output = Path(__file__).with_suffix(".json")
    previous = json.loads(output.read_text()) if output.exists() else None
    modules = ("JointPlacementCredit", "UpperRasterCollision", "UpperRasterMUR", "FullWaveGap")
    source_sha256 = {f"MURClosure/{name}.lean": hashlib.sha256(
        (root / "MURClosure" / f"{name}.lean").read_bytes()).hexdigest() for name in modules}
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="anchored-joint-credit-") as temporary:
        executable = Path(temporary) / "diagnostic"
        subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", str(cpp),
                        "-o", str(executable)], check=True, preexec_fn=constrain_child)
        result = subprocess.run([str(executable)], check=True, text=True,
                                stdout=subprocess.PIPE, preexec_fn=constrain_child)
    data = json.loads(result.stdout)
    if previous is not None:
        assert previous["qCuts"] == data["qCuts"]
        assert previous["full_wave_scan"] == data["full_wave_scan"]
        assert len(previous["points"]) == len(data["points"])
        for old, new in zip(previous["points"], data["points"]):
            for key, value in old.items():
                if key not in ("seconds", "adaptive"):
                    assert new[key] == value, (old["M"], key)
        data["checks"]["prior_fixed_cut_results_match"] = True
    for relative, expected in source_sha256.items():
        assert hashlib.sha256((root / relative).read_bytes()).hexdigest() == expected, relative
    data["status"] = "Finite deterministic diagnostic, not a Lean proof or a universal result."
    data["selection"] = "First two M above each anchor/2 with M >= 4, M composite, and 2M-3 composite."
    data["anchor_provider_status"] = [
        {"E": 4194304, "M": 2097152, "status": "previously independently compiled native prefix",
         "declaration": "SquareTailCoverage.goldbach_through_4194304"},
        {"E": 223093290, "M": 111546645, "status": "actual source read; not independently kernel replayed",
         "declaration": "MirroredMUR.goldbach_through_223093290"},
    ]
    data["definitions"] = {
        "D": "prime addresses [M+1,2M-3]",
        "P": "prime owners p with p*p <= M-1 and p not dividing 2M",
        "A_p": "Owned k>=p, p*k<=M-1, minFac(p*k)=p, and prime reflected donor 2M-p*k",
        "O_p": "All owned k>=p with p*k<=M-1 and minFac(p*k)=p",
        "C_p": "Exact clipped mod12 collision count in [p,floor((M-1)/p)]",
        "old_b_p": "A_p for p=3; min(O_p,C_p) for p>=5",
        "J_p": "O_p for p<5; actual owned/cofactor-collision intersection for p>=5",
        "X_Q": "Union on the same J_p addresses of proper strikes q*q<=g and q divides g, g=2M-p*k",
        "refined_row": "min(old_b_p,J_p-card(X_Q))",
        "adaptive_cutoff": "Least prime z with the same summed refined cap below supply; exact per-owner reflected-LPF histograms",
        "full_wave": "Every integer address in [W*q,W*(q+1)), q>=1, lower endpoint>=2",
        "ordinary_gap": "Consecutive prime endpoints P<Q, P>=3, with Q-P>=W",
        "aligned_gap_criterion": "A full width-W wave fits in(P,Q) exactly when Q-P>=2W-(P mod W)",
    }
    data["source_sha256"] = source_sha256
    data["diagnostic_sha256"] = {cpp.name: hashlib.sha256(cpp.read_bytes()).hexdigest(),
                                 Path(__file__).name: hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    data["resources"]["wrapper_elapsed_seconds"] = time.monotonic() - started
    data["limits"] = [
        "Only four specified residual midpoints were tested; no new prefix certificate is claimed.",
        "The stronger anchor remains source-only evidence, regardless of this diagnostic.",
        "Small qCut credits do not amount to full reflected-composite coverage.",
        "The four adaptive cutoffs are finite diagnostics; no universal size law or asymptotic scaling is inferred.",
        "The low source-three cap remains its exact actual aligned count.",
        "The wave experiment concerns primal full-wave blockage, not paired MUR blockage.",
    ]
    output.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({"output": str(output), "resources": data["resources"],
                      "points": [{k: v for k, v in point.items() if k != "selected_rows"}
                                 for point in data["points"]],
                      "full_wave_scan": data["full_wave_scan"], "checks": data["checks"]}, indent=2))


if __name__ == "__main__":
    main()
