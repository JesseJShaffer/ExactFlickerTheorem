#!/usr/bin/env python3
"""
Unified runner for `Run5_PreFormalization_Probes` (`R5-A`..`R5-D`):
  - R5-A: Wall #1 `ContourResidueShiftContract` finite-rectangle Cauchy & horizontal-cap decay.
  - R5-B: Hecke `L(s, psi_k)` all-k theta positivity (`R5-GUARD-H1`), 3-4-1 strip, & Polya-Jensen Turan.
  - R5-C: Legendre short-window `L^2/L^4` (`R5-GUARD-L1`) + pure-discrete Pven-Burau × `H_2 + 2 H_1`.
  - R5-D: Twin Primes Korial-2 zero-leak wings (`TP-GUARD-03`), `GRH61a` DH calibration, & OMCCompute
          unified column-lattice row clock + signed mirror borrow.

Strict isolation: zero `.lean` edits, zero `lake` calls, zero `git` mutations (safe while Run 4 builds).
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
V4_DIR = HERE.parent / "C4_Gamorial_LowFreq_v4"
for p in (str(HERE), str(V4_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

from r5_a_wall1_contour_shift import run_r5_a
from r5_b_hecke_allk_turan_and_341 import run_r5_b
from r5_c_legendre_short_window_and_pven_moment import run_r5_c
from r5_d_twin_korial2_and_dh_calibration import run_r5_d
from v4_common import gauss_primes_and_factorizations


def main() -> None:
    t0 = time.perf_counter()

    t_pre = time.perf_counter()
    gauss_data = gauss_primes_and_factorizations(10000)
    dt_pre = time.perf_counter() - t_pre
    print(f"[PRE] gauss_primaries={len(gauss_data['primaries'])} ({dt_pre:.3f}s)", flush=True)

    ta = time.perf_counter()
    pa = run_r5_a()
    dta = time.perf_counter() - ta
    print(f"[R5-A] ok={pa['ok']} ({dta:.3f}s)", flush=True)

    tb = time.perf_counter()
    pb = run_r5_b(gauss_data)
    dtb = time.perf_counter() - tb
    print(f"[R5-B] ok={pb['ok']} ({dtb:.3f}s)", flush=True)

    tc = time.perf_counter()
    pc = run_r5_c()
    dtc = time.perf_counter() - tc
    print(f"[R5-C] ok={pc['ok']} ({dtc:.3f}s)", flush=True)

    td = time.perf_counter()
    pd = run_r5_d()
    dtd = time.perf_counter() - td
    print(f"[R5-D] ok={pd['ok']} ({dtd:.3f}s)", flush=True)

    total_dt = time.perf_counter() - t0
    receipt = {
        "run_id": "Run5-PreFormalization-Probes-v1",
        "elapsed_seconds": total_dt,
        "probe_timings_seconds": {
            "precompute_gauss": round(dt_pre, 3),
            "R5_A_wall1_contour_shift": round(dta, 3),
            "R5_B_hecke_allk_turan_341": round(dtb, 3),
            "R5_C_legendre_short_window_pven": round(dtc, 3),
            "R5_D_twin_korial2_dh_omc": round(dtd, 3),
        },
        "R5_A_wall1_contour_shift": pa,
        "R5_B_hecke_allk_turan_341": pb,
        "R5_C_legendre_short_window_pven": pc,
        "R5_D_twin_korial2_dh_omc": pd,
        "all_checks_ok": bool(pa["ok"] and pb["ok"] and pc["ok"] and pd["ok"]),
    }
    out_path = HERE / "run5_probes_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "all_checks_ok": receipt["all_checks_ok"],
                "elapsed_seconds": receipt["elapsed_seconds"],
                "receipt_path": str(out_path),
            },
            indent=2,
        )
    )
    assert receipt["all_checks_ok"]


if __name__ == "__main__":
    main()
