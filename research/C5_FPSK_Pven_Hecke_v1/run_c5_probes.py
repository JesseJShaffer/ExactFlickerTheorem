#!/usr/bin/env python3
"""
Unified runner for C5-FPSK-Pven-Hecke-v1 (Step-1 Isolated Python Verification):
  - C5_P1: Pure-pulse imaginary Pven well-ordered partitions (`Z`, `Z[i]`, `Z[w]`, `D=23`) +
           `PVEN-GUARD-E1` (`506` Eisenstein filter-before-bucket) & `PVEN-GUARD-CONJ` (`183`/`85`).
  - C5_P2: 2D `FPSK` horizontal row-scan Pven-labeled Timing Burau gap polynomials (`y=1, 2` in `Z[i]`
           and `y=1` in `Z[w]`), lifting Astra's Priority #1 upgrade into 2D!
  - C5_P3: Entire Hecke Grossencharakter `L(s, psi_k)` (`k = 1, 2`) — analytic dual of `FPSK` breaking
           `GAM-GUARD-2`, `V4-GUARD-8`, and `RH-GUARD-41` + honest `L_{>B}(s, psi_1)` tail experiment.
  - C5_P4: `#150`/`#151` anchored Lighthouse spine vs. tail calibration for Run-4 Lane D2.

Zero `.lean` edits, zero `lake` calls, zero `git` mutations, zero edits to v1-v4 or SGCounter.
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

from c5_p1_imaginary_pvens import run_c5_p1
from c5_p2_fpsk_row_pven_gaps import run_c5_p2
from c5_p3_hecke_grossencharakter import run_c5_p3
from c5_p4_lighthouse_anchor_pincer import run_c5_p4
from v4_common import (
    eisen_primes_and_factorizations,
    gauss_primes_and_factorizations,
    rational_primes_and_factorizations,
)


def main() -> None:
    t0 = time.perf_counter()

    t_pre = time.perf_counter()
    rat_data = rational_primes_and_factorizations(4096)
    gauss_data = gauss_primes_and_factorizations(10000)
    eisen_data_10k = eisen_primes_and_factorizations(10000)
    dt_pre = time.perf_counter() - t_pre
    print(
        f"[PRE] Z_primes={len(rat_data['primes'])}, "
        f"gauss_primaries={len(gauss_data['primaries'])}, "
        f"eisen_primaries={len(eisen_data_10k['primaries'])} ({dt_pre:.3f}s)",
        flush=True,
    )

    t1 = time.perf_counter()
    p1 = run_c5_p1(rat_data, gauss_data, eisen_data_10k)
    dt1 = time.perf_counter() - t1
    print(f"[C5_P1] ok={p1['ok']} ({dt1:.3f}s)", flush=True)

    t2 = time.perf_counter()
    p2 = run_c5_p2(gauss_data, eisen_data_10k)
    dt2 = time.perf_counter() - t2
    print(f"[C5_P2] ok={p2['ok']} ({dt2:.3f}s)", flush=True)

    t3 = time.perf_counter()
    p3 = run_c5_p3(gauss_data)
    dt3 = time.perf_counter() - t3
    print(f"[C5_P3] ok={p3['ok']} ({dt3:.3f}s)", flush=True)

    t4 = time.perf_counter()
    p4 = run_c5_p4()
    dt4 = time.perf_counter() - t4
    print(f"[C5_P4] ok={p4['ok']} ({dt4:.3f}s)", flush=True)

    total_dt = time.perf_counter() - t0
    receipt = {
        "run_id": "C5-FPSK-Pven-Hecke-v1",
        "elapsed_seconds": total_dt,
        "probe_timings_seconds": {
            "precompute_pure_pulse": round(dt_pre, 3),
            "C5_P1": round(dt1, 3),
            "C5_P2": round(dt2, 3),
            "C5_P3": round(dt3, 3),
            "C5_P4": round(dt4, 3),
        },
        "C5_P1_imaginary_pvens": p1,
        "C5_P2_fpsk_row_pven_gaps": p2,
        "C5_P3_hecke_grossencharakter": p3,
        "C5_P4_lighthouse_anchor_pincer": p4,
        "all_checks_ok": bool(p1["ok"] and p2["ok"] and p3["ok"] and p4["ok"]),
    }

    out_path = HERE / "c5_probe_receipt.json"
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
