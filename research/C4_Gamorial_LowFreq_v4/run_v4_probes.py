#!/usr/bin/env python3
"""
Unified runner for C4-Gamorial-LowFreq-v4 (100% Native Pure-Pulse Prime Source +
FPSK Frequency-Phase-Shift Keying Carriers + Composite 180-deg Hemisphere +
Full Astra Kernel-Coverage & Norm-25 / Conjugate-Split Swap Rejection Gates).

Writes machine-verified receipt `c4_v4_probe_receipt.json` inside `C4_Gamorial_LowFreq_v4/`.
Zero `.lean` edits, zero `lake` calls, zero edits to v1/v2/v3 or SGCounter.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from probe_v4_p1_native_flicker_fpsk_voronoi import run_v4_p1
from probe_v4_p2_2d_gamorial_and_clipped_transfer import run_v4_p2
from probe_v4_p3_fpsk_carrier_9channel_and_species import run_v4_p3
from probe_v4_p4_countercases_and_fpsk_gates import run_v4_p4
from v4_common import (
    eisen_primes_and_factorizations,
    gauss_primes_and_factorizations,
    rational_primes_and_factorizations,
)


def main() -> None:
    t0 = time.perf_counter()

    t_pre = time.perf_counter()
    rat_data = rational_primes_and_factorizations(4000)
    gauss_data = gauss_primes_and_factorizations(10000)
    eisen_data = eisen_primes_and_factorizations(3000)
    dt_pre = time.perf_counter() - t_pre
    print(
        f"[PRE] Z_primes={len(rat_data['primes'])}, "
        f"gauss_primaries={len(gauss_data['primaries'])} (primes={len(gauss_data['primes'])}), "
        f"eisen_primaries={len(eisen_data['primaries'])} ({dt_pre:.3f}s)",
        flush=True,
    )

    t1 = time.perf_counter()
    p1 = run_v4_p1(rat_data, gauss_data, eisen_data)
    dt1 = time.perf_counter() - t1
    print(f"[V4_P1] ok={p1['ok']} ({dt1:.3f}s)", flush=True)

    t2 = time.perf_counter()
    p2 = run_v4_p2(gauss_data)
    dt2 = time.perf_counter() - t2
    print(f"[V4_P2] ok={p2['ok']} ({dt2:.3f}s)", flush=True)

    t3 = time.perf_counter()
    p3 = run_v4_p3(rat_data, gauss_data, eisen_data)
    dt3 = time.perf_counter() - t3
    print(f"[V4_P3] ok={p3['ok']} ({dt3:.3f}s)", flush=True)

    t4 = time.perf_counter()
    p4 = run_v4_p4(rat_data, gauss_data)
    dt4 = time.perf_counter() - t4
    print(f"[V4_P4] ok={p4['ok']} ({dt4:.3f}s)", flush=True)

    total_dt = time.perf_counter() - t0
    receipt = {
        "run_id": "C4-Gamorial-LowFreq-v4",
        "elapsed_seconds": total_dt,
        "probe_timings_seconds": {
            "precompute_native_pulse_sources": round(dt_pre, 3),
            "V4_P1": round(dt1, 3),
            "V4_P2": round(dt2, 3),
            "V4_P3": round(dt3, 3),
            "V4_P4": round(dt4, 3),
        },
        "V4_P1_native_flicker_fpsk_voronoi": p1,
        "V4_P2_2d_gamorial_and_clipped_transfer": p2,
        "V4_P3_fpsk_carrier_9channel_and_species": p3,
        "V4_P4_countercases_and_fpsk_gates": p4,
        "all_checks_ok": bool(p1["ok"] and p2["ok"] and p3["ok"] and p4["ok"]),
    }

    out_path = HERE / "c4_v4_probe_receipt.json"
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
