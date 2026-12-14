#!/usr/bin/env python3
"""
Unified Runner for C4-Gamorial-LowFreq-v3 (Native Prime Source + Physical Reconstruction Gate +
`#158` 9-Channel Gaussian Source Lift + Jesse's `RSCi` 180-deg Hemisphere + Exact Dual Voronoi).
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from v3_common import (  # type: ignore  # noqa: E402
    eisen_primes_and_factorizations,
    gauss_primes_and_factorizations,
    rational_primes_and_factorizations,
)
from probe_v3_p1_native_flicker_dual_voronoi import run_v3_p1  # type: ignore  # noqa: E402
from probe_v3_p2_2d_gamorial_exact_cutoffs import run_v3_p2  # type: ignore  # noqa: E402
from probe_v3_p3_9channel_species_and_reconstruction import run_v3_p3  # type: ignore  # noqa: E402
from probe_v3_p4_countercases_and_swap_gate import run_v3_p4  # type: ignore  # noqa: E402


def main() -> None:
    t0 = time.perf_counter()
    timings = {}

    ts = time.perf_counter()
    rat_data = rational_primes_and_factorizations(4000)
    gauss_data = gauss_primes_and_factorizations(10000)
    eisen_data = eisen_primes_and_factorizations(3000)
    timings["precompute_native_pulse_sources"] = round(time.perf_counter() - ts, 3)
    print(
        f"[PRE] Z_primes={len(rat_data['primes'])}, "
        f"gauss_primaries={len(gauss_data['primaries'])} (primes={len(gauss_data['primes'])}), "
        f"eisen_primaries={len(eisen_data['primaries'])} ({timings['precompute_native_pulse_sources']}s)",
        flush=True,
    )

    ts = time.perf_counter()
    p1 = run_v3_p1(rat_data, gauss_data, eisen_data)
    timings["V3_P1"] = round(time.perf_counter() - ts, 3)
    print(f"[V3_P1] ok={p1['ok']} ({timings['V3_P1']}s)", flush=True)

    ts = time.perf_counter()
    p2 = run_v3_p2(gauss_data)
    timings["V3_P2"] = round(time.perf_counter() - ts, 3)
    print(f"[V3_P2] ok={p2['ok']} ({timings['V3_P2']}s)", flush=True)

    ts = time.perf_counter()
    p3 = run_v3_p3(rat_data, gauss_data, eisen_data)
    timings["V3_P3"] = round(time.perf_counter() - ts, 3)
    print(f"[V3_P3] ok={p3['ok']} ({timings['V3_P3']}s)", flush=True)

    ts = time.perf_counter()
    p4 = run_v3_p4(rat_data, gauss_data)
    timings["V3_P4"] = round(time.perf_counter() - ts, 3)
    print(f"[V3_P4] ok={p4['ok']} ({timings['V3_P4']}s)", flush=True)

    elapsed = time.perf_counter() - t0
    receipt = {
        "run_id": "C4-Gamorial-LowFreq-v3",
        "elapsed_seconds": elapsed,
        "probe_timings_seconds": timings,
        "V3_P1_native_flicker_dual_voronoi": p1,
        "V3_P2_2d_gamorial_exact_cutoffs": p2,
        "V3_P3_9channel_species_and_rsci_hemisphere": p3,
        "V3_P4_countercases_and_swap_gate": p4,
        "all_checks_ok": bool(p1["ok"] and p2["ok"] and p3["ok"] and p4["ok"]),
    }

    out_path = HERE / "c4_v3_probe_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {"all_checks_ok": receipt["all_checks_ok"], "elapsed_seconds": elapsed, "receipt_path": str(out_path)},
            indent=2,
        )
    )
    assert receipt["all_checks_ok"] is True


if __name__ == "__main__":
    main()
