#!/usr/bin/env python3
"""
Unified Runner for 100% Native Prime-Source C4-Gamorial-LowFreq-v2 Probes (`V2_P1`-`V2_P4`).
Zero `%`-sieves, zero `math.gcd`, zero norm-only `p % 4 == 1` shortcuts, zero `0.75` Akatsuka `mp.e1`.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from v2_common import (  # type: ignore  # noqa: E402
    eisen_primes_and_factorizations,
    gauss_primes_and_factorizations,
    rational_primes_and_factorizations,
)
from probe_v2_p1_native_flicker_gw_and_voronoi import run_v2_p1  # type: ignore  # noqa: E402
from probe_v2_p2_2d_dynamic_gamorial_and_odd_species import run_v2_p2  # type: ignore  # noqa: E402
from probe_v2_p3_omega_flattening_and_pythagorean_dft import run_v2_p3  # type: ignore  # noqa: E402
from probe_v2_p4_final_solution_countercases import run_v2_p4  # type: ignore  # noqa: E402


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
    p1 = run_v2_p1(rat_data, gauss_data, eisen_data)
    timings["V2_P1"] = round(time.perf_counter() - ts, 3)
    print(f"[V2_P1] ok={p1['ok']} ({timings['V2_P1']}s)", flush=True)

    ts = time.perf_counter()
    p2 = run_v2_p2(gauss_data)
    timings["V2_P2"] = round(time.perf_counter() - ts, 3)
    print(f"[V2_P2] ok={p2['ok']} ({timings['V2_P2']}s)", flush=True)

    ts = time.perf_counter()
    p3 = run_v2_p3(rat_data, gauss_data, eisen_data)
    timings["V2_P3"] = round(time.perf_counter() - ts, 3)
    print(f"[V2_P3] ok={p3['ok']} ({timings['V2_P3']}s)", flush=True)

    ts = time.perf_counter()
    p4 = run_v2_p4(gauss_data)
    timings["V2_P4"] = round(time.perf_counter() - ts, 3)
    print(f"[V2_P4] ok={p4['ok']} ({timings['V2_P4']}s)", flush=True)

    elapsed = time.perf_counter() - t0
    receipt = {
        "run_id": "C4-Gamorial-LowFreq-v2-NativePrimeSource",
        "elapsed_seconds": elapsed,
        "probe_timings_seconds": timings,
        "V2_P1_native_flicker_gw_and_voronoi": p1,
        "V2_P2_2d_dynamic_gamorial_and_odd_species": p2,
        "V2_P3_omega_flattening_and_pythagorean_dft": p3,
        "V2_P4_final_solution_countercases": p4,
        "all_checks_ok": bool(p1["ok"] and p2["ok"] and p3["ok"] and p4["ok"]),
    }

    out_path = HERE / "c4_v2_probe_receipt.json"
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
