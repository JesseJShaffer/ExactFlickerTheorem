#!/usr/bin/env python3
"""
Unified Runner for IO-Omega-Flat-v1 Probes (`IO1`-`IO5`).
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from io_common import eisen_primes_and_factorizations, gauss_primes_and_factorizations  # type: ignore  # noqa: E402
from probe_io1_imaginary_native_omega_and_char_lock import run_probe_io1  # type: ignore  # noqa: E402
from probe_io2_gaussian_bias_and_quarter_turn_euler import run_probe_io2  # type: ignore  # noqa: E402
from probe_io3_pseudospecies_flattening_final_position import run_probe_io3  # type: ignore  # noqa: E402
from probe_io4_non_ufd_d23_ideal_omega_and_eisenstein import run_probe_io4  # type: ignore  # noqa: E402
from probe_io5_native_countercases import run_probe_io5  # type: ignore  # noqa: E402


def main() -> None:
    t0 = time.perf_counter()
    timings = {}

    ts = time.perf_counter()
    gauss_data = gauss_primes_and_factorizations(10000)
    eisen_data = eisen_primes_and_factorizations(3000)
    timings["precompute_2d_factors"] = round(time.perf_counter() - ts, 3)
    print(
        f"[PRE] gauss_primaries={len(gauss_data['primaries'])}, eisen_primaries={len(eisen_data['primaries'])} ({timings['precompute_2d_factors']}s)",
        flush=True,
    )

    ts = time.perf_counter()
    io1 = run_probe_io1(gauss_data, eisen_data)
    timings["IO1"] = round(time.perf_counter() - ts, 3)
    print(f"[IO1] ok={io1['ok']} ({timings['IO1']}s)", flush=True)

    ts = time.perf_counter()
    io2 = run_probe_io2(gauss_data)
    timings["IO2"] = round(time.perf_counter() - ts, 3)
    print(f"[IO2] ok={io2['ok']} ({timings['IO2']}s)", flush=True)

    ts = time.perf_counter()
    io3 = run_probe_io3(gauss_data)
    timings["IO3"] = round(time.perf_counter() - ts, 3)
    print(f"[IO3] ok={io3['ok']} ({timings['IO3']}s)", flush=True)

    ts = time.perf_counter()
    io4 = run_probe_io4(eisen_data)
    timings["IO4"] = round(time.perf_counter() - ts, 3)
    print(f"[IO4] ok={io4['ok']} ({timings['IO4']}s)", flush=True)

    ts = time.perf_counter()
    io5 = run_probe_io5(gauss_data, eisen_data)
    timings["IO5"] = round(time.perf_counter() - ts, 3)
    print(f"[IO5] ok={io5['ok']} ({timings['IO5']}s)", flush=True)

    elapsed = time.perf_counter() - t0
    receipt = {
        "run_id": "IO-Omega-Flat-v1",
        "elapsed_seconds": elapsed,
        "probe_timings_seconds": timings,
        "IO1_imaginary_native_omega_and_char_lock": io1,
        "IO2_gaussian_bias_and_quarter_turn_euler": io2,
        "IO3_pseudospecies_flattening_final_position": io3,
        "IO4_non_ufd_d23_ideal_omega_and_eisenstein": io4,
        "IO5_native_countercases": io5,
        "all_checks_ok": bool(io1["ok"] and io2["ok"] and io3["ok"] and io4["ok"] and io5["ok"]),
    }

    out_path = HERE / "io_probe_receipt.json"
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
