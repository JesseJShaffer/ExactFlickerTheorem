#!/usr/bin/env python3
"""
Unified Runner for C4-Gamorial-LowFreq-v1 Probes (`P1`-`P4`)
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from probe_p1_zeta_svj_and_lowfreq import run_probe_p1  # type: ignore  # noqa: E402
from probe_p2_dynamic_gamorial_and_odd_species import run_probe_p2  # type: ignore  # noqa: E402
from probe_p3_twisted_chi4_chi23_microscope import run_probe_p3  # type: ignore  # noqa: E402
from probe_p4_countercase_offline_zero_bisection import run_probe_p4  # type: ignore  # noqa: E402


def main() -> None:
    t0 = time.perf_counter()
    timings = {}

    ts = time.perf_counter()
    p1 = run_probe_p1()
    timings["P1"] = round(time.perf_counter() - ts, 3)
    print(f"[P1] ok={p1['ok']} ({timings['P1']}s)", flush=True)

    ts = time.perf_counter()
    p2 = run_probe_p2()
    timings["P2"] = round(time.perf_counter() - ts, 3)
    print(f"[P2] ok={p2['ok']} ({timings['P2']}s)", flush=True)

    ts = time.perf_counter()
    p3 = run_probe_p3()
    timings["P3"] = round(time.perf_counter() - ts, 3)
    print(f"[P3] ok={p3['ok']} ({timings['P3']}s)", flush=True)

    ts = time.perf_counter()
    p4 = run_probe_p4()
    timings["P4"] = round(time.perf_counter() - ts, 3)
    print(f"[P4] ok={p4['ok']} ({timings['P4']}s)", flush=True)

    elapsed = time.perf_counter() - t0

    receipt = {
        "run_id": "C4-Gamorial-LowFreq-v1",
        "elapsed_seconds": elapsed,
        "probe_timings_seconds": timings,
        "P1_zeta_svj_and_lowfreq": p1,
        "P2_dynamic_gamorial_and_odd_species": p2,
        "P3_twisted_chi4_chi23_microscope": p3,
        "P4_countercase_offline_zero_bisection": p4,
        "all_checks_ok": bool(p1["ok"] and p2["ok"] and p3["ok"] and p4["ok"]),
    }

    out_path = HERE / "c4_probe_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_checks_ok": receipt["all_checks_ok"], "elapsed_seconds": elapsed, "receipt_path": str(out_path)}, indent=2))
    assert receipt["all_checks_ok"] is True


if __name__ == "__main__":
    main()
