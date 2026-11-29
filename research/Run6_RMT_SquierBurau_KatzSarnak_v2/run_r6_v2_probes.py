#!/usr/bin/env python3
"""
Master Runner for Run-6 v2 Pre-Formalization Verifications (V2-A through V2-D):
  Isolated from Run 5, original Run6_Probes, and SGCounter/Run6Review.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
V4_DIR = HERE.parent / "C4_Gamorial_LowFreq_v4"
sys.path.insert(0, str(V4_DIR))
sys.path.insert(0, str(HERE))

from v4_common import gauss_primes_and_factorizations  # noqa: E402
from v2_a_burau_hecke_local_factor_and_transport import run_v2_a  # noqa: E402
from v2_b_owner_sensitive_nonbacktracking_burau import run_v2_b  # noqa: E402
from v2_c_eft_waxman_and_beyond_alpha1 import run_v2_c  # noqa: E402
from v2_d_legendre_one_sided_deficit_and_slack import run_v2_d  # noqa: E402


def main() -> None:
    t0 = time.perf_counter()

    tp = time.perf_counter()
    gauss_data = gauss_primes_and_factorizations(1200)
    t_pre = time.perf_counter() - tp
    print(f"[PRE] gauss_primaries={len(gauss_data['primaries'])} ({t_pre:.3f}s)", flush=True)

    ta = time.perf_counter()
    res_a = run_v2_a(gauss_data)
    t_a = time.perf_counter() - ta
    print(f"[V2-A] ok={res_a['ok']} ({t_a:.3f}s)", flush=True)

    tb = time.perf_counter()
    res_b = run_v2_b()
    t_b = time.perf_counter() - tb
    print(f"[V2-B] ok={res_b['ok']} ({t_b:.3f}s)", flush=True)

    tc = time.perf_counter()
    res_c = run_v2_c(gauss_data)
    t_c = time.perf_counter() - tc
    print(f"[V2-C] ok={res_c['ok']} ({t_c:.3f}s)", flush=True)

    td = time.perf_counter()
    res_d = run_v2_d()
    t_d = time.perf_counter() - td
    print(f"[V2-D] ok={res_d['ok']} ({t_d:.3f}s)", flush=True)

    elapsed = time.perf_counter() - t0
    receipt = {
        "run_id": "Run6-RMT-SquierBurau-KatzSarnak-v2",
        "elapsed_seconds": elapsed,
        "probe_timings_seconds": {
            "precompute_gauss": round(t_pre, 3),
            "V2_A_burau_hecke_local_and_transport": round(t_a, 3),
            "V2_B_owner_sensitive_nonbacktracking": round(t_b, 3),
            "V2_C_waxman_and_beyond_alpha1": round(t_c, 3),
            "V2_D_legendre_one_sided_deficit": round(t_d, 3),
        },
        "V2_A_burau_hecke_local_and_transport": res_a,
        "V2_B_owner_sensitive_nonbacktracking": res_b,
        "V2_C_waxman_and_beyond_alpha1": res_c,
        "V2_D_legendre_one_sided_deficit": res_d,
        "all_checks_ok": bool(res_a["ok"] and res_b["ok"] and res_c["ok"] and res_d["ok"]),
    }

    out_path = HERE / "run6_v2_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "all_checks_ok": receipt["all_checks_ok"],
                "elapsed_seconds": elapsed,
                "receipt_path": str(out_path),
            },
            indent=2,
        ),
        flush=True,
    )
    if not receipt["all_checks_ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
