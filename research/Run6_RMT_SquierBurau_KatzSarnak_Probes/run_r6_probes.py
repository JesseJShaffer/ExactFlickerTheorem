#!/usr/bin/env python3
"""
Master Runner for Run-6 Pre-Formalization Verifications (R6-A through R6-D):
  Runs in complete isolation while Run 5 executes in the main session
  (zero `.lean` edits, zero `lake` calls, zero `git` mutations, zero `ES_Zeros` imports).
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
from r6_a_squier_psi1_complex_burau import run_r6_a  # noqa: E402
from r6_b_burau_rmt_equidistribution_honest_test import run_r6_b  # noqa: E402
from r6_c_grh43b_allk_absorber_rmt_moments import run_r6_c  # noqa: E402
from r6_d_legendre_l4_markov_crossover_check import run_r6_d  # noqa: E402


def main() -> None:
    t0 = time.perf_counter()

    tp = time.perf_counter()
    gauss_data = gauss_primes_and_factorizations(1200)
    t_pre = time.perf_counter() - tp
    print(f"[PRE] gauss_primaries={len(gauss_data['primaries'])} ({t_pre:.3f}s)", flush=True)

    ta = time.perf_counter()
    res_a = run_r6_a(gauss_data)
    t_a = time.perf_counter() - ta
    print(f"[R6-A] ok={res_a['ok']} ({t_a:.3f}s)", flush=True)

    tb = time.perf_counter()
    res_b = run_r6_b()
    t_b = time.perf_counter() - tb
    print(f"[R6-B] ok={res_b['ok']} ({t_b:.3f}s)", flush=True)

    tc = time.perf_counter()
    res_c = run_r6_c(gauss_data)
    t_c = time.perf_counter() - tc
    print(f"[R6-C] ok={res_c['ok']} ({t_c:.3f}s)", flush=True)

    td = time.perf_counter()
    res_d = run_r6_d()
    t_d = time.perf_counter() - td
    print(f"[R6-D] ok={res_d['ok']} ({t_d:.3f}s)", flush=True)

    elapsed = time.perf_counter() - t0
    receipt = {
        "run_id": "Run6-RMT-SquierBurau-KatzSarnak-Probes-v1",
        "elapsed_seconds": elapsed,
        "probe_timings_seconds": {
            "precompute_gauss": round(t_pre, 3),
            "R6_A_squier_psi1_complex_burau": round(t_a, 3),
            "R6_B_burau_rmt_equidistribution": round(t_b, 3),
            "R6_C_grh43b_katz_sarnak_symmetry": round(t_c, 3),
            "R6_D_legendre_l4_markov_crossover": round(t_d, 3),
        },
        "R6_A_squier_psi1_complex_burau": res_a,
        "R6_B_burau_rmt_equidistribution": res_b,
        "R6_C_grh43b_katz_sarnak_symmetry": res_c,
        "R6_D_legendre_l4_markov_crossover": res_d,
        "all_checks_ok": bool(res_a["ok"] and res_b["ok"] and res_c["ok"] and res_d["ok"]),
    }

    out_path = HERE / "run6_probes_receipt.json"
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
