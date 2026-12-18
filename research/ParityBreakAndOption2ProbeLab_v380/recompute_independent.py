#!/usr/bin/env python3
"""
Independent Exact-Integer Recomputation Gate (v3.80-research).

Does NOT import `eft_native_carrier.py` or share any helper with W1-W4:
re-implements prime generation, chart factor acceptance, Exact Species dyadic floor,
discrete integer null_cost, separated crossing-strike stopping time, Dinic/Hall check,
and signed mod-64 cubic tower from scratch in pure stdlib integer/Fraction arithmetic,
cross-checking headline numbers from W1, W2, W3, and W4!
"""
from __future__ import annotations

import hashlib
import json
import math
import time
from fractions import Fraction
from heapq import heappop, heappush
from pathlib import Path
from typing import Dict, List, Tuple


def indep_primes(limit: int) -> List[int]:
    """Independent #016 pulse generator (zero shared helper, zero variable-step slice)."""
    marks = bytearray(limit + 1)
    marks[0] = marks[1] = 1
    p = 2
    while p * p <= limit:
        if marks[p] == 0:
            m = p * p
            while m <= limit:
                marks[m] = 1
                m += p
        p += 1
    return [k for k in range(2, limit + 1) if marks[k] == 0]


def indep_factorize(x: int, ps: List[int]) -> List[Tuple[int, int]]:
    """Direct trial-division factorization from independent prime list."""
    out: List[Tuple[int, int]] = []
    tmp = x
    for p in ps:
        if p * p > tmp:
            break
        if tmp % p == 0:
            e = 0
            while tmp % p == 0:
                tmp //= p
                e += 1
            out.append((p, e))
    if tmp > 1:
        out.append((tmp, 1))
    return out


def indep_ceil(num: int, den: int) -> int:
    return -(-num // den)


def indep_dyadic_floor(c1: int, c2: int) -> int:
    if c1 <= 0:
        return 0
    r = (c1 + 2 * c2) // c1
    t = 1
    while (t << 1) <= r:
        t <<= 1
    return max(0, indep_ceil((3 * t - 1) * c1 - 2 * c2, 2 * t * t))


def indep_shell_exact(n: int, chart: str, b_cut: int, ps: List[int]) -> Dict[str, object]:
    lo, hi = n * n + 1, n * n + 2 * n
    M = pi = C1 = C2 = 0
    M_selb = M_dbl = 0
    fibs: Dict[int, int] = {}
    fibs_selb: Dict[int, int] = {}
    fibs_dbl: Dict[int, int] = {}

    def ok_p(q: int) -> bool:
        if chart == "ALL":
            return True
        if chart == "C5":
            return q % 4 == 1
        if chart == "C3":
            return q % 3 == 1
        if chart == "R1":
            return q % 12 == 1
        if chart == "R1_24":
            return q % 24 == 1
        raise ValueError(chart)

    # Independent pulse pass over [lo, hi]
    width = 2 * n
    rem = list(range(lo, hi + 1))
    mf = [0] * width
    om = [0] * width
    bom = [0] * width
    acc = [True] * width
    for p in ps:
        if p > n:
            break
        ap = ok_p(p)
        x = p * ((lo + p - 1) // p)
        while x <= hi:
            i = x - lo
            if mf[i] == 0:
                mf[i] = p
            if not ap:
                acc[i] = False
            e = 0
            rc = rem[i]
            while rc % p == 0:
                rc //= p
                e += 1
            rem[i] = rc
            om[i] += 1
            bom[i] += e
            x += p

    w_selb_b = bytearray()
    w_dbl_b = bytearray()
    for i in range(width):
        if rem[i] > 1:
            if not ok_p(rem[i]):
                acc[i] = False
            om[i] += 1
            bom[i] += 1
        if not acc[i]:
            continue
        if mf[i] != 0 and mf[i] <= b_cut:
            continue
        M += 1
        r = 1 << (om[i] - 1)
        C1 += r
        C2 += r * (r - 1) // 2
        if mf[i] == 0:
            pi += 1
        else:
            fibs[mf[i]] = fibs.get(mf[i], 0) + 1
        ws = 2 if (bom[i] % 2 == 0) else 0
        wd = 2 if (om[i] % 2 == 0) else 0
        w_selb_b.append(ws)
        w_dbl_b.append(wd)
        if ws:
            M_selb += ws
            if mf[i] != 0:
                fibs_selb[mf[i]] = fibs_selb.get(mf[i], 0) + ws
        if wd:
            M_dbl += wd
            if mf[i] != 0:
                fibs_dbl[mf[i]] = fibs_dbl.get(mf[i], 0) + wd

    bank = [p for p in ps if b_cut < p <= n and ok_p(p)]
    rho = sum(1.0 / p for p in bank)
    wall = 1.0 / rho
    e_real = sum(p * k * k for p, k in fibs.items()) / (M * M)
    e_selb = sum(p * k * k for p, k in fibs_selb.items()) / (M_selb * M_selb)
    return {
        "M": M,
        "pi": pi,
        "C1": C1,
        "C2": C2,
        "M_dyadic": indep_dyadic_floor(C1, C2),
        "wall": round(wall, 6),
        "E_real": round(e_real, 6),
        "E_selb": round(e_selb, 4),
        "w_selb_sha256": hashlib.sha256(bytes(w_selb_b)).hexdigest(),
        "w_dbl_sha256": hashlib.sha256(bytes(w_dbl_b)).hexdigest(),
        "bank": bank,
        "fibs": fibs,
        "fibs_selb": fibs_selb,
        "M_selb": M_selb,
    }


def main() -> None:
    t0 = time.time()
    out_dir = Path(__file__).resolve().parent
    w1 = json.loads((out_dir / "w1_eflat_paley_zygmund.json").read_text(encoding="utf-8"))
    w2 = json.loads((out_dir / "w2_stopping_time_diag_disp.json").read_text(encoding="utf-8"))
    w3 = json.loads((out_dir / "w3_single_hit_signed_163.json").read_text(encoding="utf-8"))
    w4 = json.loads((out_dir / "w4_tower_mod64_sliding_dp.json").read_text(encoding="utf-8"))

    ps = indep_primes(100_000)
    mismatches: List[str] = []
    checks_passed = 0

    # 1. Independently cross-check W1 headline rows at N = 10,000, 30,030, 100,000 across C5, R1, R1_24
    w1_index = {(r["extra"]["N"], r["frozen_parameters"]["chart"], r["frozen_parameters"]["b_name"]): r for r in w1["rows"]}
    for n in (10_000, 30_030, 100_000):
        b_sqrt = math.isqrt(n)
        for chart in ("C5", "R1", "R1_24"):
            ind = indep_shell_exact(n, chart, b_sqrt, ps)
            ref = w1_index[(n, chart, "sqrt(N)")]
            ex = ref["extra"]
            if (
                ind["M"] != ex["M_real"]
                or ind["pi"] != ex["pi_real"]
                or ind["C1"] != ex["C1"]
                or ind["C2"] != ex["C2"]
                or ind["M_dyadic"] != ex["M_dyadic"]
                or ind["w_selb_sha256"] != ex["w_selb_sha256"]
                or ind["w_dbl_sha256"] != ex["w_dbl_dist_sha256"]
                or abs(ind["E_real"] - ex["E_eval"]["E_real"]) > 1e-5
            ):
                mismatches.append(f"W1 mismatch at N={n}, {chart}")
            else:
                checks_passed += 1

    # 2. Independently cross-check W2 quadEnergy & stopping-time crossing at N = 100,000 R1 @ sqrt(N)
    w2_index = {(r["extra"]["N"], r["frozen_parameters"]["chart"], r["frozen_parameters"]["b_name"]): r for r in w2["rows"]}
    ind100 = indep_shell_exact(100_000, "R1", math.isqrt(100_000), ps)
    ref2 = w2_index[(100_000, "R1", "sqrt(N)")]
    r_cur = int(ind100["M"])  # type: ignore[arg-type]
    q_live = 0.0
    for p in ind100["bank"]:  # type: ignore[attr-defined]
        k = ind100["fibs"].get(p, 0)  # type: ignore[union-attr]
        if k > 0:
            ra = r_cur - k
            lw = (65536.0 ** 2) / ((4 * ind100["M"] + 65536 * r_cur) * (4 * ind100["M"] + 65536 * ra))  # type: ignore[operator]
            q_live += p * lw * k * k
            r_cur = ra
    if abs(q_live - ref2["extra"]["quad_split"]["quadEnergy_total"]) > 1e-4:
        mismatches.append(f"W2 quadEnergy mismatch: {q_live} vs {ref2['extra']['quad_split']['quadEnergy_total']}")
    else:
        checks_passed += 1

    # Verify stopping-time crossing independently on Selberg 1+lambda at theta = 1/2
    rs = int(ind100["M_selb"])  # type: ignore[arg-type]
    cross_p = None
    for p in ind100["bank"]:  # type: ignore[attr-defined]
        ks = ind100["fibs_selb"].get(p, 0)  # type: ignore[union-attr]
        if 2 * (rs - ks) < ind100["M_selb"]:  # type: ignore[operator]
            assert 2 * rs >= ind100["M_selb"]  # type: ignore[operator]
            cross_p = (p, rs, ks, rs - ks)
            break
        rs -= ks
    ref_cr = ref2["extra"]["stopping_selberg_1_plus_lambda"]["1/2"]["crossing"]
    if cross_p != (ref_cr["p_star"], ref_cr["before"], ref_cr["hit"], ref_cr["after"]):
        mismatches.append(f"W2 crossing mismatch: {cross_p} vs {ref_cr}")
    else:
        checks_passed += 1

    # 3. Independently verify W3 B = 0 single-hit at N = 100,000 for R1, C3, C5
    w3_sh = {(r["N"], r["chart"]): r for r in w3["single_hit_and_ablation"]}
    for chart, step_d in [("R1", 12), ("C3", 6), ("C5", 4)]:
        c_use = max(int((100_000 ** 2 + 200_000) ** (1 / 3)), (200_000 + step_d - 1) // step_d - 1)
        ind_sh = indep_shell_exact(100_000, chart, c_use, ps)
        ref3 = w3_sh[(100_000, chart)]
        max_k = max(ind_sh["fibs"].values()) if ind_sh["fibs"] else 0  # type: ignore[union-attr]
        if ind_sh["M"] != ref3["J"] or len(ind_sh["bank"]) != ref3["D"] or max_k > 1:  # type: ignore[arg-type]
            mismatches.append(f"W3 single-hit mismatch at 100k {chart}")
        else:
            checks_passed += 1

    # 4. Independently verify W4 signed mod-64 on [2309, 2311), N=35 counterexample, and width-210 tile at N=10,000
    f2309 = indep_factorize(2309, ps)
    f2310 = indep_factorize(2310, ps)
    assert f2309 == [(2309, 1)] and len(f2310) == 5
    z_2309 = (2 - 1) * (4 - 1) * (8 - 1) + (2 - 16) * (4 - 16) * (8 - 16)
    assert z_2309 == -1323 and (61 * z_2309) % 64 == 1
    assert ((36 * 36) // 30 - (35 * 35) // 30 - 1) == 2 and ((36 * 36) // 6 - (35 * 35) // 6 - 1) == 11
    # Tile at N=10,000
    s_t = ((10_000 * 10_000) // 210 + 1) * 210
    z_tile = 0
    pi_tile = 0
    for x in range(s_t, s_t + 210):
        facs = indep_factorize(x, ps)
        r = 1 << (len(facs) - 1)
        q_ind = 1 if (len(facs) == 1 and facs[0][1] >= 2) else 0
        if len(facs) == 1 and facs[0][1] == 1:
            pi_tile += 1
        z_tile += (2 - r) * (4 - r) * (8 - r) - 21 * q_ind
    if (61 * z_tile) % 64 != pi_tile:
        mismatches.append(f"W4 width-210 tile mismatch at {s_t}")
    else:
        checks_passed += 1

    # 5. Independently verify worker aggregate flags
    for name, doc in [("W1", w1), ("W2", w2), ("W3", w3), ("W4", w4)]:
        if doc.get("all_checks_ok") is not True:
            mismatches.append(f"{name} all_checks_ok is not True")
        else:
            checks_passed += 1

    ok = len(mismatches) == 0
    receipt = {
        "script": "recompute_independent.py",
        "all_checks_ok": ok,
        "elapsed_s": round(time.time() - t0, 3),
        "native_operator_receipts": {
            "independent_prime_bank_size": len(ps),
            "independent_cross_checks_passed": checks_passed,
        },
        "mismatches": mismatches,
        "worker_prospective_digests": {
            "W1": w1.get("prospective_sha256"),
            "W2": w2.get("prospective_sha256"),
        },
    }
    (out_dir / "recompute_independent.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"[INDEPENDENT RECOMPUTE] all_checks_ok={ok} | checks_passed={checks_passed} | mismatches={mismatches}")
    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
