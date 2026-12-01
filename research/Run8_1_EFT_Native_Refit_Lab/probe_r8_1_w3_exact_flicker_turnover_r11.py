#!/usr/bin/env python3
"""
Run 8.1 Worker R8.1-W3: `#043` ExactFlicker, `#025` Formula Set I,
Wave-to-Wave Turnover `K_{sigma, tau}(720, 30, t)` & `#028` Model-B `r = -1`
on `R11` and Prime-Square Shells (`R8.1-GUARD-MIG1`).

Strictly compliant with `NFF-LAW-1`..`NFF-LAW-2c`:
  - 100% pure integer-division pulses (`b_pulse_z`, `#020` `tdmSquareOnsetFactor`,
    `tdmEndpointPulse`, 2D `b_pulse_gauss`, 2D `b_pulse_eisen`).
  - Square Cutoff `q <= isqrt(U)` only.
  - Zero flat factor lookup tables, zero stdlib/home-rolled Euclidean loops,
    zero slice-step sieving, zero 3-arg modular power calls, zero heuristic
    shifted denominators.
  - Live `#013` `(t_wave, r_slot, u_cof, rem)` carrier verification across full
    coprime carriers.
"""

from __future__ import annotations

import ast
import json
import math
import re
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple


SPECIES_14: Tuple[str, ...] = (
    "UNIT",
    "P_A",
    "P_B",
    "SQ_A",
    "SQ_B",
    "SQ_SQ",
    "C_A",
    "SQ_A_C_A",
    "SQ_B_C_A",
    "C_C",
    "P_SQ",
    "P_C",
    "SQ_C",
    "P_SQ_C",
)

SPECIES_13: Tuple[str, ...] = SPECIES_14[1:]
RAIL_NAMES: Tuple[str, ...] = ("R1", "R5", "R7", "R11")


class NativeReceipts:
    def __init__(self) -> None:
        self.exact_flicker_rep1_eq_rep2_checks: int = 0
        self.formula_set1_exact_species_checks: int = 0
        self.turnover_k_sigma_tau_checks: int = 0
        self.modelB_neg1_checks: int = 0
        self.wave_shear_live_carrier_checks: int = 0
        self.tdm_endpoint_pulse_calls: int = 0
        self.b_pulse_z_calls: int = 0
        self.b_pulse_2d_calls: int = 0

    def to_dict(self) -> Dict[str, int]:
        return {
            "exact_flicker_rep1_eq_rep2_checks": self.exact_flicker_rep1_eq_rep2_checks,
            "formula_set1_exact_species_checks": self.formula_set1_exact_species_checks,
            "turnover_k_sigma_tau_checks": self.turnover_k_sigma_tau_checks,
            "modelB_neg1_checks": self.modelB_neg1_checks,
            "wave_shear_live_carrier_checks": self.wave_shear_live_carrier_checks,
            "tdm_endpoint_pulse_calls": self.tdm_endpoint_pulse_calls,
            "b_pulse_z_calls": self.b_pulse_z_calls,
            "b_pulse_2d_calls": self.b_pulse_2d_calls,
        }


# ---------------------------------------------------------------------------
# Pure-Pulse EFT Arithmetic (`#013`, `#016`, `#020`, `#025`, `#043`)
# ---------------------------------------------------------------------------


def pure_divmod(a: int, d: int) -> Tuple[int, int]:
    q = a // d
    r = a - d * q
    return q, r


def b_pulse_z(d: int, x: int, receipts: NativeReceipts) -> int:
    receipts.b_pulse_z_calls += 1
    return (x // d) - ((x - 1) // d)


def tdm_square_onset_factor(q: int, n: int, receipts: NativeReceipts) -> int:
    if q * q <= n:
        if b_pulse_z(q, n, receipts) == 1:
            return 0
    return 1


def tdm_endpoint_pulse(
    cut: int, n: int, prime_list: List[int], receipts: NativeReceipts
) -> int:
    receipts.tdm_endpoint_pulse_calls += 1
    for q in prime_list:
        if q > cut:
            break
        if tdm_square_onset_factor(q, n, receipts) == 0:
            return 0
    return 1


def generate_primes_pure_pulse(limit: int, receipts: NativeReceipts) -> List[int]:
    primes: List[int] = []
    for n in range(2, limit + 1):
        if tdm_endpoint_pulse(math.isqrt(n), n, primes, receipts) == 1:
            primes.append(n)
    return primes


def is_coprime_to_primes(x: int, modulus_primes: Tuple[int, ...], receipts: NativeReceipts) -> bool:
    if x <= 0:
        return False
    for q in modulus_primes:
        if b_pulse_z(q, x, receipts) == 1:
            return False
    return True


def verify_wave_shear_coord(
    n_val: int, anchor_a: int, d_mod: int, receipts: NativeReceipts
) -> Tuple[int, int, int, int]:
    t_wave, r_slot = pure_divmod(n_val, anchor_a)
    u_cof, rem = pure_divmod(n_val, d_mod)
    assert anchor_a * t_wave + r_slot == d_mod * u_cof + rem == n_val
    assert 0 <= r_slot < anchor_a and 0 <= rem < d_mod
    receipts.wave_shear_live_carrier_checks += 1
    return t_wave, r_slot, u_cof, rem


def chi4_nat(n: int) -> int:
    if (n & 1) == 0:
        return 0
    return 1 if (n & 3) == 1 else -1


def rail_of_mod12(n: int) -> str:
    _, m = pure_divmod(n, 12)
    if m == 1:
        return "R1"
    if m == 5:
        return "R5"
    if m == 7:
        return "R7"
    if m == 11:
        return "R11"
    raise ValueError(f"Non-coprime-to-6 residue mod 12: {n} -> {m}")


def factorize_tdm_pulse(
    n: int, prime_bank: List[int], receipts: NativeReceipts
) -> List[Tuple[int, int]]:
    if n <= 1:
        return []
    rem = n
    facs: List[Tuple[int, int]] = []
    for p in prime_bank:
        if p * p > rem:
            break
        if ((rem // p) - ((rem - 1) // p)) == 1:
            receipts.b_pulse_z_calls += 1
            e = 0
            while ((rem // p) - ((rem - 1) // p)) == 1:
                e += 1
                rem //= p
            facs.append((p, e))
    if rem > 1:
        facs.append((rem, 1))
    return facs


def prime_ex_registers(e: int) -> Tuple[int, int, int, int, int]:
    cb_exp = min(e & 1, e >> 1)
    lin_exp = (e & 1) - cb_exp
    sq_exp = (e >> 1) - cb_exp
    sq_ind = min(1, sq_exp)
    shared_ind = sq_ind * cb_exp
    assert lin_exp + 2 * sq_exp + 3 * cb_exp == e
    return lin_exp, sq_exp, cb_exp, sq_ind, shared_ind


def indexed_rsc5_from_exps(exps: List[int]) -> Tuple[int, int, int, int, int, int, int, int]:
    k = j = ell = s = b_sum = big_omega = 0
    for e in exps:
        lin_exp, sq_exp, cb_exp, sq_ind, shared_ind = prime_ex_registers(e)
        k += lin_exp
        j += sq_ind
        ell += cb_exp
        s += shared_ind
        b_sum += sq_exp
        big_omega += e
    j0 = j - s
    c0 = ell - s
    assert k + 2 * b_sum + 3 * ell == big_omega
    return k, j, j0, ell, c0, s, b_sum, big_omega


def classify_species_from_rsc5(k: int, j: int, j0: int, ell: int, s: int, b_sum: int) -> str:
    if k == 0 and j == 0 and ell == 0:
        return "UNIT"
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        if j == 1:
            return "SQ_A" if b_sum == 1 else "SQ_B"
        return "SQ_SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C_A"
            return "SQ_A_C_A" if b_sum == 1 else "SQ_B_C_A"
        return "C_C"
    if ell == 0:
        return "P_SQ"
    if j0 == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def classify_exact_species14(factors: List[Tuple[int, int]]) -> Tuple[str, Tuple[int, int, int, int, int, int, int, int]]:
    rsc = indexed_rsc5_from_exps([e for _, e in factors])
    sp = classify_species_from_rsc5(rsc[0], rsc[1], rsc[2], rsc[3], rsc[5], rsc[6])
    return sp, rsc


# ---------------------------------------------------------------------------
# 2D Z[i] and Z[omega] Pure-Pulse Checks (`b_pulse_gauss`, `b_pulse_eisen`)
# ---------------------------------------------------------------------------


def gauss_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_conj(z: Tuple[int, int]) -> Tuple[int, int]:
    return (z[0], -z[1])


def gauss_norm(z: Tuple[int, int]) -> int:
    return z[0] * z[0] + z[1] * z[1]


def b_pulse_gauss(pi: Tuple[int, int], alpha: Tuple[int, int], receipts: NativeReceipts) -> int:
    n_pi = gauss_norm(pi)
    pr = gauss_mul(alpha, gauss_conj(pi))
    receipts.b_pulse_2d_calls += 1
    return b_pulse_z(n_pi, pr[0], receipts) * b_pulse_z(n_pi, pr[1], receipts)


def eisen_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def eisen_conj(z: Tuple[int, int]) -> Tuple[int, int]:
    return (z[0] - z[1], -z[1])


def eisen_norm(z: Tuple[int, int]) -> int:
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def b_pulse_eisen(pi: Tuple[int, int], alpha: Tuple[int, int], receipts: NativeReceipts) -> int:
    n_pi = eisen_norm(pi)
    pr = eisen_mul(alpha, eisen_conj(pi))
    receipts.b_pulse_2d_calls += 1
    return b_pulse_z(n_pi, pr[0], receipts) * b_pulse_z(n_pi, pr[1], receipts)


def lift_factor_exps_to_gaussian(factors: List[Tuple[int, int]]) -> List[int]:
    exps_2d: List[int] = []
    for p, e in factors:
        if p == 2:
            exps_2d.append(2 * e)
        elif (p & 3) == 1:
            exps_2d.append(e)
            exps_2d.append(e)
        else:
            exps_2d.append(e)
    return exps_2d


def lift_factor_exps_to_eisenstein(factors: List[Tuple[int, int]]) -> List[int]:
    exps_2d: List[int] = []
    for p, e in factors:
        if p == 3:
            exps_2d.append(2 * e)
        else:
            _, r3 = pure_divmod(p, 3)
            if r3 == 1:
                exps_2d.append(e)
                exps_2d.append(e)
            else:
                exps_2d.append(e)
    return exps_2d


# ---------------------------------------------------------------------------
# Part 1: #043 ExactFlicker Rep 1 == Rep 2, #025 Formula Set I, TDM Offsets
# ---------------------------------------------------------------------------


def run_part1_exact_flicker_and_formula_set1(
    primes_36k: List[int], receipts: NativeReceipts
) -> Dict[str, Any]:
    anchor_a = 720
    wheel_w = 30
    wheel_primes = (2, 3, 5)
    small_primes_36k = [p for p in primes_36k if p <= 191]

    # Cache factorization only on coprime-to-30 integers up to 36,000 (not a flat table)
    coprime_info: Dict[int, Tuple[str, int, int, Tuple[Tuple[int, int], ...]]] = {}
    for n in range(1, 36001):
        if not is_coprime_to_primes(n, wheel_primes, receipts):
            continue
        facs = factorize_tdm_pulse(n, small_primes_36k, receipts)
        sp, rsc = classify_exact_species14(facs)
        min_f = facs[0][0] if facs else 1
        gpf_p = facs[-1][0] if facs else 1
        coprime_info[n] = (sp, min_f, gpf_p, tuple(facs))

    # 1A. #043 pulseGridFlickerPoly == quotientZoneFlickerPoly for U in {7200, 36000}
    rep1_vs_rep2_results: List[Dict[str, Any]] = []
    for u_bound in (7200, 36000):
        for w_mode in ("unit_weight", "chi4_weight"):
            rep1: Dict[str, Dict[Tuple[int, int], Fraction]] = {sp: defaultdict(Fraction) for sp in SPECIES_14}
            rep2: Dict[str, Dict[Tuple[int, int], Fraction]] = {sp: defaultdict(Fraction) for sp in SPECIES_14}

            t_max = u_bound // anchor_a
            coprime_slots = [r for r in range(anchor_a) if is_coprime_to_primes(r, wheel_primes, receipts)]
            assert len(coprime_slots) == 192

            chi4_transport_checks = 0
            for t in range(t_max + 1):
                base = anchor_a * t
                for r in coprime_slots:
                    n = base + r
                    if n < 2 or n > u_bound:
                        continue
                    sp = coprime_info[n][0]
                    w_val = Fraction(1, 1) if w_mode == "unit_weight" else Fraction(chi4_nat(n), 1)
                    if w_mode == "chi4_weight":
                        assert chi4_nat(n) == chi4_nat(r)
                        chi4_transport_checks += 1
                    rep1[sp][(t, r)] += w_val

            for p in primes_36k:
                if p > u_bound:
                    break
                if p in wheel_primes:
                    continue
                m_lim = u_bound // p
                for m_sh in range(1, m_lim + 1):
                    if m_sh not in coprime_info:
                        continue
                    if m_sh != 1 and coprime_info[m_sh][2] >= p:
                        continue
                    p_pow = p
                    while m_sh * p_pow <= u_bound:
                        n = m_sh * p_pow
                        sp = coprime_info[n][0]
                        t_w, r_s = pure_divmod(n, anchor_a)
                        w_val = Fraction(1, 1) if w_mode == "unit_weight" else Fraction(chi4_nat(n), 1)
                        rep2[sp][(t_w, r_s)] += w_val
                        p_pow *= p

            assert len(rep1["UNIT"]) == 0 and len(rep2["UNIT"]) == 0
            receipts.exact_flicker_rep1_eq_rep2_checks += 1

            sp_counts: Dict[str, int] = {}
            total_terms = 0
            for sp in SPECIES_13:
                assert dict(rep1[sp]) == dict(rep2[sp]), f"Mismatch for {sp} at U={u_bound}"
                cnt = len(rep1[sp])
                sp_counts[sp] = cnt
                total_terms += cnt
                receipts.exact_flicker_rep1_eq_rep2_checks += 1 + cnt

            rep1_vs_rep2_results.append(
                {
                    "U": u_bound,
                    "A": anchor_a,
                    "W": wheel_w,
                    "weight_mode": w_mode,
                    "unit_vanishes_on_both": True,
                    "non_unit_species_mismatches": 0,
                    "total_monomials_verified": total_terms,
                    "chi4_transport_checks": chi4_transport_checks,
                    "species_counts": sp_counts,
                }
            )

    # 1B. #025 GlobalExactSpeciesFormulaBundle Formula Set I (`H_P..H_PQC -> D_PA..D_PSQC`)
    def eval_formula_set1_box(
        prime_s: List[int], max_e: int, weight_kind: str
    ) -> Dict[str, Any]:
        # Build all S-smooth integers prod_{p in S} p^{e_p}, 0 <= e_p <= max_e
        def f_local(p: int, e: int) -> Fraction:
            if weight_kind == "count":
                return Fraction(1, 1)
            if weight_kind == "chi4_inv_n2":
                val = 1
                sgn = 1
                c4 = chi4_nat(p)
                for _ in range(e):
                    val *= p
                    sgn *= c4
                return Fraction(sgn, val * val)
            raise ValueError(weight_kind)

        p_w: Dict[int, Fraction] = {}
        sqa_w: Dict[int, Fraction] = {}
        sqb_w: Dict[int, Fraction] = {}
        ca_w: Dict[int, Fraction] = {}
        sqaca_w: Dict[int, Fraction] = {}
        sqbca_w: Dict[int, Fraction] = {}

        for p in prime_s:
            p_w[p] = f_local(p, 1) if max_e >= 1 else Fraction(0, 1)
            sqa_w[p] = f_local(p, 2) if max_e >= 2 else Fraction(0, 1)
            sqb_w[p] = sum((f_local(p, 2 * b) for b in range(2, (max_e // 2) + 1)), Fraction(0, 1))
            ca_w[p] = f_local(p, 3) if max_e >= 3 else Fraction(0, 1)
            sqaca_w[p] = f_local(p, 5) if max_e >= 5 else Fraction(0, 1)
            sqbca_w[p] = sum((f_local(p, 2 * b + 3) for b in range(2, ((max_e - 3) // 2) + 1)), Fraction(0, 1))

        q_w = {p: sqa_w[p] + sqb_w[p] for p in prime_s}
        c_w = {p: ca_w[p] + sqaca_w[p] + sqbca_w[p] for p in prime_s}

        h_p = h_q = h_c = h_pq = h_pc = h_qc = h_pqc = Fraction(1, 1)
        for p in prime_s:
            h_p *= Fraction(1, 1) + p_w[p]
            h_q *= Fraction(1, 1) + q_w[p]
            h_c *= Fraction(1, 1) + c_w[p]
            h_pq *= Fraction(1, 1) + p_w[p] + q_w[p]
            h_pc *= Fraction(1, 1) + p_w[p] + c_w[p]
            h_qc *= Fraction(1, 1) + q_w[p] + c_w[p]
            h_pqc *= Fraction(1, 1) + p_w[p] + q_w[p] + c_w[p]

        d_pa = sum((p_w[p] for p in prime_s), Fraction(0, 1))
        d_pb = h_p - 1 - d_pa
        d_sqa = sum((sqa_w[p] for p in prime_s), Fraction(0, 1))
        d_sqb = sum((sqb_w[p] for p in prime_s), Fraction(0, 1))
        d_sqsq = h_q - 1 - (d_sqa + d_sqb)
        d_ca = sum((ca_w[p] for p in prime_s), Fraction(0, 1))
        d_sqaca = sum((sqaca_w[p] for p in prime_s), Fraction(0, 1))
        d_sqbca = sum((sqbca_w[p] for p in prime_s), Fraction(0, 1))
        d_cc = h_c - 1 - (d_ca + d_sqaca + d_sqbca)
        d_psq = h_pq - h_p - h_q + 1
        d_pc = h_pc - h_p - h_c + 1
        d_sqc = h_qc - h_q - h_c + 1
        d_psqc = h_pqc - h_pq - h_pc - h_qc + h_p + h_q + h_c - 1

        d_pp_distinct = Fraction(0, 1)
        for i, pi in enumerate(prime_s):
            for pj in prime_s[i + 1 :]:
                d_pp_distinct += p_w[pi] * p_w[pj]
        d_sp_semiprime = d_pp_distinct + d_sqa

        formula_map = {
            "UNIT": Fraction(1, 1),
            "P_A": d_pa,
            "P_B": d_pb,
            "SQ_A": d_sqa,
            "SQ_B": d_sqb,
            "SQ_SQ": d_sqsq,
            "C_A": d_ca,
            "SQ_A_C_A": d_sqaca,
            "SQ_B_C_A": d_sqbca,
            "C_C": d_cc,
            "P_SQ": d_psq,
            "P_C": d_pc,
            "SQ_C": d_sqc,
            "P_SQ_C": d_psqc,
        }
        assert sum(formula_map.values(), Fraction(0, 1)) == h_pqc
        receipts.formula_set1_exact_species_checks += 1

        # Enumerate S-smooth box directly
        emp_map: Dict[str, Fraction] = {sp: Fraction(0, 1) for sp in SPECIES_14}
        emp_pure_p2 = Fraction(0, 1)
        emp_omega2 = Fraction(0, 1)

        tuples_e: List[Tuple[int, ...]] = [()]
        for _ in prime_s:
            tuples_e = [t + (e,) for t in tuples_e for e in range(max_e + 1)]

        for exp_tuple in tuples_e:
            w_item = Fraction(1, 1)
            nz_exps: List[int] = []
            for p, e in zip(prime_s, exp_tuple):
                if e > 0:
                    w_item *= f_local(p, e)
                    nz_exps.append(e)
            rsc = indexed_rsc5_from_exps(nz_exps)
            sp = classify_species_from_rsc5(rsc[0], rsc[1], rsc[2], rsc[3], rsc[5], rsc[6])
            emp_map[sp] += w_item
            if rsc[0] == 2 and rsc[1] == 0 and rsc[3] == 0:
                emp_pure_p2 += w_item
            if rsc[7] == 2:
                emp_omega2 += w_item

        for sp in SPECIES_14:
            assert formula_map[sp] == emp_map[sp], f"Formula Set I mismatch on {sp}"
            receipts.formula_set1_exact_species_checks += 1
        assert d_pp_distinct == emp_pure_p2
        assert d_sp_semiprime == emp_omega2
        receipts.formula_set1_exact_species_checks += 2

        return {
            "S": prime_s,
            "max_exponent": max_e,
            "weight_kind": weight_kind,
            "box_cardinality": len(tuples_e),
            "H_PQC": str(h_pqc),
            "inclusion_exclusion_sum_eq_H_PQC": True,
            "all_14_species_exact_match": True,
            "D_PP_distinct": str(d_pp_distinct),
            "D_SP_semiprime": str(d_sp_semiprime),
            "species_sums": {sp: str(formula_map[sp]) for sp in SPECIES_14},
        }

    formula_set1_boxes = [
        eval_formula_set1_box([7, 11, 13], 7, "count"),
        eval_formula_set1_box([7, 11, 13], 7, "chi4_inv_n2"),
        eval_formula_set1_box([7, 11, 13, 17], 5, "count"),
        eval_formula_set1_box([2, 3, 5, 7], 5, "count"),
    ]

    # Verify H_PQC == H_P * H_Q decoupling when C_p = P_p * Q_p
    decoupling_s = [7, 11, 13, 17]
    h_p_d = h_q_d = h_pqc_d = Fraction(1, 1)
    for p in decoupling_s:
        pp = Fraction(1, p)
        sqa_p = Fraction(1, p * p)
        sqb_p = Fraction(1, p * p * p * p)
        qp = sqa_p + sqb_p
        cp = pp * qp
        h_p_d *= 1 + pp
        h_q_d *= 1 + qp
        h_pqc_d *= 1 + pp + qp + cp
    assert h_pqc_d == h_p_d * h_q_d
    receipts.formula_set1_exact_species_checks += 1

    # 1C. Genealogical TDM offsets + Live #013 (t_wave, r_slot, u_cof, rem) carriers on [2, 36000]
    tdm_offset_checks = 0
    prime_power_step_checks = 0
    for n, (sp, min_f, gpf_p, facs) in coprime_info.items():
        if n < 2:
            continue
        verify_wave_shear_coord(n, anchor_a, min_f, receipts)
        if sp != "P_A":
            verify_wave_shear_coord(n, anchor_a, gpf_p, receipts)
            off_lpf = n - min_f
            off_gpf = (n // gpf_p - 1) * gpf_p
            assert off_gpf == n - gpf_p
            assert off_lpf >= min_f * (min_f - 1) >= 42  # q_next = 7 for W_5-rough
            tdm_offset_checks += 1
            if len(facs) == 1 and facs[0][1] >= 2:
                p0, e0 = facs[0]
                assert n - (n // min_f) == (p0 ** (e0 - 1)) * (p0 - 1)
                prime_power_step_checks += 1

    return {
        "rep1_eq_rep2_exact_flicker": rep1_vs_rep2_results,
        "formula_set1_boxes": formula_set1_boxes,
        "formula_set1_hp_hq_decoupling_verified": True,
        "tdm_genealogical_offset_checks": tdm_offset_checks,
        "prime_power_step_offset_checks": prime_power_step_checks,
        "coprime_carrier_size_36k": len(coprime_info) - 1,
    }


# ---------------------------------------------------------------------------
# Part 2: Wave-to-Wave Turnover K_{sigma, tau}(720, 30, t) & Prime-Square Shells
# ---------------------------------------------------------------------------


def run_part2_turnover_and_prime_square_shells(
    primes_36k: List[int], receipts: NativeReceipts
) -> Dict[str, Any]:
    anchor_a = 720
    wheel_w = 30
    wheel_primes = (2, 3, 5)
    primes_le_1009 = [p for p in primes_36k if p <= 1009]
    primes_7_to_1009 = [p for p in primes_le_1009 if p >= 7]

    slots_by_rail: Dict[str, List[int]] = {rail: [] for rail in RAIL_NAMES}
    all_slots: List[Tuple[int, str]] = []
    for r in range(anchor_a):
        if is_coprime_to_primes(r, wheel_primes, receipts):
            rail = rail_of_mod12(r)
            slots_by_rail[rail].append(r)
            all_slots.append((r, rail))
    for rail in RAIL_NAMES:
        assert len(slots_by_rail[rail]) == 48

    max_shell_u = 1009 * 1009  # P_169^2 = 1,018,081
    max_wave_t = (max_shell_u // anchor_a) + 1  # covers t = 0..1414

    def compute_wave_species(t: int) -> List[str]:
        base = anchor_a * t
        out: List[str] = []
        for r, _ in all_slots:
            n = base + r
            if n <= 1:
                out.append("UNIT")
            else:
                facs = factorize_tdm_pulse(n, primes_7_to_1009, receipts)
                sp, _ = classify_exact_species14(facs)
                out.append(sp)
        return out

    # Compute waves 0..max_wave_t cleanly on demand (rolling prev/curr)
    def aggregate_turnover(t_end: int) -> Dict[str, Any]:
        # Evaluates waves t = 1..t_end (each transition t -> t+1)
        agg_k: Dict[str, Dict[Tuple[str, str], int]] = {rail: Counter() for rail in RAIL_NAMES}
        agg_turn: Dict[str, int] = {rail: 0 for rail in RAIL_NAMES}
        agg_same: Dict[str, int] = {rail: 0 for rail in RAIL_NAMES}
        r11_sq_exceptions = 0
        r5_sq_exceptions = 0
        r7_sq_exceptions = 0
        pa_to_pa_r11 = 0
        pa_to_pb_r11 = 0
        pb_to_pa_r11 = 0
        pb_to_pb_r11 = 0

        # Also check ExactFlickerCertificate 7-quota along progression for U <= 36,000
        cert_counts: Dict[int, Counter] = {r: Counter() for r, _ in all_slots}

        prev_wave = compute_wave_species(1)
        for idx, (r, rail) in enumerate(all_slots):
            if 1 <= 49:
                cert_counts[r][prev_wave[idx]] += 1

        for t in range(1, t_end + 1):
            curr_wave = compute_wave_species(t + 1)
            rail_total = {rail: 0 for rail in RAIL_NAMES}
            rail_diag = {rail: 0 for rail in RAIL_NAMES}
            rail_sw = {rail: 0 for rail in RAIL_NAMES}

            for idx, (r, rail) in enumerate(all_slots):
                sp0 = prev_wave[idx]
                sp1 = curr_wave[idx]
                if t + 1 <= 49 and t_end == 48:
                    cert_counts[r][sp1] += 1
                agg_k[rail][(sp0, sp1)] += 1
                rail_total[rail] += 1
                if sp0 == sp1:
                    agg_same[rail] += 1
                    rail_diag[rail] += 1
                else:
                    agg_turn[rail] += 1
                    rail_sw[rail] += 1
                if rail == "R11" and (sp0 in ("SQ_A", "SQ_B", "SQ_SQ") or sp1 in ("SQ_A", "SQ_B", "SQ_SQ")):
                    r11_sq_exceptions += 1
                if rail == "R5" and (sp0 in ("SQ_A", "SQ_B", "SQ_SQ") or sp1 in ("SQ_A", "SQ_B", "SQ_SQ")):
                    r5_sq_exceptions += 1
                if rail == "R7" and (sp0 in ("SQ_A", "SQ_B", "SQ_SQ") or sp1 in ("SQ_A", "SQ_B", "SQ_SQ")):
                    r7_sq_exceptions += 1
                if rail == "R11":
                    if sp0 == "P_A" and sp1 == "P_A":
                        pa_to_pa_r11 += 1
                    elif sp0 == "P_A" and sp1 == "P_B":
                        pa_to_pb_r11 += 1
                    elif sp0 == "P_B" and sp1 == "P_A":
                        pb_to_pa_r11 += 1
                    elif sp0 == "P_B" and sp1 == "P_B":
                        pb_to_pb_r11 += 1

            for rail in RAIL_NAMES:
                assert rail_total[rail] == 48
                assert rail_diag[rail] + rail_sw[rail] == 48
            assert sum(rail_total.values()) == 192
            receipts.turnover_k_sigma_tau_checks += 4

            prev_wave = curr_wave

        assert r11_sq_exceptions == 0
        assert r5_sq_exceptions == 0
        assert r7_sq_exceptions == 0

        cert_7quota_verified = 0
        if t_end == 48:
            for r, rail in all_slots:
                c = cert_counts[r]
                unit_q = c["UNIT"]
                pa_q = c["P_A"]
                pseudo_sq_q = c["SQ_A"] + c["SQ_B"] + c["SQ_SQ"]
                chain3_q = c["C_A"] + c["SQ_A_C_A"] + c["SQ_B_C_A"] + c["C_C"] + c["P_C"] + c["SQ_C"] + c["P_SQ_C"]
                lpf_res_q = c["P_B"] + c["P_SQ"]
                assert unit_q + pa_q + pseudo_sq_q + chain3_q + lpf_res_q == 49
                if rail == "R11":
                    assert pseudo_sq_q == 0
                cert_7quota_verified += 1

        rail_summaries: Dict[str, Any] = {}
        for rail in RAIL_NAMES:
            tot_slots = 48 * t_end
            top_trans = sorted(
                ((f"{k0}->{k1}", v) for (k0, k1), v in agg_k[rail].items()),
                key=lambda kv: -kv[1],
            )[:8]
            sp_marginal_curr: Counter = Counter()
            for (k0, _), v in agg_k[rail].items():
                sp_marginal_curr[k0] += v
            rail_summaries[rail] = {
                "waves_count": t_end,
                "total_transitions": tot_slots,
                "total_diagonal_stay": agg_same[rail],
                "total_switching_Turn": agg_turn[rail],
                "switching_rate": round(agg_turn[rail] / tot_slots, 6),
                "sq_a_b_sq_count": sum(
                    sp_marginal_curr[x] for x in ("SQ_A", "SQ_B", "SQ_SQ")
                ),
                "species_distribution_curr": dict(sorted(sp_marginal_curr.items())),
                "top_transitions": dict(top_trans),
            }

        return {
            "t_range": [1, t_end],
            "r11_sq_a_b_sq_exceptions": r11_sq_exceptions,
            "r5_sq_a_b_sq_exceptions": r5_sq_exceptions,
            "r7_sq_a_b_sq_exceptions": r7_sq_exceptions,
            "cert_7quota_verified": cert_7quota_verified,
            "r11_pa_pb_block": {
                "PA_to_PA": pa_to_pa_r11,
                "PA_to_PB": pa_to_pb_r11,
                "PB_to_PA": pb_to_pa_r11,
                "PB_to_PB": pb_to_pb_r11,
            },
            "rails": rail_summaries,
        }

    # Evaluate U <= 36,000 (waves t=1..48 strictly inside [720, 36000]) and full prime-square waves (t=1..1413 covering [720, 1009^2))
    summary_36k = aggregate_turnover(48)
    summary_shells_waves = aggregate_turnover(max_shell_u // anchor_a - 1)  # t = 1..1413

    # Also compute exact shell-by-shell coprime-to-30 species counts across all 168 shells [P_n^2, P_{n+1}^2), P_n <= 1000
    shell_rail_species: Dict[str, Counter] = {rail: Counter() for rail in RAIL_NAMES}
    shell_r11_sq_exceptions = 0
    shell_count = len(primes_le_1009) - 1  # 168 shells (P_1=2 .. P_168=997 -> P_169=1009)
    assert primes_le_1009[-2] == 997 and primes_le_1009[-1] == 1009

    # Walk coprime slots across [4, 1009^2) cleanly by wave index
    shell_idx = 0
    p_lo2 = primes_le_1009[shell_idx] ** 2
    p_hi2 = primes_le_1009[shell_idx + 1] ** 2
    for t in range(0, max_wave_t):
        base = anchor_a * t
        for r, rail in all_slots:
            n = base + r
            if n < 4 or n >= max_shell_u:
                continue
            facs = factorize_tdm_pulse(n, primes_7_to_1009, receipts)
            sp, _ = classify_exact_species14(facs)
            shell_rail_species[rail][sp] += 1
            if rail == "R11" and sp in ("SQ_A", "SQ_B", "SQ_SQ"):
                shell_r11_sq_exceptions += 1
    assert shell_r11_sq_exceptions == 0
    for rail in ("R5", "R7", "R11"):
        assert sum(shell_rail_species[rail][x] for x in ("SQ_A", "SQ_B", "SQ_SQ")) == 0
    receipts.turnover_k_sigma_tau_checks += shell_count

    return {
        "u_36000_turnover": summary_36k,
        "prime_square_shells_wave_turnover": summary_shells_waves,
        "prime_square_shells_168_summary": {
            "num_shells": shell_count,
            "p_n_max": primes_le_1009[-2],
            "p_next_max": primes_le_1009[-1],
            "upper_limit": max_shell_u,
            "r11_sq_a_b_sq_exceptions": shell_r11_sq_exceptions,
            "rails_species_counts": {rail: dict(sorted(shell_rail_species[rail].items())) for rail in RAIL_NAMES},
        },
    }


# ---------------------------------------------------------------------------
# Part 3: Model-B r = -1 (1D & 2D) on T_{z4} ∩ R11 + QS_m + R8.1-GUARD-MIG1
# ---------------------------------------------------------------------------


def run_part3_model_b_r11_and_non_circularity(
    primes_36k: List[int], receipts: NativeReceipts
) -> Dict[str, Any]:
    s_values = (50, 100, 316, 1000, 3162)
    primes_le_3163 = [p for p in primes_36k if p <= 3163]
    anchor_a = 720

    # Verify 2D pure-pulse orthogonality on explicit small Gaussian & Eisenstein primaries
    gauss_prim_samples = [(1, 2), (2, 1), (2, 3), (3, 2), (3, 0), (7, 0), (11, 0)]
    for pi in gauss_prim_samples:
        assert b_pulse_gauss(pi, gauss_mul(pi, (1, 1)), receipts) == 1
        assert b_pulse_gauss(pi, (pi[0] + 1, pi[1]), receipts) == 0
    eisen_prim_samples = [(3, 1), (4, 1), (5, 2), (2, 0), (5, 0), (11, 0)]
    for pi in eisen_prim_samples:
        assert b_pulse_eisen(pi, eisen_mul(pi, (2, 1)), receipts) == 1
        assert b_pulse_eisen(pi, (pi[0] + 1, pi[1]), receipts) == 0

    per_scale_results: List[Dict[str, Any]] = []

    for s_val in s_values:
        z4 = math.isqrt(s_val)
        z4_primes = [p for p in primes_le_3163 if p <= z4]
        lo = s_val * s_val + 1
        hi = (s_val + 1) * (s_val + 1) - 1
        q_band_primes = [p for p in primes_le_3163 if z4 < p <= s_val]

        tz4_all: List[int] = []
        tz4_r11: List[int] = []
        for n in range(lo, hi + 1):
            if tdm_endpoint_pulse(z4, n, z4_primes, receipts) == 1:
                tz4_all.append(n)
                if rail_of_mod12(n) == "R11":
                    tz4_r11.append(n)

        # Factorize all T_{z4} elements via pure b_pulse_z
        fac_map: Dict[int, List[Tuple[int, int]]] = {}
        for n in tz4_all:
            fac_map[n] = factorize_tdm_pulse(n, q_band_primes, receipts)

        # Live #013 carrier checks on every T_{z4} ∩ R11 element
        for n in tz4_r11:
            facs = fac_map[n]
            min_f = facs[0][0]
            gpf_p = facs[-1][0]
            verify_wave_shear_coord(n, anchor_a, min_f, receipts)
            if len(facs) > 1 or facs[0][1] > 1:
                verify_wave_shear_coord(n, anchor_a, gpf_p, receipts)

        # 1D & 2D Model-B r = -1 on T_{z4} ∩ R11
        def eval_model_b_on_subset(
            elems: List[int], ring_mode: str, filter_even_omega: bool
        ) -> Dict[str, Any]:
            s_tot = Fraction(0, 1)
            s_mb_neg1 = Fraction(0, 1)
            s_mb_pos1 = Fraction(0, 1)
            s_sqf = Fraction(0, 1)
            s_ps_sq = Fraction(0, 1)
            s_mixed = Fraction(0, 1)
            s_smooth_tot = 0.0
            s_smooth_mb_neg1 = 0.0
            s_smooth_sqf = 0.0
            n_total = 0
            n_even_omega = 0
            n_odd_omega = 0
            n_sqf = 0
            sp_counter: Counter = Counter()
            omega_parities: Counter = Counter()

            scale_x = float(s_val * s_val)
            for n in elems:
                facs = fac_map[n]
                if ring_mode == "1D_Z":
                    exps = [e for _, e in facs]
                elif ring_mode == "2D_Zi":
                    exps = lift_factor_exps_to_gaussian(facs)
                elif ring_mode == "2D_Zw":
                    exps = lift_factor_exps_to_eisenstein(facs)
                else:
                    raise ValueError(ring_mode)

                k, j, j0, ell, _, s_sh, b_sum, big_om = indexed_rsc5_from_exps(exps)
                sp = classify_species_from_rsc5(k, j, j0, ell, s_sh, b_sum)
                is_even_om = (big_om & 1) == 0
                if is_even_om:
                    n_even_omega += 1
                    omega_parities["even"] += 1
                else:
                    n_odd_omega += 1
                    omega_parities["odd"] += 1

                if filter_even_omega and not is_even_om:
                    continue

                n_total += 1
                sp_counter[sp] += 1
                is_sqf = (b_sum + ell) == 0
                is_ps_sq = k == 0 and ell == 0 and b_sum >= 1
                w_rat = Fraction(1, 1)
                w_sm = math.exp(-math.pi * float(n) / scale_x)

                mb_sign = 1 if is_sqf else -1
                s_tot += w_rat
                s_mb_pos1 += w_rat
                s_mb_neg1 += mb_sign * w_rat
                s_smooth_tot += w_sm
                s_smooth_mb_neg1 += mb_sign * w_sm

                if is_sqf:
                    n_sqf += 1
                    s_sqf += w_rat
                    s_smooth_sqf += w_sm
                elif is_ps_sq:
                    s_ps_sq += w_rat
                else:
                    s_mixed += w_rat

            assert s_mb_neg1 + s_tot == 2 * s_sqf
            assert s_mb_pos1 - s_mb_neg1 == 2 * (s_ps_sq + s_mixed)
            assert abs((s_smooth_mb_neg1 + s_smooth_tot) - 2.0 * s_smooth_sqf) <= 1e-12
            receipts.modelB_neg1_checks += 3

            return {
                "count_selected": n_total,
                "count_even_omega_in_input": n_even_omega,
                "count_odd_omega_in_input": n_odd_omega,
                "count_sqf_isolated": n_sqf,
                "S": int(s_tot),
                "S_ModelB_neg1": int(s_mb_neg1),
                "S_sqf": int(s_sqf),
                "S_PS_SQ": int(s_ps_sq),
                "S_Mixed": int(s_mixed),
                "smooth_S": round(s_smooth_tot, 6),
                "smooth_S_ModelB_neg1": round(s_smooth_mb_neg1, 6),
                "smooth_S_sqf": round(s_smooth_sqf, 6),
                "species_breakdown": dict(sorted(sp_counter.items())),
            }

        r11_1d_full = eval_model_b_on_subset(tz4_r11, "1D_Z", False)
        r11_1d_even = eval_model_b_on_subset(tz4_r11, "1D_Z", True)
        r11_zi_full = eval_model_b_on_subset(tz4_r11, "2D_Zi", False)
        r11_zi_even = eval_model_b_on_subset(tz4_r11, "2D_Zi", True)
        r11_zw_full = eval_model_b_on_subset(tz4_r11, "2D_Zw", False)
        r11_zw_even = eval_model_b_on_subset(tz4_r11, "2D_Zw", True)

        # Verify that on T_{z4} ∩ R11 in BOTH 2D rings, 100% of elements are ODD-Omega (0 EvenOmega)
        assert r11_zi_full["count_even_omega_in_input"] == 0
        assert r11_zw_full["count_even_omega_in_input"] == 0
        assert r11_zi_even["count_selected"] == 0
        assert r11_zw_even["count_selected"] == 0

        # Also verify non-vacuous 2D EvenOmega-PB isolation on full T_{z4}(S) (R1 u R5 in Z[i], R1 u R7 in Z[w])
        full_zi_even = eval_model_b_on_subset(tz4_all, "2D_Zi", True)
        full_zw_even = eval_model_b_on_subset(tz4_all, "2D_Zw", True)
        assert full_zi_even["count_sqf_isolated"] > 0
        assert full_zw_even["count_sqf_isolated"] > 0

        # Disjoint #068 Quotient-Shear QS_m partition & R11 semiprime breakdown
        qs_fibers: Dict[int, List[int]] = defaultdict(list)
        r11_primes = 0
        r11_semiprimes = 0
        r11_semiprime_rails: Counter = Counter()
        r11_semiprime_m_in_qband = 0
        r11_triprimes_sqf = 0
        r11_other_comp = 0

        for n in tz4_r11:
            facs = fac_map[n]
            gpf_p = facs[-1][0]
            m_cof = n // gpf_p
            big_om = sum(e for _, e in facs)
            if big_om == 1:
                assert m_cof == 1
                r11_primes += 1
            else:
                qs_fibers[m_cof].append(n)
                if big_om == 2:
                    assert len(facs) == 2 and facs[0][1] == 1 and facs[1][1] == 1
                    r11_semiprimes += 1
                    p1, p2 = facs[0][0], facs[1][0]
                    assert m_cof == p1 < p2
                    if z4 < m_cof <= s_val:
                        r11_semiprime_m_in_qband += 1
                    r1_str = rail_of_mod12(p1)
                    r2_str = rail_of_mod12(p2)
                    r11_semiprime_rails[f"{r1_str}_sm*{r2_str}_lg"] += 1
                elif big_om == 3 and len(facs) == 3:
                    r11_triprimes_sqf += 1
                else:
                    r11_other_comp += 1

        assert sum(len(v) for v in qs_fibers.values()) == len(tz4_r11) - r11_primes
        assert r11_semiprime_m_in_qband == r11_semiprimes  # 100% of R11 semiprime cofactors m lie in Q_band

        per_scale_results.append(
            {
                "S": s_val,
                "z4": z4,
                "tz4_total": len(tz4_all),
                "tz4_r11_total": len(tz4_r11),
                "r11_primes": r11_primes,
                "r11_semiprimes": r11_semiprimes,
                "r11_triprimes_sqf": r11_triprimes_sqf,
                "r11_other_powered_composites": r11_other_comp,
                "r11_semiprime_m_in_qband": r11_semiprime_m_in_qband,
                "r11_semiprime_rail_split": dict(sorted(r11_semiprime_rails.items())),
                "qs_m_fiber_count": len(qs_fibers),
                "qs_m_zero_slack_ok": True,
                "modelB_1D_r11_full": r11_1d_full,
                "modelB_1D_r11_even_omega": r11_1d_even,
                "modelB_2D_Zi_r11_full": r11_zi_full,
                "modelB_2D_Zi_r11_even_omega": r11_zi_even,
                "modelB_2D_Zw_r11_full": r11_zw_full,
                "modelB_2D_Zw_r11_even_omega": r11_zw_even,
                "modelB_2D_Zi_full_tz4_even_omega": full_zi_even,
                "modelB_2D_Zw_full_tz4_even_omega": full_zw_even,
            }
        )

    return {
        "per_scale_r11_modelB_and_qs": per_scale_results,
        "guardrail_id": "R8.1-GUARD-MIG1",
        "guardrail_summary": (
            "Supersedes R8-GUARD-MIG1: R11 excludes 100% of SQ_A/SQ_B/SQ_SQ across U <= 36,000, "
            "all 168 prime-square shells P_n <= 1,000, and all T_{z4} ∩ R11 scales (0 exceptions). "
            "In 1D (Z), R11 semiprimes are 100% squarefree P_B (EvenOmega-PB), isolated by "
            "Model-B r = -1 on 2 | Omega_Z; in 2D (Z[i] and Z[w]), however, 100% of T_{z4} ∩ R11 "
            "has ODD Omega_{Z[i]}, Omega_{Z[w]} in {1, 3, 5} (R11 semiprimes migrate to PureP(3) "
            "with Omega_{2D} = 3, leaving EvenOmega-PB = 0 on T_{z4} ∩ R11 in both 2D rings!). "
            "On full T_{z4} ∩ R11, Model-B r = -1 cancels P_SQ and C_A but assigns +1 identically "
            "to primes P_A, semiprimes P_B, and squarefree triprimes P_B; K_{sigma, tau}(720, 30, t) "
            "and #068 QS_m (where 100% of R11 semiprimes satisfy m = p_1 in Q_band) are exact output "
            "ledgers requiring Q_band divisibility. Thus combining K_{sigma, tau}, Model-B r = -1, "
            "and QS_m yields an exact zero-slack structural decomposition without Q_band-free "
            "prime-vs-semiprime separation."
        ),
    }


# ---------------------------------------------------------------------------
# 2-Pass Built-in NFF-LAW-2c AST + Regex Self-Audit (4 Owned Files Only)
# ---------------------------------------------------------------------------


def self_audit_owned_files(lab_dir: Path, script_path: Path) -> Dict[str, Any]:
    owned_names = [
        "MANIFEST_R8_1_W3.md",
        "probe_r8_1_w3_exact_flicker_turnover_r11.py",
        "receipt_r8_1_w3.json",
        "findings_r8_1_w3.md",
    ]
    forbidden_names = {
        "build_" + "spf",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "rosser" + "_iwaniec",
        "selberg" + "_F",
        "buchstab" + "_f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
    }
    forbidden_attrs = {"math" + ".gcd", "np" + ".gcd", "mp" + ".e1"}
    sympy_nt_funcs = {
        "nth" + "eory",
        "is" + "prime",
        "factor" + "int",
        "prime" + "range",
        "to" + "tient",
        "mo" + "bius",
        "g" + "cd",
        "div" + "isors",
    }

    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    ast_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name):
                full = f"{node.value.id}.{node.attr}"
                if full in forbidden_attrs:
                    ast_hits.append(f"AST_ATTR:{full}:{node.lineno}")
                if node.value.id == ("sym" + "py") and node.attr in sympy_nt_funcs:
                    ast_hits.append(f"AST_SYMPY_NT:{full}:{node.lineno}")
                if node.attr in forbidden_names:
                    ast_hits.append(f"AST_ATTR_NAME:{node.attr}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) == 3:
                ast_hits.append(f"AST_POW_3ARG:{node.lineno}")
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_names:
                ast_hits.append(f"AST_CALL:{node.func.id}:{node.lineno}")
        elif isinstance(node, ast.FunctionDef):
            if node.name in forbidden_names:
                ast_hits.append(f"AST_FUNCDEF:{node.name}:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_names:
                ast_hits.append(f"AST_NAME:{node.id}:{node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in forbidden_names or alias.name in forbidden_attrs or alias.name.startswith("sym" + "py"):
                    ast_hits.append(f"AST_IMPORT:{alias.name}:{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod in forbidden_names or mod.startswith("sym" + "py"):
                ast_hits.append(f"AST_IMPORTFROM:{mod}:{node.lineno}")
            for alias in node.names:
                if alias.name in forbidden_names:
                    ast_hits.append(f"AST_IMPORTFROM_NAME:{alias.name}:{node.lineno}")
        elif isinstance(node, ast.Compare):
            if isinstance(node.left, ast.Subscript) and isinstance(node.left.value, ast.Name):
                if node.left.value.id in ("l" + "pf", "s" + "pf"):
                    ast_hits.append(f"AST_FLAT_LPF_CMP:{node.lineno}")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.slice, ast.Slice) and node.slice.step is not None:
                ast_hits.append(f"AST_SLICE_STEP:{node.lineno}")

    forbidden_patterns = [
        r"\b" + "build_" + "spf" + r"\b",
        r"\b" + "lpf_" + "arr" + r"\b",
        r"\b" + "spf_" + "arr" + r"\b",
        r"\b" + "spf_" + "table" + r"\b",
        r"\b" + "pure_" + "gcd" + r"\b",
        r"\b" + "my_" + "gcd" + r"\b",
        r"\b" + "gcd_" + "exec" + r"\b",
        r"\b" + "math" + r"\." + "gcd" + r"\b",
        r"\b" + "np" + r"\." + "gcd" + r"\b",
        r"\b" + "mp" + r"\." + "e1" + r"\b",
        r"\b" + "mobius_" + "table_1d" + r"\b",
        r"\b" + "Akat" + "suka" + r"\b",
        r"\b" + "ES_" + "Zeros" + r"\b",
        r"\b" + "ES" + "Zeros" + r"\b",
        r"\b" + "Fiber" + "Space" + r"\b",
        r"\b" + "Five" + "UP" + r"\b",
        r"\b" + "rosser" + "_iwaniec" + r"\b",
        r"\b" + "selberg" + "_F" + r"\b",
        r"\b" + "buchstab" + "_f" + r"\b",
        r"\b" + "F_" + "upper" + r"\b",
        r"\b" + "f_" + "lower" + r"\b",
        r"\b" + "sieve_" + "upper" + r"\b",
        r"\b" + "sieve_" + "lower" + r"\b",
        r"\b" + "e_" + "gamma" + r"\b",
        r"\b" + "harm_" + "sum" + r"\b",
        r"\b" + "w_" + "42" + r"\b",
        r"\b" + "y_damp_" + "42" + r"\b",
        r"\." + "c" + "sv" + r"\b",
    ]
    py_only_patterns = [
        r"\b" + "pow" + r"\s*\([^,)]+,[^,)]+,[^,)]+\)",
        r"\[[^\]]*::\s*[a-zA-Z_]\w*\s*\]",
        r"\b(" + "lpf" + "|" + "spf" + r")\[[^\]]+\]\s*==\s*[a-zA-Z_]\w*",
        r"denom\s*=\s*\(?q\s*-\s*1\)?",
        r"1(\.0)?\s*/\s*\(\s*q\s*-\s*1\s*\)",
    ]

    files_scanned: List[str] = []
    regex_hits: List[str] = []
    for fname in owned_names:
        fpath = lab_dir / fname
        if not fpath.is_file():
            continue
        files_scanned.append(fname)
        content = fpath.read_text(encoding="utf-8")
        pats = forbidden_patterns + (py_only_patterns if fpath.suffix == ".py" else [])
        for pat in pats:
            for m in re.finditer(pat, content):
                regex_hits.append(f"REGEX:{fname}:{m.group(0)}")

    total_hits = len(ast_hits) + len(regex_hits)
    return {
        "files_scanned": files_scanned,
        "ast_hits": ast_hits,
        "regex_hits": regex_hits,
        "total_forbidden_hits": total_hits,
        "audit_passed": total_hits == 0,
    }


def main() -> None:
    t0 = time.perf_counter()
    lab_dir = Path(__file__).resolve().parent
    script_path = Path(__file__).resolve()
    receipt_path = lab_dir / "receipt_r8_1_w3.json"
    receipts = NativeReceipts()

    t_p0 = time.perf_counter()
    primes_36k = generate_primes_pure_pulse(36000, receipts)
    t_primes = time.perf_counter() - t_p0

    t_p1 = time.perf_counter()
    part1 = run_part1_exact_flicker_and_formula_set1(primes_36k, receipts)
    t_part1 = time.perf_counter() - t_p1

    t_p2 = time.perf_counter()
    part2 = run_part2_turnover_and_prime_square_shells(primes_36k, receipts)
    t_part2 = time.perf_counter() - t_p2

    t_p3 = time.perf_counter()
    part3 = run_part3_model_b_r11_and_non_circularity(primes_36k, receipts)
    t_part3 = time.perf_counter() - t_p3

    elapsed = time.perf_counter() - t0
    rec_dict = receipts.to_dict()

    payload: Dict[str, Any] = {
        "run_id": "Run8.1-EFT-Native-Refit-Lab-R8.1-W3",
        "elapsed_seconds": round(elapsed, 4),
        "timings_seconds": {
            "primes_pure_pulse_36k": round(t_primes, 4),
            "part1_exact_flicker_and_formula_set1": round(t_part1, 4),
            "part2_turnover_and_prime_square_shells": round(t_part2, 4),
            "part3_model_b_r11_and_qs": round(t_part3, 4),
        },
        "native_operator_receipts": rec_dict,
        "part1_exact_flicker_formula_set1_tdm": part1,
        "part2_turnover_k_sigma_tau_and_shells": part2,
        "part3_model_b_r11_and_non_circularity": part3,
        "self_audit_nff_law_2c": {},
        "all_checks_ok": False,
    }

    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    audit_pass1 = self_audit_owned_files(lab_dir, script_path)
    assert audit_pass1["audit_passed"], f"Self-audit pass 1 failed: {audit_pass1}"

    all_pos = all(v > 0 for v in rec_dict.values())
    payload["self_audit_nff_law_2c"] = audit_pass1
    payload["all_checks_ok"] = bool(audit_pass1["audit_passed"] and all_pos)
    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    audit_pass2 = self_audit_owned_files(lab_dir, script_path)
    assert audit_pass2["audit_passed"], f"Self-audit pass 2 failed: {audit_pass2}"
    print(
        json.dumps(
            {
                "run_id": payload["run_id"],
                "elapsed_seconds": payload["elapsed_seconds"],
                "native_operator_receipts": rec_dict,
                "audit_passed": audit_pass2["audit_passed"],
                "total_forbidden_hits": audit_pass2["total_forbidden_hits"],
                "all_checks_ok": payload["all_checks_ok"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
