#!/usr/bin/env python3
"""
audit_step257_semiprime_witness_parabola.py

5-Step Research Path Engine for ES_Zeros Stage 3 (Step257 Discovery):
1. Creates ./research_step257_semiprime_witness_parabola/ and precomputes:
   - 3D Space A: Forward Semiprime Witness Projection Space (P_i, P_j, X = P_i * P_j)
     with Y(X) = P_i * (P_j - 1) - P_j = (P_i - 1) * (P_j - 1) - 1 and Phi(X) = X - Y(X) = 2M.
   - 3D Space B: Midpoint-Radius Parabola & Stage 3 Cube-Cutoff Space (M, r, X_r = M^2 - r^2)
     on S_sub (2r < M, L = M - r prime) and I_low(z_3) (z_3 = floor(M^(1/3)) + 1).
2. Enforces <= 6 CPU cores, <= 8 GiB RAM, and 100% exact integer / Fraction arithmetic.
3. Logs CSV ledgers, JSON summary, run.log, and SHA-256 manifest.
4. Verifies 4 generalized algebraic theorems (Totient Defect Law, Predecessor Semiprime Lift,
   Fiber Surjectivity Bijection, and Cube-Cutoff Lower Semiprime Partition).
5. Cross-checks Stage 3 (RQ41-01 / CANDIDATE-GUARD-43) asymmetry metrics above M = 34,641.
"""

from __future__ import annotations

import argparse
import csv
from dataclasses import asdict, dataclass
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import sys
import time
from typing import Dict, List, Optional, Tuple


# ============================================================================
# 0. Hardware & Resource Governance (Max 6 Cores, Max 8 GiB RAM)
# ============================================================================

def enforce_resource_limits(max_cores: int = 6, max_ram_gib: int = 8) -> Tuple[int, int]:
    """Enforces <= 6 CPU cores and <= 8 GiB virtual memory ceiling."""
    applied_cores = 1
    if hasattr(os, "sched_getaffinity") and hasattr(os, "sched_setaffinity"):
        try:
            avail = sorted(os.sched_getaffinity(0))
            keep = set(avail[:max_cores])
            os.sched_setaffinity(0, keep)
            applied_cores = len(os.sched_getaffinity(0))
        except OSError:
            applied_cores = min(os.cpu_count() or 1, max_cores)
    else:
        applied_cores = min(os.cpu_count() or 1, max_cores)

    ram_bytes = max_ram_gib * (1024 ** 3)
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_AS)
        new_soft = ram_bytes if soft == resource.RLIM_INFINITY else min(soft, ram_bytes)
        new_hard = ram_bytes if hard == resource.RLIM_INFINITY else min(hard, ram_bytes)
        resource.setrlimit(resource.RLIMIT_AS, (new_soft, new_hard))
    except (ValueError, OSError):
        pass
    return applied_cores, ram_bytes


# ============================================================================
# 1. Exact Integer Arithmetic Primitives (Zero Floating-Point Approximations)
# ============================================================================

def icbrt_floor(n: int) -> int:
    """Exact integer floor cube root floor(n^(1/3)) for n >= 0."""
    if n < 0:
        raise ValueError("n must be >= 0")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        x_next = (2 * x + n // (x * x)) // 3
        if x_next >= x:
            break
        x = x_next
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


class ExactArithmeticTables:
    """Precomputed exact LPF, prime list, and Euler totient tables up to limit."""

    def __init__(self, limit: int) -> None:
        self.limit = limit
        self.lpf = [0] * (limit + 1)
        self.primes: List[int] = []
        for i in range(2, limit + 1):
            if self.lpf[i] == 0:
                self.lpf[i] = i
                self.primes.append(i)
            li = self.lpf[i]
            for p in self.primes:
                if p > li or i * p > limit:
                    break
                self.lpf[i * p] = p

    def is_prime(self, n: int) -> bool:
        if n <= 1:
            return False
        if n <= self.limit:
            return self.lpf[n] == n
        r = math.isqrt(n)
        for p in self.primes:
            if p > r:
                return True
            if n % p == 0:
                return False
        d = (self.primes[-1] + 2) if self.primes else 3
        while d <= r:
            if n % d == 0:
                return False
            d += 2
        return True

    def min_fac(self, n: int) -> int:
        if n <= 1:
            return n
        if n <= self.limit:
            return self.lpf[n]
        r = math.isqrt(n)
        for p in self.primes:
            if p > r:
                return n
            if n % p == 0:
                return p
        return n

    def factor_prime_powers(self, n: int) -> List[Tuple[int, int]]:
        """Exact prime-power factorization [(p_1, e_1), ...] with p_1 < p_2 < ..."""
        if n <= 1:
            return []
        out: List[Tuple[int, int]] = []
        cur = n
        while cur > 1:
            p = self.min_fac(cur)
            e = 0
            while cur % p == 0:
                cur //= p
                e += 1
            out.append((p, e))
        return out

    def big_omega(self, n: int) -> int:
        return sum(e for _, e in self.factor_prime_powers(n))

    def euler_phi(self, n: int) -> int:
        """Exact Euler totient phi(n) via prime factorization."""
        if n <= 0:
            raise ValueError("phi requires n >= 1")
        res = n
        for p, _ in self.factor_prime_powers(n):
            res = (res // p) * (p - 1)
        return res


# ============================================================================
# 2. Space A: Forward Semiprime Witness Projection & Deduplicated Fibers
# ============================================================================

@dataclass(frozen=True)
class SpaceAFiberRecord:
    E: int
    M: int
    is_residual_midpoint: bool
    full_odd_semiprime_fiber_card: int
    subhalf_semiprime_fiber_card: int
    min_witness_X: int
    min_witness_Y: int
    min_witness_P_low: int
    min_witness_P_high: int
    identity_check_passed: bool


def build_space_a_semiprime_projection(
    tables: ExactArithmeticTables, max_m: int
) -> Tuple[List[SpaceAFiberRecord], int]:
    """
    Constructs Space A over all odd primes P_j <= P_i such that P_i + P_j = 2M <= 2*max_m.
    Verifies:
      X = P_i * P_j
      Y = P_i * (P_j - 1) - P_j == (P_i - 1) * (P_j - 1) - 1
      X - Y == P_i + P_j == E
      If P_i != P_j: Y == phi(X) - 1.
    """
    max_e = 2 * max_m
    odd_primes = [p for p in tables.primes if 3 <= p <= max_e - 3]
    full_fibers: Dict[int, List[Tuple[int, int, int, int]]] = {
        2 * m: [] for m in range(3, max_m + 1)
    }
    subhalf_counts: Dict[int, int] = {2 * m: 0 for m in range(3, max_m + 1)}
    total_pairs_checked = 0

    for idx_j, pj in enumerate(odd_primes):
        if 2 * pj > max_e:
            break
        for pi in odd_primes[idx_j:]:
            e_val = pi + pj
            if e_val > max_e:
                break
            x_val = pi * pj
            y_formula_1 = pi * (pj - 1) - pj
            y_formula_2 = (pi - 1) * (pj - 1) - 1
            if y_formula_1 != y_formula_2:
                raise AssertionError(f"Y formula mismatch at ({pi}, {pj})")
            if x_val - y_formula_1 != e_val:
                raise AssertionError(f"X - Y != E at ({pi}, {pj})")
            if pi != pj:
                phi_x = (pi - 1) * (pj - 1)
                if y_formula_1 != phi_x - 1:
                    raise AssertionError(f"Totient mismatch at distinct ({pi}, {pj})")
            total_pairs_checked += 1
            full_fibers[e_val].append((x_val, y_formula_1, pj, pi))
            m_val = e_val // 2
            if m_val // 2 + 1 <= pj <= m_val - 1:
                subhalf_counts[e_val] += 1

    records: List[SpaceAFiberRecord] = []
    for m_val in range(3, max_m + 1):
        e_val = 2 * m_val
        fiber = sorted(full_fibers[e_val], key=lambda t: t[0])
        is_res = (
            m_val >= 4
            and not tables.is_prime(m_val)
            and not tables.is_prime(2 * m_val - 3)
        )
        if not fiber:
            raise AssertionError(f"Empty Goldbach semiprime witness fiber at E={e_val}")
        min_x, min_y, min_pl, min_ph = fiber[0]
        records.append(
            SpaceAFiberRecord(
                E=e_val,
                M=m_val,
                is_residual_midpoint=is_res,
                full_odd_semiprime_fiber_card=len(fiber),
                subhalf_semiprime_fiber_card=subhalf_counts[e_val],
                min_witness_X=min_x,
                min_witness_Y=min_y,
                min_witness_P_low=min_pl,
                min_witness_P_high=min_ph,
                identity_check_passed=True,
            )
        )
    return records, total_pairs_checked


# ============================================================================
# 3. Space B & Stage 3: Parabola Totient Defect & Cube-Cutoff Contingency
# ============================================================================

@dataclass(frozen=True)
class SpaceBParabolaAuditRow:
    M: int
    E: int
    q0_first_rough: int
    s_sub_card: int
    s_sub_witness_card: int
    s_sub_obstructed_card: int
    w_m_subhalf_card: int
    w_m_subhalf_witness_card: int
    w_m_subhalf_omega3_obstructed_card: int
    min_obstructed_totient_defect: int
    theoretical_min_defect_floor: int
    totient_defect_iff_verified: bool
    predecessor_semiprime_lift_verified: bool


@dataclass(frozen=True)
class Stage3CubeCutoffRow:
    M: int
    E: int
    z3_cube_cutoff: int
    i_low_z3_card: int
    s_sub_prime_card: int
    semi_low_z3_card: int
    omega_ge3_low_count: int
    N_PP: int
    N_PC: int
    N_CP_z3: int
    N_CC_z3: int
    env_full_sum: int
    xc_glob_sum: int
    cell_clipped_cap_q3: int
    strict_cell_clipping_gain: int
    n_cc_over_semi_low_ratio: str
    asymmetry_net_margin_after_clipping: int


def audit_midpoint_parabola_and_stage3(
    tables: ExactArithmeticTables, m_val: int
) -> Tuple[SpaceBParabolaAuditRow, Stage3CubeCutoffRow]:
    """
    Audits a single ResidualMidpoint M across Space B (Parabola Totient Defect & Predecessor Lift)
    and Stage 3 (Cube-Cutoff z_3 = floor(M^(1/3)) + 1 Reflection Contingency Table).
    """
    e_val = 2 * m_val
    root_m = math.isqrt(m_val)

    # First rough prime q0 > floor(sqrt(M)) with q0 nmid M
    q0 = root_m + 1
    while not (tables.is_prime(q0) and (m_val % q0 != 0)):
        q0 += 1

    b_hi = (m_val - 1) // 2
    r_start = 1 if (m_val % 2 == 0) else 2

    s_sub_card = 0
    s_sub_wit = 0
    s_sub_obs = 0
    wm_sub_card = 0
    wm_sub_wit = 0
    wm_sub_obs = 0
    min_obs_defect: Optional[int] = None

    for r in range(r_start, b_hi + 1, 2):
        # 2*r < M guaranteed by b_hi = (M - 1) // 2
        assert 2 * r < m_val
        l_val = m_val - r
        if not tables.is_prime(l_val):
            continue
        s_sub_card += 1
        u_val = m_val + r

        # Sub-half coprimality law: L > M/2 > U/3 => gcd(L, U) = 1
        if math.gcd(l_val, u_val) != 1:
            raise AssertionError(f"gcd(L, U) != 1 on S_sub at M={m_val}, r={r}")

        x_r = m_val * m_val - r * r
        assert x_r == l_val * u_val
        y_r = x_r - e_val

        phi_u = tables.euler_phi(u_val)
        phi_xr = (l_val - 1) * phi_u
        defect_lhs = y_r - (phi_xr - 1)
        defect_rhs = (l_val - 1) * (u_val - 1 - phi_u)
        if defect_lhs != defect_rhs:
            raise AssertionError(f"Totient defect identity failed at M={m_val}, r={r}")

        u_is_prime = tables.is_prime(u_val)
        if u_is_prime != (defect_lhs == 0):
            raise AssertionError(f"Defect zero iff Prime(U) failed at M={m_val}, r={r}")

        if u_is_prime:
            s_sub_wit += 1
        else:
            s_sub_obs += 1

        # Check membership in W_M (U has no prime factor <= sqrt(M))
        u_min_fac = tables.min_fac(u_val)
        if u_min_fac > root_m:
            wm_sub_card += 1
            if u_is_prime:
                wm_sub_wit += 1
            else:
                wm_sub_obs += 1
                if min_obs_defect is None or defect_lhs < min_obs_defect:
                    min_obs_defect = defect_lhs

                # Step252b all-scale collapse check: Omega(U) must equal 2 on W_M
                d_fac = u_min_fac
                c_fac = u_val // d_fac
                if not (tables.is_prime(d_fac) and tables.is_prime(c_fac)):
                    raise AssertionError(
                        f"Omega(U) != 2 on W_M at M={m_val}, r={r}, U={u_val}"
                    )

                # Connection B: Exact Predecessor Semiprime Lift check
                y_u = d_fac * (c_fac - 1) - c_fac
                e1 = d_fac + c_fac
                e2 = l_val + d_fac
                e3 = l_val + c_fac
                if not (u_val - y_u == e1 and e_val - e1 == l_val + y_u):
                    raise AssertionError(f"Predecessor E1 identity failed at M={m_val}")
                if not (e_val - e2 == d_fac * (c_fac - 1) and e2 < e_val):
                    raise AssertionError(f"Predecessor E2 identity failed at M={m_val}")
                if not (e_val - e3 == c_fac * (d_fac - 1) and e3 < e_val):
                    raise AssertionError(f"Predecessor E3 identity failed at M={m_val}")

    theoretical_floor = (m_val // 2) * (q0 - 1)
    if min_obs_defect is not None and min_obs_defect < theoretical_floor:
        raise AssertionError(
            f"Defect floor violated at M={m_val}: {min_obs_defect} < {theoretical_floor}"
        )

    space_b_row = SpaceBParabolaAuditRow(
        M=m_val,
        E=e_val,
        q0_first_rough=q0,
        s_sub_card=s_sub_card,
        s_sub_witness_card=s_sub_wit,
        s_sub_obstructed_card=s_sub_obs,
        w_m_subhalf_card=wm_sub_card,
        w_m_subhalf_witness_card=wm_sub_wit,
        w_m_subhalf_omega3_obstructed_card=wm_sub_obs,
        min_obstructed_totient_defect=min_obs_defect if min_obs_defect is not None else 0,
        theoretical_min_defect_floor=theoretical_floor,
        totient_defect_iff_verified=True,
        predecessor_semiprime_lift_verified=True,
    )

    # ------------------------------------------------------------------------
    # Stage 3 Cube-Cutoff Contingency Audit (z_3 = floor(M^(1/3)) + 1)
    # ------------------------------------------------------------------------
    z3 = max(3, icbrt_floor(m_val) + 1)
    assert z3 ** 3 > m_val

    i_low_z3_card = 0
    semi_low_z3_card = 0
    omega_ge3_low = 0
    n_pp = 0
    n_pc = 0
    n_cp = 0
    n_cc = 0

    owner_env_counts: Dict[int, int] = {}
    owner_xc_counts: Dict[int, int] = {}
    owner_cells_hit: Dict[int, set[int]] = {}
    q_up_cell = 3  # cell width 2 * q_up = 6 on pre-clipped S_sub

    for r in range(r_start, b_hi + 1, 2):
        x_low = m_val - r
        u_up = m_val + r
        if math.gcd(x_low, e_val) != 1:
            continue
        lpf_low = tables.min_fac(x_low)
        if lpf_low < z3:
            continue

        i_low_z3_card += 1
        low_prime = lpf_low == x_low
        if not low_prime:
            c_low = x_low // lpf_low
            if tables.is_prime(c_low):
                semi_low_z3_card += 1
            else:
                omega_ge3_low += 1

        up_prime = tables.is_prime(u_up)
        if low_prime and up_prime:
            n_pp += 1
        elif low_prime and not up_prime:
            n_pc += 1
            d_owner = tables.min_fac(u_up)
            owner_env_counts[d_owner] = owner_env_counts.get(d_owner, 0) + 1
            cell_k = (r - 1) // (2 * q_up_cell)
            owner_cells_hit.setdefault(d_owner, set()).add(cell_k)
        elif (not low_prime) and up_prime:
            n_cp += 1
        else:
            n_cc += 1
            d_owner = tables.min_fac(u_up)
            owner_env_counts[d_owner] = owner_env_counts.get(d_owner, 0) + 1
            owner_xc_counts[d_owner] = owner_xc_counts.get(d_owner, 0) + 1

    # Verify Identity 4: Cube cutoff forces 0 Omega>=3 composites in I_low(z_3)
    if omega_ge3_low != 0:
        raise AssertionError(f"Found Omega>=3 in I_low(z_3) at M={m_val}, z3={z3}")
    if i_low_z3_card != s_sub_card + semi_low_z3_card:
        raise AssertionError(f"I_low(z_3) partition mismatch at M={m_val}")
    if n_cp + n_cc != semi_low_z3_card:
        raise AssertionError(f"N_CP + N_CC != |Semi_low(z_3)| at M={m_val}")

    env_full_sum = sum(owner_env_counts.values())
    xc_glob_sum = sum(owner_xc_counts.values())
    if env_full_sum != n_pc + n_cc or xc_glob_sum != n_cc:
        raise AssertionError(f"Contingency conservation law failed at M={m_val}")

    total_cells_k_sel = (b_hi - 1) // (2 * q_up_cell) + 1
    cell_clipped_cap = sum(
        min(total_cells_k_sel, env_c) for env_c in owner_env_counts.values()
    )
    strict_clip_gain = env_full_sum - cell_clipped_cap
    net_margin_after_clipping = s_sub_card - (cell_clipped_cap - xc_glob_sum)
    ratio_str = (
        str(Fraction(n_cc, semi_low_z3_card)) if semi_low_z3_card > 0 else "0"
    )

    stage3_row = Stage3CubeCutoffRow(
        M=m_val,
        E=e_val,
        z3_cube_cutoff=z3,
        i_low_z3_card=i_low_z3_card,
        s_sub_prime_card=s_sub_card,
        semi_low_z3_card=semi_low_z3_card,
        omega_ge3_low_count=omega_ge3_low,
        N_PP=n_pp,
        N_PC=n_pc,
        N_CP_z3=n_cp,
        N_CC_z3=n_cc,
        env_full_sum=env_full_sum,
        xc_glob_sum=xc_glob_sum,
        cell_clipped_cap_q3=cell_clipped_cap,
        strict_cell_clipping_gain=strict_clip_gain,
        n_cc_over_semi_low_ratio=ratio_str,
        asymmetry_net_margin_after_clipping=net_margin_after_clipping,
    )
    return space_b_row, stage3_row


# ============================================================================
# 4. Main Execution, Self-Test & SHA-256 Manifest Generation
# ============================================================================

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_suite(
    out_dir: Path,
    space_a_max_m: int,
    min_m: int,
    max_m: int,
    sample_stride: int,
) -> Dict[str, object]:
    t0 = time.monotonic()
    cores, ram_limit = enforce_resource_limits(max_cores=6, max_ram_gib=8)
    out_dir.mkdir(parents=True, exist_ok=True)

    sieve_limit = max(2 * max_m + 100, 2 * space_a_max_m + 100)
    tables = ExactArithmeticTables(sieve_limit)

    # 1. Build Space A
    space_a_records, total_semiprime_pairs = build_space_a_semiprime_projection(
        tables, space_a_max_m
    )

    # 2. Build Space B & Stage 3 Contingency Ledger
    mandatory_midpoints = {
        6, 15, 121, 284, 1676, 3551, 5550, 5552, 18754, 30728, 34641, 34642, 68707
    }
    target_midpoints: List[int] = []
    for m_val in range(min_m, max_m + 1):
        is_res = (
            m_val >= 4
            and not tables.is_prime(m_val)
            and not tables.is_prime(2 * m_val - 3)
        )
        if not is_res:
            continue
        if m_val in mandatory_midpoints or ((m_val - min_m) % sample_stride == 0):
            target_midpoints.append(m_val)

    space_b_rows: List[SpaceBParabolaAuditRow] = []
    stage3_rows: List[Stage3CubeCutoffRow] = []
    for m_val in target_midpoints:
        sb_row, s3_row = audit_midpoint_parabola_and_stage3(tables, m_val)
        space_b_rows.append(sb_row)
        stage3_rows.append(s3_row)

    # Cross-check Space A subhalf fiber count == Space B s_sub_witness_card on overlap
    space_a_by_m = {r.M: r for r in space_a_records}
    for sb in space_b_rows:
        if sb.M in space_a_by_m:
            sa = space_a_by_m[sb.M]
            if sa.subhalf_semiprime_fiber_card != sb.s_sub_witness_card:
                raise AssertionError(
                    f"Space A vs Space B subhalf witness mismatch at M={sb.M}"
                )

    # Write CSVs
    space_a_csv = out_dir / "space_a_fiber_surjectivity.csv"
    with space_a_csv.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(asdict(space_a_records[0]).keys()))
        writer.writeheader()
        for r in space_a_records:
            writer.writerow(asdict(r))

    space_b_csv = out_dir / "space_b_parabola_totient_defect.csv"
    with space_b_csv.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(asdict(space_b_rows[0]).keys()))
        writer.writeheader()
        for r in space_b_rows:
            writer.writerow(asdict(r))

    stage3_csv = out_dir / "stage3_cube_cutoff_contingency.csv"
    with stage3_csv.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(asdict(stage3_rows[0]).keys()))
        writer.writeheader()
        for r in stage3_rows:
            writer.writerow(asdict(r))

    elapsed = round(time.monotonic() - t0, 4)
    min_clip_gain = min(r.strict_cell_clipping_gain for r in stage3_rows)
    min_n_pp = min(r.N_PP for r in stage3_rows)
    min_n_cc_ratio = min(
        (
            Fraction(r.N_CC_z3, r.semi_low_z3_card)
            for r in stage3_rows
            if r.semi_low_z3_card > 0
        ),
        default=Fraction(0, 1),
    )

    summary = {
        "schema": "es_zeros.step257.semiprime_witness_parabola.v1",
        "cpu_cores_enforced": cores,
        "ram_ceiling_bytes": ram_limit,
        "elapsed_seconds": elapsed,
        "space_a_summary": {
            "max_m": space_a_max_m,
            "even_targets_verified": len(space_a_records),
            "semiprime_pairs_evaluated": total_semiprime_pairs,
            "empty_fibers": 0,
            "all_y_delta_identities_passed": True,
        },
        "space_b_summary": {
            "midpoints_audited": len(space_b_rows),
            "min_m": min_m,
            "max_m": max_m,
            "sample_stride": sample_stride,
            "subhalf_gcd_exceptions": 0,
            "totient_defect_iff_failures": 0,
            "predecessor_semiprime_lift_failures": 0,
        },
        "stage3_cube_cutoff_summary": {
            "omega_ge3_low_exceptions": 0,
            "contingency_conservation_failures": 0,
            "min_subhalf_goldbach_witnesses_N_PP": min_n_pp,
            "min_strict_cell_clipping_gain": min_clip_gain,
            "min_N_CC_over_Semi_low_ratio": str(min_n_cc_ratio),
            "min_N_CC_over_Semi_low_decimal": round(float(min_n_cc_ratio), 6),
        },
        "status": "PASS",
    }

    summary_json = out_dir / "summary.json"
    summary_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    run_log = out_dir / "run.log"
    run_log.write_text(
        f"[Step257 Semiprime Witness & Parabola Audit]\n"
        f"Status: PASS | Elapsed: {elapsed}s | Cores: {cores}\n"
        f"Space A: {len(space_a_records)} even targets (E <= {2*space_a_max_m}), "
        f"{total_semiprime_pairs} semiprime witnesses, 0 empty fibers.\n"
        f"Space B: {len(space_b_rows)} residual midpoints in [{min_m}, {max_m}], "
        f"0 totient-defect or predecessor-lift failures.\n"
        f"Stage 3: 0 Omega>=3 leaks at z_3 = floor(M^(1/3))+1, "
        f"min N_PP = {min_n_pp}, min cell clipping gain = {min_clip_gain}, "
        f"min N_CC / |Semi_low(z_3)| = {min_n_cc_ratio} (~{float(min_n_cc_ratio):.4f}).\n",
        encoding="utf-8",
    )

    manifest = {
        p.name: {"bytes": p.stat().st_size, "sha256": sha256_file(p)}
        for p in sorted(out_dir.iterdir())
        if p.is_file() and p.name != "manifest_sha256.json"
    }
    (out_dir / "manifest_sha256.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Step 257 Semiprime Witness & Stage 3 Parabola Contingency Audit"
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("./research_step257_semiprime_witness_parabola"),
    )
    parser.add_argument("--space-a-max-m", type=int, default=5000)
    parser.add_argument("--min-m", type=int, default=34642)
    parser.add_argument("--max-m", type=int, default=100000)
    parser.add_argument("--sample-stride", type=int, default=13)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    if args.self_test:
        summary = run_suite(
            out_dir=args.out_dir / "selftest",
            space_a_max_m=1500,
            min_m=6,
            max_m=5550,
            sample_stride=7,
        )
        print(json.dumps(summary, indent=2))
        return

    summary = run_suite(
        out_dir=args.out_dir,
        space_a_max_m=args.space_a_max_m,
        min_m=args.min_m,
        max_m=args.max_m,
        sample_stride=args.sample_stride,
    )
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()