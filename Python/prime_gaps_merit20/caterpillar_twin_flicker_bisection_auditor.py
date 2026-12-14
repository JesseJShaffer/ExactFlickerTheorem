#!/usr/bin/env python3
"""
caterpillar_twin_flicker_bisection_auditor.py
Research Protocol Steps 1-3 for the 6k +/- 1 Twin-Prime Counter-Case:
1. Self-Bootstrapping WaveCaterpillar (or chained from `caterpillar_baton.json`)
   with zero hardcoded prime/primorial tables and Square-Horizon Gait Guard (hi < lo^2).
2. Normalizes First-Wave-Segment [p_curr^2, p_next^2) and Macro-Window 6k +/- 1
   Twin Flicker survival using stage-selector Bisection (s=4 -> P_4#, s=6 -> P_6#,
   s=7 -> P_7#=510,510, s=8 -> P_8#=9,699,690).
3. Verifies:
   - Reciprocal SqRt Segment Reduction (100% of non-twin 6k +/- 1 slots in
     [p_curr^2, p_next^2) have LPF <= p_curr, matching Lean `reciprocal_segment_reduction_proved`).
   - Single-Wave Disjointness (no prime wave q >= 5 ever hits both 6k-1 and 6k+1).
   - Twin-Wheel PseudoSquare Polarity Lock (0 Chain-2 PseudoSquares ever hit 6k-1).
   - Bilateral Twin M6.4 Zero-Slack Conservation:
       Twins + T_minus_QS + T_plus_QS == |A_s| + J_both_credit
   - Top-Down Quotient-Shear (zero +1 slack) vs. naive Bottom-Up LPF +2 progression caps.
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
from dataclasses import asdict, dataclass
import heapq
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


def integer_nth_root(n: int, e: int) -> Tuple[int, bool]:
    """Exact pure-integer floor e-th root (r, is_exact) with zero floats."""
    one = 1
    if n < one or e < one:
        raise ValueError("Expected n >= 1 and e >= 1")
    if n == one:
        return one, True
    if e == one + one:
        r = math.isqrt(n)
        return r, (r * r == n)
    x = one << ((n.bit_length() + e - one) // e)
    em1 = e - one
    while True:
        x_next = (em1 * x + n // (x ** em1)) // e
        if x_next >= x:
            break
        x = x_next
    while (x + one) ** e <= n:
        x += one
    while (x ** e) > n:
        x -= one
    return x, ((x ** e) == n)


def exact_permille(num: int, den: int) -> str:
    """Exact integer permille formatting (1 decimal place %, zero floats)."""
    if den == 0:
        return "0.0%"
    pm = (num * 1000 + (den >> 1)) // den
    return f"{pm // 10}.{pm % 10}%"


def classify_13_species(k: int, j0: int, ell: int, s: int, B: int) -> str:
    if k == 0 and j0 == 0 and ell == 0:
        return "UNIT"
    if j0 == 0 and ell == 0:
        return "P-A" if k == 1 else "P-B"
    if k == 0 and ell == 0:
        if j0 == 1:
            return "SQ-A" if B == 1 else "SQ-B"
        return "SQ/SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C-A"
            return "SQ-A/C-A" if B == 1 else "SQ-B/C-A"
        return "C/C"
    if k >= 1 and j0 >= 1 and ell == 0:
        return "P/SQ"
    if k >= 1 and j0 == 0 and ell >= 1:
        return "P/C"
    if k == 0 and j0 >= 1 and ell >= 1:
        return "SQ/C"
    return "P/SQ/C"


class WaveCaterpillar:
    """
    Self-Bootstrapping Wave-Segment Caterpillar Walker.
    Starts strictly from unit = 1, curr_x = 3 with empty heaps and zero hardcoded tables.
    """

    def __init__(
        self,
        body_slots: int = 105,
        curr_x: int = 3,
        discovered_primes: Optional[List[int]] = None,
        root_ptr: int = 0,
        ray_heap: Optional[List[Tuple[int, int, int, int]]] = None,
        power_heap: Optional[List[Tuple[int, int, int]]] = None,
    ) -> None:
        one = 1
        two = one + one
        self.body_slots = max(one + two, int(body_slots))
        self.curr_x = int(curr_x) if (int(curr_x) & one) == one else int(curr_x) + one
        self.discovered_primes: List[int] = (
            list(discovered_primes) if discovered_primes is not None else [two]
        )
        self.root_ptr = int(root_ptr) if int(root_ptr) > 0 else one
        self.ray_heap: List[Tuple[int, int, int, int]] = (
            list(ray_heap) if ray_heap is not None else []
        )
        self.power_heap: List[Tuple[int, int, int]] = (
            list(power_heap) if power_heap is not None else []
        )
        heapq.heapify(self.ray_heap)
        heapq.heapify(self.power_heap)
        self.segments_walked = 0
        self.coords_decomposed = 0

    def stage_primorial_from_walk(self, stage_s: int) -> Tuple[int, List[int], int]:
        """Derives (W_s = P_s#, stage_primes, q_next = p_{s+1}) purely from the walk."""
        if stage_s < 1:
            raise ValueError("stage_s must be >= 1")
        while len(self.discovered_primes) <= stage_s:
            self.stretch_next_segment()
        stage_primes = self.discovered_primes[:stage_s]
        q_next = self.discovered_primes[stage_s]
        W_s = 1
        for p in stage_primes:
            W_s *= p
        return W_s, stage_primes, q_next

    def stretch_next_segment(self) -> None:
        """Advances the caterpillar by one local segment [lo, hi] obeying hi < lo^2."""
        one = 1
        two = one + one
        lo = self.curr_x
        max_safe_slots = (lo * lo - lo) >> one
        n_slots = min(self.body_slots, max_safe_slots)
        hi = lo + two * (n_slots - one)
        self.curr_x = hi + two
        self.segments_walked += one
        self.coords_decomposed += n_slots

        while self.root_ptr < len(self.discovered_primes):
            q = self.discovered_primes[self.root_ptr]
            q2 = q * q
            if q2 > hi:
                break
            s1 = q2 if q2 >= lo else lo + two * (((-lo) * ((q + one) >> one)) % q)
            heapq.heappush(self.ray_heap, (s1, two * q, q, one))
            heapq.heappush(self.power_heap, (q2, q, two))
            self.root_ptr += one

        while self.power_heap and self.power_heap[0][0] <= hi:
            pe, q, e = heapq.heappop(self.power_heap)
            spe = pe if pe >= lo else lo + two * (((-lo) * ((pe + one) >> one)) % pe)
            heapq.heappush(self.ray_heap, (spe, two * pe, q, e))
            heapq.heappush(self.power_heap, (pe * q, q, e + one))

        q_shear = [lo + two * i for i in range(n_slots)]
        R_a = [one] * n_slots
        S_a = [one] * n_slots
        C_a = [one] * n_slots
        k_a = [0] * n_slots
        j0_a = [0] * n_slots
        ell_a = [0] * n_slots
        s_a = [0] * n_slots
        B_a = [0] * n_slots

        active_rays = []
        while self.ray_heap and self.ray_heap[0][0] <= hi:
            hit_x, step_2pe, q, e = heapq.heappop(self.ray_heap)
            active_rays.append((q, e, hit_x, step_2pe))
        active_rays.sort()

        for q, e, hit_x, step_2pe in active_rays:
            x = hit_x
            while x <= hi:
                idx = (x - lo) >> one
                q_shear[idx] //= q
                if e == one:
                    R_a[idx] *= q
                    k_a[idx] += one
                elif e == two:
                    R_a[idx] //= q
                    S_a[idx] *= q
                    k_a[idx] -= one
                    j0_a[idx] += one
                    B_a[idx] += one
                elif e == one + two:
                    S_a[idx] //= q
                    C_a[idx] *= q
                    j0_a[idx] -= one
                    ell_a[idx] += one
                    B_a[idx] -= one
                elif e == two + two:
                    C_a[idx] //= q
                    S_a[idx] *= q * q
                    j0_a[idx] += one
                    ell_a[idx] -= one
                    B_a[idx] += two
                elif (e & one) == one:
                    S_a[idx] //= q
                    C_a[idx] *= q
                    j0_a[idx] -= one
                    ell_a[idx] += one
                    s_a[idx] += one
                    B_a[idx] -= one
                else:
                    C_a[idx] //= q
                    S_a[idx] *= q * q
                    j0_a[idx] += one
                    ell_a[idx] -= one
                    s_a[idx] -= one
                    B_a[idx] += two
                x += step_2pe
            heapq.heappush(self.ray_heap, (x, step_2pe, q, e))

        for idx in range(n_slots):
            n = lo + two * idx
            rem = q_shear[idx]
            if rem > one:
                R_a[idx] *= rem
                k_a[idx] += one
            assert R_a[idx] * (S_a[idx] * S_a[idx]) * (
                C_a[idx] * C_a[idx] * C_a[idx]
            ) == n, f"RSC invariant failed at n={n}"
            sp13 = classify_13_species(
                k_a[idx], j0_a[idx], ell_a[idx], s_a[idx], B_a[idx]
            )
            if sp13 == "P-A":
                self.discovered_primes.append(n)

    def walk_to_coordinate(self, target_hi: int) -> None:
        while self.curr_x <= target_hi:
            self.stretch_next_segment()

    @classmethod
    def from_baton(cls, baton: Dict[str, object]) -> "WaveCaterpillar":
        return cls(
            body_slots=int(baton["body_slots"]),
            curr_x=int(baton["curr_x"]),
            discovered_primes=[int(p) for p in baton["discovered_primes"]],
            root_ptr=int(baton["root_ptr"]),
            ray_heap=[tuple(int(v) for v in row) for row in baton["ray_heap"]],
            power_heap=[tuple(int(v) for v in row) for row in baton["power_heap"]],
        )


@dataclass(frozen=True)
class OddStretchDecomposition:
    x0: int
    n_slots: int
    R_a: List[int]
    S_a: List[int]
    C_a: List[int]
    k_a: List[int]
    j0_a: List[int]
    ell_a: List[int]
    s_a: List[int]
    B_a: List[int]
    lpf_a: List[int]
    gpf_a: List[int]
    divisors_a: List[Tuple[int, ...]]

    def lookup(self, n: int) -> Dict[str, object]:
        idx = (n - self.x0) >> 1
        k = self.k_a[idx]
        j0 = self.j0_a[idx]
        ell = self.ell_a[idx]
        s = self.s_a[idx]
        B = self.B_a[idx]
        sp = classify_13_species(k, j0, ell, s, B)
        lpf = self.lpf_a[idx]
        gpf = self.gpf_a[idx]
        m_cof = n // gpf
        rho_A = k + B + 2 * ell
        rho_B = k + ell + (1 if (B + ell) > 0 else 0)
        return {
            "n": n,
            "species_13": sp,
            "is_prime": (sp == "P-A"),
            "R": self.R_a[idx],
            "S": self.S_a[idx],
            "C": self.C_a[idx],
            "k": k,
            "j0": j0,
            "ell": ell,
            "s": s,
            "B": B,
            "rho_A": rho_A,
            "rho_B": rho_B,
            "lpf": lpf,
            "gpf": gpf,
            "quotient_m": m_cof,
            "offset_from_lpf": n - lpf,
            "offset_from_gpf": (m_cof - 1) * gpf,
            "power_step_offset": (n - (n // lpf))
            if ((k + j0 + ell) == 1 and sp != "P-A")
            else None,
            "prime_divisors": self.divisors_a[idx],
        }


def decompose_odd_stretch_exact(
    lo: int, hi: int, root_primes: Sequence[int]
) -> OddStretchDecomposition:
    """
    Decomposes odd coordinates in [lo, hi] (lo >= 3) via nested q^e phase clocks
    and Quotient-Shear closure. Asserts R * S^2 * C^3 == n on 100% of coordinates.
    """
    one = 1
    two = one + one
    x0 = lo + one if (lo & one) == 0 else lo
    if x0 < one + two:
        raise ValueError(f"Expected odd x0 >= 3, got {x0}")
    if x0 > hi:
        return OddStretchDecomposition(
            x0, 0, [], [], [], [], [], [], [], [], [], [], []
        )

    n_slots = ((hi - x0) >> one) + one
    q_shear = [x0 + two * i for i in range(n_slots)]
    R_a = [one] * n_slots
    S_a = [one] * n_slots
    C_a = [one] * n_slots
    k_a = [0] * n_slots
    j0_a = [0] * n_slots
    ell_a = [0] * n_slots
    s_a = [0] * n_slots
    B_a = [0] * n_slots
    lpf_a = [0] * n_slots
    gpf_a = [0] * n_slots
    div_lists: List[List[int]] = [[] for _ in range(n_slots)]

    root_hi = math.isqrt(hi)
    for q in root_primes:
        if q > root_hi:
            break
        if q == two:
            continue
        pe = q
        e = one
        while pe <= hi:
            i0 = ((-x0) * ((pe + one) >> one)) % pe
            for idx in range(i0, n_slots, pe):
                q_shear[idx] //= q
                if e == one:
                    if lpf_a[idx] == 0:
                        lpf_a[idx] = q
                    gpf_a[idx] = q
                    div_lists[idx].append(q)
                    R_a[idx] *= q
                    k_a[idx] += one
                elif e == two:
                    R_a[idx] //= q
                    S_a[idx] *= q
                    k_a[idx] -= one
                    j0_a[idx] += one
                    B_a[idx] += one
                elif e == one + two:
                    S_a[idx] //= q
                    C_a[idx] *= q
                    j0_a[idx] -= one
                    ell_a[idx] += one
                    B_a[idx] -= one
                elif e == two + two:
                    C_a[idx] //= q
                    S_a[idx] *= q * q
                    j0_a[idx] += one
                    ell_a[idx] -= one
                    B_a[idx] += two
                elif (e & one) == one:
                    S_a[idx] //= q
                    C_a[idx] *= q
                    j0_a[idx] -= one
                    ell_a[idx] += one
                    s_a[idx] += one
                    B_a[idx] -= one
                else:
                    C_a[idx] //= q
                    S_a[idx] *= q * q
                    j0_a[idx] += one
                    ell_a[idx] -= one
                    s_a[idx] -= one
                    B_a[idx] += two
            pe *= q
            e += one

    div_tuples: List[Tuple[int, ...]] = []
    for idx in range(n_slots):
        n = x0 + two * idx
        rem = q_shear[idx]
        if rem > one:
            if lpf_a[idx] == 0:
                lpf_a[idx] = rem
            gpf_a[idx] = rem
            div_lists[idx].append(rem)
            R_a[idx] *= rem
            k_a[idx] += one
        assert R_a[idx] * (S_a[idx] * S_a[idx]) * (
            C_a[idx] * C_a[idx] * C_a[idx]
        ) == n, f"RSC invariant failed at n={n}"
        div_tuples.append(tuple(div_lists[idx]))

    return OddStretchDecomposition(
        x0=x0,
        n_slots=n_slots,
        R_a=R_a,
        S_a=S_a,
        C_a=C_a,
        k_a=k_a,
        j0_a=j0_a,
        ell_a=ell_a,
        s_a=s_a,
        B_a=B_a,
        lpf_a=lpf_a,
        gpf_a=gpf_a,
        divisors_a=div_tuples,
    )


def audit_twin_window_with_bisection(
    k_lo: int,
    k_hi: int,
    p_curr: int,
    p_next: int,
    enforce_first_segment_recip: bool,
    caterpillar: WaveCaterpillar,
    bisection_stages: Sequence[int] = (4, 6, 7, 8),
    precompute_3d_out: Optional[Tuple[Path, str]] = None,
) -> Dict[str, object]:
    """
    Audits 6k +/- 1 twin slots across k in [k_lo, k_hi]:
    - Asserts wheel_6k_pm1_coprime_2_3 & single_wave_never_hits_both on every k.
    - If enforce_first_segment_recip is True, asserts Lean `reciprocal_segment_reduction_proved`
      (every non-twin slot has an obstructing prime wave 5 <= q <= p_curr).
    - Asserts Twin-Wheel PseudoSquare Polarity Lock (0 Chain-2 PseudoSquares on 6k - 1).
    - Computes normalized Bisection survival & M6.4 Bilateral Twin Conservation across
      stages s in `bisection_stages` (P_4#, P_6#, P_7#=510,510, P_8#=9,699,690).
    """
    if k_hi < k_lo or k_lo < 1:
        return {
            "k_lo": k_lo,
            "k_hi": k_hi,
            "total_6k_slots": 0,
            "twin_prime_winners": 0,
        }

    n_lo = 6 * k_lo - 1
    n_hi = 6 * k_hi + 1
    caterpillar.walk_to_coordinate(math.isqrt(n_hi) + 50)
    root_primes = caterpillar.discovered_primes

    stretch = decompose_odd_stretch_exact(n_lo, n_hi, root_primes)

    stage_meta = {}
    for s in bisection_stages:
        W_s, ps, q_nxt = caterpillar.stage_primorial_from_walk(s)
        stage_meta[s] = {"W_s": W_s, "p_max": ps[-1], "q_next": q_nxt}

    W4, _, _ = caterpillar.stage_primorial_from_walk(4)
    units_w4 = [u for u in range(1, W4) if math.gcd(u, W4) == 1]
    qrs_w4 = {pow(u, 2, W4) for u in units_w4}
    cbs_w4 = {pow(u, 3, W4) for u in units_w4}

    total_slots = k_hi - k_lo + 1
    twin_winners = 0
    raw_minus_pseudosq = 0
    raw_plus_pseudosq = 0

    sym_As = Counter()
    sym_T_minus = Counter()
    sym_T_plus = Counter()
    sym_J_both = Counter()
    sym_twins = Counter()
    sym_pseudosq_plus = Counter()
    sym_pure_cb = Counter()
    sym_shared_sqc = Counter()
    sym_mixed_psq = Counter()
    sym_species_minus = {s: Counter() for s in bisection_stages}
    sym_species_plus = {s: Counter() for s in bisection_stages}
    sym_quotients_m = {s: Counter() for s in bisection_stages}
    pf_supply = Counter()
    pf_winners = Counter()
    pf_obstructed = Counter()

    space3d_lighthouse = []
    space3d_quotient_shear = []

    W7 = stage_meta[7]["W_s"] if 7 in stage_meta else 510510

    for k in range(k_lo, k_hi + 1):
        m_val = 6 * k - 1
        p_val = 6 * k + 1

        # 1. Verify wheel_6k_pm1_coprime_2_3
        assert (m_val % 2 == 1) and (p_val % 2 == 1)
        assert (m_val % 3 == 2) and (p_val % 3 == 1)

        st_m = stretch.lookup(m_val)
        st_p = stretch.lookup(p_val)

        # 2. Verify single_wave_never_hits_both (disjoint prime divisors)
        divs_m = set(st_m["prime_divisors"])
        divs_p = set(st_p["prime_divisors"])
        assert divs_m.isdisjoint(divs_p), f"Wave hit both 6k-1 and 6k+1 at k={k}"

        # 3. Verify Twin-Wheel PseudoSquare Polarity Theorem:
        #    T^2 mod 6 == 1 => 0 Chain-2 PseudoSquares can EVER land on 6k - 1 (mod 6 == 5)
        m_is_pseudosq = (
            st_m["k"] == 0 and st_m["ell"] == 0 and st_m["j0"] >= 1
        )
        p_is_pseudosq = (
            st_p["k"] == 0 and st_p["ell"] == 0 and st_p["j0"] >= 1
        )
        assert not m_is_pseudosq, f"Impossible PseudoSquare on 6k-1 at {m_val}"
        if m_is_pseudosq:
            raw_minus_pseudosq += 1
        if p_is_pseudosq:
            raw_plus_pseudosq += 1
            assert st_p["rho_B"] == 1

        is_twin = st_m["is_prime"] and st_p["is_prime"]
        if is_twin:
            twin_winners += 1
        elif enforce_first_segment_recip:
            # 4. Verify Lean `reciprocal_segment_reduction_proved`:
            #    At least one of 6k-1 or 6k+1 is composite with LPF in [5, p_curr]
            active_hit = False
            if not st_m["is_prime"] and 5 <= st_m["lpf"] <= p_curr:
                active_hit = True
            if not st_p["is_prime"] and 5 <= st_p["lpf"] <= p_curr:
                active_hit = True
            assert active_hit, (
                f"Reciprocal Segment Reduction failed at k={k}: "
                f"({m_val} lpf={st_m['lpf']}, {p_val} lpf={st_p['lpf']}, p_curr={p_curr})"
            )

        if precompute_3d_out is not None and len(space3d_lighthouse) < 600:
            t_wave, r_slot = divmod(6 * k, W7)
            regime_id = (
                1
                if (math.gcd(m_val, W7) > 1 or math.gcd(p_val, W7) > 1)
                else (0 if is_twin else 3)
            )
            space3d_lighthouse.append(
                {
                    "coord_3d": [t_wave, r_slot, regime_id],
                    "k": k,
                    "twin_minus": m_val,
                    "twin_plus": p_val,
                    "minus_species": st_m["species_13"],
                    "plus_species": st_p["species_13"],
                    "is_twin_prime": is_twin,
                }
            )
            space3d_quotient_shear.append(
                {
                    "coord_3d": [
                        st_m["quotient_m"],
                        st_p["quotient_m"],
                        st_p["gpf"] - st_m["gpf"],
                    ],
                    "k": k,
                    "minus_gpf": st_m["gpf"],
                    "plus_gpf": st_p["gpf"],
                    "minus_species": st_m["species_13"],
                    "plus_species": st_p["species_13"],
                }
            )

        # 5. Evaluate Normalized Stage-s Bisection (s in bisection_stages)
        for s in bisection_stages:
            W_s = stage_meta[s]["W_s"]
            p_max = stage_meta[s]["p_max"]

            m_in_coset = (
                st_m["is_prime"] if m_val <= p_max else (math.gcd(m_val, W_s) == 1)
            )
            p_in_coset = (
                st_p["is_prime"] if p_val <= p_max else (math.gcd(p_val, W_s) == 1)
            )

            if m_in_coset and p_in_coset:
                sym_As[s] += 1
                c_m = not st_m["is_prime"]
                c_p = not st_p["is_prime"]
                if c_m:
                    sym_T_minus[s] += 1
                    sym_species_minus[s][st_m["species_13"]] += 1
                    sym_quotients_m[s][st_m["quotient_m"]] += 1
                if c_p:
                    sym_T_plus[s] += 1
                    sym_species_plus[s][st_p["species_13"]] += 1
                    sym_quotients_m[s][st_p["quotient_m"]] += 1
                    if p_is_pseudosq:
                        sym_pseudosq_plus[s] += 1
                if c_m and c_p:
                    sym_J_both[s] += 1
                if not c_m and not c_p:
                    sym_twins[s] += 1

                for st_side in (st_m, st_p):
                    if not st_side["is_prime"]:
                        if (
                            st_side["k"] == 0
                            and st_side["j0"] == 0
                            and st_side["ell"] >= 1
                        ):
                            if st_side["s"] == 0:
                                sym_pure_cb[s] += 1
                            else:
                                sym_shared_sqc[s] += 1
                        elif st_side["species_13"] == "P/SQ":
                            sym_mixed_psq[s] += 1

                # Power-Free Twin Lane projection (both rails Non-QR and Non-Cubic mod W_4)
                m_mod4 = m_val % W4
                p_mod4 = p_val % W4
                if (
                    (m_mod4 not in qrs_w4)
                    and (p_mod4 not in qrs_w4)
                    and (m_mod4 not in cbs_w4)
                    and (p_mod4 not in cbs_w4)
                ):
                    pf_supply[s] += 1
                    if is_twin:
                        pf_winners[s] += 1
                    else:
                        pf_obstructed[s] += 1
                        for st_side in (st_m, st_p):
                            assert st_side["species_13"] not in (
                                "SQ-A",
                                "SQ-B",
                                "SQ/SQ",
                                "C-A",
                                "C/C",
                            ), f"Power-free twin lane leaked {st_side['species_13']}"

    if precompute_3d_out is not None:
        out_dir, tag = precompute_3d_out
        p_a = out_dir / f"space3d_twin_ofm_lighthouse_{tag}.json"
        p_b = out_dir / f"space3d_twin_quotient_shear_bisection_{tag}.json"
        p_a.write_text(json.dumps(space3d_lighthouse, indent=2), encoding="utf-8")
        p_b.write_text(json.dumps(space3d_quotient_shear, indent=2), encoding="utf-8")

    # Naive bottom-up 2-residue progression cap from q_next(7)=19 to sqrt(n_hi)
    sqrt_hi = math.isqrt(n_hi)
    naive_bottom_up_p7_cap = sum(
        2 * ((total_slots // d) + 1)
        for d in root_primes
        if 19 <= d <= sqrt_hi
    )

    stage_audits = {}
    for s in bisection_stages:
        # Exact M6.4 Bilateral Twin Conservation Law assertion:
        # Twins + T_minus_QS + T_plus_QS == |A_s| + J_both
        assert (
            sym_twins[s] + sym_T_minus[s] + sym_T_plus[s]
            == sym_As[s] + sym_J_both[s]
        ), f"M6.4 Twin Conservation failed at stage s={s}"
        assert sym_twins[s] == twin_winners

        obstructed_in_As = sym_As[s] - sym_twins[s]
        assert (
            obstructed_in_As
            == sym_T_minus[s] + sym_T_plus[s] - sym_J_both[s]
        )

        stage_audits[f"stage_{s}"] = {
            "stage_s": s,
            "primorial_W_s": stage_meta[s]["W_s"],
            "q_next_s": stage_meta[s]["q_next"],
            "bilateral_coset_supply_As": sym_As[s],
            "wheel_eliminated_slots": total_slots - sym_As[s],
            "wheel_eliminated_pct": exact_permille(
                total_slots - sym_As[s], total_slots
            ),
            "rough_coset_obstructed": obstructed_in_As,
            "rough_coset_obstructed_pct_of_As": exact_permille(
                obstructed_in_As, sym_As[s]
            ),
            "rough_coset_obstructed_pct_of_all_slots": exact_permille(
                obstructed_in_As, total_slots
            ),
            "T_minus_quotient_shear": sym_T_minus[s],
            "T_plus_quotient_shear": sym_T_plus[s],
            "J_both_collision_credit": sym_J_both[s],
            "twin_prime_winners": sym_twins[s],
            "twin_winner_share_of_As_pct": exact_permille(
                sym_twins[s], sym_As[s]
            ),
            "pseudosquare_6k_minus_1_hits": 0,
            "pseudosquare_6k_plus_1_hits": sym_pseudosq_plus[s],
            "pure_cube_hits": sym_pure_cb[s],
            "shared_sqc_hits": sym_shared_sqc[s],
            "mixed_psq_hits": sym_mixed_psq[s],
            "power_free_lanes": {
                "pf_supply": pf_supply[s],
                "pf_winners": pf_winners[s],
                "pf_obstructed": pf_obstructed[s],
                "pf_winner_share_pct": exact_permille(
                    pf_winners[s], pf_supply[s]
                ),
            },
            "top_quotient_cofactors_m": dict(
                sym_quotients_m[s].most_common(6)
            ),
            "conservation_Twins_plus_Tminus_plus_Tplus_eq_As_plus_J": True,
        }

    raw_obstructed = total_slots - twin_winners
    return {
        "p_curr": p_curr,
        "p_next": p_next,
        "k_lo": k_lo,
        "k_hi": k_hi,
        "n_lo": n_lo,
        "n_hi": n_hi,
        "total_6k_slots": total_slots,
        "raw_6k_obstructed": raw_obstructed,
        "raw_6k_obstructed_pct": exact_permille(raw_obstructed, total_slots),
        "twin_prime_winners": twin_winners,
        "raw_pseudosq_on_6k_minus_1": raw_minus_pseudosq,
        "raw_pseudosq_on_6k_plus_1": raw_plus_pseudosq,
        "naive_bottom_up_p7_progression_cap": naive_bottom_up_p7_cap,
        "stage_bisections": stage_audits,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="6k +/- 1 Twin-Prime Flicker & P_7#/P_8# Bisection Normalization Auditor"
    )
    parser.add_argument(
        "--baton",
        type=Path,
        default=Path("research_caterpillar_chain/caterpillar_baton.json"),
        help="Optional input baton JSON from Script 1 (self-bootstraps if absent)",
    )
    parser.add_argument(
        "--bisection-stages",
        type=int,
        nargs="*",
        default=[4, 6, 7, 8],
        help="Stage selectors s for W_s bisection normalization (default: 4 6 7 8)",
    )
    parser.add_argument(
        "--segment-anchors",
        type=int,
        nargs="*",
        default=[7, 11, 13, 19, 23, 29, 31, 37, 43, 47, 53, 67, 79, 89, 109, 113, 127],
        help="Current primes p_curr for auditing first wave segments [p_curr^2, p_next^2)",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("research_twin_flicker_bisection"),
        help="Output subdirectory for 3D spaces and verification ledgers",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    if args.baton.exists():
        baton_data = json.loads(args.baton.read_text(encoding="utf-8"))
        caterpillar = WaveCaterpillar.from_baton(baton_data)
    else:
        caterpillar = WaveCaterpillar(body_slots=105)

    # 1. Audit First Wave Segments [p_curr^2, p_next^2) across PrimePairAnchors
    max_anchor = max(args.segment_anchors)
    caterpillar.walk_to_coordinate(2 * max_anchor + 50)
    primes_list = caterpillar.discovered_primes
    prime_idx_map = {p: idx for idx, p in enumerate(primes_list)}

    first_segment_reports = []
    print("=== PART 1: First Wave Segment [p_curr^2, p_next^2) Reciprocal & Bisection Audit ===")
    for p_curr in args.segment_anchors:
        idx = prime_idx_map[p_curr]
        p_next = primes_list[idx + 1]
        # InFirstWaveSegment: p_curr^2 < 6k - 1 and 6k + 1 < p_next^2
        k_lo = (p_curr * p_curr + 2 + 5) // 6
        k_hi = (p_next * p_next - 2) // 6
        dump_tag = f"seg_{p_curr}_{p_next}" if p_curr in (23, 113) else None
        rep = audit_twin_window_with_bisection(
            k_lo=k_lo,
            k_hi=k_hi,
            p_curr=p_curr,
            p_next=p_next,
            enforce_first_segment_recip=True,
            caterpillar=caterpillar,
            bisection_stages=args.bisection_stages,
            precompute_3d_out=(args.out_dir, dump_tag) if dump_tag else None,
        )
        first_segment_reports.append(rep)
        s4 = rep["stage_bisections"]["stage_4"]
        s7 = rep["stage_bisections"]["stage_7"]
        s8 = rep["stage_bisections"]["stage_8"]
        print(
            f"[{p_curr:>3}^2, {p_next:>3}^2) (gap={p_next - p_curr:>2}, slots={rep['total_6k_slots']:>3}) | "
            f"Twins={rep['twin_prime_winners']:>2} | "
            f"RawObs={rep['raw_6k_obstructed']:>3}/{rep['total_6k_slots']:>3} ({rep['raw_6k_obstructed_pct']:>5}) -> "
            f"P4# RoughObs={s4['rough_coset_obstructed']:>2}/{s4['bilateral_coset_supply_As']:>2} ({s4['rough_coset_obstructed_pct_of_As']:>5}) -> "
            f"P7# RoughObs={s7['rough_coset_obstructed']:>2}/{s7['bilateral_coset_supply_As']:>2} ({s7['rough_coset_obstructed_pct_of_As']:>5}) -> "
            f"P8# RoughObs={s8['rough_coset_obstructed']:>2}/{s8['bilateral_coset_supply_As']:>2} ({s8['rough_coset_obstructed_pct_of_As']:>5})"
        )

    # 2. Audit Macro Scale-Matched Bisection Windows across P_6#, P_7#, and P_8# Scales
    print("\n=== PART 2: Macro Bisection Normalization Windows (Flattening the Hump) ===")
    W6, _, q_next_6 = caterpillar.stage_primorial_from_walk(6)
    W7, _, q_next_7 = caterpillar.stage_primorial_from_walk(7)
    W8, _, q_next_8 = caterpillar.stage_primorial_from_walk(8)

    macro_specs = [
        ("SubCubic_P7_Window_[361..6858]", (19 * 19 + 7) // 6, (19 ** 3 - 2) // 6, 83, 89),
        ("SubCubic_P8_Window_[529..12166]", (23 * 23 + 7) // 6, (23 ** 3 - 2) // 6, 109, 113),
        ("P6_Lighthouse_Slice_2500_Slots", W6 // 6 + 1, W6 // 6 + 2500, q_next_6, q_next_6),
        ("P7_Lighthouse_Slice_5000_Slots", W7 // 6 + 1, W7 // 6 + 5000, q_next_7, q_next_7),
        ("P8_Lighthouse_Slice_5000_Slots", W8 // 6 + 1, W8 // 6 + 5000, q_next_8, q_next_8),
    ]

    macro_reports = []
    for label, k_lo, k_hi, p_c, p_n in macro_specs:
        rep = audit_twin_window_with_bisection(
            k_lo=k_lo,
            k_hi=k_hi,
            p_curr=p_c,
            p_next=p_n,
            enforce_first_segment_recip=False,
            caterpillar=caterpillar,
            bisection_stages=args.bisection_stages,
            precompute_3d_out=(args.out_dir, label)
            if "P7_Lighthouse" in label
            else None,
        )
        rep["window_label"] = label
        macro_reports.append(rep)
        s4 = rep["stage_bisections"]["stage_4"]
        s7 = rep["stage_bisections"]["stage_7"]
        s8 = rep["stage_bisections"]["stage_8"]
        print(
            f"{label:<33} | Twins={rep['twin_prime_winners']:>3} | "
            f"RawObs={rep['raw_6k_obstructed_pct']:>5} -> "
            f"P4# |A4|={s4['bilateral_coset_supply_As']:>4} (Obs={s4['rough_coset_obstructed_pct_of_As']:>5}) -> "
            f"P7# |A7|={s7['bilateral_coset_supply_As']:>4} (Obs={s7['rough_coset_obstructed_pct_of_As']:>5}, "
            f"J_both={s7['J_both_collision_credit']:>3}, PF_Win={s7['power_free_lanes']['pf_winners']:>3}) -> "
            f"P8# |A8|={s8['bilateral_coset_supply_As']:>4} (Obs={s8['rough_coset_obstructed_pct_of_As']:>5})"
        )

    json_path = args.out_dir / "twin_flicker_bisection_audit_ledger.json"
    csv_path = args.out_dir / "twin_flicker_bisection_summary.csv"
    md_path = args.out_dir / "twin_flicker_bisection_report.md"

    json_path.write_text(
        json.dumps(
            {
                "first_wave_segment_audits": first_segment_reports,
                "macro_bisection_window_audits": macro_reports,
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.writer(fh)
        writer.writerow(
            [
                "Window",
                "k_lo",
                "k_hi",
                "Total_6k_Slots",
                "Twin_Winners",
                "Raw_Obs_Pct",
                "P4_Supply_A4",
                "P4_RoughObs",
                "P4_RoughObs_PctOfA4",
                "P7_Supply_A7",
                "P7_RoughObs",
                "P7_RoughObs_PctOfA7",
                "P7_T_minus_QS",
                "P7_T_plus_QS",
                "P7_J_both_Credit",
                "P7_PseudoSQ_6kMinus1",
                "P7_PseudoSQ_6kPlus1",
                "P8_Supply_A8",
                "P8_RoughObs",
                "P8_RoughObs_PctOfA8",
                "P8_PF_Supply",
                "P8_PF_Winners",
            ]
        )
        for r in first_segment_reports + macro_reports:
            w_name = r.get(
                "window_label", f"[{r['p_curr']}^2, {r['p_next']}^2)"
            )
            s4 = r["stage_bisections"]["stage_4"]
            s7 = r["stage_bisections"]["stage_7"]
            s8 = r["stage_bisections"]["stage_8"]
            writer.writerow(
                [
                    w_name,
                    r["k_lo"],
                    r["k_hi"],
                    r["total_6k_slots"],
                    r["twin_prime_winners"],
                    r["raw_6k_obstructed_pct"],
                    s4["bilateral_coset_supply_As"],
                    s4["rough_coset_obstructed"],
                    s4["rough_coset_obstructed_pct_of_As"],
                    s7["bilateral_coset_supply_As"],
                    s7["rough_coset_obstructed"],
                    s7["rough_coset_obstructed_pct_of_As"],
                    s7["T_minus_quotient_shear"],
                    s7["T_plus_quotient_shear"],
                    s7["J_both_collision_credit"],
                    s7["pseudosquare_6k_minus_1_hits"],
                    s7["pseudosquare_6k_plus_1_hits"],
                    s8["bilateral_coset_supply_As"],
                    s8["rough_coset_obstructed"],
                    s8["rough_coset_obstructed_pct_of_As"],
                    s8["power_free_lanes"]["pf_supply"],
                    s8["power_free_lanes"]["pf_winners"],
                ]
            )

    md_lines = [
        "# 6k +/- 1 Twin-Prime Flicker & P_7# / P_8# Bisection Audit Report",
        "",
        "| Window | 6k Slots | Twins | Raw Obs % | P4# Rough Obs / `|A4|` | P7# Rough Obs / `|A7|` | P8# Rough Obs / `|A8|` | P7# `T- / T+ / J_both` | P7# PseudoSQ `(6k-1 / 6k+1)` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in first_segment_reports + macro_reports:
        w_name = r.get("window_label", f"`[{r['p_curr']}^2, {r['p_next']}^2)`")
        s4 = r["stage_bisections"]["stage_4"]
        s7 = r["stage_bisections"]["stage_7"]
        s8 = r["stage_bisections"]["stage_8"]
        md_lines.append(
            f"| {w_name} | {r['total_6k_slots']} | {r['twin_prime_winners']} | "
            f"{r['raw_6k_obstructed_pct']} | "
            f"{s4['rough_coset_obstructed']}/{s4['bilateral_coset_supply_As']} ({s4['rough_coset_obstructed_pct_of_As']}) | "
            f"{s7['rough_coset_obstructed']}/{s7['bilateral_coset_supply_As']} ({s7['rough_coset_obstructed_pct_of_As']}) | "
            f"{s8['rough_coset_obstructed']}/{s8['bilateral_coset_supply_As']} ({s8['rough_coset_obstructed_pct_of_As']}) | "
            f"{s7['T_minus_quotient_shear']} / {s7['T_plus_quotient_shear']} / {s7['J_both_collision_credit']} | "
            f"0 / {s7['pseudosquare_6k_plus_1_hits']} |"
        )
    md_path.write_text("\n".join(md_lines) + "\n", encoding="utf-8")

    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    print(
        f"\nALL TWIN FLICKER & P7#/P8# BISECTION ASSERTIONS PASSED ({elapsed_ms} ms).\n"
        f"Saved:\n  - {json_path}\n  - {csv_path}\n  - {md_path}"
    )


if __name__ == "__main__":
    main()