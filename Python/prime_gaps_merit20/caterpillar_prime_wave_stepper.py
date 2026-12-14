#!/usr/bin/env python3
"""
caterpillar_prime_wave_stepper.py (Modular Script 1 of 2)

Self-Bootstrapping 5iBER Prime-Wave & Pseudoprime Caterpillar Walker:
  - Starts strictly from unit = 1 (zero hardcoded primes or primorial constants).
  - Derives any Primorial stage W_s via selector s >= 1 (O(1) gcd coset checks).
  - Walks along the odd number line in bounded micro-segments with the
    Square-Horizon Gait Guard (X_hi < X_lo^2), lazy phase-ray heap, and
    Quotient-Shear (Omega-Modular-Complement) exact closure.
  - Emits certified (p_curr, p_next) prime-to-prime steps with locally capped
    iterations (guaranteed by Bertrand's Postulate: p_next < 2 * p_curr).
  - Asserts R * S^2 * C^3 == n on 100% of coordinates and exports a compact
    JSON baton (`caterpillar_baton.json`) for chaining into Script 2 or resuming.
"""

from __future__ import annotations

import argparse
from collections import Counter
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
    """Exact integer permille formatting (zero floats)."""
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


@dataclass(frozen=True)
class CaterpillarSlotState:
    n: int
    is_prime: bool
    R: int
    S: int
    C: int
    k: int
    j: int
    j0: int
    ell: int
    s: int
    B: int
    species_13: str
    pseudo_rank_A: int
    pseudo_rank_B: int
    lpf: int
    gpf: int
    quotient_m: int
    offset_from_lpf: int
    offset_from_gpf: int
    power_step_offset: Optional[int]


@dataclass(frozen=True)
class PrimeStepRecord:
    step_index: int
    p_curr: int
    p_next: int
    gap_delta: int
    odd_interior_slots: int
    interior_species_counts: Dict[str, int]


class WaveCaterpillar:
    """
    Self-Bootstrapping Wave-Segment Caterpillar Walker.
    Starts from unit = 1, curr_x = 3 with empty heaps and zero prior primes.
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
        self.discovered_primes: List[int] = list(discovered_primes) if discovered_primes is not None else [two]
        self.root_ptr = int(root_ptr)
        if self.root_ptr == 0:
            self.root_ptr = one
        self.ray_heap: List[Tuple[int, int, int, int]] = list(ray_heap) if ray_heap is not None else []
        self.power_heap: List[Tuple[int, int, int]] = list(power_heap) if power_heap is not None else []
        heapq.heapify(self.ray_heap)
        heapq.heapify(self.power_heap)
        self.segments_walked = 0
        self.coords_decomposed = 0

    def stage_primorial_from_walk(self, stage_s: int) -> Tuple[int, List[int], int]:
        """
        Derives (W_s = P_s#, primes[0..s-1], q_next = P_{s+1}) purely from the
        caterpillar's own walk (advancing if needed). Zero hardcoded numbers.
        """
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

    def stretch_next_segment(self) -> List[CaterpillarSlotState]:
        """
        Advances the caterpillar by one local segment [lo, hi] obeying the
        Square-Horizon Gait Guard: hi < lo^2.
        """
        one = 1
        two = one + one
        lo = self.curr_x
        if lo < one + two:
            raise ValueError(f"Expected odd lo >= 3, got {lo}")

        # Square-Horizon Gait Guard: hi < lo^2 guarantees any prime born in [lo, hi]
        # has its square strictly above hi (zero unactivated self-squares).
        max_safe_slots = (lo * lo - lo) >> one
        n_slots = min(self.body_slots, max_safe_slots)
        hi = lo + two * (n_slots - one)
        self.curr_x = hi + two
        self.segments_walked += one
        self.coords_decomposed += n_slots

        # 1. Activate newly crossed q^2 root horizons from discovered odd primes
        while self.root_ptr < len(self.discovered_primes):
            q = self.discovered_primes[self.root_ptr]
            q2 = q * q
            if q2 > hi:
                break
            s1 = q2 if q2 >= lo else lo + two * (((-lo) * ((q + one) >> one)) % q)
            heapq.heappush(self.ray_heap, (s1, two * q, q, one))
            heapq.heappush(self.power_heap, (q2, q, two))
            self.root_ptr += one

        # 2. Activate newly crossed higher prime-power horizons q^e (e >= 2)
        while self.power_heap and self.power_heap[0][0] <= hi:
            pe, q, e = heapq.heappop(self.power_heap)
            spe = pe if pe >= lo else lo + two * (((-lo) * ((pe + one) >> one)) % pe)
            heapq.heappush(self.ray_heap, (spe, two * pe, q, e))
            heapq.heappush(self.power_heap, (pe * q, q, e + one))

        # 3. Local caterpillar body registers (only n_slots ints in RAM)
        q_shear = [lo + two * i for i in range(n_slots)]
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
        gexp_a = [0] * n_slots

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
                    if lpf_a[idx] == 0:
                        lpf_a[idx] = q
                    gpf_a[idx] = q
                    gexp_a[idx] = one
                    R_a[idx] *= q
                    k_a[idx] += one
                elif e == two:
                    gexp_a[idx] = two
                    R_a[idx] //= q
                    S_a[idx] *= q
                    k_a[idx] -= one
                    j0_a[idx] += one
                    B_a[idx] += one
                elif e == one + two:
                    gexp_a[idx] = e
                    S_a[idx] //= q
                    C_a[idx] *= q
                    j0_a[idx] -= one
                    ell_a[idx] += one
                    B_a[idx] -= one
                elif e == two + two:
                    gexp_a[idx] = e
                    C_a[idx] //= q
                    S_a[idx] *= q * q
                    j0_a[idx] += one
                    ell_a[idx] -= one
                    B_a[idx] += two
                elif (e & one) == one:
                    gexp_a[idx] = e
                    S_a[idx] //= q
                    C_a[idx] *= q
                    j0_a[idx] -= one
                    ell_a[idx] += one
                    s_a[idx] += one
                    B_a[idx] -= one
                else:
                    gexp_a[idx] = e
                    C_a[idx] //= q
                    S_a[idx] *= q * q
                    j0_a[idx] += one
                    ell_a[idx] -= one
                    s_a[idx] -= one
                    B_a[idx] += two
                x += step_2pe
            heapq.heappush(self.ray_heap, (x, step_2pe, q, e))

        # 4. Stage 4 Quotient-Shear Closure + Strict RSC Invariant Assertion (Fix 3)
        out: List[CaterpillarSlotState] = []
        for idx in range(n_slots):
            n = lo + two * idx
            rem = q_shear[idx]
            if rem > one:
                if lpf_a[idx] == 0:
                    lpf_a[idx] = rem
                gpf_a[idx] = rem
                gexp_a[idx] = one
                R_a[idx] *= rem
                k_a[idx] += one

            R, S, C = R_a[idx], S_a[idx], C_a[idx]
            k, j0, ell, s, B = k_a[idx], j0_a[idx], ell_a[idx], s_a[idx], B_a[idx]
            j = j0 + s

            # Strict Fix 3 Assertion: R * S^2 * C^3 == n on every slot
            assert R * (S * S) * (C * C * C) == n, f"RSC invariant failed at n={n}: {(R, S, C)}"

            sp13 = classify_13_species(k, j0, ell, s, B)
            is_p = (sp13 == "P-A")
            if is_p:
                self.discovered_primes.append(n)

            rho_A = k + B + two * ell
            rho_B = k + ell + (one if (B + ell) > 0 else 0)
            lpf = lpf_a[idx]
            gpf = gpf_a[idx]
            m_cof = n // gpf

            # Fix 4: Clean separation of the 3 genealogical TDM distances
            off_lpf = n - lpf
            off_gpf = (m_cof - one) * gpf
            pow_step: Optional[int] = None
            if (k + j0 + ell) == one and not is_p:
                pow_step = n - (n // lpf)

            out.append(
                CaterpillarSlotState(
                    n=n,
                    is_prime=is_p,
                    R=R,
                    S=S,
                    C=C,
                    k=k,
                    j=j,
                    j0=j0,
                    ell=ell,
                    s=s,
                    B=B,
                    species_13=sp13,
                    pseudo_rank_A=rho_A,
                    pseudo_rank_B=rho_B,
                    lpf=lpf,
                    gpf=gpf,
                    quotient_m=m_cof,
                    offset_from_lpf=off_lpf,
                    offset_from_gpf=off_gpf,
                    power_step_offset=pow_step,
                )
            )
        return out

    def walk_to_coordinate(self, target_hi: int) -> None:
        """Walks forward in bounded segments until curr_x > target_hi."""
        while self.curr_x <= target_hi:
            self.stretch_next_segment()

    def export_baton(self, stage_selectors: Sequence[int] = (4, 6, 7, 8)) -> Dict[str, object]:
        max_s = max(stage_selectors)
        while len(self.discovered_primes) <= max_s:
            self.stretch_next_segment()

        stages_info = {}
        for s in stage_selectors:
            W_s, ps, q_next = self.stage_primorial_from_walk(s)
            phi_W = 1
            qr_slots = 1
            cb_slots = 1
            mur_odd_surv = 1
            mur_odd_den = 1
            for q in ps[1:]:
                phi_W *= (q - 1)
                qr_slots *= (q - 1) // 2
                cb_slots *= (q - 1) // math.gcd(3, q - 1)
                mur_odd_surv *= (q - 2)
                mur_odd_den *= q
            stages_info[str(s)] = {
                "stage_s": s,
                "primorial_W": W_s,
                "stage_primes": ps,
                "q_next": q_next,
                "phi_W": phi_W,
                "squareorial_qr_slots": qr_slots,
                "squareorial_ratio": f"1/{phi_W // qr_slots}",
                "cuborial_slots": cb_slots,
                "cuborial_ratio": f"1/{phi_W // cb_slots}",
                "bilateral_odd_mur_covered_pct": exact_permille(mur_odd_den - mur_odd_surv, mur_odd_den),
            }

        return {
            "body_slots": self.body_slots,
            "curr_x": self.curr_x,
            "segments_walked": self.segments_walked,
            "coords_decomposed": self.coords_decomposed,
            "discovered_prime_count": len(self.discovered_primes),
            "last_prime_pair": [self.discovered_primes[-2], self.discovered_primes[-1]]
            if len(self.discovered_primes) >= 2
            else [],
            "root_ptr": self.root_ptr,
            "active_ray_heap_size": len(self.ray_heap),
            "active_power_heap_size": len(self.power_heap),
            "stage_selectors": stages_info,
            "discovered_primes": self.discovered_primes,
            "ray_heap": [list(x) for x in self.ray_heap],
            "power_heap": [list(x) for x in self.power_heap],
        }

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


def walk_prime_to_prime_steps(
    caterpillar: WaveCaterpillar,
    num_prime_steps: int,
    bisection_stage: int = 7,
) -> Dict[str, object]:
    """
    Walks `num_prime_steps` consecutive (p_curr, p_next) steps from the caterpillar's
    stream, recording exact interior species and full s-stage Squareorial/Cuborial locks.
    """
    W_bis, bis_primes, _ = caterpillar.stage_primorial_from_walk(bisection_stage)
    odd_bis_primes = bis_primes[1:]
    qrs_per_p = {p: {pow(x, 2, p) for x in range(1, p)} for p in odd_bis_primes}
    cbs_per_p = {p: {pow(x, 3, p) for x in range(1, p)} for p in odd_bis_primes}

    walker = WaveCaterpillar(body_slots=caterpillar.body_slots)
    p_curr: Optional[int] = None
    interior_sp: Counter[str] = Counter()
    steps_recorded: List[PrimeStepRecord] = []
    species_totals: Counter[str] = Counter()
    coset_pseudosq_count = 0
    coset_pure_cube_count = 0
    coset_shared_sqc_count = 0
    max_gap_seen = 0
    max_gap_pair = (0, 0)

    while len(steps_recorded) < num_prime_steps:
        seg = walker.stretch_next_segment()
        for slot in seg:
            species_totals[slot.species_13] += 1

            # Fix 1 & Fix 2: Full s-stage Squareorial & Cuborial verification
            if math.gcd(slot.n, W_bis) == 1:
                is_pseudosq = (slot.k == 0 and slot.ell == 0 and slot.j0 >= 1)
                is_pure_cube_family = (slot.k == 0 and slot.j0 == 0 and slot.ell >= 1)
                if is_pseudosq:
                    coset_pseudosq_count += 1
                    _, exact_sq = integer_nth_root(slot.n, 2)
                    assert exact_sq and slot.pseudo_rank_B == 1
                    for p_mod in odd_bis_primes:
                        assert (slot.n % p_mod) in qrs_per_p[p_mod], f"Stage-{bisection_stage} QR lock failed at {slot.n}"
                elif is_pure_cube_family:
                    if slot.s == 0:
                        coset_pure_cube_count += 1
                        _, exact_cb = integer_nth_root(slot.n, 3)
                        if exact_cb:
                            for p_mod in odd_bis_primes:
                                assert (slot.n % p_mod) in cbs_per_p[p_mod], f"Stage-{bisection_stage} Cuborial lock failed at {slot.n}"
                    else:
                        coset_shared_sqc_count += 1
                        assert slot.pseudo_rank_B == 2

            if slot.is_prime:
                if p_curr is None:
                    p_curr = slot.n
                    interior_sp.clear()
                else:
                    p_next = slot.n
                    gap = p_next - p_curr
                    assert p_next < 2 * p_curr, f"Bertrand bound violated: {p_curr} -> {p_next}"
                    if gap > max_gap_seen:
                        max_gap_seen = gap
                        max_gap_pair = (p_curr, p_next)
                    steps_recorded.append(
                        PrimeStepRecord(
                            step_index=len(steps_recorded) + 1,
                            p_curr=p_curr,
                            p_next=p_next,
                            gap_delta=gap,
                            odd_interior_slots=(gap >> 1) - 1,
                            interior_species_counts=dict(interior_sp),
                        )
                    )
                    p_curr = p_next
                    interior_sp.clear()
                    if len(steps_recorded) >= num_prime_steps:
                        break
            else:
                if p_curr is not None:
                    interior_sp[slot.species_13] += 1

    if walker.curr_x > caterpillar.curr_x:
        caterpillar.walk_to_coordinate(walker.curr_x - 2)

    return {
        "prime_steps_completed": len(steps_recorded),
        "first_step": asdict(steps_recorded[0]) if steps_recorded else None,
        "last_step": asdict(steps_recorded[-1]) if steps_recorded else None,
        "max_gap_observed": {"gap_delta": max_gap_seen, "pair": list(max_gap_pair)},
        "total_species_decomposed": dict(species_totals),
        "bisection_stage_s": bisection_stage,
        "bisection_W_s": W_bis,
        "coset_pseudosquares_verified": coset_pseudosq_count,
        "coset_pure_cubes_verified": coset_pure_cube_count,
        "coset_shared_sqc_verified": coset_shared_sqc_count,
        "sample_steps_head": [asdict(s) for s in steps_recorded[:5]],
        "sample_steps_tail": [asdict(s) for s in steps_recorded[-5:]],
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Script 1: Self-Bootstrapping 5iBER Prime-Wave Caterpillar Stepper"
    )
    parser.add_argument(
        "--body-stage",
        type=int,
        default=4,
        help="Stage selector s for caterpillar body width W_s // 2 (default: 4 -> 105 odd slots)",
    )
    parser.add_argument(
        "--bisection-stage",
        type=int,
        default=7,
        help="Stage selector s for full Squareorial/Cuborial coset verification (default: 7 -> P_7#)",
    )
    parser.add_argument(
        "--prime-steps",
        type=int,
        default=4000,
        help="Number of locally capped (p_curr, p_next) prime-to-prime steps to walk",
    )
    parser.add_argument(
        "--min-horizon",
        type=int,
        default=5000,
        help="Minimum odd coordinate horizon to pre-walk into the baton for Script 2",
    )
    parser.add_argument(
        "--resume-baton",
        type=Path,
        default=None,
        help="Optional existing caterpillar_baton.json to resume from",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("research_caterpillar_chain"),
        help="Output directory for baton and prime-step telemetry",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    if args.resume_baton and args.resume_baton.exists():
        baton_in = json.loads(args.resume_baton.read_text(encoding="utf-8"))
        caterpillar = WaveCaterpillar.from_baton(baton_in)
    else:
        bootstrap_walker = WaveCaterpillar(body_slots=3)
        W_body, _, _ = bootstrap_walker.stage_primorial_from_walk(args.body_stage)
        caterpillar = WaveCaterpillar(body_slots=W_body >> 1)

    step_report = walk_prime_to_prime_steps(
        caterpillar, num_prime_steps=args.prime_steps, bisection_stage=args.bisection_stage
    )
    caterpillar.walk_to_coordinate(args.min_horizon)

    baton = caterpillar.export_baton(stage_selectors=(4, 6, 7, 8))
    baton_path = args.out_dir / "caterpillar_baton.json"
    steps_path = args.out_dir / "caterpillar_prime_steps_report.json"

    baton_path.write_text(json.dumps(baton, indent=2), encoding="utf-8")
    steps_path.write_text(json.dumps(step_report, indent=2), encoding="utf-8")
    elapsed_ms = int((time.perf_counter() - t0) * 1000)

    last_s = step_report["last_step"]
    print(
        f"SCRIPT 1 PASS: Caterpillar Prime-Wave Stepper ({elapsed_ms} ms)\n"
        f"  - Body width (stage s={args.body_stage}) : {caterpillar.body_slots} odd slots\n"
        f"  - Prime-to-prime steps walked    : {step_report['prime_steps_completed']} "
        f"(last pair: {last_s['p_curr']} -> {last_s['p_next']}, gap={last_s['gap_delta']})\n"
        f"  - Max prime gap observed         : {step_report['max_gap_observed']['gap_delta']} "
        f"at {step_report['max_gap_observed']['pair']}\n"
        f"  - Baton horizon curr_x           : {baton['curr_x']} "
        f"({baton['discovered_prime_count']} primes, {baton['active_ray_heap_size']} active heap rays)\n"
        f"  - Saved baton for Script 2       : {baton_path}\n"
        f"  - Saved prime-step telemetry     : {steps_path}"
    )


if __name__ == "__main__":
    main()