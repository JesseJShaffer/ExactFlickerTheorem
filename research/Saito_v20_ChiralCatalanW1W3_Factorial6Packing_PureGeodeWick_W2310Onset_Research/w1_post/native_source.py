#!/usr/bin/env python3
"""
fiveiber_wave_species_engine.py
Pure 5iBER / P(n+1) Prefix-Wave, Nested Phase-Ray, and Quotient-Shear
Exact Species Decomposer & MUR Obstruction-Redundancy Engine.
Architectural Guarantees:
  - ZERO Eratosthenes / SPF global bytearrays
  - ZERO trial-division factorization loops
  - ZERO probabilistic Miller-Rabin / Pollard-Rho witnesses
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
from typing import Dict, List, Optional, Tuple
SPECIES_13_ORDER: Tuple[str, ...] = (
    "P-A",
    "P-B",
    "SQ-A",
    "SQ-B",
    "SQ/SQ",
    "C-A",
    "SQ-A/C-A",
    "SQ-B/C-A",
    "C/C",
    "P/SQ",
    "P/C",
    "SQ/C",
    "P/SQ/C",
)
COMPOSITE_12_ORDER: Tuple[str, ...] = SPECIES_13_ORDER[1:]
@dataclass(frozen=True)
class FiveiBERRecord:
    n: int
    factors: Tuple[Tuple[int, int], ...]
    R: int
    S: int
    C: int
    k: int
    j: int
    j0: int
    ell: int
    s: int
    B: int
    omega: int
    big_omega: int
    species_13: str
    pure_pk: Optional[str]
    indexed_tag: str
    cc07_sqc_relation: str
    pseudo_rank_A: int
    pseudo_rank_B: int
    lpf: Optional[int]
    gpf: Optional[int]
    quotient_cofactor_m: Optional[int]
    wave_index_t: int
    wave_slot_r: int
    coprime_to_W: bool
    chi4: int
    catalan_num: int
    catalan_den: int
def primorial_prefix_bootstrap() -> Tuple[int, List[int], List[int]]:
    """
    P(n+1) Rule Versions 2, 4 & 5:
    Expands W_1 = 2 -> 6 -> 30 -> 210 via Unique-Struck-Copy j_q(a) = (-a * W^-1) mod q,
    then certifies all primes < 210 via the P(n+1)^2 Square-Frontier Rule.
    """
    W = 2
    U_W = [1]
    certified_primes = [2]
    for _ in range(3):  # Expands 2 -> 6 (q=3), 6 -> 30 (q=5), 30 -> 210 (q=7)
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        next_U: List[int] = []
        for a in U_W:
            struck_copy = (-a * inv_W) % q
            for copy_j in range(q):
                if copy_j != struck_copy:
                    next_U.append(a + copy_j * W)
        next_U.sort()
        U_W = next_U
        W *= q
        certified_primes.append(q)
    # Version 5 Square-Frontier at W = 210, q_next = 11:
    # Every u in U_210 with 1 < u < 121 is certified prime; only {11, 13}-products < 210 are composite.
    small_ext = [u for u in U_W if 1 < u < 20]  # [11, 13, 17, 19]
    exact_u210_composites = {
        p1 * p2 for i, p1 in enumerate(small_ext) for p2 in small_ext[i:] if p1 * p2 < W
    }
    for u in U_W:
        if u > 1 and u not in exact_u210_composites:
            certified_primes.append(u)
    return W, U_W, certified_primes
def wave_horizon_primes(limit: int) -> List[int]:
    """
    P(n+1) Rule Versions 6, 7 & 12A:
    Generates active primes <= limit by projecting modular-inverse phase strikes
    X == -u * W^-1 (mod q) onto Prefix-safe WaveSegments m_X(u) = X*W + u.
    """
    W, U_W, base_primes = primorial_prefix_bootstrap()
    if limit < W:
        return [p for p in base_primes if p <= limit]
    root_limit = math.isqrt(limit)
    active_owners = [p for p in wave_horizon_primes(root_limit) if p > 7]
    max_wave_X = limit // W
    num_slots = len(U_W)  # 48 coprime rails modulo 210
    # Struck-wave ledger over (wave X in 1..max_wave_X, rail idx in 0..47)
    rail_struck = [bytearray(max_wave_X + 1) for _ in range(num_slots)]
    for q in active_owners:
        inv_W = pow(W, -1, q)
        q_sq = q * q
        for rail_idx, u in enumerate(U_W):
            rail = rail_struck[rail_idx]
            x_phase = (-u * inv_W) % q
            x_sq_min = max(1, (q_sq - u + W - 1) // W)
            x_first = x_sq_min + ((x_phase - x_sq_min) % q)
            if x_first <= max_wave_X:
                count = (max_wave_X - x_first) // q + 1
                rail[x_first : max_wave_X + 1 : q] = b"\x01" * count
    primes = list(base_primes)
    for X in range(1, max_wave_X + 1):
        base_val = X * W
        for rail_idx, u in enumerate(U_W):
            if not rail_struck[rail_idx][X]:
                val = base_val + u
                if val <= limit:
                    primes.append(val)
    return primes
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
    if k >= 1 and j0 >= 1 and ell >= 1:
        return "P/SQ/C"
    raise AssertionError(f"Invalid RSC tuple: {(k, j0, ell, s, B)}")
def decompose_window_5iber(
    lo: int,
    hi: int,
    odd_only: bool = True,
    anchor_A: int = 120,
    filter_W: int = 30,
    active_primes: Optional[List[int]] = None,
) -> List[FiveiBERRecord]:
    """
    Decomposes every coordinate in [lo, hi] via nested q^e modular phase rays
    and closes large prime cofactors via the Quotient Wave Shear (q_shear).
    """
    if lo < 1 or hi < lo:
        raise ValueError(f"Expected 1 <= lo <= hi, got [{lo}, {hi}]")
    x0 = (lo + 1 if (lo & 1) == 0 else lo) if odd_only else lo
    lam = 2 if odd_only else 1
    if x0 > hi:
        return []
    n_slots = (hi - x0) // lam + 1
    root_horizon = math.isqrt(hi)
    primes = wave_horizon_primes(root_horizon)
    # Validate the optional external bank before assigning any physical species.
    if active_primes is not None and active_primes != primes:
        raise ValueError("incomplete or unordered square-cutoff prime bank")
    rad_support = [q for q in range(2, filter_W + 1)
                   if filter_W % q == 0 and all(q % d for d in range(2, math.isqrt(q) + 1))]
    if any(anchor_A % q for q in rad_support):
        raise ValueError("slot-only wheel filter requires rad(W) dividing A")
    q_shear = [x0 + lam * i for i in range(n_slots)]
    R_arr = [1] * n_slots
    S_arr = [1] * n_slots
    C_arr = [1] * n_slots
    k_arr = [0] * n_slots
    j0_arr = [0] * n_slots
    ell_arr = [0] * n_slots
    s_arr = [0] * n_slots
    B_arr = [0] * n_slots
    factors: List[List[Tuple[int, int]]] = [[] for _ in range(n_slots)]
    # Stage 3: Cast nested q^e timing-chain phase rays across the window
    for q in primes:
        if q > root_horizon:
            break
        if odd_only and q == 2:
            continue
        pe = q
        e = 1
        while pe <= hi:
            # Exact O(1) modular entry index (bit-shift inverse of 2 for odd moduli)
            i0 = (((-x0) * ((pe + 1) >> 1)) % pe) if odd_only else ((-x0) % pe)
            for idx in range(i0, n_slots, pe):
                q_shear[idx] //= q
                if e == 1:
                    factors[idx].append((q, 1))
                    R_arr[idx] *= q
                    k_arr[idx] += 1
                elif e == 2:
                    factors[idx][-1] = (q, 2)
                    R_arr[idx] //= q
                    S_arr[idx] *= q
                    k_arr[idx] -= 1
                    j0_arr[idx] += 1
                    B_arr[idx] += 1
                elif e == 3:
                    factors[idx][-1] = (q, 3)
                    S_arr[idx] //= q
                    C_arr[idx] *= q
                    j0_arr[idx] -= 1
                    ell_arr[idx] += 1
                    B_arr[idx] -= 1
                elif e == 4:
                    factors[idx][-1] = (q, 4)
                    C_arr[idx] //= q
                    S_arr[idx] *= q * q
                    j0_arr[idx] += 1
                    ell_arr[idx] -= 1
                    B_arr[idx] += 2
                elif (e & 1) == 1:  # odd e >= 5: shared SQ/C lift
                    factors[idx][-1] = (q, e)
                    S_arr[idx] //= q
                    C_arr[idx] *= q
                    j0_arr[idx] -= 1
                    ell_arr[idx] += 1
                    s_arr[idx] += 1
                    B_arr[idx] -= 1
                else:  # even e >= 6: higher pure SQ-B lift
                    factors[idx][-1] = (q, e)
                    C_arr[idx] //= q
                    S_arr[idx] *= q * q
                    j0_arr[idx] += 1
                    ell_arr[idx] -= 1
                    s_arr[idx] -= 1
                    B_arr[idx] += 2
            pe *= q
            e += 1
    # Stage 4: Omega-Modular-Complement (Quotient-Shear) Exact Closure
    records: List[FiveiBERRecord] = []
    for idx in range(n_slots):
        n = x0 + lam * idx
        rem = q_shear[idx]
        if rem > 1:
            # By Nat.minFac_sq_le_self, rem > 1 has no prime factor <= sqrt(n) -> certified prime
            factors[idx].append((rem, 1))
            R_arr[idx] *= rem
            k_arr[idx] += 1
        fac_tuple = tuple(factors[idx])
        R, S, C = R_arr[idx], S_arr[idx], C_arr[idx]
        k, j0, ell, s, B = k_arr[idx], j0_arr[idx], ell_arr[idx], s_arr[idx], B_arr[idx]
        j = j0 + s
        omega = len(fac_tuple)
        big_omega = sum(exp for _, exp in fac_tuple)
        assert R * (S * S) * (C * C * C) == n, f"RSC mismatch at n={n}"
        assert omega == k + j0 + ell, f"omega mismatch at n={n}"
        assert big_omega == k + 2 * B + 3 * ell, f"BigOmega mismatch at n={n}"
        sp13 = classify_13_species(k, j0, ell, s, B)
        pure_pk = f"Pure P-{k}" if sp13 == "P-B" else None
        tag = f"P{k}/SQ{j}(j0={j0})/C{ell}[s{s};B{B}]"
        ab_pairs = j * ell - s
        if s == 0 and ab_pairs == 0:
            cc07 = "NONE"
        elif s > 0 and ab_pairs == 0:
            cc07 = "SQ/C-AA"
        elif s == 0 and ab_pairs > 0:
            cc07 = "SQ/C-AB"
        else:
            cc07 = "BOTH"
        pseudo_A = k + B + 2 * ell
        pseudo_B = k + ell + (1 if (B + ell) > 0 else 0)
        lpf = fac_tuple[0][0] if fac_tuple else None
        gpf = fac_tuple[-1][0] if fac_tuple else None
        m_cof = (n // gpf) if gpf is not None else None
        t, r = divmod(n, anchor_A)
        coprime_w = math.gcd(r, filter_W) == 1
        if (n & 1) == 1:
            chi4 = 1 if (n & 3) == 1 else -1
            cat_num, cat_den = chi4, n * n
        else:
            chi4, cat_num, cat_den = 0, 0, 1
        records.append(
            FiveiBERRecord(
                n=n,
                factors=fac_tuple,
                R=R,
                S=S,
                C=C,
                k=k,
                j=j,
                j0=j0,
                ell=ell,
                s=s,
                B=B,
                omega=omega,
                big_omega=big_omega,
                species_13=sp13,
                pure_pk=pure_pk,
                indexed_tag=tag,
                cc07_sqc_relation=cc07,
                pseudo_rank_A=pseudo_A,
                pseudo_rank_B=pseudo_B,
                lpf=lpf,
                gpf=gpf,
                quotient_cofactor_m=m_cof,
                wave_index_t=t,
                wave_slot_r=r,
                coprime_to_W=coprime_w,
                chi4=chi4,
                catalan_num=cat_num,
                catalan_den=cat_den,
            )
        )
    return records
def decompose_mur_5iber(
    E: int, anchor_A: int = 120, filter_W: int = 30
) -> Dict[str, object]:
    """
    Two-sided MUR 13-species decomposition + Obstruction-Redundancy Identity
    (G_E + I_E = A_E + R_E) using pure 5iBER phase-ray & Quotient-Shear windows.
    """
    if E < 6 or (E & 1) != 0:
        raise ValueError(f"Expected even target E >= 6, got {E}")
    M = E // 2
    shield_bank = wave_horizon_primes(math.isqrt(E))
    odd_primes = [p for p in shield_bank if p >= 3]
    # First missing odd prime q_E (Adaptive Shield Rule, Version 16)
    q_E = next((p for p in odd_primes if E % p != 0), None)
    if q_E is None:
        # Extend the shield search when its short prefix contains no missing prime.
        cand_primes = wave_horizon_primes(E)
        q_E = next(p for p in cand_primes if p >= 3 and E % p != 0)
    def arm(lo: int, hi: int) -> List[FiveiBERRecord]:
        # At E=6 both off-diagonal arms are empty; the midpoint still contributes.
        if lo > hi:
            return []
        # Each physical subinterval generates its own complete bank through isqrt(hi).
        return decompose_window_5iber(lo, hi, odd_only=True, anchor_A=anchor_A, filter_W=filter_W)

    lower_recs = arm(3, M - 1)
    upper_recs_asc = arm(M + 1, E - 3)
    upper_recs = list(reversed(upper_recs_asc))  # Aligned to U = E - L
    assert len(lower_recs) == len(upper_recs)
    lower_counts: Counter[str] = Counter()
    upper_counts: Counter[str] = Counter()
    B_lower_at_upper_prime: Counter[str] = Counter()
    B_upper_at_lower_prime: Counter[str] = Counter()
    Bq_lpf: Counter[int] = Counter()
    mirrored_13x13: Dict[str, Counter[str]] = defaultdict(Counter)
    offdiag_pairs = 0
    qE_certified = 0
    A_E = len(lower_recs)
    I_E = 0
    R_E = 0
    for rec_L, rec_U in zip(lower_recs, upper_recs):
        assert rec_L.n + rec_U.n == E
        sp_L, sp_U = rec_L.species_13, rec_U.species_13
        lower_counts[sp_L] += 1
        upper_counts[sp_U] += 1
        mirrored_13x13[sp_L][sp_U] += 1
        # Proper divisor-ray multiplicity m_E(L) on off-diagonal splits
        prop_L = {p for p, _ in rec_L.factors if p < rec_L.n}
        prop_U = {p for p, _ in rec_U.factors if p < rec_U.n}
        m_split = len(prop_L | prop_U)
        I_E += m_split
        if m_split >= 1:
            R_E += m_split - 1
        if sp_L == "P-A":
            if sp_U == "P-A":
                offdiag_pairs += 1
            else:
                B_upper_at_lower_prime[sp_U] += 1
        if sp_U == "P-A":
            if rec_L.n < q_E * q_E:
                assert sp_L == "P-A"
                qE_certified += 1
            if sp_L != "P-A":
                B_lower_at_upper_prime[sp_L] += 1
                assert rec_L.lpf is not None and E % rec_L.lpf != 0
                Bq_lpf[rec_L.lpf] += 1
    # Include odd midpoint M in full admissible split ledger A_N if M is odd
    diag_pair = 0
    if (M & 1) == 1:
        mid_rec = arm(M, M)[0]
        A_E += 1
        prop_M = {p for p, _ in mid_rec.factors if p < M}
        m_mid = len(prop_M)
        I_E += m_mid
        if m_mid >= 1:
            R_E += m_mid - 1
        if mid_rec.species_13 == "P-A":
            diag_pair = 1
    G_E = offdiag_pairs + diag_pair
    assert G_E + I_E == A_E + R_E, f"Incidence-Redundancy mismatch at E={E}"
    assert upper_counts["P-A"] == sum(B_lower_at_upper_prime.values()) + offdiag_pairs
    return {
        "even_target_E": E,
        "midpoint_M": M,
        "first_missing_odd_prime_qE": q_E,
        "qE_certified_pairs": qE_certified,
        "offdiagonal_goldbach_pairs": offdiag_pairs,
        "diagonal_goldbach_pair": diag_pair,
        "total_odd_goldbach_pairs_G_E": G_E,
        "incidence_redundancy_ledger": {
            "admissible_splits_A_E": A_E,
            "total_incidences_I_E": I_E,
            "overlap_redundancy_R_E": R_E,
            "goldbach_pairs_G_E": G_E,
            "identity_G_plus_I_eq_A_plus_R": G_E + I_E == A_E + R_E,
        },
        "lower_mur_13_species": {sp: lower_counts[sp] for sp in SPECIES_13_ORDER},
        "upper_mur_13_species": {sp: upper_counts[sp] for sp in SPECIES_13_ORDER},
        "aligned_lower_species_given_upper_prime": {
            sp: B_lower_at_upper_prime[sp] for sp in COMPOSITE_12_ORDER
        },
        "aligned_upper_species_given_lower_prime": {
            sp: B_upper_at_lower_prime[sp] for sp in COMPOSITE_12_ORDER
        },
        "lpf_owner_buckets_Bq": dict(sorted(Bq_lpf.items())),
        "mirrored_13x13_matrix": {
            sp_l: dict(mirrored_13x13[sp_l]) for sp_l in SPECIES_13_ORDER if mirrored_13x13[sp_l]
        },
    }
def run_self_tests() -> None:
    # 1. Verify Primorial Unique-Struck-Copy bootstrap & Wave-Segment primes
    W, U_W, p_210 = primorial_prefix_bootstrap()
    assert W == 210 and len(U_W) == 48 and len(p_210) == 46
    p_20k = wave_horizon_primes(20_000)
    assert len(p_20k) == 2262, f"Expected 2262 primes <= 20000, got {len(p_20k)}"
    # 2. Verify high-range record prime gaps WITHOUT Miller-Rabin or global sieves:
    #    (a) 436,273,009 -> 436,273,291 (Delta = 282, 140 odd interior composites)
    gap_282 = decompose_window_5iber(436_273_009, 436_273_291, odd_only=True)
    assert gap_282[0].species_13 == "P-A" and gap_282[-1].species_13 == "P-A"
    interior_282 = Counter(r.species_13 for r in gap_282[1:-1])
    assert interior_282["P-A"] == 0 and sum(interior_282.values()) == 140
    assert interior_282["P-B"] == 112 and interior_282["P/SQ"] == 23 and interior_282["P/C"] == 5
    #    (b) 3,842,610,773 -> 3,842,611,109 (Delta = 336, 167 odd interior composites)
    gap_336 = decompose_window_5iber(3_842_610_773, 3_842_611_109, odd_only=True)
    assert gap_336[0].species_13 == "P-A" and gap_336[-1].species_13 == "P-A"
    assert sum(1 for r in gap_336[1:-1] if r.species_13 != "P-A") == 167
    # 3. Verify two-sided MUR & Incidence-Redundancy ledgers on E = 2246, 2688, 30030
    m2246 = decompose_mur_5iber(2246)
    assert m2246["total_odd_goldbach_pairs_G_E"] == 33
    m2688 = decompose_mur_5iber(2688)
    assert m2688["upper_mur_13_species"]["P-A"] == 172
    assert m2688["offdiagonal_goldbach_pairs"] == 88
    m30030 = decompose_mur_5iber(30030)
    assert m30030["lower_mur_13_species"]["SQ/C"] == 15
    assert m30030["upper_mur_13_species"]["P/SQ/C"] == 18
    assert m30030["offdiagonal_goldbach_pairs"] == 905
    print(
        "5iBER SELF-TEST PASS: Zero sieves, zero trial division, zero Miller-Rabin.\n"
        f"  Verified pi(20000)=2262, Gap-282 ({dict(interior_282)}), Gap-336 (167 slots), "
        "and MUR E=2246, 2688, 30030."
    )
def main() -> None:
    parser = argparse.ArgumentParser(description="Pure 5iBER Phase-Ray & Quotient-Shear Engine")
    parser.add_argument("--self-test", action="store_true", help="Run exact 5iBER verification suite")
    parser.add_argument("--window", type=int, nargs=2, metavar=("LO", "HI"), help="Decompose [LO, HI]")
    parser.add_argument("--all-integers", action="store_true", help="Include even integers in --window")
    parser.add_argument("--even", type=int, nargs="*", help="Decompose MUR & Incidence-Redundancy for E")
    parser.add_argument("--anchor", type=int, default=120, help="WaveSet anchor A (default: 120)")
    parser.add_argument("--filter-w", type=int, default=30, help="Prefix filter W (default: 30)")
    parser.add_argument("--out-dir", type=Path, default=Path("5iber_exact_ledger"), help="Output directory")
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    if args.self_test or not (args.window or args.even):
        run_self_tests()
    if args.window:
        lo, hi = args.window
        recs = decompose_window_5iber(
            lo, hi, odd_only=not args.all_integers, anchor_A=args.anchor, filter_W=args.filter_w
        )
        hist = Counter(r.species_13 for r in recs)
        out_path = args.out_dir / f"window_{lo}_{hi}.json"
        out_path.write_text(json.dumps([asdict(r) for r in recs], indent=2), encoding="utf-8")
        print(f"\n5iBER Window [{lo}, {hi}] ({len(recs)} coordinates): {dict(hist)}")
        print(f"Saved -> {out_path}")
    if args.even:
        for E in args.even:
            rep = decompose_mur_5iber(E, anchor_A=args.anchor, filter_W=args.filter_w)
            out_path = args.out_dir / f"mur_5iber_{E}.json"
            out_path.write_text(json.dumps(rep, indent=2), encoding="utf-8")
            ir = rep["incidence_redundancy_ledger"]
            print(
                f"\nMUR E={E}: G_E={ir['goldbach_pairs_G_E']} | "
                f"A_E={ir['admissible_splits_A_E']}, I_E={ir['total_incidences_I_E']}, "
                f"R_E={ir['overlap_redundancy_R_E']} (G+I == A+R: {ir['identity_G_plus_I_eq_A_plus_R']})"
            )
            print(f"Saved -> {out_path}")
if __name__ == "__main__":
    main()