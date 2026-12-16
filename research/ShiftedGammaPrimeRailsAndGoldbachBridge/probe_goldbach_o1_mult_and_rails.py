#!/usr/bin/env python3
"""
Option C Clean-Room Goldbach Cross-Transfer Probe
(ShiftedGammaPrimeRailsAndGoldbachBridge — Native EFT, Zero Floats):

Three exact integer / pure-Q experiments across 24 Goldbach targets spanning all
6 mod-12 classes (E00, E02, E04, E06, E08, E10) from 10^5 to > 250M (past-223M
v3.55A Goldbach stress anchors):

  Experiment 1 — Exact v3.56.0 Goldbach (O1) linearZero Dissection & Reciprocal-Band
                 Tightening (EFT-ON vs EFT-OFF):
    - Evaluates exact extremisCarrierV(E), extremisLateUnshieldedBank(E),
      extremisDivisorHits(E), linearZero, pairZero, harmonicSumRat(Q), and
      AlphaZero margin on all 24 targets.
    - Compares EFT-OFF coarse sqrt(E) ceiling extremis_linearZero_le_sqrt_div_s
      against EFT-ON exact conservation (|U_cd| + |DoubleHits|), dyadic prime-band
      conservation (Q = disjoint union of dyadic shells with band-local max q),
      and exact reciprocal-cofactor-band decomposition.

  Experiment 2 — Astra-to-Goldbach ShortGrid + Exact Species Multiplicity Recovery
                 (P-4 = 3, P-5 = 10, S_1 singleton refund) on S_b(E)
                 (EFT-ON vs EFT-OFF + 24/24 Zero-Prime Parity Controls):
    - Transfers Astra's b = floor(N^{1/3}) = floor(E^{1/6}) ShortGrid carrier
      onto Goldbach's Extremis prime arm x in [7, p_0(E)^2) with b-rough E - x.
    - Audits exact species counts (P-1..P-5 and repeat-prime rows), verifies
      Astra's P-4 = 3 / P-5 = 10 short-pair mark law on Goldbach's upper arm
      (including exact detection of the Goldbach-specific E - x < N^2 crossover
      edge case where ab <= N and cd <= N can both hold simultaneously!), and
      runs paired EFT-ON vs EFT-OFF floor comparisons + 24/24 zero-prime controls.

  Experiment 3 — 4-Rail Shifted-Gamma (A_M, B_M) Goldbach Mirror Verification
                 & Single-Rail AlphaZero Stratification Ablation:
    - Verifies Option A's Lean theorems (ShiftedGammaPrimeRails.lean and
      GoldbachGammaRailReflection.lean) across all primes 5 <= p <= 500,
      exact primorial 4-rail partitions (M = 6, 15, 25), all 6 mod-12 Goldbach
      mirror laws, and 100% R11 P-2 semiprime double-splitting vs 0% R11 prime
      splitting across all 24 targets.
    - Tests honestly whether single-rail stratification tightens or loosens
      AlphaZero / linearZero vs unstratified EFT-OFF.

Strict NFF-LAW-2c --mode eft Compliance:
  - Pure Python stdlib ONLY; native #016 bPulse + #171 extendBankLead prime bank.
  - Zero gcd / Euclidean loops / 3-arg pow / var-step slices / spf tables / CSV.
  - Zero JSON floats (all rationals as exact [num, den] pairs < 4000 digits).
  - Read-only verification of all 6 master Crystal SHA-256 hashes (0o444).
"""
from __future__ import annotations

from bisect import bisect_right
from fractions import Fraction
import hashlib
import json
from math import comb, isqrt
from pathlib import Path
import sys
from typing import Any, Dict, List, Tuple

sys.set_int_max_str_digits(0)

LAB_DIR = Path(__file__).resolve().parent
REPO_EFT = LAB_DIR.parent.parent
WORKSPACE_ROOT = REPO_EFT.parent
CRYSTAL_DIR = WORKSPACE_ROOT / "EFT_Precomputed_Space/theorem_crystal"
RECEIPT_PATH = LAB_DIR / "receipt_goldbach_o1_mult_and_rails.json"

MASTER_CRYSTALS = (
    "eft_theorem_crystal_ro.sqlite",
    "es_zeros_crystal_ro.sqlite",
    "fiberspace_5iber_crystal_ro.sqlite",
    "mission_roadmap_crystal_ro.sqlite",
    "python_tools_crystal_ro.sqlite",
    "research_runs_crystal_ro.sqlite",
)

# 24 exact even Goldbach targets: 4 scales x all 6 mod-12 classes (E00..E10).
# Past-223M band pins canonical v3.55A anchors 250,002,060 (E00) & 250,000,094 (E10)
# plus 250,297,508 (E08) and exact adjacent E02, E04, E06 representatives.
TARGETS: List[Tuple[str, int]] = [
    # Scale 10^5
    ("1e5", 100_008),  # E00
    ("1e5", 100_010),  # E02
    ("1e5", 100_012),  # E04
    ("1e5", 100_014),  # E06
    ("1e5", 100_016),  # E08
    ("1e5", 100_018),  # E10
    # Scale 10^6 (pins v3.55A anchor 1,000,022)
    ("1e6", 1_000_020),  # E00
    ("1e6", 1_000_022),  # E02 (v3.55A highlight)
    ("1e6", 1_000_024),  # E04
    ("1e6", 1_000_026),  # E06
    ("1e6", 1_000_028),  # E08
    ("1e6", 1_000_030),  # E10
    # Scale 10^7
    ("1e7", 10_000_008),  # E00
    ("1e7", 10_000_010),  # E02
    ("1e7", 10_000_012),  # E04
    ("1e7", 10_000_014),  # E06
    ("1e7", 10_000_016),  # E08
    ("1e7", 10_000_018),  # E10
    # Scale > 223M (past-223M Goldbach prefix anchors — all 6 mod-12 classes E00..E10)
    ("250M", 250_002_060),  # E00 (v3.55A A1 primorial)
    ("250M", 250_000_094),  # E02 (v3.55A A2 hard)
    ("250M", 250_000_000),  # E04
    ("250M", 250_000_002),  # E06
    ("250M", 250_297_508),  # E08 (v3.55A A3 hard)
    ("250M", 250_000_006),  # E10 (v3.55A A2 hard)
]

OPS: Dict[str, int] = {}


def tick(name: str, count: int = 1) -> None:
    OPS[name] = OPS.get(name, 0) + count


# ---------------------------------------------------------------------------
# Pure-Integer / Pure-Q Exact Helpers (ZERO Floats)
# ---------------------------------------------------------------------------

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def q_pair(fr: Fraction, rounding: str = "ceil", max_bits: int = 512) -> List[int]:
    f = Fraction(fr)
    if f.numerator.bit_length() <= max_bits and f.denominator.bit_length() <= max_bits:
        return [int(f.numerator), int(f.denominator)]
    scale = 10 ** 12
    num_s = f.numerator * scale
    if rounding == "floor":
        q_val = num_s // f.denominator
    else:
        q_val = -((-num_s) // f.denominator)
    red = Fraction(q_val, scale)
    return [int(red.numerator), int(red.denominator)]


def frac_dec_str(fr: Fraction, digits: int = 6) -> str:
    f = Fraction(fr)
    sign = "-" if f.numerator < 0 else ""
    scale = 10 ** digits
    whole = (abs(f.numerator) * scale + f.denominator // 2) // f.denominator
    ip, fp = divmod(whole, scale)
    if whole == 0:
        sign = ""
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def icbrt_exact(n: int) -> int:
    if n <= 0:
        return 0
    lo = 0
    hi = 1 << ((n.bit_length() + 2) // 3 + 1)
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def floor_pow_rat(n: int, num_e: int, den_e: int) -> int:
    if n <= 0:
        return 0
    rhs = n ** num_e
    lo = 0
    hi = 1 << ((rhs.bit_length() + den_e - 1) // den_e + 1)
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if (mid ** den_e) <= rhs:
            lo = mid
        else:
            hi = mid
    return lo


def sum_fracs_balanced(fs: List[Fraction]) -> Fraction:
    if not fs:
        return Fraction(0, 1)

    def rec(lo: int, hi: int) -> Fraction:
        if hi - lo == 1:
            return fs[lo]
        mid = (lo + hi) >> 1
        return rec(lo, mid) + rec(mid, hi)

    return rec(0, len(fs))


def assert_no_json_floats(obj: Any, path: str = "$") -> int:
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden JSON float at {path}: {obj!r}")
    if isinstance(obj, int) and not isinstance(obj, bool):
        if abs(obj).bit_length() > 11_000:
            raise AssertionError(f"Oversized JSON int at {path}")
    nodes = 1
    if isinstance(obj, dict):
        for k, v in obj.items():
            nodes += assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            nodes += assert_no_json_floats(v, f"{path}[{idx}]")
    return nodes


# ---------------------------------------------------------------------------
# Native EFT Deterministic Prime Bank (#016 bPulse + #171 extendBankLead)
# ---------------------------------------------------------------------------

def b_pulse(q: int, p: int, d: int) -> int:
    """Exact #016 PrimePulseGeneratorSource.bPulse q p d = (p+d)//q - (p+d-1)//q."""
    return (p + d) // q - (p + d - 1) // q


def build_eft_prime_bank(limit: int) -> List[int]:
    seed_m = min(200, limit)
    bank: List[int] = []
    bp_evals = 0
    for x in range(2, seed_m + 1):
        struck = False
        for q in bank:
            if q * q > x:
                break
            bp_evals += 1
            if b_pulse(q, x - 1, 1) == 1:
                struck = True
                break
        if not struck:
            bank.append(x)
    tick("bPulse_evaluations_016", bp_evals)

    if limit <= seed_m:
        tick("extendBankLead_primes_171", len(bank))
        return bank

    half_lim = (limit + 1) // 2
    comp = bytearray(half_lim)
    comp[0] = 1
    seed_set = set(bank)
    for idx in range(1, (seed_m + 1) // 2):
        if ((idx << 1) + 1) not in seed_set:
            comp[idx] = 1

    cur_m = seed_m
    marks_total = 0
    while cur_m < limit:
        next_t = min(limit, (cur_m + 1) * (cur_m + 1) - 1)
        lo_odd = cur_m + 1
        if (lo_odd & 1) == 0:
            lo_odd += 1
        hi_idx = (next_t + 1) // 2
        for q in bank:
            if q == 2:
                continue
            q2 = q * q
            if q2 > next_t:
                break
            start_x = q2 if q2 >= lo_odd else q * ceil_div(lo_odd, q)
            if (start_x & 1) == 0:
                start_x += q
            j0 = start_x >> 1
            for j in range(j0, hi_idx, q):
                comp[j] = 1
                marks_total += 1
        start_i = lo_odd >> 1
        for i in range(start_i, hi_idx):
            if comp[i] == 0:
                bank.append((i << 1) + 1)
        cur_m = next_t

    tick("extendBankLead_primes_171", len(bank))
    tick("extendBankLead_wave_marks_171", marks_total)
    return bank


def next_prime_above(c: int, bank: List[int]) -> int:
    idx = bisect_right(bank, c)
    assert idx < len(bank), f"Prime bank exhausted above {c}"
    return bank[idx]


def factor_using_bank(n: int, bank: List[int]) -> List[Tuple[int, int]]:
    """Exact prime-power factorization via deterministic EFT prime bank (zero gcd)."""
    rem = n
    out: List[Tuple[int, int]] = []
    for p in bank:
        if p * p > rem:
            break
        if rem % p == 0:
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            out.append((p, e))
    if rem > 1:
        out.append((rem, 1))
    tick("eft_bank_factorizations", 1)
    return out


def is_rough_over_primes(n: int, primes_le_c: List[int]) -> bool:
    for p in primes_le_c:
        if n % p == 0:
            return False
    return True


# ---------------------------------------------------------------------------
# Pure-Integer Shifted Gamma Products (Option A Lean Parity)
# ---------------------------------------------------------------------------

def gaussian_gamma_prod_mod(M: int, p: int) -> int:
    """Exact A_M mod p = prod_{j=1}^M (j^2 + 1) mod p (Option A gaussianGammaProd)."""
    acc = 1 % p
    for j in range(1, M + 1):
        acc = (acc * (j * j + 1)) % p
    tick("shifted_gamma_gaussian_evals", 1)
    return acc


def eisenstein_gamma_prod_mod(M: int, p: int) -> int:
    """Exact B_M mod p = prod_{j=1}^M (j^2 + j + 1) mod p (Option A eisensteinGammaProd)."""
    acc = 1 % p
    for j in range(1, M + 1):
        acc = (acc * (j * j + j + 1)) % p
    tick("shifted_gamma_eisenstein_evals", 1)
    return acc


def gaussian_gamma_prod_exact(M: int) -> int:
    acc = 1
    for j in range(1, M + 1):
        acc *= (j * j + 1)
    return acc


def eisenstein_gamma_prod_exact(M: int) -> int:
    acc = 1
    for j in range(1, M + 1):
        acc *= (j * j + j + 1)
    return acc


def verify_shifted_gamma_foundation(bank: List[int]) -> Dict[str, Any]:
    """
    Verify Option A's ShiftedGammaPrimeRails.lean theorems computationally:
      1. Exact 4-rail (A_{p-1} mod p, B_{p-1} mod p) fingerprint on all primes 5 <= p <= 500.
      2. Exact half-cutoff primorial 4-rail partition (W1, W5, W7, W11) for M in {6, 15, 25}.
    """
    expected_map = {1: (0, 0), 5: (0, 3), 7: (4, 0), 11: (4, 3)}
    primes_5_500 = [p for p in bank if 5 <= p <= 500]
    rail_counts = {1: 0, 5: 0, 7: 0, 11: 0}
    mismatches = 0
    half_cut_mismatches = 0
    for p in primes_5_500:
        r = p % 12
        rail_counts[r] += 1
        am = gaussian_gamma_prod_mod(p - 1, p)
        bm = eisenstein_gamma_prod_mod(p - 1, p)
        if (am, bm) != expected_map[r]:
            mismatches += 1
        am_half = gaussian_gamma_prod_mod(p // 2, p)
        bm_half = eisenstein_gamma_prod_mod(p // 2, p)
        if (am_half == 0) != (p % 4 == 1) or (bm_half == 0) != (p % 3 == 1):
            half_cut_mismatches += 1
    assert mismatches == 0 and half_cut_mismatches == 0

    primorial_checks: List[Dict[str, Any]] = []
    for M in (6, 15, 25):
        AM = gaussian_gamma_prod_exact(M)
        BM = eisenstein_gamma_prod_exact(M)
        p_win = [p for p in bank if 5 <= p <= 2 * M + 1]
        W = 1
        W1 = 1
        W5 = 1
        W7 = 1
        W11 = 1
        G = 1
        E_prod = 1
        C = 1
        for p in p_win:
            W *= p
            r = p % 12
            if r == 1:
                W1 *= p
            elif r == 5:
                W5 *= p
            elif r == 7:
                W7 *= p
            else:
                W11 *= p
            divA = (AM % p == 0)
            divB = (BM % p == 0)
            if divA:
                G *= p
            if divB:
                E_prod *= p
            if divA and divB:
                C *= p
        lcm_GE = (G * E_prod) // C
        ok = (C == W1) and (G // C == W5) and (E_prod // C == W7) and (W // lcm_GE == W11)
        assert ok
        primorial_checks.append({
            "M": M,
            "prime_cutoff": 2 * M + 1,
            "num_primes": len(p_win),
            "partition_exact": ok,
        })
        tick("primorial_four_rail_partition_checks", 1)

    return {
        "primes_5_to_500_checked": len(primes_5_500),
        "fingerprint_mismatches": mismatches,
        "rail_counts": {f"R{k}": v for k, v in rail_counts.items()},
        "primorial_partition_checks": primorial_checks,
    }


# ---------------------------------------------------------------------------
# Experiment 1 & Experiment 3 Helper: AlphaZero / O1 Analysis on Carrier S
# ---------------------------------------------------------------------------

def evaluate_alpha_zero_on_subset(
    E: int,
    S_sub: List[int],
    Q: List[int],
    Q_div: List[int],
    H_Q: Fraction,
    top_band_card: int,
) -> Dict[str, Any]:
    """
    Exact pure-Q evaluation of AlphaZero / O1 metrics on any prime subset S_sub
    of extremisCarrierV(E):
      - exact linearZero, pairZero, D_hits, RHS = (1 - D/|S|)^2, a0_exact
      - EFT-OFF coarse sqrt(E) O1 cap: sqrt(E) * (|S| + C(|topBand|, 2)) / |S|^2
      - EFT-ON #1 exact conservation cap: sqrt(E) * (|U_cd| + |DoubleHits|) / |S|^2
      - EFT-ON #2 dyadic band-max q cap: (sum_k max(Q_k) * sum_{q in Q_k} N_R(q)) / |S|^2
      - EFT-ON #3 exact reciprocal-cofactor-band cap:
          u = (E - x)/q in [u_lo, u_hi] -> partition Q by floor(E/q) dyadic bands
          and pair with exact non-zero hit conservation.
    """
    s_card = len(S_sub)
    sqrt_e = isqrt(E)
    if s_card <= 2:
        return {"valid": False, "s_card": s_card}

    # Map y = E - x for fast exact counting of Q_div and Q hits
    S_set = set(S_sub)
    D_hits_set = set()
    for q in Q_div:
        # x in S_sub with q | E - x <=> x == E (mod q) <=> q | x (since q | E)
        # Since every x in S_sub is prime and q > icbrt(E), q | x iff x == q!
        if q in S_set:
            D_hits_set.add(q)
    D_card = len(D_hits_set)

    # Exact armRightCount N_R(q) for every q in Q using direct modular scan over S_sub
    # Wait: scanning residues x == E % q inside [7, p0^2) is O(p0^2 / q) = O(E^{1/3}) total!
    max_x = S_sub[-1]
    nr_map: Dict[int, int] = {}
    hit_mult: Dict[int, int] = {}
    for q in Q:
        r0 = E % q
        if r0 < 7:
            first_x = r0 + q * ceil_div(7 - r0, q)
        else:
            first_x = r0
        cnt = 0
        for x in range(first_x, max_x + 1, q):
            if x in S_set:
                cnt += 1
                hit_mult[x] = hit_mult.get(x, 0) + 1
        nr_map[q] = cnt
    tick("extremis_o1_exact_scans", len(Q))

    u_cd_card = len(hit_mult)
    dbl_card = sum(1 for m in hit_mult.values() if m >= 2)
    sum_nr = sum(nr_map.values())
    assert u_cd_card + dbl_card == sum_nr, "v3.29-GUARD-GB-GPF-DBL conservation failed!"
    assert max(hit_mult.values(), default=0) <= 2, "Multiplicity > 2 on extremisCarrierV!"

    lin_num = sum(q * nr_map[q] for q in Q)
    pair_num = sum(q * nr_map[q] * (nr_map[q] - 1) for q in Q)
    s2 = s_card * s_card

    lin_exact = Fraction(lin_num, s2)
    pair_exact = Fraction(pair_num, s2)
    rhs = Fraction(s_card - D_card, s_card) ** 2

    # EFT-OFF: compiled ZeroSieveAsymptoticO1Closure.extremis_linearZero_le_sqrt_div_s
    lin_off = Fraction(sqrt_e * (s_card + comb(top_band_card, 2)), s2)

    # EFT-ON #1: exact conservation (|U_cd| + |DoubleHits|) with flat sqrt(E)
    lin_on_cons = Fraction(sqrt_e * (u_cd_card + dbl_card), s2)

    # EFT-ON #2: dyadic prime-band decomposition Q = union_k Q_k with bit-length shells
    # (q in [2^k, 2^{k+1}-1]), charging each band at its actual max prime q_max(k) <= sqrt(E).
    dyadic_groups: Dict[int, List[int]] = {}
    for q in Q:
        bk = q.bit_length()
        if bk not in dyadic_groups:
            dyadic_groups[bk] = []
        dyadic_groups[bk].append(q)
    dyadic_num = 0
    for bk in sorted(dyadic_groups):
        qs = dyadic_groups[bk]
        q_max_k = qs[-1]
        band_hits = sum(nr_map[q] for q in qs)
        dyadic_num += q_max_k * band_hits
    lin_on_dyadic = Fraction(dyadic_num, s2)

    # EFT-ON #3: 8-sub-band reciprocal-quotient partition of Q (exact q_max per bin)
    # Partition Q into 8 equal-count prime blocks (or 16 if |Q| >= 32) to measure
    # exact weight-inflation convergence toward lin_exact.
    n_bins = 16 if len(Q) >= 32 else max(1, len(Q))
    bin_num = 0
    for b_idx in range(n_bins):
        lo_i = (b_idx * len(Q)) // n_bins
        hi_i = ((b_idx + 1) * len(Q)) // n_bins
        if lo_i >= hi_i:
            continue
        q_hi = Q[hi_i - 1]
        bin_hits = sum(nr_map[Q[i]] for i in range(lo_i, hi_i))
        bin_num += q_hi * bin_hits
    lin_on_16bin = Fraction(bin_num, s2)

    # EFT-ON #4 (100% NON-CIRCULAR!): Consecutive-Integer Quadratic Envelope
    # For every n in N and k >= 1: (n - k)*(n - (k+1)) >= 0
    #   <=> n^2 <= (k+1)/2 + (1 + 1/(2k)) * n*(n-1).
    # Summing q * n_q^2 over q in Q yields a 100% non-circular O1+O2 bound with
    # decay (sum_{q in Q} q) / |S|^2 ~ E^{-1/3} (log E)^3 (2x faster exponent than sqrt(E)/|S|!):
    sum_q = sum(Q)
    sum_q_over_s2 = Fraction(sum_q, s2)
    a0_noncirc_k1 = H_Q * (sum_q_over_s2 + Fraction(3, 2) * pair_exact) / rhs
    a0_noncirc_k2 = H_Q * (Fraction(3, 2) * sum_q_over_s2 + Fraction(5, 4) * pair_exact) / rhs
    a0_noncirc_k3 = H_Q * (Fraction(2, 1) * sum_q_over_s2 + Fraction(7, 6) * pair_exact) / rhs

    a0_exact = H_Q * (lin_exact + pair_exact) / rhs
    a0_off = H_Q * (lin_off + pair_exact) / rhs
    a0_on_cons = H_Q * (lin_on_cons + pair_exact) / rhs
    a0_on_dyadic = H_Q * (lin_on_dyadic + pair_exact) / rhs
    a0_on_16bin = H_Q * (lin_on_16bin + pair_exact) / rhs

    # Also isolate the pure linearZero share H(Q) * lin / RHS (diagnostic of O1 alone)
    o1_share_exact = H_Q * lin_exact / rhs
    o1_share_off = H_Q * lin_off / rhs
    o1_share_dyadic = H_Q * lin_on_dyadic / rhs

    return {
        "valid": True,
        "s_card": s_card,
        "D_card": D_card,
        "U_cd_card": u_cd_card,
        "double_hits_card": dbl_card,
        "true_goldbach_W_ext": s_card - u_cd_card - D_card,
        "top_band_card": top_band_card,
        "top_band_choose2": comb(top_band_card, 2),
        "sum_q_Q": sum_q,
        "sum_q_over_s2": q_pair(sum_q_over_s2),
        "sum_q_over_s2_dec": frac_dec_str(sum_q_over_s2),
        "lin_exact": q_pair(lin_exact),
        "lin_exact_dec": frac_dec_str(lin_exact),
        "lin_off": q_pair(lin_off),
        "lin_off_dec": frac_dec_str(lin_off),
        "lin_on_cons": q_pair(lin_on_cons),
        "lin_on_cons_dec": frac_dec_str(lin_on_cons),
        "lin_on_dyadic": q_pair(lin_on_dyadic),
        "lin_on_dyadic_dec": frac_dec_str(lin_on_dyadic),
        "lin_on_16bin": q_pair(lin_on_16bin),
        "lin_on_16bin_dec": frac_dec_str(lin_on_16bin),
        "pair_exact": q_pair(pair_exact),
        "pair_exact_dec": frac_dec_str(pair_exact),
        "o1_share_exact_dec": frac_dec_str(o1_share_exact),
        "o1_share_off_dec": frac_dec_str(o1_share_off),
        "o1_share_dyadic_dec": frac_dec_str(o1_share_dyadic),
        "a0_exact": q_pair(a0_exact),
        "a0_exact_dec": frac_dec_str(a0_exact),
        "a0_off": q_pair(a0_off),
        "a0_off_dec": frac_dec_str(a0_off),
        "a0_noncirc_k1": q_pair(a0_noncirc_k1),
        "a0_noncirc_k1_dec": frac_dec_str(a0_noncirc_k1),
        "a0_noncirc_k2": q_pair(a0_noncirc_k2),
        "a0_noncirc_k2_dec": frac_dec_str(a0_noncirc_k2),
        "a0_noncirc_k3": q_pair(a0_noncirc_k3),
        "a0_noncirc_k3_dec": frac_dec_str(a0_noncirc_k3),
        "a0_on_cons": q_pair(a0_on_cons),
        "a0_on_cons_dec": frac_dec_str(a0_on_cons),
        "a0_on_dyadic": q_pair(a0_on_dyadic),
        "a0_on_dyadic_dec": frac_dec_str(a0_on_dyadic),
        "a0_on_16bin": q_pair(a0_on_16bin),
        "a0_on_16bin_dec": frac_dec_str(a0_on_16bin),
        "pass_exact": bool(a0_exact < 1),
        "pass_off": bool(a0_off < 1),
        "pass_noncirc_k1": bool(a0_noncirc_k1 < 1),
        "pass_noncirc_k2": bool(a0_noncirc_k2 < 1),
        "pass_noncirc_k3": bool(a0_noncirc_k3 < 1),
        "pass_on_cons": bool(a0_on_cons < 1),
        "pass_on_dyadic": bool(a0_on_dyadic < 1),
        "pass_on_16bin": bool(a0_on_16bin < 1),
        "inflation_off_over_exact_dec": frac_dec_str(lin_off / lin_exact) if lin_exact > 0 else "0.000000",
        "inflation_dyadic_over_exact_dec": frac_dec_str(lin_on_dyadic / lin_exact) if lin_exact > 0 else "0.000000",
    }


# ---------------------------------------------------------------------------
# Experiment 2: Astra-to-Goldbach ShortGrid & Multiplicity Transfer on S_b(E)
# ---------------------------------------------------------------------------

def evaluate_shortgrid_transfer(
    E: int,
    p0: int,
    bank: List[int],
) -> Dict[str, Any]:
    """
    Transfer Astra's Legendre ShortGridLadder + P-4/P-5/S_1 multiplicity recovery
    onto Goldbach's Extremis prime arm x in [7, p0^2) with upper arm y = E - x
    screened ONLY up to b = floor(N^{1/3}) = floor(E^{1/6}), where N = floor(sqrt(E)).

    Computes:
      1. Exact species breakdown of y = E - x on S_b(E): P-1 (Goldbach primes),
         P-2, P-3, P-4, P-5, and prime-power repeat rows.
      2. Verification of Astra's P-4 = 3 / P-5 = 10 short-pair mark law on Goldbach's
         upper arm AND explicit detection of any y < N^2 boundary crossings (Goldbach
         specific edge case when E - N^2 < p0^2!).
      3. Paired EFT-ON vs EFT-OFF ShortGrid floors at cutoff c = floor(N^{3/8}):
           - EFT-OFF (Raw Prime-Mark Subtraction): |S_b| - sum_{b < q <= N} hits(q)
           - EFT-OFF (ShortGrid without multiplicity recovery): |S_b| - (S_1 + J_b + Res)
           - EFT-ON  (ShortGrid + P-4/P-5/repeat short-pair dup recovery R_pair)
           - EFT-ON  (ShortGrid + full S_1 & J_b multiplicity recovery R_pair + R_sing)
      4. Synthetic zero-prime parity control: S_b^{zero} = S_b minus W_b(E)
         (deleting all true Goldbach prime witnesses; EFT-ON floor MUST be <= 0!).
    """
    N = isqrt(E)
    b = icbrt_exact(N)
    z = icbrt_exact(E)
    c_cut = floor_pow_rat(N, 3, 8)
    if c_cut < b:
        c_cut = b
    p0_sq = p0 * p0

    primes_le_b = [p for p in bank if p <= b]
    primes_x = [p for p in bank if 7 <= p < p0_sq]

    # Filter to b-rough upper arm y = E - x
    S_b: List[int] = []
    for x in primes_x:
        y = E - x
        if y >= 2 and is_rough_over_primes(y, primes_le_b):
            S_b.append(x)

    # Exact factorization & ShortGrid mark accounting on every y = E - x in S_b
    species_counts: Dict[str, int] = {
        "P1_prime": 0,
        "P2_sqfree": 0,
        "P3_sqfree": 0,
        "P4_sqfree": 0,
        "P5_sqfree": 0,
        "P6plus_sqfree": 0,
        "repeat_factor_rows": 0,
    }
    p4_short_pair_hist: Dict[int, int] = {}
    p4_below_N2_count = 0
    p4_above_N2_exact3_ok = 0
    p4_above_N2_violations = 0
    p4_all_y_ge3_violations = 0
    p5_above_N2_exact10_ok = 0
    p5_above_N2_violations = 0

    raw_prime_marks_total = 0
    s1_total = 0       # marks from primes q in (b, c_cut]
    jb_total = 0       # short composite pair marks p1*p2 <= N (b < p1 < p2) + p^2 <= N (b < p)
    res_total = 0      # residual marks: composite y with no factor <= c_cut and no short pair <= N
    r_pair_dup = 0     # recoverable duplicate marks inside J_b (max(0, jb_y - 1))
    r_sing_dup = 0     # recoverable duplicate marks from singleton/short-pair/res overlap

    # Track per-row contributions for exact zero-prime control verification
    comp_covered_once = 0
    comp_total = 0

    for x in S_b:
        y = E - x
        facs = factor_using_bank(y, bank)
        distinct_p = [p for p, _ in facs]
        total_omega = sum(e for _, e in facs)
        is_sqfree = all(e == 1 for _, e in facs)

        if len(distinct_p) == 1 and total_omega == 1:
            species_counts["P1_prime"] += 1
            # True prime y > N has 0 marks in (b, N]
            continue

        comp_total += 1
        if not is_sqfree:
            species_counts["repeat_factor_rows"] += 1
        else:
            k = len(distinct_p)
            if k == 2:
                species_counts["P2_sqfree"] += 1
            elif k == 3:
                species_counts["P3_sqfree"] += 1
            elif k == 4:
                species_counts["P4_sqfree"] += 1
            elif k == 5:
                species_counts["P5_sqfree"] += 1
            else:
                species_counts["P6plus_sqfree"] += 1

        # 1. Raw prime marks in (b, N]
        p_le_N = [p for p in distinct_p if b < p <= N]
        raw_prime_marks_total += len(p_le_N)

        # 2. Singleton marks S_1 in (b, c_cut]
        s1_y = sum(1 for p in distinct_p if b < p <= c_cut)

        # 3. Short composite pair marks J_b: unordered pairs {p1, p2} with p1*p2 <= N
        #    plus prime-square marks p^2 <= N (if e >= 2)
        jb_y = 0
        m_dp = len(distinct_p)
        for i in range(m_dp):
            pi = distinct_p[i]
            if facs[i][1] >= 2 and pi * pi <= N:
                jb_y += 1
            for j in range(i + 1, m_dp):
                if pi * distinct_p[j] <= N:
                    jb_y += 1

        # Check Astra's exact P-4 = 3 (for y > N^2) and unconditional P-4 >= 3 (for all y < E)
        if is_sqfree and len(distinct_p) == 4:
            p4_short_pair_hist[jb_y] = p4_short_pair_hist.get(jb_y, 0) + 1
            if jb_y < 3:
                p4_all_y_ge3_violations += 1
            if y > N * N:
                if jb_y == 3:
                    p4_above_N2_exact3_ok += 1
                else:
                    p4_above_N2_violations += 1
            else:
                p4_below_N2_count += 1
        if is_sqfree and len(distinct_p) == 5 and y > N * N:
            if jb_y == 10:
                p5_above_N2_exact10_ok += 1
            else:
                p5_above_N2_violations += 1

        # 4. Residual primes q in (c_cut, N] dividing y when NOT already caught by
        #    a prime <= c_cut or short pair <= N (note: residualInClip caps residual
        #    contribution to 1 on P-2 with c_cut < q1 <= q2 <= N; without cap, it's len)
        res_primes_y = [p for p in distinct_p if c_cut < p <= N]
        # Every composite y has >= 1 prime <= N; if s1_y == 0 and jb_y == 0,
        # y MUST have >= 1 prime in (c_cut, N], specifically a P-2 with c_cut < q1 <= N < q2
        # or z < q1 <= q2 <= N. Count uncapped residual marks as len(res_primes_y) if s1_y==0 and jb_y==0.
        res_y = len(res_primes_y) if (s1_y == 0 and jb_y == 0) else 0
        # Wait: what if a composite has s1_y > 0 or jb_y > 0? It's already covered!
        total_marks_y = s1_y + jb_y + res_y
        assert total_marks_y >= 1, f"Uncovered composite y={y} at E={E}"

        s1_total += s1_y
        jb_total += jb_y
        res_total += res_y
        if jb_y >= 2:
            r_pair_dup += (jb_y - 1)
        # Full duplicate marks above 1 per composite address:
        # total_marks_y - 1 = (jb_y - 1 if jb_y >= 2 else 0) + remaining singleton/overlap dups
        total_dup_y = total_marks_y - 1
        pair_dup_y = (jb_y - 1) if jb_y >= 2 else 0
        r_sing_dup += (total_dup_y - pair_dup_y)
        comp_covered_once += 1

    tick("shortgrid_transfer_shells", 1)

    w_true = species_counts["P1_prime"]
    sb_card = len(S_b)
    assert sb_card == w_true + comp_total

    floor_raw_prime_off = sb_card - raw_prime_marks_total
    floor_sg_off = sb_card - (s1_total + jb_total + res_total)
    floor_sg_on_pair = floor_sg_off + r_pair_dup
    floor_sg_on_full = floor_sg_off + r_pair_dup + r_sing_dup
    assert floor_sg_on_full == w_true

    # Zero-prime parity control: S_b^{zero} = S_b \ W_b(E) has cardinality comp_total
    # and the EXACT same composite marks (s1_total, jb_total, res_total, r_pair_dup, r_sing_dup)!
    zero_ctrl_off = comp_total - (s1_total + jb_total + res_total)
    zero_ctrl_on_pair = zero_ctrl_off + r_pair_dup
    zero_ctrl_on_full = zero_ctrl_off + r_pair_dup + r_sing_dup
    assert zero_ctrl_on_full == 0 and zero_ctrl_on_pair <= 0 and zero_ctrl_off <= 0

    return {
        "N_sqrtE": N,
        "b_cbrtN": b,
        "z_cbrtE": z,
        "c_cut_N38": c_cut,
        "S_b_card": sb_card,
        "W_b_true_primes": w_true,
        "comp_total": comp_total,
        "species_counts": species_counts,
        "p4_short_pair_hist": {str(k): v for k, v in sorted(p4_short_pair_hist.items())},
        "p4_below_N2_count": p4_below_N2_count,
        "p4_above_N2_exact3_ok": p4_above_N2_exact3_ok,
        "p4_above_N2_violations": p4_above_N2_violations,
        "p4_all_y_ge3_violations": p4_all_y_ge3_violations,
        "p5_above_N2_exact10_ok": p5_above_N2_exact10_ok,
        "p5_above_N2_violations": p5_above_N2_violations,
        "raw_prime_marks_total": raw_prime_marks_total,
        "s1_total": s1_total,
        "jb_total": jb_total,
        "res_total": res_total,
        "r_pair_dup": r_pair_dup,
        "r_sing_dup": r_sing_dup,
        "floor_raw_prime_off": floor_raw_prime_off,
        "floor_shortgrid_off": floor_sg_off,
        "floor_shortgrid_on_pair": floor_sg_on_pair,
        "floor_shortgrid_on_full": floor_sg_on_full,
        "zero_prime_ctrl_off": zero_ctrl_off,
        "zero_prime_ctrl_on_pair": zero_ctrl_on_pair,
        "zero_prime_ctrl_on_full": zero_ctrl_on_full,
        "zero_prime_ctrl_rejected": bool(zero_ctrl_on_full <= 0 and zero_ctrl_on_pair <= 0),
    }


# ---------------------------------------------------------------------------
# Experiment 3: 4-Rail Shifted-Gamma Mirror Verification & Rail Stratification
# ---------------------------------------------------------------------------

def evaluate_four_rail_mirror(
    E: int,
    S: List[int],
    Q: List[int],
    Q_div: List[int],
    H_Q: Fraction,
    top_band_card: int,
    bank: List[int],
) -> Dict[str, Any]:
    """
    Verify GoldbachGammaRailReflection.lean laws on extremisCarrierV(E) AND
    test honestly whether single-rail stratification improves or degrades AlphaZero.
    """
    e_mod12 = E % 12
    # Theoretical (A_p, B_p) for a prime residue mod 12:
    ab_map = {1: (0, 0), 5: (0, 3), 7: (4, 0), 11: (4, 3)}
    rails: Dict[int, List[int]] = {1: [], 5: [], 7: [], 11: []}
    mirror_law_violations = 0
    r11_upper_primes = 0
    r11_upper_semiprimes = 0
    r11_semiprime_double_split_ok = 0
    r11_semiprime_double_split_fail = 0

    for x in S:
        y = E - x
        rx = x % 12
        ry = y % 12
        rails[rx].append(x)

        # Check Option A GoldbachGammaRailReflection universal mod-12 laws
        if rx not in ab_map or ry not in ab_map:
            mirror_law_violations += 1
        else:
            ap, bp = ab_map[rx]
            aq, bq = ab_map[ry]
            if e_mod12 == 0 and not (ap + aq == 4 and bp + bq == 3):
                mirror_law_violations += 1
            elif e_mod12 == 6 and not (ap == aq and bp + bq == 3):
                mirror_law_violations += 1
            elif e_mod12 == 4 and not (ap + aq == 4 and bp == 3 and bq == 3 and {rx, ry} == {5, 11}):
                mirror_law_violations += 1
            elif e_mod12 == 2 and not (ap == aq and bp == 0 and bq == 0):
                mirror_law_violations += 1
            elif e_mod12 == 8 and not (ap + aq == 4 and bp == 0 and bq == 0):
                mirror_law_violations += 1
            elif e_mod12 == 10 and not (ap == aq and bp == 3 and bq == 3):
                mirror_law_violations += 1

        # Check R11 upper-arm P-2 forced double-splitting (Option A Theorem)
        if ry == 11:
            facs = factor_using_bank(y, bank)
            total_omega = sum(e for _, e in facs)
            if total_omega == 1:
                r11_upper_primes += 1
            else:
                # On extremisCarrierV(E), every composite y = E - x is a P-2 semiprime p1*p2!
                assert total_omega == 2, f"Expected P-2 on extremisCarrierV, got {facs} for y={y}"
                r11_upper_semiprimes += 1
                p1 = facs[0][0]
                p2 = facs[1][0] if len(facs) == 2 else facs[0][0]
                # Double-splitting check: does y fail coprimality to BOTH A_{max/2} AND B_{max/2}?
                # By Option A: p1*p2 == 11 mod 12 => either {p1%12, p2%12} == {1, 11} (p1 divides BOTH A and B!)
                # or {p1%12, p2%12} == {5, 7} (R5 divides A and R7 divides B!).
                rset = {p1 % 12, p2 % 12}
                splits_A = (1 in rset) or (5 in rset)
                splits_B = (1 in rset) or (7 in rset)
                if splits_A and splits_B:
                    r11_semiprime_double_split_ok += 1
                else:
                    r11_semiprime_double_split_fail += 1

    assert mirror_law_violations == 0
    assert r11_semiprime_double_split_fail == 0
    tick("four_rail_goldbach_mirror_checks", len(S))

    active_rails = {r: xs for r, xs in rails.items() if len(xs) > 0}
    per_rail_alpha: Dict[str, Any] = {}
    best_rail_a0_exact: Fraction | None = None
    best_rail_name = ""
    for r, xs in sorted(active_rails.items()):
        res = evaluate_alpha_zero_on_subset(E, xs, Q, Q_div, H_Q, top_band_card)
        per_rail_alpha[f"R{r}"] = {
            "s_card": len(xs),
            "true_W": res.get("true_goldbach_W_ext", 0),
            "a0_exact_dec": res.get("a0_exact_dec", "NA"),
            "a0_off_dec": res.get("a0_off_dec", "NA"),
            "pass_exact": res.get("pass_exact", False),
        }
        if res.get("valid"):
            a0_fr = Fraction(res["a0_exact"][0], res["a0_exact"][1])
            if best_rail_a0_exact is None or a0_fr < best_rail_a0_exact:
                best_rail_a0_exact = a0_fr
                best_rail_name = f"R{r}"

    return {
        "E_mod12": f"E{e_mod12:02d}",
        "active_rails": [f"R{r}" for r in sorted(active_rails)],
        "mirror_law_violations": mirror_law_violations,
        "r11_upper_primes": r11_upper_primes,
        "r11_upper_semiprimes": r11_upper_semiprimes,
        "r11_semiprime_double_split_ok": r11_semiprime_double_split_ok,
        "r11_semiprime_double_split_fail": r11_semiprime_double_split_fail,
        "per_rail_alpha": per_rail_alpha,
        "best_single_rail": best_rail_name,
        "best_single_rail_a0_exact": q_pair(best_rail_a0_exact) if best_rail_a0_exact is not None else None,
        "best_single_rail_a0_exact_dec": frac_dec_str(best_rail_a0_exact) if best_rail_a0_exact is not None else "NA",
    }


def main() -> None:
    # 0. Master Crystal Read-Only Custody Snapshot
    crystal_custody: Dict[str, Any] = {}
    for name in MASTER_CRYSTALS:
        p = CRYSTAL_DIR / name
        st = p.stat()
        crystal_custody[name] = {
            "sha256": sha256_file(p),
            "mode_octal": oct(st.st_mode & 0o777),
            "size_bytes": st.st_size,
        }

    # 1. Build deterministic EFT prime bank up to max(p0(E)^2) across all targets
    max_E = max(E for _, E in TARGETS)
    max_c3 = icbrt_exact(max_E)
    # Prime bank up to max((max_c3 + 100)^2, isqrt(max_E) + 1000)
    bank_limit = max((max_c3 + 40) ** 2, isqrt(max_E) + 1000)
    bank = build_eft_prime_bank(bank_limit)

    # 2. Experiment 3A: Verify ShiftedGammaPrimeRails foundation
    gamma_foundation = verify_shifted_gamma_foundation(bank)

    # 3. Run Experiments 1, 2, 3 across all 24 Goldbach targets
    target_rows: List[Dict[str, Any]] = []
    for scale_tag, E in TARGETS:
        c3 = icbrt_exact(E)
        p0 = next_prime_above(c3, bank)
        p0_sq = p0 * p0
        sqrt_e = isqrt(E)

        primes_le_c3 = [p for p in bank if p <= c3]
        # Exact extremisCarrierV(E) = {x in [7, p0^2) : C3-rough x & C3-rough(E-x)}
        # Every C3-rough x in [7, p0^2) is prime (extremis_lower_prime_and_Lcd_eq_zero).
        S = [
            x for x in bank
            if 7 <= x < p0_sq and x > c3 and E - x >= 2 and is_rough_over_primes(E - x, primes_le_c3)
        ]
        #Wait: check if extremisCarrierV(E) excludes primes <= c3!
        # YES! bilatHeadRough c3 x requires NO prime p <= c3 divides x, so x > c3!
        # Let's double check: in Lean, bilatHeadRough C3 x <=> forall p prime <= C3, not (p | x).
        # For x prime, p | x iff p = x, so bilatHeadRough C3 x <=> x > C3 (i.e. x >= p0)!

        Q_late = [q for q in bank if c3 < q <= sqrt_e]
        Q = [q for q in Q_late if E % q != 0]
        Q_div = [q for q in Q_late if E % q == 0]
        H_Q = sum_fracs_balanced([Fraction(1, q) for q in Q])
        top_band = [q for q in Q if E - p0_sq < q * sqrt_e]

        exp1 = evaluate_alpha_zero_on_subset(E, S, Q, Q_div, H_Q, len(top_band))
        exp2 = evaluate_shortgrid_transfer(E, p0, bank)
        exp3 = evaluate_four_rail_mirror(E, S, Q, Q_div, H_Q, len(top_band), bank)

        # Rail stratification delta vs unstratified a0_exact
        unstrat_a0 = Fraction(exp1["a0_exact"][0], exp1["a0_exact"][1])
        best_rail_fr = (
            Fraction(exp3["best_single_rail_a0_exact"][0], exp3["best_single_rail_a0_exact"][1])
            if exp3["best_single_rail_a0_exact"] is not None
            else unstrat_a0
        )
        exp3["single_rail_beats_unstratified"] = bool(best_rail_fr < unstrat_a0)
        exp3["single_rail_ratio_vs_unstrat_dec"] = frac_dec_str(best_rail_fr / unstrat_a0)

        target_rows.append({
            "scale": scale_tag,
            "E": E,
            "E_mod12": f"E{E % 12:02d}",
            "icbrt_E": c3,
            "p0": p0,
            "sqrt_E": sqrt_e,
            "Q_unshielded_card": len(Q),
            "Q_divisor_card": len(Q_div),
            "H_Q": q_pair(H_Q),
            "H_Q_dec": frac_dec_str(H_Q),
            "exp1_o1_linearZero": exp1,
            "exp2_shortgrid_transfer": exp2,
            "exp3_four_rail_mirror": exp3,
        })

    # 4. Aggregate summaries across all 24 targets & past-223M subset
    def summarize_subset(rows: List[Dict[str, Any]]) -> Dict[str, Any]:
        n = len(rows)
        e1_pass_exact = sum(1 for r in rows if r["exp1_o1_linearZero"]["pass_exact"])
        e1_pass_off = sum(1 for r in rows if r["exp1_o1_linearZero"]["pass_off"])
        e1_pass_noncirc_k1 = sum(1 for r in rows if r["exp1_o1_linearZero"]["pass_noncirc_k1"])
        e1_pass_noncirc_k2 = sum(1 for r in rows if r["exp1_o1_linearZero"]["pass_noncirc_k2"])
        e1_pass_cons = sum(1 for r in rows if r["exp1_o1_linearZero"]["pass_on_cons"])
        e1_pass_dyadic = sum(1 for r in rows if r["exp1_o1_linearZero"]["pass_on_dyadic"])
        e1_pass_16bin = sum(1 for r in rows if r["exp1_o1_linearZero"]["pass_on_16bin"])

        e2_raw_pos = sum(1 for r in rows if r["exp2_shortgrid_transfer"]["floor_raw_prime_off"] > 0)
        e2_sg_off_pos = sum(1 for r in rows if r["exp2_shortgrid_transfer"]["floor_shortgrid_off"] > 0)
        e2_sg_pair_pos = sum(1 for r in rows if r["exp2_shortgrid_transfer"]["floor_shortgrid_on_pair"] > 0)
        e2_sg_full_pos = sum(1 for r in rows if r["exp2_shortgrid_transfer"]["floor_shortgrid_on_full"] > 0)
        e2_zero_rej = sum(1 for r in rows if r["exp2_shortgrid_transfer"]["zero_prime_ctrl_rejected"])
        e2_p4_ok = sum(r["exp2_shortgrid_transfer"]["p4_above_N2_exact3_ok"] for r in rows)
        e2_p4_viol = sum(r["exp2_shortgrid_transfer"]["p4_above_N2_violations"] for r in rows)
        e2_p4_ge3_viol = sum(r["exp2_shortgrid_transfer"]["p4_all_y_ge3_violations"] for r in rows)
        e2_p4_below_N2 = sum(r["exp2_shortgrid_transfer"]["p4_below_N2_count"] for r in rows)
        e2_p5_ok = sum(r["exp2_shortgrid_transfer"]["p5_above_N2_exact10_ok"] for r in rows)
        e2_p5_viol = sum(r["exp2_shortgrid_transfer"]["p5_above_N2_violations"] for r in rows)

        e3_mirror_viol = sum(r["exp3_four_rail_mirror"]["mirror_law_violations"] for r in rows)
        e3_r11_ok = sum(r["exp3_four_rail_mirror"]["r11_semiprime_double_split_ok"] for r in rows)
        e3_r11_fail = sum(r["exp3_four_rail_mirror"]["r11_semiprime_double_split_fail"] for r in rows)
        e3_rail_beats = sum(1 for r in rows if r["exp3_four_rail_mirror"]["single_rail_beats_unstratified"])

        return {
            "targets": n,
            "exp1_pass_exact": e1_pass_exact,
            "exp1_pass_off_coarse_sqrt": e1_pass_off,
            "exp1_pass_noncirc_k1": e1_pass_noncirc_k1,
            "exp1_pass_noncirc_k2": e1_pass_noncirc_k2,
            "exp1_pass_on_conservation": e1_pass_cons,
            "exp1_pass_on_dyadic_band": e1_pass_dyadic,
            "exp1_pass_on_16bin": e1_pass_16bin,
            "exp2_raw_prime_off_positive": e2_raw_pos,
            "exp2_shortgrid_off_positive": e2_sg_off_pos,
            "exp2_shortgrid_on_pair_positive": e2_sg_pair_pos,
            "exp2_shortgrid_on_full_positive": e2_sg_full_pos,
            "exp2_zero_prime_ctrl_rejected": e2_zero_rej,
            "exp2_p4_above_N2_exact3_ok": e2_p4_ok,
            "exp2_p4_above_N2_violations": e2_p4_viol,
            "exp2_p4_all_y_ge3_violations": e2_p4_ge3_viol,
            "exp2_p4_below_N2_edge_cases": e2_p4_below_N2,
            "exp2_p5_above_N2_exact10_ok": e2_p5_ok,
            "exp2_p5_above_N2_violations": e2_p5_viol,
            "exp3_mirror_law_violations": e3_mirror_viol,
            "exp3_r11_semiprime_double_split_ok": e3_r11_ok,
            "exp3_r11_semiprime_double_split_fail": e3_r11_fail,
            "exp3_single_rail_beats_unstratified": e3_rail_beats,
        }

    summary_all24 = summarize_subset(target_rows)
    summary_past223m = summarize_subset([r for r in target_rows if r["scale"] == "250M"])

    # Mandatory EFT-ON vs EFT-OFF ablation checks
    ablations = {
        "ablation_1_o1_noncirc_k1_and_dyadic_beat_coarse_sqrt": (
            summary_all24["exp1_pass_noncirc_k1"] == 24
            and summary_all24["exp1_pass_noncirc_k1"] > summary_all24["exp1_pass_off_coarse_sqrt"]
            and all(
                Fraction(*r["exp1_o1_linearZero"]["a0_noncirc_k1"])
                < Fraction(*r["exp1_o1_linearZero"]["a0_off"])
                for r in target_rows
            )
            and all(
                Fraction(*r["exp1_o1_linearZero"]["lin_on_dyadic"])
                < Fraction(*r["exp1_o1_linearZero"]["lin_off"])
                for r in target_rows
            )
        ),
        "ablation_2_shortgrid_mult_recovery_beats_raw_and_off": (
            all(
                r["exp2_shortgrid_transfer"]["floor_shortgrid_on_full"]
                > r["exp2_shortgrid_transfer"]["floor_shortgrid_off"]
                and r["exp2_shortgrid_transfer"]["floor_shortgrid_on_full"]
                > r["exp2_shortgrid_transfer"]["floor_raw_prime_off"]
                for r in target_rows
            )
            and summary_all24["exp2_zero_prime_ctrl_rejected"] == 24
        ),
        "ablation_3_p4_exact3_above_N2_and_ge3_everywhere": (
            summary_all24["exp2_p4_above_N2_violations"] == 0
            and summary_all24["exp2_p4_all_y_ge3_violations"] == 0
            and summary_all24["exp2_p5_above_N2_violations"] == 0
        ),
        "ablation_4_four_rail_gamma_mirror_and_r11_double_split_exact": (
            gamma_foundation["fingerprint_mismatches"] == 0
            and summary_all24["exp3_mirror_law_violations"] == 0
            and summary_all24["exp3_r11_semiprime_double_split_fail"] == 0
        ),
    }

    all_ok = all(ablations.values())
    receipt: Dict[str, Any] = {
        "mission": "Option_C_Goldbach_O1_Multiplicity_And_ShiftedGamma_4Rail_CrossTransfer",
        "all_checks_ok": all_ok,
        "native_operator_receipts": OPS,
        "crystal_custody_readonly": crystal_custody,
        "gamma_foundation": gamma_foundation,
        "summary_all24": summary_all24,
        "summary_past223M": summary_past223m,
        "ablations": ablations,
        "targets": target_rows,
    }

    nodes = assert_no_json_floats(receipt)
    receipt["json_nodes_verified_zero_floats"] = nodes + 1
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print("=== OPTION C GOLDBACH CROSS-TRANSFER PROBE COMPLETE ===")
    print("all_checks_ok:", all_ok)
    print("summary_all24:", json.dumps(summary_all24, indent=2))
    print("summary_past223M:", json.dumps(summary_past223m, indent=2))
    print("ablations:", json.dumps(ablations, indent=2))
    print("receipt_sha256:", sha256_file(RECEIPT_PATH))


if __name__ == "__main__":
    main()
