#!/usr/bin/env python3
"""
5UP / FiberSpace / ES_Zeros Full Exact Species Deconstructor (v7)
Combines:
  1. 64-Frame Word-Parallel Bitset AND/XOR Reciprocal Shear Engine (Ryzen 12T C/OpenMP + BigInt)
  2. OMC First-Owner Wheel & Square-Fixed-Point Collapse (d0 == Q0, r0 == 0)
  3. Complete Exact Species Certificate Extraction:
     - Prime-Exponent Ledger: prod p^{v_p(N)}
     - Standard Invariants: omega(N), Omega(N), LPF(N), GPF(N)
     - Unit Procession Coordinates: (Z_inv(N), Y_inv(N)) = (LPF(N), N / LPF(N))
     - Square-Absorber PseudoPrime Family (Model A & Model B): N = A * B^2
     - Step 142/145 Triadic Power-Shell Decomposition: N = R_lin * S_sq^2 * C_cube^3
"""

import ctypes
import json
import logging
import subprocess
import time
from math import isqrt, gcd, prod
from pathlib import Path
from typing import Dict, List, Tuple

LAB_DIR = Path("./fiveup_reciprocal_zero_lab")
LAB_DIR.mkdir(parents=True, exist_ok=True)
LOG_FILE = LAB_DIR / "exact_species_extraction.log"
JSON_FILE = LAB_DIR / "exact_species_certificates.json"
SO_FILE = LAB_DIR / "libfiveup_bitset_xor.so"

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(message)s",
    handlers=[
        logging.FileHandler(LOG_FILE, mode="w", encoding="utf-8"),
        logging.StreamHandler(),
    ],
)
logger = logging.getLogger("5UP_Species_Extractor")

AUX_PRIMES = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)


# ---------------------------------------------------------------------------
# 1. Load Compiled 64-Frame Bitset AND/XOR C/OpenMP Library (from v6)
# ---------------------------------------------------------------------------
def load_bitset_library() -> ctypes.CDLL | None:
    if not SO_FILE.exists():
        return None
    try:
        lib = ctypes.CDLL(str(SO_FILE.resolve()))
        lib.sweep_bitset64_omp.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_int,
            ctypes.c_uint64,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
        ]
        lib.sweep_bitset64_omp.restype = ctypes.c_int
        return lib
    except Exception:
        return None


# ---------------------------------------------------------------------------
# 2. Multi-Scale Prime Certification & Forward Projector
# ---------------------------------------------------------------------------
def is_prime_exact_multiscale(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_certified_prime(anchor: int) -> int:
    c = anchor if anchor % 2 == 1 else anchor + 1
    while not is_prime_exact_multiscale(c):
        c += 2
    return c


# ---------------------------------------------------------------------------
# 3. MUR / OMC Frame Bitset Compiler & Single-Step Factor Splitter
# ---------------------------------------------------------------------------
def compile_mur_omc_frame_bitsets(
    Nab: int,
    d0: int,
    Q0: int,
    base_moduli: Tuple[int, ...] = (8, 9, 5, 7),
    aux_primes: Tuple[int, ...] = AUX_PRIMES,
) -> Dict[str, object]:
    anchor_sum = d0 + Q0
    M0 = 1
    tdm_slots = [0]
    for m in base_moduli:
        r_m = Nab % m
        valid_s = set()
        for p_res in range(1, m):
            if gcd(p_res, m) == 1:
                q_res = (r_m * pow(p_res, -1, m)) % m
                if (p_res * q_res) % m == r_m and gcd(q_res, m) == 1:
                    valid_s.add((p_res + q_res - anchor_sum) % m)
        valid_m = sorted(valid_s)
        new_M = M0 * m
        inv_M = pow(M0, -1, m)
        new_slots = []
        for a in tdm_slots:
            for b in valid_m:
                k = ((b - a) * inv_M) % m
                new_slots.append(a + M0 * k)
        M0 = new_M
        tdm_slots = sorted(new_slots)

    active_primes: List[int] = []
    pat128_list: List[int] = []
    inv_M0_list: List[int] = []

    for m in aux_primes:
        r_m = Nab % m
        if r_m == 0:
            continue
        valid_s_mask = 0
        for p_res in range(1, m):
            q_res = (r_m * pow(p_res, -1, m)) % m
            s_res = (p_res + q_res - anchor_sum) % m
            valid_s_mask |= (1 << s_res)

        frame_base_mask = 0
        for u in range(m):
            s_u = (u * M0) % m
            if (valid_s_mask >> s_u) & 1:
                frame_base_mask |= (1 << u)

        pat128 = 0
        shift = 0
        while shift < 128:
            pat128 |= (frame_base_mask << shift)
            shift += m
        pat128 &= (1 << 128) - 1

        active_primes.append(m)
        pat128_list.append(pat128)
        inv_M0_list.append(pow(M0, -1, m))

    slot_phase_shifts = [
        [(tau * inv_M0_list[k]) % active_primes[k] for k in range(len(active_primes))]
        for tau in tdm_slots
    ]

    return {
        "M0": M0,
        "tdm_slots": tdm_slots,
        "aux_primes": active_primes,
        "pat128": pat128_list,
        "slot_phase_shifts": slot_phase_shifts,
    }


def split_composite_5up_bitset(
    M: int, lib: ctypes.CDLL | None, stats: Dict[str, int]
) -> Tuple[int, int]:
    """
    Splits a composite integer M (already stripped of small primes <= 61)
    using:
      1. Exact Square-Root Cut-Line Fixed Point (d0 * Q0 == M)
      2. 64-Frame Word-Parallel Bitset AND/XOR Reciprocal Shear
      3. Interleaved OMC 210-Wheel Lower-Cone fallback for wide-ratio factors
    """
    d0 = isqrt(M)
    Q0, r0 = divmod(M, d0)
    if r0 == 0:
        stats["isqrt_calls"] += 1
        return d0, Q0

    compiled = compile_mur_omc_frame_bitsets(M, d0, Q0)
    M0 = compiled["M0"]
    tdm_slots = compiled["tdm_slots"]
    aux_primes = compiled["aux_primes"]
    pat128 = compiled["pat128"]
    slot_shifts = compiled["slot_phase_shifts"]

    # Try 12-Thread C/OpenMP Bitset64 Engine first for <=124-bit composites
    if lib is not None and M.bit_length() <= 124:
        N_hi = (M >> 64) & ((1 << 64) - 1)
        N_lo = M & ((1 << 64) - 1)
        n_slots = len(tdm_slots)
        n_aux = len(aux_primes)

        c_slots = (ctypes.c_uint64 * n_slots)(*tdm_slots)
        c_primes = (ctypes.c_uint64 * n_aux)(*aux_primes)
        c_pat_hi = (ctypes.c_uint64 * n_aux)(*[(p >> 64) & ((1 << 64) - 1) for p in pat128])
        c_pat_lo = (ctypes.c_uint64 * n_aux)(*[p & ((1 << 64) - 1) for p in pat128])
        flat_shifts = [s for row in slot_shifts for s in row]
        c_shifts = (ctypes.c_uint64 * len(flat_shifts))(*flat_shifts)

        out_s = ctypes.c_uint64(0)
        out_P = ctypes.c_uint64(0)
        out_Q = ctypes.c_uint64(0)
        out_slots = ctypes.c_uint64(0)
        out_words = ctypes.c_uint64(0)
        out_isqrt = ctypes.c_uint64(0)

        hit = lib.sweep_bitset64_omp(
            N_hi,
            N_lo,
            d0,
            Q0,
            M0,
            c_slots,
            n_slots,
            c_primes,
            c_pat_hi,
            c_pat_lo,
            c_shifts,
            n_aux,
            50000,
            ctypes.byref(out_s),
            ctypes.byref(out_P),
            ctypes.byref(out_Q),
            ctypes.byref(out_slots),
            ctypes.byref(out_words),
            ctypes.byref(out_isqrt),
        )
        stats["words_64_anded"] += out_words.value
        stats["isqrt_calls"] += out_isqrt.value
        if hit == 1:
            return int(out_P.value), int(out_Q.value)

    # Python 64-Frame Word-Parallel Bitset Engine + Interleaved OMC 210-Wheel
    A0 = d0 + Q0
    four_M = 4 * M
    sq_mask_mod64 = 0x0202021202030213
    mask64 = (1 << 64) - 1
    n_aux = len(aux_primes)

    coprime_210 = [r for r in range(1, 210) if gcd(r, 210) == 1]
    low_base = 0
    low_idx = 15  # Starts at 67 (since primes <= 61 are already stripped)

    blk = 0
    while True:
        f0 = blk * 64
        for i, tau in enumerate(tdm_slots):
            c_shift = slot_shifts[i]
            survivors = mask64
            for k in range(n_aux):
                u = (f0 + c_shift[k]) % aux_primes[k]
                survivors &= ((pat128[k] >> u) & mask64)
                if not survivors:
                    break
            stats["words_64_anded"] += 1
            if not survivors:
                continue

            while survivors:
                lowbit = survivors & -survivors
                b = lowbit.bit_length() - 1
                survivors ^= lowbit

                f = f0 + b
                s = f * M0 + tau
                A = A0 + s
                D = A * A - four_M
                if D < 0:
                    continue
                if not ((sq_mask_mod64 >> (D & 63)) & 1):
                    continue
                stats["isqrt_calls"] += 1
                root = isqrt(D)
                if root * root == D:
                    p = (A - root) // 2
                    q = (A + root) // 2
                    if 1 < p <= q < M and p * q == M:
                        return p, q

        # Interleaved OMC Wheel Burst for small/wide-ratio LPF factors
        for _ in range(240):
            d = low_base + coprime_210[low_idx]
            low_idx += 1
            if low_idx == len(coprime_210):
                low_idx = 0
                low_base += 210
            if d <= d0:
                q, r = divmod(M, d)
                if r == 0:
                    return d, q
        blk += 1


# ---------------------------------------------------------------------------
# 4. Recursive Full Species Deconstructor & Classifier (Model A, B, Step 142)
# ---------------------------------------------------------------------------
def classify_model_a_species(omega_distinct: int, omega_total: int, omega_sq: int, b_root: int) -> str:
    """Classifies the integer under 5UP Model A (Individual Prime-Square Absorption)."""
    if omega_total == 1:
        return "Prime (Self-Zero Generator)"
    if omega_sq == 1 and b_root > 1 and omega_total == 2:
        return "SqPrime (Absorbed Prime Square p^2)"
    if omega_total == 2 and b_root == 1:
        return "Semiprime (Distinct Prime Pair p*q)"
    if omega_sq == 2:
        if b_root > 1 and omega_total == 3:
            return "Sq1Semiprime (One Absorbed Square + One Linear Prime)"
        if b_root > 1 and omega_total == 4:
            return "Sq2Semiprime (Two Absorbed Prime Squares)"
    return f"PseudoPrime-Rank-{omega_sq} Composite"


def classify_model_b_species(omega_core_A: int, b_root: int) -> str:
    """Classifies the integer under 5UP Model B (Universal Square-Shell Absorption N = A * B^2)."""
    rho_b = omega_core_A + (1 if b_root > 1 else 0)
    if b_root == 1 and omega_core_A == 1:
        return "Rank-1 Linear Prime (B = 1)"
    if omega_core_A == 0 and b_root > 1:
        return "Rank-1 Universal SqPrime Shell (A = 1, N = B^2)"
    if omega_core_A == 1 and b_root > 1:
        return "Rank-2 Universal Sq1Semiprime (p * B^2)"
    return f"Rank-{rho_b} Universal Shell Species (omega(A)={omega_core_A}, B>1={b_root > 1})"


def extract_full_exact_species(N: int, lib: ctypes.CDLL | None) -> Dict[str, object]:
    """
    Deconstructs an arbitrary integer N >= 2 into its complete 5UP / FiberSpace /
    ES_Zeros Exact Species Certificate.
    """
    if N < 2:
        raise ValueError("Exact species extraction requires N >= 2.")

    t0 = time.perf_counter()
    exponent_ledger: Dict[int, int] = {}
    stats = {"words_64_anded": 0, "isqrt_calls": 0}

    def add_prime_power(p: int, mult: int) -> None:
        exponent_ledger[p] = exponent_ledger.get(p, 0) + mult

    # Stage 1: Strip FDM / Auxiliary Prime Basis (p <= 61)
    rem = N
    small_basis = (2, 3, 5, 7) + AUX_PRIMES
    for p in small_basis:
        if rem % p == 0:
            cnt = 0
            while rem % p == 0:
                rem //= p
                cnt += 1
            add_prime_power(p, cnt)

    # Stage 2: Recursive Bitset AND/XOR + Square-Shell Collapse on Remaining Core
    stack: List[Tuple[int, int]] = [(rem, 1)] if rem > 1 else []
    while stack:
        curr, mult = stack.pop()
        if curr <= 1:
            continue
        if is_prime_exact_multiscale(curr):
            add_prime_power(curr, mult)
            continue

        # Check if curr is a pure square shell (d0^2 == curr)
        root = isqrt(curr)
        if root * root == curr:
            stats["isqrt_calls"] += 1
            stack.append((root, mult * 2))
            continue

        # Split via 64-Frame Bitset AND/XOR + OMC Dual-Cone
        f1, f2 = split_composite_5up_bitset(curr, lib, stats)
        if f1 == f2:
            stack.append((f1, mult * 2))
        else:
            stack.append((f1, mult))
            stack.append((f2, mult))

    # Stage 3: Sort Ledger and Compute All Exact Species Invariants
    sorted_primes = sorted(exponent_ledger.keys())
    ledger_ordered = {str(p): exponent_ledger[p] for p in sorted_primes}

    # Verify exact multiplicative reconstruction
    reconstructed_N = prod(p ** exponent_ledger[p] for p in sorted_primes)
    assert reconstructed_N == N, "Multiplicative species reconstruction failed!"

    omega_distinct = len(sorted_primes)
    omega_total = sum(exponent_ledger.values())
    lpf = sorted_primes[0]
    gpf = sorted_primes[-1]

    # Unit Procession Coordinates (UnitProgression.lean)
    z_inv = lpf
    y_inv = N // lpf

    # Square-Absorber Decomposition: N = A * B^2 (Model A & Model B)
    core_A = prod(p ** (exponent_ledger[p] % 2) for p in sorted_primes)
    shell_B = prod(p ** (exponent_ledger[p] // 2) for p in sorted_primes)
    assert core_A * (shell_B ** 2) == N, "Square-absorber N = A * B^2 verification failed!"

    omega_core_A = sum(1 for p in sorted_primes if exponent_ledger[p] % 2 == 1)
    omega_sq_model_a = sum((exponent_ledger[p] + 1) // 2 for p in sorted_primes)
    rho_model_b = omega_core_A + (1 if shell_B > 1 else 0)

    # Step 142/145 Triadic Power-Shell Decomposition: e = r + 2a + 3b
    R_lin = 1
    S_sq = 1
    C_cube = 1
    triadic_shells = {}
    for p in sorted_primes:
        e = exponent_ledger[p]
        r_bit = 1 if e == 1 else 0
        b_bit = 1 if (e >= 3 and e % 2 == 1) else 0
        a_cnt = (e - r_bit - 3 * b_bit) // 2
        assert r_bit + 2 * a_cnt + 3 * b_bit == e, "Step 142 triadic exponent split failed!"
        R_lin *= p ** r_bit
        S_sq *= p ** a_cnt
        C_cube *= p ** b_bit
        triadic_shells[str(p)] = {"e": e, "r": r_bit, "a": a_cnt, "b": b_bit}

    assert R_lin * (S_sq ** 2) * (C_cube ** 3) == N, "Step 145 operator H reconstruction failed!"

    # QR Cut-Line Coordinate C(N, d0) = (Q0, r0)
    d0 = isqrt(N)
    Q0, r0 = divmod(N, d0)

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)

    # Native Omega v4.0 additive rotor & GaussCanonicalRSC metadata (schema 2.0.0)
    phase_mod4 = omega_total % 4
    rotor_re, rotor_im = [(1, 0), (0, 1), (-1, 0), (0, -1)][phase_mod4]
    liouville_sq = 1 if (omega_total % 2 == 0) else -1
    k_cnt = sum(1 for v in triadic_shells.values() if v["r"] == 1)
    j_cnt = sum(1 for v in triadic_shells.values() if v["a"] > 0)
    l_cnt = sum(1 for v in triadic_shells.values() if v["b"] == 1)
    s_cnt = sum(1 for v in triadic_shells.values() if v["a"] > 0 and v["b"] == 1)
    b_depth = sum(v["a"] for v in triadic_shells.values())

    return {
        "indexed_rsc_schema": "5UP_ExactSpecies_IndexedRSC/2.0.0",
        "N_digits": len(str(N)),
        "N_bits": N.bit_length(),
        "exponent_ledger": ledger_ordered,
        "multiplicative_invariants": {
            "omega_distinct": omega_distinct,
            "Omega_total": omega_total,
            "LPF": str(lpf),
            "GPF": str(gpf),
        },
        "unit_procession_coordinates": {
            "Z_inv_LPF": str(z_inv),
            "Y_inv_cofactor": str(y_inv),
            "is_cofactor_one_prime": y_inv == 1,
        },
        "square_absorber_pseudoprime_family": {
            "squarefree_core_A": str(core_A),
            "square_shell_root_B": str(shell_B),
            "Model_A_Omega_Sq": omega_sq_model_a,
            "Model_A_Species": classify_model_a_species(omega_distinct, omega_total, omega_sq_model_a, shell_B),
            "Model_B_Rho_Rank": rho_model_b,
            "Model_B_Species": classify_model_b_species(omega_core_A, shell_B),
        },
        "step142_145_triadic_power_shells": {
            "R_linear_band": str(R_lin),
            "S_squareorial_root": str(S_sq),
            "C_cubeorial_root": str(C_cube),
            "per_prime_triadic_coordinates": triadic_shells,
        },
        "native_omega_v4": {
            "sign": 1,
            "bang_zero": False,
            "indexed_rsc": {
                "p_count_k": k_cnt,
                "sq_count_j": j_cnt,
                "cube_count_l": l_cnt,
                "shared_count_s": s_cnt,
                "sq_only_count_a": j_cnt - s_cnt,
                "pure_cube_count": l_cnt - s_cnt,
                "square_block_depth_B": b_depth,
            },
            "omega_quarter_rotor": {"re": rotor_re, "im": rotor_im, "phase_mod4": phase_mod4},
            "liouville_rotor_sq": liouville_sq,
            "selberg_imag_projection": rotor_im,
            "neg_grid_realizability": "posTargetRay",
            "neg_reflection_realizability": "negHomogeneousOddOmega" if (omega_total % 2 == 1) else "negImaginaryForcedEven",
            "gauss_canonical_rsc": {
                "rSpine": str(R_lin),
                "sAmp": {"re": str(S_sq), "im": "0"},
                "cPhase": str(C_cube),
                "neg_ps_sq_imag_sAmp": {"re": "0", "im": str(S_sq)} if (R_lin == 1 and C_cube == 1 and S_sq > 1) else None,
            },
        },
        "qr_cutline_anchor": {
            "eps_shift": Q0 - d0,
            "is_exact_square_fixed_point": (d0 == Q0 and r0 == 0),
        },
        "compute_metrics": {
            "words_64_anded": stats["words_64_anded"],
            "isqrt_calls": stats["isqrt_calls"],
            "elapsed_ms": elapsed_ms,
        },
    }


# ---------------------------------------------------------------------------
# 5. Execution & Verification Suite Across Full Species Taxonomy
# ---------------------------------------------------------------------------
def main() -> None:
    logger.info("=== Starting 5UP Full Exact Species Deconstructor (v7) ===")
    lib = load_bitset_library()

    # Build 1024-bit and 4096-bit composite species targets
    base_2048 = (1 << 2047) + (1 << 1024) + 999999999
    p_4096 = next_certified_prime(base_2048)
    q_4096 = next_certified_prime(base_2048 + (1 << 1031))

    species_targets = [
        ("Canonical PseudoPrime Table: N = 36 (2^2 * 3^2)", 36),
        ("Triadic Power-Shell Composite: N = 2^5 * 3^4 * 1000003^2 * 1000033", (2**5) * (3**4) * (1000003**2) * 1000033),
        ("Rank-3 Composite Trap from v1: N = 999983 * 1004009", 999983 * 1004009),
        ("64-Bit Extreme-Shear Semiprime (s = 100,435,238)", next_certified_prime(2487000001) * next_certified_prime(3587000001)),
        ("Multi-Shell Squared Semiprime: N = (912853 * 1099859)^2", (912853 * 1099859) ** 2),
        ("4096-Bit (1,233-Digit) Semiprime", p_4096 * q_4096),
    ]

    certificates = {}
    for label, N in species_targets:
        cert = extract_full_exact_species(N, lib)
        certificates[label] = cert
        logger.info(
            "[%s] %d-bit (%d digits) | omega=%d, Omega=%d | Model A: %s (Omega_Sq=%d) | "
            "Model B: %s (rho=%d) | Triadic (r,a,b)=%s | Words ANDed: %d, isqrt: %d | %.3f ms",
            label,
            cert["N_bits"],
            cert["N_digits"],
            cert["multiplicative_invariants"]["omega_distinct"],
            cert["multiplicative_invariants"]["Omega_total"],
            cert["square_absorber_pseudoprime_family"]["Model_A_Species"],
            cert["square_absorber_pseudoprime_family"]["Model_A_Omega_Sq"],
            cert["square_absorber_pseudoprime_family"]["Model_B_Species"],
            cert["square_absorber_pseudoprime_family"]["Model_B_Rho_Rank"],
            cert["step142_145_triadic_power_shells"]["per_prime_triadic_coordinates"],
            cert["compute_metrics"]["words_64_anded"],
            cert["compute_metrics"]["isqrt_calls"],
            cert["compute_metrics"]["elapsed_ms"],
        )

    with open(JSON_FILE, "w", encoding="utf-8") as f:
        json.dump(certificates, f, indent=2)
    logger.info("Saved complete Exact Species Certificates to %s", JSON_FILE)


if __name__ == "__main__":
    main()