#!/usr/bin/env python3
"""
5UP / FiberSpace / ES_Zeros Unified 4096-Bit Exact Species & Random Resolver (v9)
Unifies:
  1. Primorial Lighthouse Batch-GCD (all 22,044 primes <= 250,000 in 1 GCD)
  2. Exact Square-Shell Fixed-Point Collapse (d0 == Q0, r0 == 0)
  3. 4096-Bit Multi-Ray sqrt(k*N) 64-Frame Word-Parallel Bitset AND/XOR Engine
  4. 12-Thread Ryzen C/OpenMP Multi-Ray Cut-Line Kernel for <= 64-bit cofactors
  5. Horizon-Bounded Square-Residual Geodesic + Certified Bounded Projection
     for arbitrary cryptographic random 4096-bit integers.
"""

import ctypes
import json
import logging
import secrets
import time
from math import isqrt, gcd, prod
from pathlib import Path
from typing import Dict, List, Tuple

LAB_DIR = Path("./fiveup_reciprocal_zero_lab")
LAB_DIR.mkdir(parents=True, exist_ok=True)
LOG_FILE = LAB_DIR / "unified_4096_species.log"
JSON_FILE = LAB_DIR / "unified_4096_certificates.json"
SO_MULTIRAY = LAB_DIR / "libfiveup_multiray_random.so"

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(message)s",
    handlers=[
        logging.FileHandler(LOG_FILE, mode="w", encoding="utf-8"),
        logging.StreamHandler(),
    ],
)
logger = logging.getLogger("5UP_4096_Unified_Lab")

AUX_PRIMES = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)


# ---------------------------------------------------------------------------
# 1. Load 12-Thread Ryzen Multi-Ray Library & Build 250K Primorial Anchor
# ---------------------------------------------------------------------------
def load_multiray_lib() -> ctypes.CDLL | None:
    if not SO_MULTIRAY.exists():
        return None
    try:
        lib = ctypes.CDLL(str(SO_MULTIRAY.resolve()))
        lib.resolve_random_u64_multiray_omp.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_double,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
        ]
        lib.resolve_random_u64_multiray_omp.restype = ctypes.c_int
        return lib
    except Exception:
        return None


def build_primorial_anchor(limit: int = 250000) -> Tuple[List[int], int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    primes = [i for i, v in enumerate(sieve) if v]
    return primes, prod(primes)


logger.info("Building Primorial Lighthouse Anchor up to B = 250,000...")
PRIMES_250K, PRIMORIAL_250K = build_primorial_anchor(250000)


def is_prime_multiscale(n: int) -> bool:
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
    while not is_prime_multiscale(c):
        c += 2
    return c


# ---------------------------------------------------------------------------
# 2. 4096-Bit Multi-Ray 64-Frame Bitset AND/XOR Reciprocal Shear Engine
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
        if not valid_m:
            return {"M0": 0, "tdm_slots": [], "aux_primes": [], "pat128": [], "slot_phase_shifts": []}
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
        [(tau * inv_M0_list[idx]) % active_primes[idx] for idx in range(len(active_primes))]
        for tau in tdm_slots
    ]

    return {
        "M0": M0,
        "tdm_slots": tdm_slots,
        "aux_primes": active_primes,
        "pat128": pat128_list,
        "slot_phase_shifts": slot_phase_shifts,
    }


def try_multiray_bitset64_bigint(
    N: int,
    candidate_rays: List[int],
    blocks_per_ray: int,
    stats: Dict[str, int],
) -> Tuple[int, int, str] | None:
    """
    Sweeps candidate rational rays k in candidate_rays on arbitrary-precision
    integers (up to 4096-bit+) using 64-Frame Bitset AND/XOR pruning.
    """
    sq_mask_mod64 = 0x0202021202030213
    mask64 = (1 << 64) - 1

    for k in candidate_rays:
        Nk = k * N
        dk = isqrt(Nk)
        Qk, rk = divmod(Nk, dk)
        if rk == 0:
            g = gcd(dk, N)
            if 1 < g < N:
                return min(g, N // g), max(g, N // g), f"Cutline_Exact(k={k}, s=0)"

        # Quick direct cut-line neighborhood check (s in 0..15) before full CRT compile
        A_min = isqrt(4 * Nk)
        if A_min * A_min < 4 * Nk:
            A_min += 1
        for s_quick in range(16):
            A = A_min + s_quick
            D = A * A - 4 * Nk
            if not ((sq_mask_mod64 >> (D & 63)) & 1):
                continue
            stats["isqrt_calls"] += 1
            root = isqrt(D)
            if root * root == D:
                g = gcd((A - root) // 2 if (A - root) % 2 == 0 else A - root, N)
                if 1 < g < N:
                    return min(g, N // g), max(g, N // g), f"MultiRay_Cutline_Direct(k={k}, s={s_quick})"

        # Full 64-Frame Bitset AND/XOR sweep for odd coprime rays
        if gcd(k, 2520) != 1:
            continue
        compiled = compile_mur_omc_frame_bitsets(Nk, dk, Qk)
        M0 = compiled["M0"]
        tdm_slots = compiled["tdm_slots"]
        if not tdm_slots:
            continue
        aux_primes = compiled["aux_primes"]
        pat128 = compiled["pat128"]
        slot_shifts = compiled["slot_phase_shifts"]
        n_aux = len(aux_primes)
        A0 = dk + Qk
        four_Nk = 4 * Nk

        for blk in range(blocks_per_ray):
            f0 = blk * 64
            for i, tau in enumerate(tdm_slots):
                c_shift = slot_shifts[i]
                survivors = mask64
                for idx in range(n_aux):
                    u = (f0 + c_shift[idx]) % aux_primes[idx]
                    survivors &= ((pat128[idx] >> u) & mask64)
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
                    D = A * A - four_Nk
                    if D < 0:
                        continue
                    if not ((sq_mask_mod64 >> (D & 63)) & 1):
                        continue
                    stats["isqrt_calls"] += 1
                    root = isqrt(D)
                    if root * root == D:
                        P_scaled = (A - root) // 2
                        g = gcd(P_scaled, N)
                        if 1 < g < N:
                            return min(g, N // g), max(g, N // g), f"Bitset64_AND_XOR(k={k}, s={s})"
    return None


# ---------------------------------------------------------------------------
# 3. Bounded Square-Residual Geodesic Walker (Never Hangs on 4096-Bit Cores)
# ---------------------------------------------------------------------------
def bounded_square_residual_geodesic(
    N: int, max_steps: int = 16384
) -> Tuple[int, int, int] | None:
    """
    Walks r_N(x^2 + c) up to max_steps. Returns (p, q, steps) if a factor
    owner is struck within the horizon, or None if N is a rough core beyond the horizon.
    """
    steps = 0
    y = 2
    c = 1
    r = 1
    q = 1
    g = 1
    m = 128
    while g == 1 and steps < max_steps:
        x = y
        for _ in range(r):
            y = (y * y + c) % N
        k = 0
        while k < r and g == 1 and steps < max_steps:
            ys = y
            lim = min(m, r - k)
            for _ in range(lim):
                y = (y * y + c) % N
                q = (q * abs(x - y)) % N
                steps += 1
            g = gcd(q, N)
            k += m
        r <<= 1
    if g == N:
        while steps < max_steps + 2048:
            ys = (ys * ys + c) % N
            g = gcd(abs(x - ys), N)
            steps += 1
            if g > 1:
                break
    if 1 < g < N:
        return min(g, N // g), max(g, N // g), steps
    return None


# ---------------------------------------------------------------------------
# 4. Unified Multi-Scale & 4096-Bit Exact Species Resolver
# ---------------------------------------------------------------------------
def resolve_unified_species_4096(
    N: int,
    lib: ctypes.CDLL | None,
    max_geodesic_steps: int = 8192,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    ledger: Dict[int, int] = {}
    unresolved_rough_cores: List[str] = []
    trace: List[str] = []
    stats = {"words_64_anded": 0, "isqrt_calls": 0, "multiray_c_rays": 0}

    def add_prime(p: int, mult: int) -> None:
        ledger[p] = ledger.get(p, 0) + mult

    rem = N

    # Stage 1: Primorial Lighthouse Batch-GCD (All 22,044 primes <= 250,000)
    while True:
        g = gcd(rem, PRIMORIAL_250K)
        if g == 1:
            break
        for p in PRIMES_250K:
            if g % p == 0:
                cnt = 0
                while rem % p == 0:
                    rem //= p
                    cnt += 1
                add_prime(p, cnt)
                trace.append(f"Primorial_250K_GCD(p={p}^{cnt})")
                g //= p
                if g == 1:
                    break

    # Candidate rational rays for BigInt Multi-Ray Bitset64 fan (k=1 + Fibonacci/Burau + odd rays)
    rational_ray_fan = [1, 2, 3, 5, 7, 8, 11, 13, 17, 19, 21, 23, 29, 31, 34, 55, 89, 91, 144]

    stack: List[Tuple[int, int]] = [(rem, 1)] if rem > 1 else []
    while stack:
        curr, mult = stack.pop()
        if curr <= 1:
            continue
        if is_prime_multiscale(curr):
            add_prime(curr, mult)
            trace.append(f"Certified_Prime({curr.bit_length()}b)")
            continue

        # Stage 2: Exact Square-Shell Fixed-Point Check (d0 == Q0, r0 == 0)
        root = isqrt(curr)
        stats["isqrt_calls"] += 1
        if root * root == curr:
            trace.append(f"Square_Shell_Collapse({root.bit_length()}b^2)")
            stack.append((root, mult * 2))
            continue

        # Stage 3: 12-Thread Ryzen C/OpenMP Multi-Ray Engine for <= 64-bit cores
        if lib is not None and curr.bit_length() <= 64:
            cbrt_c = int(round(curr ** (1.0 / 3.0))) + 2
            sixth_c = float(curr ** (1.0 / 6.0))
            out_p = ctypes.c_uint64(0)
            out_q = ctypes.c_uint64(0)
            out_k = ctypes.c_uint64(0)
            out_s = ctypes.c_uint64(0)
            out_rays = ctypes.c_uint64(0)
            hit = lib.resolve_random_u64_multiray_omp(
                curr, cbrt_c, sixth_c,
                ctypes.byref(out_p), ctypes.byref(out_q),
                ctypes.byref(out_k), ctypes.byref(out_s), ctypes.byref(out_rays),
            )
            stats["multiray_c_rays"] += out_rays.value
            if hit == 1 and 1 < out_p.value < curr:
                trace.append(f"Ryzen_C_MultiRay(k={out_k.value}, s={out_s.value})")
                stack.append((int(out_p.value), mult))
                stack.append((int(out_q.value), mult))
                continue

        # Stage 4: 4096-Bit Multi-Ray 64-Frame Bitset AND/XOR Engine
        bitset_hit = try_multiray_bitset64_bigint(curr, rational_ray_fan, blocks_per_ray=4, stats=stats)
        if bitset_hit is not None:
            f1, f2, mode_str = bitset_hit
            trace.append(mode_str)
            stack.append((f1, mult))
            stack.append((f2, mult))
            continue

        # Stage 5: Horizon-Bounded Square-Residual Geodesic
        geo_hit = bounded_square_residual_geodesic(curr, max_steps=max_geodesic_steps)
        if geo_hit is not None:
            f1, f2, g_steps = geo_hit
            trace.append(f"Square_Residual_Geodesic(steps={g_steps})")
            stack.append((f1, mult))
            stack.append((f2, mult))
            continue

        # Stage 6: Certified Bounded Projection for Unstructured Rough Composite Core
        unresolved_rough_cores.append(f"{curr} (bits={curr.bit_length()}, mult={mult})")
        trace.append(f"Bounded_Horizon_Rough_Composite_Core({curr.bit_length()}b)")

    # Synthesize Exact Species Invariants on Resolved Part
    sorted_p = sorted(ledger.keys())
    resolved_prod = prod(p ** ledger[p] for p in sorted_p) if sorted_p else 1

    core_A = prod(p ** (ledger[p] % 2) for p in sorted_p) if sorted_p else 1
    shell_B = prod(p ** (ledger[p] // 2) for p in sorted_p) if sorted_p else 1
    omega_core_A = sum(1 for p in sorted_p if ledger[p] % 2 == 1)
    omega_sq_a = sum((ledger[p] + 1) // 2 for p in sorted_p)
    rho_b = omega_core_A + (1 if shell_B > 1 else 0)

    triadic = {}
    for p in sorted_p:
        e = ledger[p]
        r_bit = 1 if e == 1 else 0
        b_bit = 1 if (e >= 3 and e % 2 == 1) else 0
        a_cnt = (e - r_bit - 3 * b_bit) // 2
        triadic[str(p) if p.bit_length() <= 128 else f"<{p.bit_length()}b_prime>"] = {
            "e": e, "r": r_bit, "a": a_cnt, "b": b_bit
        }

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)

    # Native Omega v4.0 additive rotor metadata with strict Trap-18 Partial BigInt Rotor Guard
    fully_resolved = len(unresolved_rough_cores) == 0
    omega_res = sum(ledger.values())
    prefix_phase = omega_res % 4
    pref_re, pref_im = [(1, 0), (0, 1), (-1, 0), (0, -1)][prefix_phase]
    native_v4_block = {
        "status": "certified" if fully_resolved else "partialUnresolved",
        "prefix_omega_quarter_rotor": {"re": pref_re, "im": pref_im, "phase_mod4": prefix_phase},
        "omega_quarter_rotor": {"re": pref_re, "im": pref_im, "phase_mod4": prefix_phase} if fully_resolved else None,
        "liouville_rotor_sq": (1 if (omega_res % 2 == 0) else -1) if fully_resolved else None,
        "selberg_imag_projection": pref_im if fully_resolved else None,
    }

    return {
        "indexed_rsc_schema": "5UP_ExactSpecies_IndexedRSC/2.0.0",
        "N_bits": N.bit_length(),
        "N_digits": len(str(N)),
        "fully_resolved_to_primes": fully_resolved,
        "resolved_prime_species_count": len(sorted_p),
        "Omega_resolved": omega_res,
        "UnitProcession_LPF": str(sorted_p[0]) if sorted_p else "Unresolved_Rough_Core",
        "Model_A_Omega_Sq": omega_sq_a,
        "Model_B_Rho_Rank": rho_b,
        "Step142_Triadic_Shells": triadic,
        "native_omega_v4": native_v4_block,
        "unresolved_rough_composite_cores": unresolved_rough_cores,
        "resolution_trace": trace,
        "compute_metrics": {
            "words_64_anded": stats["words_64_anded"],
            "isqrt_calls": stats["isqrt_calls"],
            "elapsed_ms": elapsed_ms,
        },
    }


# ---------------------------------------------------------------------------
# 5. Execution Suite Across All Four 4096-Bit Regimes
# ---------------------------------------------------------------------------
def main() -> None:
    logger.info("=== Starting 5UP Unified 4096-Bit Exact Species & Random Resolver (v9) ===")
    lib = load_multiray_lib()

    # 1. 4096-Bit Fourth-Root Semiprime (k = 1)
    base_2048 = (1 << 2047) + (1 << 1024) + 999999999
    p1_4096 = next_certified_prime(base_2048)
    q1_4096 = next_certified_prime(base_2048 + (1 << 1031))
    N_4096_fourth_root = p1_4096 * q1_4096

    # 2. 4096-Bit Unbalanced Rational-Ray Semiprime (q / p ~ 91, k = 91)
    base_p_ray = (1 << 2044) + (1 << 900) + 7777777
    p_ray_4096 = next_certified_prime(base_p_ray)
    q_ray_4096 = next_certified_prime(91 * p_ray_4096 + (1 << 1020))
    N_4096_unbalanced_ray = p_ray_4096 * q_ray_4096

    # 3. 4096-Bit Triadic Power-Shell Composite (N = 2^5 * 29^3 * P_1020^2 * Q_2030)
    p_sq_1020 = next_certified_prime((1 << 1019) + 1234567)
    q_lin_2030 = next_certified_prime((1 << 2029) + 7654321)
    N_4096_triadic_shell = (2 ** 5) * (29 ** 3) * (p_sq_1020 ** 2) * q_lin_2030

    # 4. Live Cryptographic Random 4096-Bit Integer (secrets.randbits(4096))
    N_4096_crypto_random = secrets.randbits(4096) | (1 << 4095) | 1

    suite = [
        ("4096-Bit Fourth-Root Semiprime (k=1)", N_4096_fourth_root),
        ("4096-Bit Unbalanced Rational-Ray Semiprime (q/p ~ 91, k=91)", N_4096_unbalanced_ray),
        ("4096-Bit Triadic Power-Shell Composite (2^5 * 29^3 * P^2 * Q)", N_4096_triadic_shell),
        ("Live Cryptographic Random 4096-Bit Integer (Bounded Horizon)", N_4096_crypto_random),
    ]

    results = {}
    for label, N_val in suite:
        cert = resolve_unified_species_4096(N_val, lib)
        results[label] = cert
        logger.info(
            "[%s] %d-bit (%d digits) | Fully Resolved=%s | LPF=%s | Triadic=%s | "
            "Trace=%s | Words ANDed=%d, isqrt=%d | %.3f ms",
            label,
            cert["N_bits"],
            cert["N_digits"],
            cert["fully_resolved_to_primes"],
            cert["UnitProcession_LPF"][:36],
            cert["Step142_Triadic_Shells"],
            cert["resolution_trace"],
            cert["compute_metrics"]["words_64_anded"],
            cert["compute_metrics"]["isqrt_calls"],
            cert["compute_metrics"]["elapsed_ms"],
        )

    with open(JSON_FILE, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    logger.info("Saved Unified 4096-Bit Certificates to %s", JSON_FILE)


if __name__ == "__main__":
    main()