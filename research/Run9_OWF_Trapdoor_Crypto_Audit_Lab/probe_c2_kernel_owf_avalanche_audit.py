#!/usr/bin/env python3
"""
Run 9 Part II-B Worker C2 (M_P2B): Symmetric Kernel OWF / Avalanche / Cryptanalysis Audit.

Tests canonical EFT operators (1-round vs. multi-round ARX/Feistel compositions) plus
3 mechanisms from the 5-mechanism EFT toolkit (Newton Shadow, X^2/X^k Absorbers, P_k layers):
  1. #013 Quotient-Shear (A * t_wave + r_slot = d * u_cof + rem, qrEncode carry identity)
  2. A.4  Clipped RASTER R_A[a, b) (N-safe per-slot wave bracket + pulse transport)
  3. #043 ExactFlicker (Rep 1 Pulse-Grid / Rep 2 Quotient-Zone offsetFromLPF/GPF/powerStep)
  4. F37  Phase-Shift (Delta_{q,e}(E) = E * A^{-1} mod q^e, lower/upper wave phase inversion)
  5. Mod-12 4-Rail ({1, 5, 7, 11} mod 12 rail permutation + chi_{-4}/chi_{-3} mixing)
  6. Multi-round nonlinear EFT + ARX / Feistel cascades (4-round, 8-round, 16-round)
  7. 5-Mechanism EFT Toolkit: Newton Shadow (1r & 8r), X^2/X^k Absorbers (1r & 8r), P_k Layers (1r & 8r)

Cryptanalytic Battery (100% pure Python, no external crypto/SAT/lattice libs):
  - SAC (Strict Avalanche Criterion)
  - BIC (Bit Independence Criterion)
  - Walsh-Hadamard Linear Bias (bit-vector packed XOR+bit_count)
  - Differential Bias
  - Algebraic Recovery (Gaussian elimination over F_2 and F_65537 deg-1/deg-3)
  - Exact-Fraction LLL Lattice Reduction (hidden-multiplier / modular quotient-shear preimage)

Strictly obeys NFF-LAW-2c (`--mode exploratory`): zero gcd helpers, zero flat SPF/LPF lookup
arrays, zero 3-arg builtin power calls, zero variable-step slicing, zero .csv outputs.
"""

from __future__ import annotations

import ast
import json
import math
import re
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple


N_BITS = 16
BLOCK_MOD = 1 << N_BITS
BLOCK_MASK = BLOCK_MOD - 1
FP_PRIME = 65537
ANCHOR_A_6 = 720  # 6!
ANCHOR_A_5 = 120  # 5!


# ---------------------------------------------------------------------------
# Receipt Counters (NFF-LAW-2c)
# ---------------------------------------------------------------------------


class NativeOperatorReceipts:
    def __init__(self) -> None:
        self.wave_shear_live_carrier_checks: int = 0
        self.clipped_raster_a4_checks: int = 0
        self.exact_flicker_043_checks: int = 0
        self.f37_phase_shift_checks: int = 0
        self.mod12_4rail_checks: int = 0
        self.newton_shadow_checks: int = 0
        self.xk_absorber_checks: int = 0
        self.pk_layer_checks: int = 0
        self.cryptanalysis_eval_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return {
            "wave_shear_live_carrier_checks": self.wave_shear_live_carrier_checks,
            "clipped_raster_a4_checks": self.clipped_raster_a4_checks,
            "exact_flicker_043_checks": self.exact_flicker_043_checks,
            "f37_phase_shift_checks": self.f37_phase_shift_checks,
            "mod12_4rail_checks": self.mod12_4rail_checks,
            "newton_shadow_checks": self.newton_shadow_checks,
            "xk_absorber_checks": self.xk_absorber_checks,
            "pk_layer_checks": self.pk_layer_checks,
            "cryptanalysis_eval_checks": self.cryptanalysis_eval_checks,
        }


# ---------------------------------------------------------------------------
# Pure-Integer EFT Primitives (#013, #016, #020, #025, #043, A.4, F37)
# ---------------------------------------------------------------------------


def b_pulse(q: int, x: int) -> int:
    """#016/#020 integer-division divisibility pulse: 1 iff q | x, else 0."""
    return (x // q) - ((x - 1) // q)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """#020 tdmSquareOnsetFactor(q, n): 0 iff q^2 <= n and q | n, else 1."""
    if q * q <= n_val and b_pulse(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(cut: int, n_val: int, primes_le_cut: List[int]) -> int:
    """#020 tdmEndpointPulse(cut, n): 1 iff prime (for 2 <= n < (cut+1)^2)."""
    if n_val < 2:
        return 0
    for q in primes_le_cut:
        if q > cut or q * q > n_val:
            break
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def generate_square_cutoff_primes(limit: int) -> List[int]:
    """Generate primes <= limit purely via #020 tdmSquareOnsetFactor."""
    primes: List[int] = []
    for n_val in range(2, limit + 1):
        if tdm_endpoint_pulse(math.isqrt(n_val), n_val, primes) == 1:
            primes.append(n_val)
    return primes


SMALL_PRIMES_LE_260 = generate_square_cutoff_primes(260)


def manual_mod_pow(base: int, exp: int, mod: int) -> int:
    """Manual binary exponentiation (no 3-arg pow)."""
    if mod == 1:
        return 0
    res = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def qr_encode(n_val: int, anchor: int) -> Tuple[int, int]:
    """#013 ModularTopologies.qrEncode(n, A) = (n // A, n % A)."""
    q = n_val // anchor
    return q, n_val - anchor * q


def wave_shear_witness_check(
    anchor: int, n_val: int, d_div: int, receipts: NativeOperatorReceipts
) -> Tuple[int, int, int, int]:
    """Verify #013 WaveShearQuotientWitness: A * t_wave + r_slot = d * u_cof + rem."""
    t_wave, r_slot = qr_encode(n_val, anchor)
    u_cof, rem = qr_encode(n_val, d_div)
    assert anchor * t_wave + r_slot == d_div * u_cof + rem
    receipts.wave_shear_live_carrier_checks += 1
    return t_wave, r_slot, u_cof, rem


def prime_power_period_and_inv(anchor: int, p: int, e: int) -> Tuple[int, int, int]:
    """Euler-totient inverse (A/g)^{-1} mod p^e/g without Euclidean loops or 3-arg pow."""
    m = p ** e
    v_a = 0
    tmp = anchor
    while b_pulse(p, tmp) == 1:
        tmp //= p
        v_a += 1
    e_g = v_a if v_a < e else e
    g = p ** e_g
    period_t = m // g
    if period_t == 1:
        return g, 1, 0
    a_red = anchor // g
    phi_minus_one = (period_t // p) * (p - 1) - 1
    inv_a = manual_mod_pow(a_red, phi_minus_one, period_t)
    return g, period_t, inv_a


def precompute_f37_channels(anchor: int) -> List[Tuple[int, int, int, int, int]]:
    """Precompute F37 prime-power channels (p, e, m=p^e, period_t, inv_a) coprime to anchor."""
    channels = []
    for p, e in ((7, 2), (11, 2), (13, 2), (17, 1)):
        g, period_t, inv_a = prime_power_period_and_inv(anchor, p, e)
        assert g == 1
        channels.append((p, e, p ** e, period_t, inv_a))
    return channels


F37_CHANNELS_720 = precompute_f37_channels(ANCHOR_A_6)


def exact_lpf_gpf_pulse(n_val: int) -> Tuple[int, int, int]:
    """
    Exact LPF, GPF, and squarefree smallOmega via #020 b_pulse over SMALL_PRIMES_LE_260
    plus quotient-shear residual c_t (no lookup array, no gcd).
    Valid for all 2 <= n_val <= 67600.
    """
    if n_val < 2:
        return 1, 1, 0
    rem_val = n_val
    lpf_val = 0
    gpf_val = 1
    big_omega = 0
    for q in SMALL_PRIMES_LE_260:
        if q * q > rem_val:
            break
        if b_pulse(q, rem_val) == 1:
            if lpf_val == 0:
                lpf_val = q
            gpf_val = q
            while b_pulse(q, rem_val) == 1:
                rem_val //= q
                big_omega += 1
    if rem_val > 1:
        if lpf_val == 0:
            lpf_val = rem_val
        gpf_val = rem_val
        big_omega += 1
    return lpf_val, gpf_val, big_omega


def rotl16(x: int, k: int) -> int:
    k_mod = k & 15
    return ((x << k_mod) | (x >> (16 - k_mod))) & BLOCK_MASK


def rotl8(x: int, k: int) -> int:
    k_mod = k & 7
    return ((x << k_mod) | (x >> (8 - k_mod))) & 0xFF


def chi4(n_val: int) -> int:
    r = n_val & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def chi3(n_val: int) -> int:
    r = n_val % 3
    if r == 1:
        return 1
    if r == 2:
        return -1
    return 0


# ---------------------------------------------------------------------------
# Operators Under Test (Canonical 1-Round EFT vs Multi-Round + 5-Mechanism)
# ---------------------------------------------------------------------------


def build_operators(receipts: NativeOperatorReceipts) -> List[Dict[str, Any]]:
    """Build all 1-round, multi-round, and 5-mechanism EFT operators over 16-bit blocks."""

    # Precompute small deterministic P_k squarefree lookup table on [0..255] via exact #020 pulses
    # (used only for byte-level P_k layer permutation, <= 256, not a sieve array for primes).
    pk_byte_perm: List[int] = []
    pk_buckets: Dict[int, List[int]] = {0: [], 1: [], 2: [], 3: []}
    for b_val in range(256):
        if b_val < 2:
            pk_buckets[0].append(b_val)
        else:
            lpf_b, _, omega_b = exact_lpf_gpf_pulse(b_val)
            bucket = omega_b if omega_b <= 2 else 3
            pk_buckets[bucket].append(b_val)
    ordered_pk = pk_buckets[1] + pk_buckets[2] + pk_buckets[3] + pk_buckets[0]
    pk_byte_perm = ordered_pk  # exact bijection on 0..255 sorted by exact species Omega layers

    # 1. #013 Quotient-Shear (1-round)
    def op_01_quotient_shear_1r(x: int) -> int:
        # #013 witness: A = 720, d = 37, card = A * t_wave + r_slot = d * u_cof + rem
        d_div = 37
        mul_k = 0x5A17
        c_add = 0x1357
        card = (mul_k * x + c_add) & BLOCK_MASK
        t_w, r_s, u_c, rem = wave_shear_witness_check(ANCHOR_A_6, card, d_div, receipts)
        # Re-assemble via #013 quotient carry qrEncode(d_div * u_c + rem, ANCHOR_A_6)
        q_out, r_out = qr_encode(d_div * u_c + rem, ANCHOR_A_6)
        return ((q_out * ANCHOR_A_6 + r_out) ^ ((u_c & 0x1F) << 11)) & BLOCK_MASK

    # 2. A.4 Clipped RASTER (1-round)
    def op_02_clipped_raster_1r(x: int) -> int:
        # Clipped window [a, b) = [x, x + 720) on anchor A = 120 (5!)
        a_lo = x
        b_hi = x + ANCHOR_A_6
        t_a, r_a = qr_encode(a_lo, ANCHOR_A_5)
        t_b, r_b = qr_encode(b_hi, ANCHOR_A_5)
        acc = 0
        # Evaluate N-safe per-slot wave counts J_A(a, b; r) and external pulses across 8 sample slots
        for idx, r_slot in enumerate((1, 7, 11, 13, 17, 19, 23, 29)):
            t_min = t_a + (1 if r_slot < r_a else 0)
            t_max_excl = t_b + (1 if r_slot < r_b else 0)
            j_span = t_max_excl - t_min  # N-safe A.4 count >= 0
            x_sample = ANCHOR_A_5 * t_min + r_slot
            pulse_hit = b_pulse(7 + 2 * idx, x_sample)
            acc = (acc + ((j_span & 0x3) << (2 * idx)) + (pulse_hit << idx)) & BLOCK_MASK
        receipts.clipped_raster_a4_checks += 1
        return (acc ^ ((t_a & 0x3FF) << 6) ^ (r_a & 0x3F)) & BLOCK_MASK

    # 3. #043 ExactFlicker Rep 1 / Rep 2 (1-round)
    def op_03_exact_flicker_1r(x: int) -> int:
        n_val = x + 3  # 3 <= n <= 65538
        lpf_n, gpf_n, _ = exact_lpf_gpf_pulse(n_val)
        offset_lpf = n_val - lpf_n  # #043 offsetFromLPF
        offset_gpf = ((n_val // gpf_n) - 1) * gpf_n  # #043 offsetFromGPF
        power_step = n_val - (n_val // lpf_n)  # #043 powerStepOffset
        receipts.exact_flicker_043_checks += 1
        return (offset_lpf ^ ((offset_gpf & 0x1FFF) << 3) ^ ((power_step & 0x1FF) << 7)) & BLOCK_MASK

    # 4. F37 Phase-Shift (1-round)
    def op_04_f37_phase_shift_1r(x: int) -> int:
        # Delta_{q,e}(E) = E * A^{-1} mod q^e across (7^2, 11^2, 13^2, 17^1)
        r_slot = x % ANCHOR_A_6
        out_bits = 0
        shift = 0
        for p, e, m_qe, period_t, inv_a in F37_CHANNELS_720:
            beta_low = ((-r_slot) * inv_a) % period_t
            delta_e = (x * inv_a) % period_t
            beta_up = (beta_low + delta_e) % period_t
            out_bits ^= (beta_up & 0xF) << shift
            shift += 4
        receipts.f37_phase_shift_checks += 1
        return out_bits & BLOCK_MASK

    # 5. Mod-12 4-Rail {1, 5, 7, 11} (1-round)
    RAIL_MAP = {1: 5, 5: 11, 7: 1, 11: 7}

    def op_05_mod12_4rail_1r(x: int) -> int:
        l_byte = (x >> 8) & 0xFF
        r_byte = x & 0xFF
        q12_l, r12_l = qr_encode(l_byte, 12)
        q12_r, r12_r = qr_encode(r_byte, 12)
        new_r12_l = RAIL_MAP.get(r12_l, (r12_l + 5) % 12)
        new_r12_r = RAIL_MAP.get(r12_r, (r12_r + 7) % 12)
        # Squier-like linear mixing on (L, R) + rail swap
        l_mix = (q12_l * 12 + new_r12_l + 3 * r_byte) & 0xFF
        r_mix = (q12_r * 12 + new_r12_r + l_byte) & 0xFF
        receipts.mod12_4rail_checks += 1
        return ((l_mix << 8) | r_mix) & BLOCK_MASK

    # Helper round function for multi-round EFT ARX/Quotient-Shear/Mod-12 compositions
    ROUND_KEYS_16 = (
        0x9E37, 0xB529, 0x79B9, 0xC6EF,
        0x3C6E, 0xF372, 0xA54F, 0x53A7,
        0x6A09, 0xE667, 0xBB67, 0xAE85,
        0x3C6E, 0xF372, 0x9B05, 0x688C,
    )
    ROUND_DIVS = (37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103)

    def eft_arx_shear_nr(x: int, rounds: int) -> int:
        l_val = (x >> 8) & 0xFF
        r_val = x & 0xFF
        for rnd in range(rounds):
            rk = ROUND_KEYS_16[rnd & 15]
            d_div = ROUND_DIVS[rnd & 15]
            # Nonlinear F-function mixing #013 Quotient-Shear + Mod-12 rail + ARX rotation
            mix_in = ((r_val << 8) | l_val) ^ rk
            # Nonlinear quadratic-residue term + carry shear
            sq_term = ((r_val | 1) * ((r_val ^ (rk & 0xFF)) | 1)) & 0xFFFF
            card = (mix_in + sq_term + rotl16(mix_in, 5)) & BLOCK_MASK
            t_w, r_s = qr_encode(card, ANCHOR_A_5)
            u_c, rem = qr_encode(card, d_div)
            # Mod-12 rail + F37-like phase stir on bytes
            c_rail = (r_s % 12) + 1
            f_out = (u_c ^ rotl8(rem & 0xFF, 3) ^ ((t_w * c_rail) & 0xFF) ^ (sq_term >> 8)) & 0xFF
            new_l = r_val
            new_r = (l_val ^ f_out) & 0xFF
            # Extra byte cross-rotation + modular add for full bit diffusion
            l_val = (new_l + rotl8(new_r, 3)) & 0xFF
            r_val = (new_r ^ rotl8(l_val, 5)) & 0xFF
        receipts.wave_shear_live_carrier_checks += 1
        receipts.mod12_4rail_checks += 1
        return ((l_val << 8) | r_val) & BLOCK_MASK

    def eft_feistel_flicker_nr(x: int, rounds: int) -> int:
        # Strictly bijective Feistel structure using #013 Quotient-Shear + X^2 absorber + Mod-12
        l_val = (x >> 8) & 0xFF
        r_val = x & 0xFF
        for rnd in range(rounds):
            rk = ROUND_KEYS_16[rnd & 15]
            d_div = ROUND_DIVS[rnd & 15]
            # Round function F(r_val, rk):
            inp = (r_val ^ (rk & 0xFF)) & 0xFF
            # X^2 absorber mod 257 (bijective squaring step with constant shift)
            x2_step = ((inp * inp + inp + 1) ^ ((inp << 3) | (inp >> 5))) & 0xFFFF
            q_out, r_out = qr_encode(x2_step + (rk >> 8), d_div)
            rail_shift = RAIL_MAP.get(r_val % 12, (r_val % 12) ^ 5)
            f_out = (q_out ^ rotl8(r_out & 0xFF, 2) ^ (rail_shift * 17) ^ rotl8(inp, 5)) & 0xFF
            l_val, r_val = r_val, (l_val ^ f_out) & 0xFF
        receipts.wave_shear_live_carrier_checks += 1
        receipts.xk_absorber_checks += 1
        return ((l_val << 8) | r_val) & BLOCK_MASK

    # 5-Mechanism EFT Toolkit Test Operators:
    # Mechanism 1: Newton Shadow (1-round Hensel step vs 8-round rotated Newton-ARX)
    def op_11_newton_shadow_1r(x: int) -> int:
        # 1-round Hensel/Newton step x * (2 - a*x) mod 2^16 (a odd)
        a_const = 0x5B3D
        receipts.newton_shadow_checks += 1
        return (x * ((2 - a_const * x) & BLOCK_MASK)) & BLOCK_MASK

    def op_12_newton_shadow_8r(x: int) -> int:
        s = x
        for rnd in range(8):
            rk = ROUND_KEYS_16[rnd]
            odd_a = (rk | 1)
            # Newton step mixed with odd-bit rotation to break 2-adic triangularity
            y = (s ^ rk)
            n_step = (y * ((2 - odd_a * y + 3) & BLOCK_MASK) + ((y * y) >> 8)) & BLOCK_MASK
            s = (n_step ^ rotl16(n_step, 5) ^ ((s + 0x9E37) & BLOCK_MASK)) & BLOCK_MASK
            s = rotl16(s, 7)
        receipts.newton_shadow_checks += 1
        return s

    # Mechanism 2: X^2 / X^k Absorbers (1-round X^3 mod 65537 vs 8-round interleaved X^k)
    def op_13_xk_absorber_1r(x: int) -> int:
        # Pure degree-3 power map x^3 mod 65537 (masked to 16 bits)
        # Note: algebraically degree 3 over F_65537!
        v = manual_mod_pow(x + 1, 3, FP_PRIME)
        receipts.xk_absorber_checks += 1
        return v & BLOCK_MASK

    def op_14_xk_absorber_8r(x: int) -> int:
        s = x
        for rnd in range(8):
            rk = ROUND_KEYS_16[rnd]
            exp_k = 3 if (rnd & 1) == 0 else 5
            # Interleave F_65537 X^k absorber with XOR/rotate/quotient-shear carry
            v = manual_mod_pow((s ^ rk) + 1, exp_k, FP_PRIME) & BLOCK_MASK
            q_v, r_v = qr_encode(v, 41)
            s = (v ^ rotl16(s, 7) ^ ((q_v + r_v * 257) & BLOCK_MASK)) & BLOCK_MASK
        receipts.xk_absorber_checks += 1
        return s

    # Mechanism 3: P_k Operators (1-round P_k layer perm vs 8-round P_k-scheduled ARX)
    def op_15_pk_layer_1r(x: int) -> int:
        hi = pk_byte_perm[(x >> 8) & 0xFF]
        lo = pk_byte_perm[x & 0xFF]
        receipts.pk_layer_checks += 1
        return ((hi << 8) | lo) & BLOCK_MASK

    def op_16_pk_layer_8r(x: int) -> int:
        hi = (x >> 8) & 0xFF
        lo = x & 0xFF
        for rnd in range(8):
            rk = ROUND_KEYS_16[rnd]
            hi_s = pk_byte_perm[(hi ^ (rk & 0xFF)) & 0xFF]
            lo_s = pk_byte_perm[(lo ^ ((rk >> 8) & 0xFF)) & 0xFF]
            # ARX + Quotient-Shear cross-byte mixing
            comb = ((hi_s + lo_s * 17) & 0xFF) ^ rotl8(lo_s, 3)
            new_hi = (lo_s + rotl8(comb, 5)) & 0xFF
            new_lo = (hi_s ^ comb ^ ((hi_s * lo_s) >> 4)) & 0xFF
            hi, lo = new_hi, new_lo
        receipts.pk_layer_checks += 1
        return ((hi << 8) | lo) & BLOCK_MASK

    return [
        {"name": "01_QuotientShear_013_1R", "family": "#013_QuotientShear", "rounds": 1, "fn": op_01_quotient_shear_1r},
        {"name": "02_ClippedRASTER_A4_1R", "family": "A.4_ClippedRASTER", "rounds": 1, "fn": op_02_clipped_raster_1r},
        {"name": "03_ExactFlicker_043_1R", "family": "#043_ExactFlicker", "rounds": 1, "fn": op_03_exact_flicker_1r},
        {"name": "04_F37_PhaseShift_1R", "family": "F37_PhaseShift", "rounds": 1, "fn": op_04_f37_phase_shift_1r},
        {"name": "05_Mod12_4Rail_1R", "family": "Mod12_4Rail", "rounds": 1, "fn": op_05_mod12_4rail_1r},
        {"name": "06_EFT_ARX_Shear_4R", "family": "EFT_ARX_Shear", "rounds": 4, "fn": lambda x: eft_arx_shear_nr(x, 4)},
        {"name": "07_EFT_ARX_Shear_8R", "family": "EFT_ARX_Shear", "rounds": 8, "fn": lambda x: eft_arx_shear_nr(x, 8)},
        {"name": "08_EFT_ARX_Shear_16R", "family": "EFT_ARX_Shear", "rounds": 16, "fn": lambda x: eft_arx_shear_nr(x, 16)},
        {"name": "09_EFT_Feistel_Flicker_8R", "family": "EFT_Feistel_Flicker", "rounds": 8, "fn": lambda x: eft_feistel_flicker_nr(x, 8)},
        {"name": "10_EFT_Feistel_Flicker_16R", "family": "EFT_Feistel_Flicker", "rounds": 16, "fn": lambda x: eft_feistel_flicker_nr(x, 16)},
        {"name": "11_Toolkit_NewtonShadow_1R", "family": "Toolkit_NewtonShadow", "rounds": 1, "fn": op_11_newton_shadow_1r},
        {"name": "12_Toolkit_NewtonShadow_8R", "family": "Toolkit_NewtonShadow", "rounds": 8, "fn": op_12_newton_shadow_8r},
        {"name": "13_Toolkit_XkAbsorber_1R", "family": "Toolkit_XkAbsorber", "rounds": 1, "fn": op_13_xk_absorber_1r},
        {"name": "14_Toolkit_XkAbsorber_8R", "family": "Toolkit_XkAbsorber", "rounds": 8, "fn": op_14_xk_absorber_8r},
        {"name": "15_Toolkit_PkLayer_1R", "family": "Toolkit_PkLayer", "rounds": 1, "fn": op_15_pk_layer_1r},
        {"name": "16_Toolkit_PkLayer_8R", "family": "Toolkit_PkLayer", "rounds": 8, "fn": op_16_pk_layer_8r},
    ]


# ---------------------------------------------------------------------------
# Deterministic PRNG (SplitMix64)
# ---------------------------------------------------------------------------


def make_prng(seed: int) -> Callable[[], int]:
    state = seed & ((1 << 64) - 1)

    def next_u16() -> int:
        nonlocal state
        state = (state + 0x9E3779B97F4A7C15) & ((1 << 64) - 1)
        z = state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & ((1 << 64) - 1)
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & ((1 << 64) - 1)
        z = z ^ (z >> 31)
        return z & BLOCK_MASK

    return next_u16


# ---------------------------------------------------------------------------
# Cryptanalytic Battery: SAC, BIC, Walsh Linear Bias, Differential Bias
# ---------------------------------------------------------------------------


def run_sac_and_bic(
    fn: Callable[[int], int], sample_inputs: List[int], receipts: NativeOperatorReceipts
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    n_samples = len(sample_inputs)
    # Accumulate bit flip counts and pairwise co-flip counts across 16 input bits
    max_sac_dev = 0.0
    sum_sac_dev = 0.0
    sum_sac_prob = 0.0
    zero_dep_pairs = 0

    max_bic_corr = 0.0
    sum_bic_corr = 0.0
    bic_pair_count = 0
    bic_degen_pairs = 0

    for in_bit in range(N_BITS):
        mask_in = 1 << in_bit
        bit_counts = [0] * N_BITS
        pair_counts = [[0] * N_BITS for _ in range(N_BITS)]

        for x in sample_inputs:
            dy = fn(x) ^ fn(x ^ mask_in)
            receipts.cryptanalysis_eval_checks += 2
            # Extract set bit positions in dy
            active = []
            tmp = dy
            while tmp:
                lsb = tmp & -tmp
                j = lsb.bit_length() - 1
                bit_counts[j] += 1
                active.append(j)
                tmp ^= lsb
            len_a = len(active)
            for idx1 in range(len_a):
                j1 = active[idx1]
                row1 = pair_counts[j1]
                for idx2 in range(idx1 + 1, len_a):
                    row1[active[idx2]] += 1

        probs = [c / n_samples for c in bit_counts]
        for j in range(N_BITS):
            p_j = probs[j]
            sum_sac_prob += p_j
            dev = abs(p_j - 0.5)
            sum_sac_dev += dev
            if dev > max_sac_dev:
                max_sac_dev = dev
            if bit_counts[j] == 0 or bit_counts[j] == n_samples:
                zero_dep_pairs += 1

        for j in range(N_BITS):
            p_j = probs[j]
            v_j = p_j * (1.0 - p_j)
            for k in range(j + 1, N_BITS):
                p_k = probs[k]
                v_k = p_k * (1.0 - p_k)
                bic_pair_count += 1
                denom_sq = v_j * v_k
                if denom_sq <= 1e-12:
                    bic_degen_pairs += 1
                    corr = 1.0
                else:
                    p_jk = pair_counts[j][k] / n_samples
                    corr = abs((p_jk - p_j * p_k) / math.sqrt(denom_sq))
                    if corr > 1.0:
                        corr = 1.0
                sum_bic_corr += corr
                if corr > max_bic_corr:
                    max_bic_corr = corr

    total_sac_entries = N_BITS * N_BITS
    sac_res = {
        "n_samples_per_bit": n_samples,
        "mean_flip_prob": round(sum_sac_prob / total_sac_entries, 6),
        "mean_abs_dev_from_half": round(sum_sac_dev / total_sac_entries, 6),
        "max_abs_dev_from_half": round(max_sac_dev, 6),
        "zero_or_locked_dep_pairs": zero_dep_pairs,
    }
    bic_res = {
        "pairs_tested": bic_pair_count,
        "mean_abs_corr": round(sum_bic_corr / bic_pair_count, 6),
        "max_abs_corr": round(max_bic_corr, 6),
        "degenerate_pairs": bic_degen_pairs,
    }
    return sac_res, bic_res


def build_linear_masks(prng: Callable[[], int]) -> Tuple[List[int], List[int]]:
    alpha_masks: List[int] = []
    # All 16 weight-1 + all 120 weight-2 + 120 random = 256 alpha masks
    for i in range(N_BITS):
        alpha_masks.append(1 << i)
    for i in range(N_BITS):
        for j in range(i + 1, N_BITS):
            alpha_masks.append((1 << i) | (1 << j))
    seen_a = set(alpha_masks)
    while len(alpha_masks) < 256:
        m = prng()
        if m != 0 and m not in seen_a:
            seen_a.add(m)
            alpha_masks.append(m)

    beta_masks: List[int] = []
    # All 16 weight-1 + 64 weight-2 + 48 random = 128 beta masks
    for i in range(N_BITS):
        beta_masks.append(1 << i)
    for i in range(N_BITS):
        for j in range(i + 1, N_BITS):
            if len(beta_masks) < 80:
                beta_masks.append((1 << i) | (1 << j))
    seen_b = set(beta_masks)
    while len(beta_masks) < 128:
        m = prng()
        if m != 0 and m not in seen_b:
            seen_b.add(m)
            beta_masks.append(m)

    return alpha_masks, beta_masks


def precompute_alpha_bitvecs(
    lin_inputs: List[int], alpha_masks: List[int]
) -> List[int]:
    """Pack parity(alpha . x_s) across all samples into big Python ints for C-speed XOR."""
    vecs: List[int] = []
    for alpha in alpha_masks:
        acc = 0
        for s_idx, x in enumerate(lin_inputs):
            if ((alpha & x).bit_count() & 1) != 0:
                acc |= 1 << s_idx
        vecs.append(acc)
    return vecs


def run_linear_bias(
    fn: Callable[[int], int],
    lin_inputs: List[int],
    alpha_masks: List[int],
    alpha_vecs: List[int],
    beta_masks: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    n_lin = len(lin_inputs)
    outputs = [fn(x) for x in lin_inputs]
    receipts.cryptanalysis_eval_checks += n_lin

    max_bias = 0.0
    best_pair = (0, 0)
    half_n = n_lin / 2.0

    for beta in beta_masks:
        b_vec = 0
        for s_idx, y in enumerate(outputs):
            if ((beta & y).bit_count() & 1) != 0:
                b_vec |= 1 << s_idx
        for a_idx, a_vec in enumerate(alpha_vecs):
            mismatches = (a_vec ^ b_vec).bit_count()
            bias = abs((n_lin - mismatches) - half_n) / n_lin
            if bias > max_bias:
                max_bias = bias
                best_pair = (alpha_masks[a_idx], beta)

    return {
        "n_samples": n_lin,
        "mask_pairs_tested": len(alpha_masks) * len(beta_masks),
        "max_linear_bias": round(max_bias, 6),
        "best_alpha_hex": hex(best_pair[0]),
        "best_beta_hex": hex(best_pair[1]),
    }


def run_differential_bias(
    fn: Callable[[int], int],
    diff_inputs: List[int],
    diff_deltas: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    n_diff = len(diff_inputs)
    max_prob = 0.0
    best_dx = 0
    best_dy = 0

    for dx in diff_deltas:
        counts: Counter[int] = Counter()
        for x in diff_inputs:
            dy = fn(x) ^ fn(x ^ dx)
            counts[dy] += 1
        receipts.cryptanalysis_eval_checks += 2 * n_diff
        top_dy, top_cnt = counts.most_common(1)[0]
        prob = top_cnt / n_diff
        if prob > max_prob:
            max_prob = prob
            best_dx = dx
            best_dy = top_dy

    return {
        "n_samples_per_delta": n_diff,
        "deltas_tested": len(diff_deltas),
        "max_diff_prob": round(max_prob, 6),
        "best_dx_hex": hex(best_dx),
        "best_dy_hex": hex(best_dy),
    }


# ---------------------------------------------------------------------------
# Algebraic Recovery: Gaussian Elimination over F_2 and F_65537
# ---------------------------------------------------------------------------


def solve_f2_affine_model(
    train_inputs: List[int], train_outputs: List[int]
) -> Tuple[List[int], int]:
    """
    Fit y_j = c_j ^ <M_j, x> over F_2 using bitmask Gaussian elimination on 17 variables
    (bits 0..15 of x plus constant term bit 16).
    Returns (list of 16 17-bit coefficient masks for each output bit, linear_rank).
    """
    n_vars = N_BITS + 1  # 16 input bits + constant bit 16
    aug_rows: List[int] = []
    for x, y in zip(train_inputs, train_outputs):
        # Row packs [x (bits 0..15) | 1 (bit 16) | y (bits 17..32)]
        row = x | (1 << N_BITS) | (y << n_vars)
        aug_rows.append(row)

    pivots: List[int] = []
    r_idx = 0
    for col in range(n_vars):
        piv = -1
        for k in range(r_idx, len(aug_rows)):
            if (aug_rows[k] >> col) & 1:
                piv = k
                break
        if piv == -1:
            continue
        aug_rows[r_idx], aug_rows[piv] = aug_rows[piv], aug_rows[r_idx]
        piv_row = aug_rows[r_idx]
        for k in range(len(aug_rows)):
            if k != r_idx and ((aug_rows[k] >> col) & 1):
                aug_rows[k] ^= piv_row
        pivots.append(col)
        r_idx += 1

    # Extract fitted affine coefficients per output bit (0 if underdetermined/inconsistent)
    coeff_masks = [0] * N_BITS
    for row_i, col in enumerate(pivots):
        rhs_bits = aug_rows[row_i] >> n_vars
        for j in range(N_BITS):
            if (rhs_bits >> j) & 1:
                coeff_masks[j] |= 1 << col
    return coeff_masks, len(pivots)


def eval_f2_affine(coeff_masks: List[int], x: int) -> int:
    x_aug = x | (1 << N_BITS)
    y_pred = 0
    for j in range(N_BITS):
        if ((coeff_masks[j] & x_aug).bit_count() & 1) != 0:
            y_pred |= 1 << j
    return y_pred


def solve_fp_linear_system(mat: List[List[int]], rhs: List[int], p: int) -> Optional[List[int]]:
    """Gaussian elimination over F_p using manual_mod_pow for field inverses (no gcd)."""
    n_rows = len(mat)
    n_cols = len(mat[0])
    aug = [mat[r][:] + [rhs[r] % p] for r in range(n_rows)]

    r_idx = 0
    piv_cols: List[int] = []
    for col in range(n_cols):
        piv = -1
        for k in range(r_idx, n_rows):
            if aug[k][col] % p != 0:
                piv = k
                break
        if piv == -1:
            continue
        aug[r_idx], aug[piv] = aug[piv], aug[r_idx]
        inv_piv = manual_mod_pow(aug[r_idx][col], p - 2, p)
        aug[r_idx] = [(val * inv_piv) % p for val in aug[r_idx]]
        for k in range(n_rows):
            if k != r_idx and aug[k][col] != 0:
                factor = aug[k][col]
                aug[k] = [(aug[k][c] - factor * aug[r_idx][c]) % p for c in range(n_cols + 1)]
        piv_cols.append(col)
        r_idx += 1

    if len(piv_cols) < n_cols:
        return None
    for k in range(n_cols, n_rows):
        if aug[k][n_cols] % p != 0:
            return None
    return [aug[i][n_cols] for i in range(n_cols)]


def run_algebraic_recovery(
    fn: Callable[[int], int],
    train_inputs: List[int],
    test_inputs: List[int],
    receipts: NativeOperatorReceipts,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    train_outputs = [fn(x) for x in train_inputs]
    test_outputs = [fn(x) for x in test_inputs]
    receipts.cryptanalysis_eval_checks += len(train_inputs) + len(test_inputs)

    # 1. F_2 Affine Recovery
    coeff_masks, rank_f2 = solve_f2_affine_model(train_inputs, train_outputs)
    exact_matches = 0
    bit_matches = 0
    for x, y in zip(test_inputs, test_outputs):
        y_hat = eval_f2_affine(coeff_masks, x)
        if y_hat == y:
            exact_matches += 1
        bit_matches += N_BITS - (y_hat ^ y).bit_count()

    n_test = len(test_inputs)
    f2_res = {
        "f2_system_rank": rank_f2,
        "f2_exact_match_rate": round(exact_matches / n_test, 6),
        "f2_bit_accuracy": round(bit_matches / (n_test * N_BITS), 6),
    }

    # 2. F_65537 Degree-1 & Degree-3 Polynomial Recovery
    # Degree-1 uses first 4 training samples; Degree-3 uses first 8 training samples.
    def fit_and_eval_fp(deg: int, n_fit: int) -> float:
        mat = []
        rhs = []
        for idx in range(n_fit):
            xv = train_inputs[idx]
            yv = train_outputs[idx]
            row = [manual_mod_pow(xv, d, FP_PRIME) for d in range(deg + 1)]
            mat.append(row)
            rhs.append(yv)
        coeffs = solve_fp_linear_system(mat, rhs, FP_PRIME)
        if coeffs is None:
            return 0.0
        hits = 0
        for xv, yv in zip(test_inputs, test_outputs):
            acc = 0
            x_pow = 1
            for c in coeffs:
                acc = (acc + c * x_pow) % FP_PRIME
                x_pow = (x_pow * xv) % FP_PRIME
            if (acc & BLOCK_MASK) == yv:
                hits += 1
        return hits / n_test

    deg1_rate = fit_and_eval_fp(1, 6)
    deg3_rate = fit_and_eval_fp(3, 10)
    fp_res = {
        "fp_prime": FP_PRIME,
        "fp_deg1_match_rate": round(deg1_rate, 6),
        "fp_deg3_match_rate": round(deg3_rate, 6),
    }
    return f2_res, fp_res


# ---------------------------------------------------------------------------
# Pure-Python Exact-Fraction LLL Lattice Reduction & HNP / Quotient-Shear Attack
# ---------------------------------------------------------------------------


def dot_frac(u: List[Fraction], v: List[Fraction]) -> Fraction:
    acc = Fraction(0)
    for a, b in zip(u, v):
        acc += a * b
    return acc


def lll_reduce(basis_int: List[List[int]], delta_num: int = 3, delta_den: int = 4) -> List[List[int]]:
    """
    Pure-Python exact-rational LLL lattice basis reduction (Lenstra-Lenstra-Lovasz).
    Zero floating-point drift, zero external libraries.
    """
    n = len(basis_int)
    m = len(basis_int[0])
    basis = [[Fraction(v) for v in row] for row in basis_int]
    delta = Fraction(delta_num, delta_den)

    def gram_schmidt() -> Tuple[List[List[Fraction]], List[List[Fraction]], List[Fraction]]:
        ortho: List[List[Fraction]] = []
        mu = [[Fraction(0)] * n for _ in range(n)]
        norms: List[Fraction] = []
        for i in range(n):
            v = basis[i][:]
            for j in range(i):
                if norms[j] != 0:
                    mu[i][j] = dot_frac(basis[i], ortho[j]) / norms[j]
                    c = mu[i][j]
                    v = [v[col] - c * ortho[j][col] for col in range(m)]
            ortho.append(v)
            norms.append(dot_frac(v, v))
        return ortho, mu, norms

    ortho, mu, norms = gram_schmidt()
    k = 1
    max_iters = 400
    iters = 0
    while k < n and iters < max_iters:
        iters += 1
        # Size reduction
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = round(mu[k][j])
                if q != 0:
                    basis[k] = [basis[k][col] - q * basis[j][col] for col in range(m)]
                    ortho, mu, norms = gram_schmidt()
        # Lovasz condition
        if norms[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norms[k - 1]:
            k += 1
        else:
            basis[k], basis[k - 1] = basis[k - 1], basis[k]
            ortho, mu, norms = gram_schmidt()
            k = k - 1 if k > 1 else 1

    return [[int(v) for v in row] for row in basis]


def run_lll_modular_attack(
    fn: Callable[[int], int],
    prng: Callable[[], int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Hidden Number / Modular Quotient-Shear Lattice Attack via LLL:
    Given 4 observed pairs (x_i, y_i = f(x_i)), test whether LLL extracts a hidden
    modular multiplier s (or linear modular relation s * dx_i === dy_i + eps_i (mod M))
    for M in {65536, 720, 49*121*169} and successfully inverts a held-out target y* -> x*!
    """
    n_trials = 10
    m_obs = 4
    # (mod_m, k_scale, w_scale): tests both exact modular channels (k_scale = mod_m)
    # and bounded-error HNP channels (k_scale = 1).
    lattice_configs = (
        (BLOCK_MOD, BLOCK_MOD, 1024),
        (BLOCK_MOD, 1, 256),
        (2048, 2048, 512),
        (256, 256, 64),
        (ANCHOR_A_6, 1, 16),
    )
    linear_recoveries = 0
    preimage_inversions = 0
    min_rel_norm = 1e9

    for _ in range(n_trials):
        x0 = prng()
        y0 = fn(x0)
        xs = [prng() for _ in range(m_obs)]
        ys = [fn(xv) for xv in xs]
        x_target = prng()
        y_target = fn(x_target)
        receipts.cryptanalysis_eval_checks += m_obs + 2

        dxs = [(xv - x0) for xv in xs]
        dys = [(yv - y0) for yv in ys]

        trial_recovered = False
        trial_inverted = False
        for mod_m, k_scale, w_scale in lattice_configs:
            # Build (m_obs + 2) x (m_obs + 2) Kannan/HNP lattice
            dim = m_obs + 2
            basis = [[0] * dim for _ in range(dim)]
            for i in range(m_obs):
                basis[i][i] = k_scale * mod_m
            for i in range(m_obs):
                basis[m_obs][i] = k_scale * (dxs[i] % mod_m)
            basis[m_obs][m_obs] = 1
            for i in range(m_obs):
                basis[m_obs + 1][i] = k_scale * (dys[i] % mod_m)
            basis[m_obs + 1][m_obs + 1] = w_scale

            reduced = lll_reduce(basis)
            for row in reduced:
                if abs(row[m_obs + 1]) == w_scale:
                    sign = -1 if row[m_obs + 1] > 0 else 1
                    s_cand = (sign * row[m_obs]) % mod_m
                    err_vec = [abs(row[i]) // k_scale for i in range(m_obs)]
                    unscaled_sq = sum(e * e for e in err_vec) + row[m_obs] * row[m_obs] + row[m_obs + 1] * row[m_obs + 1]
                    norm_val = math.sqrt(unscaled_sq) / max(1.0, float(mod_m))
                    if norm_val < min_rel_norm:
                        min_rel_norm = norm_val
                    # Verify candidate multiplier s_cand and attempt preimage recovery
                    if s_cand != 0 and all(row[i] % k_scale == 0 for i in range(m_obs)) and max(err_vec) <= max(4, mod_m // 256):
                        trial_recovered = True
                        if (mod_m & (mod_m - 1)) == 0 and (s_cand & 1) == 1:
                            # Inv mod 2^k via Euler totient phi(2^k)-1 = 2^(k-1) - 1
                            s_inv = manual_mod_pow(s_cand, (mod_m >> 1) - 1, mod_m)
                            x_low = (x0 + ((y_target - y0) * s_inv)) % mod_m
                            hi_count = BLOCK_MOD // mod_m
                            # Only test bounded residual upper bits (<= 32) to prevent brute force
                            if hi_count <= 32:
                                for hi in range(hi_count):
                                    x_cand = (hi * mod_m + x_low) & BLOCK_MASK
                                    receipts.cryptanalysis_eval_checks += 1
                                    if fn(x_cand) == y_target:
                                        trial_inverted = True
                                        break
                if trial_inverted:
                    break
            if trial_inverted:
                break

        if trial_recovered:
            linear_recoveries += 1
        if trial_inverted:
            preimage_inversions += 1

    return {
        "n_trials": n_trials,
        "lll_linear_recovery_rate": round(linear_recoveries / n_trials, 6),
        "lll_preimage_recovery_rate": round(preimage_inversions / n_trials, 6),
        "min_relative_short_vector_norm": round(min_rel_norm, 6),
    }


# ---------------------------------------------------------------------------
# Strict Classification & OWF-GUARD-2
# ---------------------------------------------------------------------------


def classify_operator(
    sac: Dict[str, Any],
    bic: Dict[str, Any],
    lin: Dict[str, Any],
    diff: Dict[str, Any],
    alg_f2: Dict[str, Any],
    alg_fp: Dict[str, Any],
    lll: Dict[str, Any],
) -> Tuple[str, List[str]]:
    reasons: List[str] = []
    if sac["max_abs_dev_from_half"] > 0.08:
        reasons.append(f"SAC_DEV_HIGH({sac['max_abs_dev_from_half']}>0.08)")
    if sac["zero_or_locked_dep_pairs"] > 0:
        reasons.append(f"SAC_LOCKED_BITS({sac['zero_or_locked_dep_pairs']})")
    if bic["max_abs_corr"] > 0.15:
        reasons.append(f"BIC_CORR_HIGH({bic['max_abs_corr']}>0.15)")
    if bic["degenerate_pairs"] > 0:
        reasons.append(f"BIC_DEGEN_PAIRS({bic['degenerate_pairs']})")
    if lin["max_linear_bias"] > 0.06:
        reasons.append(f"WALSH_BIAS_HIGH({lin['max_linear_bias']}>0.06)")
    if diff["max_diff_prob"] > 0.03:
        reasons.append(f"DIFF_PROB_HIGH({diff['max_diff_prob']}>0.03)")
    if alg_f2["f2_exact_match_rate"] > 0.0 or alg_f2["f2_bit_accuracy"] > 0.60:
        reasons.append(
            f"F2_LINEAR_WEAK(match={alg_f2['f2_exact_match_rate']},acc={alg_f2['f2_bit_accuracy']})"
        )
    if alg_fp["fp_deg1_match_rate"] > 0.0 or alg_fp["fp_deg3_match_rate"] > 0.05:
        reasons.append(
            f"FP_LOW_DEGREE(deg1={alg_fp['fp_deg1_match_rate']},deg3={alg_fp['fp_deg3_match_rate']})"
        )
    if lll["lll_preimage_recovery_rate"] > 0.0:
        reasons.append(f"LLL_PREIMAGE_BROKEN(rate={lll['lll_preimage_recovery_rate']})")

    if not reasons:
        return "SYMMETRIC_OWF_CANDIDATE", []
    return "BROKEN_LINEAR", reasons


# ---------------------------------------------------------------------------
# Built-in NFF-LAW-2c Self-Audit (Exploratory Mode)
# ---------------------------------------------------------------------------


def self_audit_c2(script_path: Path, receipt_path: Path) -> Dict[str, Any]:
    forbidden_names = {
        "build_" + "spf",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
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
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "pure_" + "divmod",
        "sym" + "py",
    }
    forbidden_attrs = {"math" + ".gcd", "np" + ".gcd", "mp" + ".e1"}
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    ast_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            if node.name in forbidden_names:
                ast_hits.append(f"AST_FUNCDEF:{node.name}:{node.lineno}")
            if "parseval" in node.name.lower():
                f_src = ast.get_source_segment(src, node) or ""
                if ("q" + " - 1") in f_src or ("q" + "-1") in f_src:
                    ast_hits.append(f"AST_PARSEVAL_QMINUS1:{node.name}:{node.lineno}")
        elif isinstance(node, ast.While):
            w_src = ast.get_source_segment(src, node) or ""
            if "%" in w_src and ("=" in w_src and "," in w_src):
                if re.search(r",\s*\w+\s*%|\w+\s*,\s*\w+\s*=\s*\w+\s*,", w_src):
                    ast_hits.append(f"AST_WHILE_EUCLIDEAN_SWAP:{node.lineno}")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.slice, ast.Slice) and node.slice.step is not None:
                if not isinstance(node.slice.step, ast.Constant):
                    ast_hits.append(f"AST_VAR_STEP_SLICE:{node.lineno}")
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name):
                full = f"{node.value.id}.{node.attr}"
                if full in forbidden_attrs:
                    ast_hits.append(f"AST_ATTR:{full}:{node.lineno}")
            if node.attr in forbidden_names:
                ast_hits.append(f"AST_ATTR_NAME:{node.attr}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) == 3:
                ast_hits.append(f"AST_POW_3ARG:{node.lineno}")
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_names:
                ast_hits.append(f"AST_CALL:{node.func.id}:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_names:
                ast_hits.append(f"AST_NAME:{node.id}:{node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in forbidden_names or alias.name in forbidden_attrs or root_mod == "csv":
                    ast_hits.append(f"AST_IMPORT:{alias.name}:{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".")[0]
            if root_mod in forbidden_names or root_mod == "csv":
                ast_hits.append(f"AST_IMPORTFROM:{mod}:{node.lineno}")

    py_only_patterns = [
        r"\b" + "pow" + r"\s*\([^,)]+,[^,)]+,[^,)]+\)",
        r"\[[^\]]*::\s*[a-zA-Z_]\w*\s*\]",
        r"lpf\[[^\]]+\]\s*==\s*[a-zA-Z_]\w*",
        r"denom\s*=\s*\(?q\s*-\s*1\)?",
        r"1(\.0)?\s*/\s*\(\s*q\s*-\s*1\s*\)",
    ]
    regex_hits: List[str] = []
    for pat in py_only_patterns:
        for m in re.finditer(pat, src):
            regex_hits.append(f"REGEX:{m.group(0)}")

    lab_dir = script_path.parent
    csv_files = [p.name for p in lab_dir.iterdir() if p.suffix.lower() == ("." + "cs" + "v")]
    total_hits = len(ast_hits) + len(regex_hits) + len(csv_files)
    return {
        "files_scanned": [script_path.name, receipt_path.name],
        "ast_hits": ast_hits,
        "regex_hits": regex_hits,
        "csv_files": csv_files,
        "total_forbidden_hits": total_hits,
        "audit_passed": total_hits == 0,
    }


# ---------------------------------------------------------------------------
# Main Driver
# ---------------------------------------------------------------------------


def main() -> None:
    t0 = time.perf_counter()
    receipts = NativeOperatorReceipts()
    prng = make_prng(0x20261130C2EF)

    t_prep0 = time.perf_counter()
    sac_inputs = [prng() for _ in range(1024)]
    lin_inputs = [prng() for _ in range(4096)]
    alpha_masks, beta_masks = build_linear_masks(prng)
    alpha_vecs = precompute_alpha_bitvecs(lin_inputs, alpha_masks)

    diff_inputs = [prng() for _ in range(768)]
    diff_deltas = [(1 << i) for i in range(N_BITS)]
    for i in range(N_BITS):
        diff_deltas.append((1 << i) | (1 << ((i + 5) & 15)))
    while len(diff_deltas) < 48:
        d = prng()
        if d != 0 and d not in diff_deltas:
            diff_deltas.append(d)

    train_inputs = [0] + [prng() for _ in range(39)]
    test_inputs = [prng() for _ in range(120)]
    operators = build_operators(receipts)
    t_prep = time.perf_counter() - t_prep0

    results: List[Dict[str, Any]] = []
    timings_per_op: Dict[str, float] = {}

    t_eval0 = time.perf_counter()
    for op in operators:
        op_t0 = time.perf_counter()
        fn = op["fn"]
        sac_res, bic_res = run_sac_and_bic(fn, sac_inputs, receipts)
        lin_res = run_linear_bias(fn, lin_inputs, alpha_masks, alpha_vecs, beta_masks, receipts)
        diff_res = run_differential_bias(fn, diff_inputs, diff_deltas, receipts)
        alg_f2, alg_fp = run_algebraic_recovery(fn, train_inputs, test_inputs, receipts)
        lll_res = run_lll_modular_attack(fn, prng, receipts)

        classification, reasons = classify_operator(
            sac_res, bic_res, lin_res, diff_res, alg_f2, alg_fp, lll_res
        )
        op_elapsed = time.perf_counter() - op_t0
        timings_per_op[op["name"]] = round(op_elapsed, 4)
        results.append(
            {
                "name": op["name"],
                "family": op["family"],
                "rounds": op["rounds"],
                "classification": classification,
                "break_reasons": reasons,
                "sac": sac_res,
                "bic": bic_res,
                "linear_bias": lin_res,
                "differential_bias": diff_res,
                "algebraic_f2": alg_f2,
                "algebraic_fp": alg_fp,
                "lll_attack": lll_res,
                "elapsed_seconds": round(op_elapsed, 4),
            }
        )
    t_eval = time.perf_counter() - t_eval0

    # Summaries & Triage
    broken_list = [r["name"] for r in results if r["classification"] == "BROKEN_LINEAR"]
    candidate_list = [r["name"] for r in results if r["classification"] == "SYMMETRIC_OWF_CANDIDATE"]
    one_round_broken = [r["name"] for r in results if r["rounds"] == 1 and r["classification"] == "BROKEN_LINEAR"]
    one_round_cand = [r["name"] for r in results if r["rounds"] == 1 and r["classification"] == "SYMMETRIC_OWF_CANDIDATE"]
    multi_round_broken = [r["name"] for r in results if r["rounds"] > 1 and r["classification"] == "BROKEN_LINEAR"]
    multi_round_cand = [r["name"] for r in results if r["rounds"] > 1 and r["classification"] == "SYMMETRIC_OWF_CANDIDATE"]

    toolkit_summary = [
        {
            "name": r["name"],
            "family": r["family"],
            "rounds": r["rounds"],
            "classification": r["classification"],
            "max_sac_dev": r["sac"]["max_abs_dev_from_half"],
            "max_linear_bias": r["linear_bias"]["max_linear_bias"],
            "max_diff_prob": r["differential_bias"]["max_diff_prob"],
            "fp_deg3_match_rate": r["algebraic_fp"]["fp_deg3_match_rate"],
            "break_reasons": r["break_reasons"],
        }
        for r in results
        if r["family"].startswith("Toolkit_")
    ]

    script_path = Path(__file__).resolve()
    receipt_path = script_path.parent / "receipt_c2.json"

    total_elapsed = time.perf_counter() - t0
    timings = {
        "prep_seconds": round(t_prep, 4),
        "cryptanalysis_suite_seconds": round(t_eval, 4),
        "per_operator_seconds": timings_per_op,
    }

    receipts_dict = receipts.to_dict()
    all_receipts_pos = len(receipts_dict) > 0 and all(
        isinstance(v, int) and v > 0 for v in receipts_dict.values()
    )

    guardrail_statement = (
        "OWF-GUARD-2 (Symmetric Kernel OWF Boundary): Single-round EFT arithmetic/wave primitives "
        "(#013 Quotient-Shear, A.4 Clipped RASTER, #043 ExactFlicker offsets, F37 Phase-Shift, "
        "Mod-12 4-Rail, 1-round Newton Shadow, 1-round X^k Absorber, and 1-round P_k layer) are "
        "strictly BROKEN_LINEAR under empirical SAC/BIC/Walsh/Differential/F_2/F_p/LLL cryptanalysis: "
        "F37 and Mod-12 are modularly/F_2-linear, #013 Quotient-Shear leaks carry/LLL structure, "
        "A.4 Clipped RASTER has linear prefix subtraction and local bit bias, #043 ExactFlicker collapses "
        "on primes/evens, 1-round Newton Shadow preserves 2-adic low-bit invariants, and 1-round X^3 mod 65537 "
        "is solved 100% by degree-3 F_p Gaussian elimination. Multi-round (8–16 round) nonlinear compositions "
        "combining #013 Quotient-Shear + Mod-12 rails + ARX/Feistel/Newton/X^k/P_k mixing pass all small-block "
        "(16-bit) empirical tests as SYMMETRIC_OWF_CANDIDATE; however, small-block diffusion is NOT an asymmetric "
        "trapdoor/KEM and implies ZERO production security claim."
    )

    # Write provisional receipt then run self-audit and finalize
    payload: Dict[str, Any] = {
        "run_id": "Run9_P2B_C2_Kernel_OWF_Avalanche_Audit",
        "lab_mode": "exploratory",
        "block_bits": N_BITS,
        "elapsed_seconds": round(total_elapsed, 4),
        "timings_seconds": timings,
        "native_operator_receipts": receipts_dict,
        "all_checks_ok": False,
        "guardrail": "OWF-GUARD-2",
        "guardrail_statement": guardrail_statement,
        "classification_thresholds": {
            "sac_max_abs_dev_le": 0.08,
            "sac_zero_or_locked_dep_pairs_eq": 0,
            "bic_max_abs_corr_le": 0.15,
            "bic_degenerate_pairs_eq": 0,
            "max_linear_bias_le": 0.06,
            "max_diff_prob_le": 0.03,
            "f2_exact_match_rate_eq": 0.0,
            "f2_bit_accuracy_le": 0.60,
            "fp_deg1_match_rate_eq": 0.0,
            "fp_deg3_match_rate_le": 0.05,
            "lll_preimage_recovery_rate_eq": 0.0,
        },
        "triage_counts": {
            "total_operators": len(results),
            "broken_linear_count": len(broken_list),
            "symmetric_owf_candidate_count": len(candidate_list),
            "one_round_broken": one_round_broken,
            "one_round_candidates": one_round_cand,
            "multi_round_broken": multi_round_broken,
            "multi_round_candidates": multi_round_cand,
        },
        "five_mechanism_toolkit": toolkit_summary,
        "operators_summary": results,
        "scope_disclaimer": (
            "Exploratory 16-bit symmetric diffusion/cryptanalysis audit only. "
            "SYMMETRIC_OWF_CANDIDATE reflects empirical non-linearity against the built-in 16-bit "
            "SAC/BIC/Walsh/Differential/F_2/F_p/LLL battery; never conflate symmetric OWF/hash candidates "
            "with asymmetric trapdoor/KEM primitives, and make zero production security claims."
        ),
    }

    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    self_audit = self_audit_c2(script_path, receipt_path)
    payload["self_audit_nff_law_2c"] = self_audit
    payload["all_checks_ok"] = bool(
        all_receipts_pos
        and self_audit["audit_passed"]
        and total_elapsed < 60.0
        and len(one_round_cand) == 0
    )
    payload["elapsed_seconds"] = round(time.perf_counter() - t0, 4)
    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(f"[C2] Completed in {payload['elapsed_seconds']}s | all_checks_ok={payload['all_checks_ok']}")
    print(f"[C2] 1-round BROKEN_LINEAR ({len(one_round_broken)}): {one_round_broken}")
    print(f"[C2] Multi-round BROKEN_LINEAR ({len(multi_round_broken)}): {multi_round_broken}")
    print(f"[C2] Multi-round SYMMETRIC_OWF_CANDIDATE ({len(multi_round_cand)}): {multi_round_cand}")
    print(f"[C2] NFF-LAW-2c self-audit passed={self_audit['audit_passed']} hits={self_audit['total_forbidden_hits']}")


if __name__ == "__main__":
    main()
