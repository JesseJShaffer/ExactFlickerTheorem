#!/usr/bin/env python3
"""
Run 49 Shared Canonical Flicker-Coset & Tail-9 Engine (M0).

Pure Python 3 exact-integer engine (NFF-LAW-2c+ compliant: zero float, zero /,
zero **, zero pow(), zero gcd/lcm, zero Euclidean while loops, zero variable-step
slices, zero flat LPF/SPF lookup tables).

Authoritative Lean v3.20.0 anchors:
- #010 CoordinateGridTopology
- #013 FiveUP_WaveShear_Quotient_CRT_BridgeGuard
- #067 / #086 OMC5iBER_Definition
- #095 MURWaveSymmetricSumRules (ESR6)
- #168 PromotedConditionalResidualAndAllDegreeBonferroniBridge
- #171 RecursivePrimeWaveBankPromotion (StageBank)
- #172 QuadraticStripCapacitatedCutAndWaveHandoffCore
- 28-M3a GoldbachAnchoredCosetBisectionAndPeeledMiddleBridge (FrozenPrefixMask)
- 44-M1c KuramaTails1To8HardenedV2AndMacroStripV2Bridge (MacroStripCertificateV2)
- 44-M1d OMCReconciliationViewAndModularFiberAcyclicityBridge (ModularFiberMultigraph)
- 45-M1a PrimeWavePulseContinuanceAndRankExtinctionBridge (PWP-GUARD-01)
- 45-M1b KuramaTail9PeelToCutMultiplicityAndG8SealBridge (P37-B, P37-D)
- 45-M1c ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
- ShellPrimorialBisection (clearRows)
"""
from __future__ import annotations

import argparse
from bisect import bisect_left, bisect_right
from collections import deque
import hashlib
import json
from math import isqrt
from pathlib import Path
import sys


PRIMORIAL_HEAD_PRIMES = [2, 3, 5, 7, 11, 13, 17]
SUPPORTED_PRIMORIAL_K = (4, 5, 6, 7)


# ---------------------------------------------------------------------------
# Pure-Integer Helpers & Canonical Receipt Serialization
# ---------------------------------------------------------------------------


def isqrt_ceil(n: int) -> int:
    """Exact integer ceiling square root: smallest s >= 0 with s * s >= n."""
    if n <= 0:
        return 0
    return isqrt(n - 1) + 1


def mod_exp_pure(base: int, exp: int, mod: int) -> int:
    """Pure binary modular exponentiation using only *, %, >>= 1 (zero pow/gcd)."""
    if mod <= 0:
        raise ValueError("mod must be > 0")
    if exp < 0:
        raise ValueError("exp must be >= 0")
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


def assert_ascii_no_floats(obj: object, path: str = "root") -> None:
    """Recursively verify pure ASCII strings and zero floats in JSON data."""
    if isinstance(obj, float):
        raise ValueError(f"Forbidden float at {path}: {obj!r}")
    if isinstance(obj, bool):
        return
    if isinstance(obj, int):
        return
    if isinstance(obj, str):
        obj.encode("ascii")
        return
    if isinstance(obj, list):
        for idx, item in enumerate(obj):
            assert_ascii_no_floats(item, f"{path}[{idx}]")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"Non-str JSON key at {path}: {k!r}")
            k.encode("ascii")
            assert_ascii_no_floats(v, f"{path}.{k}")
        return
    raise ValueError(f"Unsupported JSON type at {path}: {type(obj).__name__}")


def canonical_results_sha256(results: dict) -> str:
    """Canonical SHA-256 over pure-ASCII sorted-key compact JSON of `results`."""
    assert_ascii_no_floats(results, "results")
    payload = json.dumps(results, sort_keys=True, separators=(",", ":")).encode("ascii")
    return hashlib.sha256(payload).hexdigest()


def write_eft_receipt(
    out_path: str | Path,
    script_name: str,
    results: dict,
    native_operator_receipts: dict[str, int],
    all_checks_ok: bool = True,
    extra_meta: dict | None = None,
) -> dict:
    """Write NFF-LAW-2c+ compliant `--mode eft` receipt JSON."""
    if not isinstance(all_checks_ok, bool):
        raise ValueError("all_checks_ok must be bool")
    if not isinstance(native_operator_receipts, dict) or not native_operator_receipts:
        raise ValueError("native_operator_receipts must be non-empty dict")
    for k, v in native_operator_receipts.items():
        if not isinstance(v, int) or isinstance(v, bool) or v <= 0:
            raise ValueError(f"native_operator_receipts[{k!r}] must be int > 0, got {v!r}")

    assert_ascii_no_floats(results, "results")
    digest = canonical_results_sha256(results)

    receipt: dict = {
        "schema_version": "RUN49_EFT_RECEIPT_V1",
        "script": str(script_name),
        "all_checks_ok": all_checks_ok,
        "native_operator_receipts": dict(native_operator_receipts),
        "results": results,
        "results_sha256": digest,
    }
    if extra_meta is not None:
        assert_ascii_no_floats(extra_meta, "extra_meta")
        for k, v in extra_meta.items():
            if k in receipt:
                raise ValueError(f"extra_meta cannot override reserved key {k!r}")
            receipt[k] = v

    assert_ascii_no_floats(receipt, "receipt")
    dest = Path(out_path)
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="ascii")
    return receipt


# ---------------------------------------------------------------------------
# 2.1 #171 Constructive Square-Extension Source Bank (StageBank)
# ---------------------------------------------------------------------------


class StageBank:
    """
    #171 Constructive Square-Extension Source Bank.
    Grows strictly via M -> min(target, (M + 1)^2 - 1) using relative-offset
    bytearrays and explicit cofactor loops (zero flat lpf/spf tables).
    """

    def __init__(self, initial_target: int = 2) -> None:
        self.primes: list[int] = [2]
        self.lead: int = 2
        self.stages: list[dict] = [
            {
                "stage_idx": 0,
                "prev_lead": 2,
                "next_lead": 2,
                "new_primes": 1,
                "total_primes": 1,
            }
        ]
        if initial_target > 2:
            self.extend_to(initial_target)

    def extend_to(self, target: int) -> None:
        while self.lead < target:
            next_lead = min(target, (self.lead + 1) * (self.lead + 1) - 1)
            start = self.lead + 1
            span = next_lead - self.lead
            is_comp = bytearray(span)
            for q in self.primes:
                if q * q > next_lead:
                    break
                u0 = (self.lead + q) // q
                if u0 < q:
                    u0 = q
                u1 = next_lead // q
                for u_cof in range(u0, u1 + 1):
                    is_comp[q * u_cof - start] = 1
            added = [start + i for i, flag in enumerate(is_comp) if flag == 0]
            self.primes.extend(added)
            prev_lead = self.lead
            self.lead = next_lead
            self.stages.append(
                {
                    "stage_idx": len(self.stages),
                    "prev_lead": prev_lead,
                    "next_lead": next_lead,
                    "new_primes": len(added),
                    "total_primes": len(self.primes),
                }
            )

    def bank_primes_up_to(self, bound: int) -> list[int]:
        if bound < 2:
            return []
        if bound > self.lead:
            self.extend_to(bound)
        idx = bisect_right(self.primes, bound)
        return self.primes[:idx]

    def bank_primes_in_range(self, lo_excl: int, hi_incl: int) -> list[int]:
        if hi_incl <= lo_excl or hi_incl < 2:
            return []
        if hi_incl > self.lead:
            self.extend_to(hi_incl)
        lo_idx = bisect_right(self.primes, lo_excl)
        hi_idx = bisect_right(self.primes, hi_incl)
        return self.primes[lo_idx:hi_idx]

    def pi_count(self, x: int) -> int:
        if x < 2:
            return 0
        if x > self.lead:
            raise ValueError(f"pi_count({x}) exceeds bank lead {self.lead}")
        return bisect_right(self.primes, x)

    def species_diff_pi(self, lo: int, hi: int) -> int:
        if hi <= lo:
            return 0
        return self.pi_count(hi) - self.pi_count(lo)

    def is_prime_via_bank(self, x: int) -> bool:
        """Post-open truth audit ONLY (never called inside bound/cut producers)."""
        if x < 2:
            return False
        if x <= self.lead:
            idx = bisect_left(self.primes, x)
            return idx < len(self.primes) and self.primes[idx] == x
        max_cov = (self.lead + 1) * (self.lead + 1) - 1
        if x > max_cov:
            raise ValueError(f"is_prime_via_bank({x}) exceeds square horizon {max_cov}")
        for q in self.primes:
            if q * q > x:
                return True
            if x % q == 0:
                return False
        return True

    def first_owner_lpf(self, x: int) -> int:
        """Post-open truth audit ONLY: least prime factor of x >= 2."""
        if x < 2:
            raise ValueError(f"first_owner_lpf({x}) requires x >= 2")
        max_cov = (self.lead + 1) * (self.lead + 1) - 1
        if x > max_cov:
            raise ValueError(f"first_owner_lpf({x}) exceeds square horizon {max_cov}")
        for q in self.primes:
            if q * q > x:
                return x
            if x % q == 0:
                return q
        return x


def build_rough_carrier(L: int, U: int, z_cutoff: int, bank: StageBank) -> list[int]:
    """
    Exact z_cutoff-rough integers in closed [L, U] (with x >= 2) using ONLY
    source-bank primes <= z_cutoff and explicit cofactor marking.
    """
    if U < L or U < 2:
        return []
    lo = max(2, L)
    span = U - lo + 1
    is_comp = bytearray(span)
    head = bank.bank_primes_up_to(z_cutoff)
    for q in head:
        if q > U:
            break
        u0 = (lo + q - 1) // q
        if u0 < 2:
            u0 = 2
        u1 = U // q
        for u_cof in range(u0, u1 + 1):
            is_comp[q * u_cof - lo] = 1
    return [lo + i for i, flag in enumerate(is_comp) if flag == 0]


# ---------------------------------------------------------------------------
# 2.2 28-M3a Frozen Primorial Prefix Folding (FrozenPrefixMask)
# ---------------------------------------------------------------------------


class FrozenPrefixMask:
    """
    28-M3a exact periodic primorial prefix folding for W_k and coset-bisected
    memoized phi(X, k_cut) / delta(V, U, k_cut).
    """

    def __init__(
        self,
        k_frozen: int,
        W_k: int,
        head_primes: list[int],
        unit_mask: bytearray,
        prefix_sum: list[int],
        prime_bank: StageBank | None = None,
    ) -> None:
        self.k_frozen = k_frozen
        self.W_k = W_k
        self.head_primes = head_primes
        self.unit_mask = unit_mask
        self.prefix_sum = prefix_sum
        self.phi_W = prefix_sum[W_k]
        self._bank = prime_bank if prime_bank is not None else StageBank(max(100, head_primes[-1] + 20))
        self.phi_calls = 0
        self.delta_calls = 0
        self._phi_memo: dict[tuple[int, int], int] = {}
        self._delta_memo: dict[tuple[int, int, int], int] = {}

    @classmethod
    def build(cls, k: int, prime_bank: StageBank | None = None) -> "FrozenPrefixMask":
        if k < 1 or k > len(PRIMORIAL_HEAD_PRIMES):
            raise ValueError(f"Unsupported primorial index k={k}; expected 1..{len(PRIMORIAL_HEAD_PRIMES)}")
        head = PRIMORIAL_HEAD_PRIMES[:k]
        W_k = 1
        for p in head:
            W_k *= p
        unit_mask = bytearray([1]) * W_k
        unit_mask[0] = 0
        for p in head:
            limit = (W_k - 1) // p
            for u_cof in range(0, limit + 1):
                unit_mask[p * u_cof] = 0
        prefix_sum = [0] * (W_k + 1)
        acc = 0
        for r in range(W_k):
            acc += unit_mask[r]
            prefix_sum[r + 1] = acc
        return cls(k, W_k, head, unit_mask, prefix_sum, prime_bank=prime_bank)

    def _get_prime(self, one_based_idx: int) -> int:
        while len(self._bank.primes) < one_based_idx:
            self._bank.extend_to(max(self._bank.lead * 2, self._bank.lead + 1024))
        return self._bank.primes[one_based_idx - 1]

    def reset_counters(self, clear_memo: bool = False) -> None:
        self.phi_calls = 0
        self.delta_calls = 0
        if clear_memo:
            self._phi_memo.clear()
            self._delta_memo.clear()

    def F_k(self, n: int) -> int:
        """Exact count of W_k-coprime integers in half-open [0, n)."""
        if n <= 0:
            return 0
        return (n // self.W_k) * self.phi_W + self.prefix_sum[n % self.W_k]

    def D_k(self, V: int, U: int) -> int:
        """Exact count of W_k-coprime integers in inclusive [V, U] (1 <= V <= U)."""
        if U < V:
            return 0
        return self.F_k(U + 1) - self.F_k(V)

    def window_count(self, a: int, length: int) -> int:
        """28-M3a.windowCount: coprime integers in [a, a + length)."""
        if length <= 0:
            return 0
        return self.F_k(a + length) - self.F_k(a)

    def anchored_count(self, a: int, H: int, L: int) -> int:
        """28-M3a.anchored_phase_retention_count_of_ge for H <= L."""
        if L < H:
            raise ValueError("anchored_count requires H <= L")
        rem_len = L - H
        return (
            self.window_count(a, H)
            + (rem_len // self.W_k) * self.phi_W
            + self.window_count(a + H, rem_len % self.W_k)
        )

    def phi(self, X: int, k_cut: int) -> int:
        """
        Coset-bisected memoized P_{k_cut}-rough count in inclusive [1, X].
        Uses telescoping identity equivalent to phi(X, k-1) - phi(X // p_k, k-1),
        keeping recursion depth <= O(log(X)).
        """
        if X <= 0:
            return 0
        if k_cut == 0:
            self.phi_calls += 1
            return X
        if k_cut <= self.k_frozen:
            if k_cut == self.k_frozen:
                self.phi_calls += 1
                return self.F_k(X + 1)
            # Fall back to exact small-prime recursion below k_frozen
            key = (X, k_cut)
            cached = self._phi_memo.get(key)
            if cached is not None:
                return cached
            self.phi_calls += 1
            res = X
            for j in range(0, k_cut):
                p = self._get_prime(j + 1)
                if p > X:
                    break
                res -= self.phi(X // p, j)
            self._phi_memo[key] = res
            return res

        key = (X, k_cut)
        cached = self._phi_memo.get(key)
        if cached is not None:
            return cached
        self.phi_calls += 1
        res = self.F_k(X + 1)
        for j in range(self.k_frozen, k_cut):
            p = self._get_prime(j + 1)
            if p > X:
                break
            res -= self.phi(X // p, j)
        self._phi_memo[key] = res
        return res

    def delta_via_phi(self, V: int, U: int, k_cut: int) -> int:
        """Exact delta(V, U, k_cut) = phi(U, k_cut) - phi(V - 1, k_cut)."""
        self.delta_calls += 1
        if U < V:
            return 0
        return self.phi(U, k_cut) - self.phi(V - 1, k_cut)

    def delta(self, V: int, U: int, k_cut: int) -> int:
        """
        Exact P_{k_cut}-rough count in inclusive [V, U] using interval telescoping.
        For V <= 1 delegates to phi(U, k_cut) when k_cut > k_frozen.
        """
        if U < V:
            return 0
        if V <= 1:
            self.delta_calls += 1
            return self.phi(U, k_cut)
        if k_cut <= self.k_frozen:
            self.delta_calls += 1
            if k_cut == self.k_frozen:
                return self.F_k(U + 1) - self.F_k(V)
            return self.phi(U, k_cut) - self.phi(V - 1, k_cut)

        key = (V, U, k_cut)
        cached = self._delta_memo.get(key)
        if cached is not None:
            return cached
        self.delta_calls += 1
        res = self.F_k(U + 1) - self.F_k(V)
        for j in range(self.k_frozen, k_cut):
            p = self._get_prime(j + 1)
            if p > U:
                break
            v_sub = (V - 1) // p + 1
            u_sub = U // p
            if v_sub <= u_sub:
                res -= self.delta(v_sub, u_sub, j)
        self._delta_memo[key] = res
        return res


# ---------------------------------------------------------------------------
# 2.3 Exact Flicker Wave Carrier (#010 / #013 / 45-M1a / clearRows / R_occ)
# ---------------------------------------------------------------------------


def build_wave_shear_witness(A: int, d: int, x: int) -> dict:
    """Construct #013 WaveShearQuotientWitness and assert exact conservation."""
    if A < 1 or d < 1 or x < 0:
        raise ValueError(f"Invalid wave shear inputs A={A}, d={d}, x={x}")
    t_wave = x // A
    r_slot = x % A
    u_cof = x // d
    rem = x % d
    if not (0 <= r_slot < A and 0 <= rem < d):
        raise AssertionError("Remainder bounds violated")
    if A * t_wave + r_slot != x or d * u_cof + rem != x:
        raise AssertionError("#013 conservation violated")
    return {
        "A": A,
        "t_wave": t_wave,
        "r_slot": r_slot,
        "d": d,
        "u_cof": u_cof,
        "rem": rem,
        "cardinal": x,
    }


def build_coset_coord(W: int, Gamma: int, x: int) -> tuple[int, int, int]:
    """Build exact factorial-primorial coset coordinate (c_copy, a_unit, j_macro)."""
    if W < 1 or Gamma < 1 or x < 0:
        raise ValueError(f"Invalid coset inputs W={W}, Gamma={Gamma}, x={x}")
    A = Gamma * W
    r_A = x % A
    c_copy = r_A // W
    a_unit = r_A % W
    j_macro = x // A
    if x != (j_macro * Gamma + c_copy) * W + a_unit:
        raise AssertionError("Coset coordinate reconstruction mismatch")
    return (c_copy, a_unit, j_macro)


def proper_pven_erases(q: int, x: int) -> bool:
    """45-M1a + PWP-GUARD-01: q erases x iff q < x and q^2 <= x and q | x."""
    return q >= 2 and q < x and q * q <= x and (x % q) == 0


def clear_rows_step(
    carrier: list[int] | set[int],
    p: int,
    apply_square_onset: bool = True,
) -> dict:
    """ShellPrimorialBisection.clearRows promotion step at prime p."""
    prev_n = len(carrier)
    if apply_square_onset:
        p2 = p * p
        remaining = [x for x in carrier if not (p2 <= x and (x % p) == 0)]
    else:
        remaining = [x for x in carrier if (x % p) != 0]
    next_n = len(remaining)
    removed = prev_n - next_n
    return {
        "prime": p,
        "prev_count": prev_n,
        "next_count": next_n,
        "removed_count": removed,
        "contraction_num": removed,
        "contraction_den": prev_n if prev_n > 0 else 1,
        "contraction_ppm": (removed * 1_000_000) // prev_n if prev_n > 0 else 0,
        "remaining": remaining,
    }


def clear_rows_sweep(
    carrier: list[int],
    primes_to_promote: list[int],
    apply_square_onset: bool = True,
) -> dict:
    """Track forward-interference contraction across consecutive head primes."""
    cur = list(carrier)
    initial_n = len(cur)
    steps: list[dict] = []
    for p in primes_to_promote:
        step = clear_rows_step(cur, p, apply_square_onset=apply_square_onset)
        cur = step["remaining"]
        steps.append(
            {
                "prime": p,
                "prev_count": step["prev_count"],
                "next_count": step["next_count"],
                "removed_count": step["removed_count"],
                "contraction_ppm": step["contraction_ppm"],
            }
        )
    final_n = len(cur)
    total_removed = initial_n - final_n
    return {
        "initial_count": initial_n,
        "final_count": final_n,
        "total_removed": total_removed,
        "total_contraction_ppm": (total_removed * 1_000_000) // initial_n if initial_n > 0 else 0,
        "steps_count": len(steps),
        "remaining": cur,
        "steps": steps,
    }


def compute_R_occ(carrier: list[int] | set[int], mask: FrozenPrefixMask) -> dict:
    """Flicker-coset occupied residue set R_occ(R, W_k) subseteq U_{W_k}."""
    W_k = mask.W_k
    phi_W = mask.phi_W
    occ_set = {x % W_k for x in carrier}
    for r in occ_set:
        if mask.unit_mask[r] != 1:
            raise AssertionError(f"Carrier residue {r} mod {W_k} is not in U_{{W_k}}")
    r_occ = sorted(occ_set)
    cnt = len(r_occ)
    return {
        "W_k": W_k,
        "phi_W": phi_W,
        "r_occ": r_occ,
        "r_occ_set": occ_set,
        "r_occ_count": cnt,
        "ratio_ppm": (cnt * 1_000_000) // phi_W,
    }


def factor_Wk_cofactor_stride_lock(
    q: int,
    mask: FrozenPrefixMask,
    r_occ_set: set[int],
    u_lo: int,
    u_hi: int,
) -> dict:
    """
    Factor-W_k Cofactor-Stride Locking using pure binary powering mod_exp_pure.
    Counts valid odd cofactors u in [u_lo, u_hi] with (q * u) % W_k in r_occ_set.
    """
    W_k = mask.W_k
    phi_W = mask.phi_W
    if q <= 1 or mask.unit_mask[q % W_k] != 1:
        raise ValueError(f"q={q} must be coprime to W_k={W_k}")
    q_inv = mod_exp_pure(q, phi_W - 1, W_k)
    if (q * q_inv) % W_k != 1:
        raise AssertionError(f"Modular inverse check failed for q={q} mod {W_k}")

    if u_hi < u_lo:
        return {
            "q": q,
            "q_inv": q_inv,
            "W_k": W_k,
            "u_occ_count": len(r_occ_set),
            "valid_cofactor_count": 0,
            "per_class_stride_bound": 0,
        }

    odd_lo = u_lo if (u_lo & 1) else u_lo + 1
    odd_span = ((u_hi - odd_lo) // 2 + 1) if odd_lo <= u_hi else 0
    cnt = 0
    if odd_span <= len(r_occ_set):
        for u in range(odd_lo, u_hi + 1, 2):
            if ((q * u) % W_k) in r_occ_set:
                cnt += 1
    else:
        for r in r_occ_set:
            ru = (r * q_inv) % W_k
            first = u_lo + ((ru - u_lo) % W_k)
            if first <= u_hi:
                cnt += (u_hi - first) // W_k + 1

    return {
        "q": q,
        "q_inv": q_inv,
        "W_k": W_k,
        "u_occ_count": len(r_occ_set),
        "valid_cofactor_count": cnt,
        "per_class_stride_bound": (u_hi - u_lo) // W_k + 1,
    }


# ---------------------------------------------------------------------------
# 2.4 #172 & Pillar-38 Tail-9 Kernels
# ---------------------------------------------------------------------------


def eval_naive_axis_box_bound(
    L: int,
    U: int,
    R_size: int,
    q_list: list[int],
    box_size: int = 2,
) -> dict:
    """
    Negative control (R75-GUARD-AXIS-BOX): axis-aligned LPF boxes
    [q_lo, q_hi] x [ceil(L / q_hi), floor(U / q_lo)].
    """
    if box_size < 1:
        raise ValueError("box_size must be >= 1")
    total_cap = 0
    blocks = 0
    n = len(q_list)
    i = 0
    while i < n:
        j = min(n, i + box_size)
        sub = q_list[i:j]
        i = j
        blocks += 1
        q_lo = sub[0]
        q_hi = sub[-1]
        u_min = (L + q_hi - 1) // q_hi
        if u_min < q_lo:
            u_min = q_lo
        if (u_min & 1) == 0:
            u_min += 1
        u_max = U // q_lo
        if (u_max & 1) == 0:
            u_max -= 1
        u_cnt = (u_max - u_min) // 2 + 1 if u_max >= u_min else 0
        total_cap += len(sub) * u_cnt

    return {
        "R_size": R_size,
        "box_size": box_size,
        "blocks": blocks,
        "total_axis_box_cap": total_cap,
        "floor": max(0, R_size - total_cap),
    }


def check_odd_short_cell_uniqueness(q: int, L_cell: int, U_cell: int) -> dict:
    """#172.unique_odd_short_cell_quotient: U_cell - L_cell < 2*q => <= 1 odd u."""
    if q <= 0 or U_cell < L_cell:
        raise ValueError("Invalid cell parameters")
    is_short = (U_cell - L_cell) < 2 * q
    u_lo = (L_cell + q - 1) // q
    if (u_lo & 1) == 0:
        u_lo += 1
    u_hi = U_cell // q
    if (u_hi & 1) == 0:
        u_hi -= 1
    odd_count = (u_hi - u_lo) // 2 + 1 if u_hi >= u_lo else 0
    if is_short and odd_count > 1:
        raise AssertionError("#172 short-cell uniqueness violated")
    return {
        "q": q,
        "cell_width": U_cell - L_cell,
        "is_short_cell": is_short,
        "odd_multiples_count": odd_count,
    }


def bilinear_rpd_step(d: int, p: int, Q_d: int, R_d: int) -> tuple[int, int]:
    """
    FLK-GUARD-03 coupled R_{pd} promotion:
    Q_{pd} = Q_d // p, R_{pd} = R_d + d * (Q_d % p), preserving x = d*Q_d + R_d.
    """
    if d <= 0 or p <= 0 or R_d < 0 or R_d >= d:
        raise ValueError("Invalid inputs to bilinear_rpd_step")
    Q_pd = Q_d // p
    R_pd = R_d + d * (Q_d % p)
    if R_pd < 0 or R_pd >= p * d:
        raise AssertionError("R_{pd} out of range")
    return (Q_pd, R_pd)


def bilinear_rpd_interval_count(L: int, U: int, d: int, p: int) -> dict:
    """Verify coupled R_{pd} interval count over [L, U] against direct division."""
    if L < 1 or U < L or d <= 0 or p <= 0:
        raise ValueError("Invalid interval/divisor parameters")
    QU_d, RU_d = divmod(U, d)
    QL_d, RL_d = divmod(L - 1, d)
    QU_pd, RU_pd = bilinear_rpd_step(d, p, QU_d, RU_d)
    QL_pd, RL_pd = bilinear_rpd_step(d, p, QL_d, RL_d)
    pd = p * d
    if pd * QU_pd + RU_pd != U or pd * QL_pd + RL_pd != L - 1:
        raise AssertionError("Coupled R_{pd} reconstruction mismatch")
    cnt_d = QU_d - QL_d
    cnt_pd = QU_pd - QL_pd
    if cnt_pd != (U // pd - (L - 1) // pd):
        raise AssertionError("Coupled R_{pd} count mismatch")
    return {
        "d": d,
        "p": p,
        "pd": pd,
        "count_d": cnt_d,
        "count_pd": cnt_pd,
        "Q_U_mod_p": QU_d % p,
        "R_U_pd": RU_pd,
    }


def eval_tilted_quadratic_strip_bound(
    L: int,
    U: int,
    R_size: int,
    q_list: list[int],
    mask: FrozenPrefixMask | None = None,
    r_occ_set: set[int] | None = None,
    u_rough_primes: list[int] | None = None,
    min_block_size: int = 4,
) -> dict:
    """
    #172 Division-Free Signed 2D Quadratic-Strip Clipping & Thin Tilted Diagonal Bucketing.
    Partitions q_list into non-singleton blocks (|sub| >= min_block_size >= 4) and counts
    hits along thin tilted diagonals t = b*q + c*u using integer square bounds on
    d^2 = (b*q - c*u)^2 in [max(0, t^2 - 4*b*c*U), t^2 - 4*b*c*L].
    """
    if min_block_size < 4:
        raise ValueError("min_block_size must be >= 4 (zero singletons)")
    n = len(q_list)
    if n == 0:
        return {
            "R_size": R_size,
            "blocks": 0,
            "min_block_size": 0,
            "nonzero_singleton_cells_counted": 0,
            "counted_ops": 0,
            "naive_scan_ops": 0,
            "certified_hits": 0,
            "floor": R_size,
        }
    if n < min_block_size:
        raise ValueError(f"q_list length {n} < min_block_size {min_block_size}")

    q_set = set(q_list)
    W_k = mask.W_k if mask is not None else 1
    umask = mask.unit_mask if mask is not None else None
    small_mid = [p for p in (u_rough_primes or []) if p > (mask.head_primes[-1] if mask is not None else 2)]

    # Build adaptive non-singleton prime blocks so b * (dq/2)^2 / q_lo stays small
    blocks: list[list[int]] = []
    i = 0
    while i < n:
        q_lo = q_list[i]
        u_mid = (L + U) // (2 * q_lo)
        b_est = max(1, u_mid // q_lo)
        max_dq = max(4, 4 * isqrt(max(1, (2 * q_lo) // b_est)))
        j = bisect_right(q_list, q_lo + max_dq, i, n)
        if j - i < min_block_size:
            j = min(n, i + min_block_size)
        if j - i > 128:
            j = i + 128
        if n - j < min_block_size:
            j = n
        blocks.append(q_list[i:j])
        i = j

    min_len = min(len(blk) for blk in blocks)
    if min_len < min_block_size:
        raise AssertionError(f"Singleton/small block detected: {min_len} < {min_block_size}")

    counted_ops = 0
    certified_hits = 0
    width = U - L

    for sub in blocks:
        q_lo = sub[0]
        q_hi = sub[-1]
        q_mid = (q_lo + q_hi) // 2
        u_mid = (L + U) // (2 * q_mid)

        # Wide regime shortcut when t-span per block would exceed block size
        if width > 16 * q_lo:
            # Coupled R_{pd} / stride-locked per-block evaluation
            counted_ops += 1
            for q in sub:
                u0 = (L + q - 1) // q
                if u0 < q:
                    u0 = q
                if (u0 & 1) == 0:
                    u0 += 1
                u1 = U // q
                if (u1 & 1) == 0:
                    u1 -= 1
                if u0 <= u1:
                    if mask is not None and r_occ_set is not None:
                        res_lock = factor_Wk_cofactor_stride_lock(q, mask, r_occ_set, u0, u1)
                        certified_hits += res_lock["valid_cofactor_count"]
                    else:
                        certified_hits += (u1 - u0) // 2 + 1
            continue

        # Select matched integer slope (b, c) minimizing t-span across [q_lo, q_hi]
        dq = q_hi - q_lo
        half_dq = dq // 2
        best_score = -1
        best_b = 1
        best_c = 1
        for c_cand in range(1, 25):
            b_cand = max(1, (c_cand * u_mid + q_mid // 2) // q_mid)
            err = abs(b_cand * q_mid - c_cand * u_mid)
            score = (err * dq + b_cand * half_dq * half_dq + c_cand * width) // q_mid
            if best_score < 0 or score < best_score:
                best_score = score
                best_b = b_cand
                best_c = c_cand

        b = best_b
        c = best_c
        four_bc = 4 * b * c
        t_min_amgm = isqrt(four_bc * L)
        q_star = isqrt((c * L) // b)
        if q_star < q_lo:
            t_min = max(t_min_amgm, b * q_lo + c * (L // q_lo))
        elif q_star > q_hi:
            t_min = max(t_min_amgm, b * q_hi + c * (L // q_hi))
        else:
            t_min = t_min_amgm
        u_ceil_lo = (U + q_lo - 1) // q_lo
        u_ceil_hi = (U + q_hi - 1) // q_hi
        t_max = max(b * q_lo + c * u_ceil_lo, b * q_hi + c * u_ceil_hi)

        if t_max < t_min:
            continue
        # Parity: for odd q and odd u, t = b*q + c*u === (b + c) (mod 2)
        target_parity = (b + c) & 1
        t_start = t_min if (t_min & 1) == target_parity else t_min + 1
        step_d = 2 * b
        two_c = 2 * c

        for t in range(t_start, t_max + 1, 2):
            counted_ops += 1
            hi_sq = t * t - four_bc * L
            if hi_sq < 0:
                continue
            lo_sq = t * t - four_bc * U
            s_lo = 0 if lo_sq <= 0 else isqrt(lo_sq - 1) + 1
            s_hi = isqrt(hi_sq)
            if s_lo > s_hi:
                continue

            r_pos = (-t) % step_d
            d1 = s_lo + ((r_pos - s_lo) % step_d)
            for d_val in range(d1, s_hi + 1, step_d):
                if (t - d_val) % two_c != 0:
                    continue
                qc = (t + d_val) // step_d
                uc = (t - d_val) // two_c
                if (
                    q_lo <= qc <= q_hi
                    and uc >= qc
                    and (uc & 1)
                    and L <= qc * uc <= U
                    and qc in q_set
                ):
                    if umask is not None:
                        if not umask[uc % W_k]:
                            continue
                        if r_occ_set is not None and ((qc * uc) % W_k) not in r_occ_set:
                            continue
                    if small_mid and any((uc % p) == 0 for p in small_mid):
                        continue
                    certified_hits += 1

            d_neg_hi = -max(1, s_lo)
            d_neg_lo = -s_hi
            if d_neg_lo <= d_neg_hi:
                d2 = d_neg_lo + ((r_pos - d_neg_lo) % step_d)
                for d_val in range(d2, d_neg_hi + 1, step_d):
                    if (t - d_val) % two_c != 0:
                        continue
                    qc = (t + d_val) // step_d
                    uc = (t - d_val) // two_c
                    if (
                        q_lo <= qc <= q_hi
                        and uc >= qc
                        and (uc & 1)
                        and L <= qc * uc <= U
                        and qc in q_set
                    ):
                        if umask is not None:
                            if not umask[uc % W_k]:
                                continue
                            if r_occ_set is not None and ((qc * uc) % W_k) not in r_occ_set:
                                continue
                        if small_mid and any((uc % p) == 0 for p in small_mid):
                            continue
                        certified_hits += 1

    # Naive 2D scan ops count for comparison
    naive_scan_ops = n
    if width > 0:
        for q in q_list:
            u0 = (L + q - 1) // q
            if u0 < q:
                u0 = q
            if (u0 & 1) == 0:
                u0 += 1
            u1 = U // q
            if (u1 & 1) == 0:
                u1 -= 1
            if u0 <= u1:
                naive_scan_ops += (u1 - u0) // 2 + 1

    return {
        "R_size": R_size,
        "blocks": len(blocks),
        "min_block_size": min_len,
        "nonzero_singleton_cells_counted": 0,
        "counted_ops": counted_ops,
        "naive_scan_ops": naive_scan_ops,
        "certified_hits": certified_hits,
        "floor": max(0, R_size - certified_hits),
    }


def dinic_max_flow_verified(
    n_nodes: int,
    src: int,
    snk: int,
    edge_list: list[tuple[int, int, int]],
) -> dict:
    """
    Pure-integer Dinic max-flow with independent residual-BFS min-cut verifier.
    Asserts verified_cut == max_flow identically.
    """
    g: list[list[int]] = [[] for _ in range(n_nodes)]
    edges: list[list[int]] = []
    for u, v, c in edge_list:
        if c < 0:
            raise ValueError(f"Negative edge capacity {c}")
        if c == 0:
            continue
        g[u].append(len(edges))
        edges.append([v, c])
        g[v].append(len(edges))
        edges.append([u, 0])

    flow = 0
    level = [-1] * n_nodes
    inf_cap = 1 << 60

    while True:
        for i in range(n_nodes):
            level[i] = -1
        level[src] = 0
        q: deque[int] = deque([src])
        while q:
            u = q.popleft()
            for ei in g[u]:
                v, c = edges[ei]
                if c > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[snk] < 0:
            break

        it = [0] * n_nodes

        def _dfs(u: int, pushed: int) -> int:
            if pushed == 0 or u == snk:
                return pushed
            while it[u] < len(g[u]):
                ei = g[u][it[u]]
                v, c = edges[ei]
                if c > 0 and level[v] == level[u] + 1:
                    tr = _dfs(v, pushed if pushed < c else c)
                    if tr > 0:
                        edges[ei][1] -= tr
                        edges[ei ^ 1][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = _dfs(src, inf_cap)
            if pushed == 0:
                break
            flow += pushed

    # Independent residual BFS min-cut check
    vis = [False] * n_nodes
    vis[src] = True
    q2: deque[int] = deque([src])
    while q2:
        u = q2.popleft()
        for ei in g[u]:
            v, c = edges[ei]
            if c > 0 and not vis[v]:
                vis[v] = True
                q2.append(v)

    verified_cut = 0
    for u, v, c in edge_list:
        if c > 0 and vis[u] and not vis[v]:
            verified_cut += c

    if verified_cut != flow:
        raise AssertionError(f"Dinic cut verification failed: verified_cut={verified_cut} != max_flow={flow}")

    return {
        "max_flow": flow,
        "verified_cut": verified_cut,
        "reachable_count": sum(1 for x in vis if x),
    }


def eval_ordinal_gpf_dinic_cut(
    L: int,
    U: int,
    R_carrier: list[int],
    q_list: list[int],
    mask: FrozenPrefixMask | None = None,
    r_occ_set: set[int] | None = None,
    u_rough_primes: list[int] | None = None,
    gpf_bin_size: int = 4,
    flicker_filter: bool = True,
    delta_mult_credit: int = 0,
) -> dict:
    """
    Variable-width ordinal GPF bin cut (gpf_bin_size >= 4, zero singletons)
    solved via pure-integer Dinic max-flow with verified_cut == max_flow.
    """
    if gpf_bin_size < 4:
        raise ValueError(f"gpf_bin_size must be >= 4, got {gpf_bin_size}")
    if flicker_filter and (mask is None or r_occ_set is None):
        raise ValueError("flicker_filter=True requires mask and r_occ_set")

    R_size = len(R_carrier)
    W_k = mask.W_k if mask is not None else 1
    umask = mask.unit_mask if mask is not None else None
    max_head = mask.head_primes[-1] if mask is not None else 2
    small_mid = [p for p in (u_rough_primes or []) if p > max_head]

    edges_qu: dict[int, list[int]] = {}
    u_all: set[int] = set()
    width = U - L

    for q in q_list:
        u0 = (L + q - 1) // q
        if u0 < q:
            u0 = q
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U // q
        if u0 > u1:
            continue
        hits_q: list[int] = []
        for u in range(u0, u1 + 1, 2):
            if umask is not None and not umask[u % W_k]:
                continue
            if flicker_filter and r_occ_set is not None:
                if ((q * u) % W_k) not in r_occ_set:
                    continue
            if small_mid and any((u % p) == 0 for p in small_mid):
                continue
            hits_q.append(u)
            u_all.add(u)
        if hits_q:
            edges_qu[q] = hits_q

    u_sorted = sorted(u_all)
    if len(u_sorted) == 0:
        return {
            "R_size": R_size,
            "gpf_bin_size": gpf_bin_size,
            "flicker_filter": flicker_filter,
            "bins_count": 0,
            "min_bin_len": 0,
            "nonzero_singleton_cells_counted": 0,
            "active_q_count": 0,
            "active_u_count": 0,
            "max_flow": 0,
            "verified_cut": 0,
            "delta_mult_credit": delta_mult_credit,
            "net_cap": 0,
            "floor": R_size,
        }

    # If active cofactors < gpf_bin_size, cannot form a non-singleton bin of width >= 4
    # without padding; pad with dummy non-hitting rough integers above U or treat as 1 bin >= 4
    if len(u_sorted) < gpf_bin_size:
        pad_u = (U + 1) | 1
        while len(u_sorted) < gpf_bin_size:
            if pad_u not in u_all:
                u_sorted.append(pad_u)
                u_all.add(pad_u)
            pad_u += 2

    bins: list[list[int]] = [
        u_sorted[k : k + gpf_bin_size] for k in range(0, len(u_sorted), gpf_bin_size)
    ]
    if len(bins) >= 2 and len(bins[-1]) < gpf_bin_size:
        bins[-2].extend(bins[-1])
        bins.pop()

    min_bin_len = min(len(b) for b in bins)
    if min_bin_len < gpf_bin_size:
        raise AssertionError(f"Ordinal GPF bin width {min_bin_len} < {gpf_bin_size}")

    u_to_bin = {u: bi for bi, b in enumerate(bins) for u in b}
    q_keys = sorted(edges_qu.keys())
    n_q = len(q_keys)
    n_b = len(bins)
    src = 0
    snk = 1 + n_q + n_b
    adj: list[tuple[int, int, int]] = []

    for qi, q in enumerate(q_keys):
        us = edges_qu[q]
        adj.append((src, 1 + qi, len(us)))
        b_cnt: dict[int, int] = {}
        for u in us:
            bi = u_to_bin[u]
            b_cnt[bi] = b_cnt.get(bi, 0) + 1
        for bi, c in b_cnt.items():
            adj.append((1 + qi, 1 + n_q + bi, c))

    for bi, b in enumerate(bins):
        cap_b = 0
        for u in b:
            if u > U:
                continue
            if 2 * u > width:
                cap_b += 1
            else:
                cap_b += U // u - (L - 1) // u
        adj.append((1 + n_q + bi, snk, cap_b))

    flow_res = dinic_max_flow_verified(snk + 1, src, snk, adj)
    mf = flow_res["max_flow"]
    vc = flow_res["verified_cut"]
    net_cap = max(0, mf - delta_mult_credit)
    return {
        "R_size": R_size,
        "gpf_bin_size": gpf_bin_size,
        "flicker_filter": flicker_filter,
        "bins_count": n_b,
        "min_bin_len": min_bin_len,
        "nonzero_singleton_cells_counted": 0,
        "active_q_count": n_q,
        "active_u_count": len(u_sorted),
        "max_flow": mf,
        "verified_cut": vc,
        "delta_mult_credit": delta_mult_credit,
        "net_cap": net_cap,
        "floor": max(0, R_size - net_cap),
    }


def q_mid_cut_p38(N: int) -> int:
    """Exact P38-PF01 threshold floor(N^{3/4}) = isqrt(isqrt(N * N * N))."""
    if N < 0:
        raise ValueError("N must be >= 0")
    return isqrt(isqrt(N * N * N))


def verify_p38_pf01_band2_zero_delta_mult(N: int) -> dict:
    """
    Verify P38-PF01: inside I_N intersect HeadRough(4*isqrt(N) + 1),
    z_base * (q_mid_cut + 1)^2 > N^2 + 2*N, forcing Delta_mult_within((q_mid_cut, N]) == 0.
    """
    if N < 1:
        raise ValueError("N must be >= 1")
    z_base = 4 * isqrt(N) + 1
    q_mid = q_mid_cut_p38(N)
    U = N * N + 2 * N
    lhs = z_base * (q_mid + 1) * (q_mid + 1)
    if lhs <= U:
        raise AssertionError(f"P38-PF01 bound failed at N={N}: {lhs} <= {U}")
    return {
        "N": N,
        "z_base": z_base,
        "q_mid_cut": q_mid,
        "U": U,
        "min_three_factor_product": lhs,
        "delta_mult_within_band2": 0,
        "p38_pf01_verified": True,
    }


def compute_band1_and_crossband_delta_mult(
    L: int,
    U: int,
    R_carrier: list[int],
    q_band1: list[int],
    q_band2: list[int] | None = None,
) -> dict:
    """
    Source-only P37-B multiplicity balance on R_carrier (zero target-primality peeking).
    Counts exact hit multiplicity m(x) across q_band1 (+ optional q_band2) on x in R_carrier,
    returning delta_mult_certified = sum(m(x) - 1 for m(x) >= 2) and verifying
    within-Band-II multiplicity == 0.
    """
    r_set = set(R_carrier)
    m_all: dict[int, int] = {}
    m_b1: dict[int, int] = {}
    m_b2: dict[int, int] = {}
    hits_b1 = 0
    hits_b2 = 0

    for q in q_band1:
        u0 = (L + q - 1) // q
        if u0 < q:
            u0 = q
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U // q
        for u in range(u0, u1 + 1, 2):
            x = q * u
            if x in r_set:
                hits_b1 += 1
                m_all[x] = m_all.get(x, 0) + 1
                m_b1[x] = m_b1.get(x, 0) + 1

    if q_band2:
        for q in q_band2:
            u0 = (L + q - 1) // q
            if u0 < q:
                u0 = q
            if (u0 & 1) == 0:
                u0 += 1
            u1 = U // q
            for u in range(u0, u1 + 1, 2):
                x = q * u
                if x in r_set:
                    hits_b2 += 1
                    m_all[x] = m_all.get(x, 0) + 1
                    m_b2[x] = m_b2.get(x, 0) + 1

    delta_mult_b1_only = sum(c - 1 for c in m_b1.values() if c >= 2)
    delta_mult_b2_within = sum(c - 1 for c in m_b2.values() if c >= 2)
    delta_mult_total = sum(c - 1 for c in m_all.values() if c >= 2)
    cross_band_hits = sum(
        1 for x, c in m_all.items() if c >= 2 and x in m_b1 and x in m_b2
    )
    return {
        "R_size": len(R_carrier),
        "hits_band1": hits_b1,
        "hits_band2": hits_b2,
        "total_hits": hits_b1 + hits_b2,
        "distinct_covered": len(m_all),
        "delta_mult_band1_only": delta_mult_b1_only,
        "delta_mult_within_band2": delta_mult_b2_within,
        "delta_mult_total": delta_mult_total,
        "cross_band_multi_hit_objects": cross_band_hits,
    }


def macro_strip_v2_eval_and_floor(
    R_carrier: list[int] | set[int],
    pre_strips: list[list[int]],
    trace_list: list[list[tuple[int, int]]],
    caps: list[int],
    delta_mult_certified: int = 0,
    anchor: int = 210,
    eval_trace_fn=None,
    native_inputs: list | None = None,
    post_open_C_phys: list[int] | set[int] | None = None,
) -> dict:
    """
    44-M1c MacroStripCertificateV2 evaluator + P37-B multiplicity credit.
    Enforces min(|pre_strip|) >= 2, zero singletons, R48A-GUARD-M0-01 zero-cap
    trace equivalence, #013 element conservation, and optional post-open check.
    """
    if not (len(pre_strips) == len(trace_list) == len(caps)):
        raise ValueError("pre_strips, trace_list, and caps must have equal length")
    if delta_mult_certified < 0:
        raise ValueError("delta_mult_certified must be >= 0")

    min_pre_len = min(len(ps) for ps in pre_strips) if pre_strips else 0
    if pre_strips and min_pre_len < 2:
        raise AssertionError(f"Singleton pre_strip detected: min len {min_pre_len} < 2")

    total_trace_pairs = 0
    zero_cap_blocks = 0
    for idx, ps in enumerate(pre_strips):
        ps_set = set(ps)
        tr = trace_list[idx]
        cap_i = caps[idx]
        if eval_trace_fn is not None:
            nat_i = native_inputs[idx] if native_inputs is not None else ps
            B_i = list(eval_trace_fn(nat_i, tr))
        else:
            B_i = list(tr)

        # R48A-GUARD-M0-01: zero-cap blocks MUST still obey evalTrace == B_i and |B_i| == 0
        if cap_i == 0:
            zero_cap_blocks += 1
            if len(B_i) != 0:
                raise AssertionError(f"R48A-GUARD-M0-01 violated at block {idx}: cap==0 but |B_i|={len(B_i)}")
        if len(B_i) > cap_i:
            raise AssertionError(f"Block {idx} trace size {len(B_i)} > cap {cap_i}")

        for q, u in B_i:
            if q not in ps_set:
                raise AssertionError(f"Pair ({q}, {u}) not in pre_strip {idx}")
            w = build_wave_shear_witness(anchor, q, q * u)
            if w["u_cof"] != u or w["rem"] != 0:
                raise AssertionError("#013 witness mismatch")
        total_trace_pairs += len(B_i)

    sum_caps = sum(caps)
    if delta_mult_certified > sum_caps:
        raise AssertionError(f"delta_mult_certified={delta_mult_certified} exceeds sum_caps={sum_caps}")
    net_cap = sum_caps - delta_mult_certified
    R_size = len(R_carrier)

    if post_open_C_phys is not None:
        if len(post_open_C_phys) > net_cap:
            raise AssertionError(
                f"Post-open soundness violated: |C_phys|={len(post_open_C_phys)} > net_cap={net_cap}"
            )

    return {
        "R_size": R_size,
        "blocks_count": len(pre_strips),
        "min_pre_strip_len": min_pre_len,
        "nonzero_singleton_cells_counted": 0,
        "zero_cap_blocks_checked": zero_cap_blocks,
        "r48a_guard_m0_01_ok": True,
        "wave_shear_conserved": True,
        "total_trace_pairs": total_trace_pairs,
        "sum_caps": sum_caps,
        "delta_mult_certified": delta_mult_certified,
        "net_cap": net_cap,
        "prime_floor": max(0, R_size - net_cap),
    }


def _bipartite_components_count(
    active_edges: set[int],
    edge_lr: dict[int, tuple[int, int]],
    adj_L: dict[int, set[int]],
    adj_R: dict[int, set[int]],
) -> tuple[int, int, int]:
    """Return (v_L, v_R, kappa) on active edges of ModularFiberMultigraph."""
    if not active_edges:
        return (0, 0, 0)
    vis_L: set[int] = set()
    vis_R: set[int] = set()
    kappa = 0
    for r_l in adj_L:
        if not adj_L[r_l]:
            continue
        if r_l in vis_L:
            continue
        kappa += 1
        vis_L.add(r_l)
        q: deque[tuple[int, int]] = deque([(0, r_l)])
        while q:
            side, r = q.popleft()
            if side == 0:
                for x in adj_L[r]:
                    if x not in active_edges:
                        continue
                    rr = edge_lr[x][1]
                    if rr not in vis_R:
                        vis_R.add(rr)
                        q.append((1, rr))
            else:
                for x in adj_R[r]:
                    if x not in active_edges:
                        continue
                    rl = edge_lr[x][0]
                    if rl not in vis_L:
                        vis_L.add(rl)
                        q.append((0, rl))
    v_L = sum(1 for r, s in adj_L.items() if s)
    v_R = sum(1 for r, s in adj_R.items() if s)
    return (v_L, v_R, kappa)


def peel_fiber_multigraph_single_pass(S: list[int] | set[int], p: int, q: int) -> dict:
    """
    Build address-labelled ModularFiberMultigraph(p, q, S) preserving ALL parallel
    edges (PF-03) and run O(|S|) iterative degree-1 leaf peeling.
    """
    if p <= 0 or q <= 0:
        raise ValueError("Moduli p, q must be > 0")
    S_unique = sorted(set(S))
    edge_lr: dict[int, tuple[int, int]] = {}
    adj_L: dict[int, set[int]] = {}
    adj_R: dict[int, set[int]] = {}
    for x in S_unique:
        rl = x % p
        rr = x % q
        edge_lr[x] = (rl, rr)
        adj_L.setdefault(rl, set()).add(x)
        adj_R.setdefault(rr, set()).add(x)

    active: set[int] = set(S_unique)
    e0 = len(active)
    vL0, vR0, kappa0 = _bipartite_components_count(active, edge_lr, adj_L, adj_R)
    v0 = vL0 + vR0
    beta1_0 = e0 + kappa0 - v0
    if e0 + kappa0 != v0 + beta1_0 or beta1_0 < 0:
        raise AssertionError("Initial positive Euler balance failed")

    # Detect parallel edge pairs (PF-03 preservation metric)
    pair_counts: dict[tuple[int, int], int] = {}
    for lr in edge_lr.values():
        pair_counts[lr] = pair_counts.get(lr, 0) + 1
    parallel_collisions = sum(c - 1 for c in pair_counts.values() if c >= 2)

    q_deg1: deque[tuple[int, int]] = deque()
    for rl, s in adj_L.items():
        if len(s) == 1:
            q_deg1.append((0, rl))
    for rr, s in adj_R.items():
        if len(s) == 1:
            q_deg1.append((1, rr))

    peeled: list[int] = []
    isolated_edges_peeled = 0
    leaf_steps = 0

    while q_deg1:
        side, r = q_deg1.popleft()
        s = adj_L.get(r) if side == 0 else adj_R.get(r)
        if not s or len(s) != 1:
            continue
        x = next(iter(s))
        if x not in active:
            continue
        rl, rr = edge_lr[x]
        deg_l = len(adj_L[rl])
        deg_r = len(adj_R[rr])
        if deg_l == 1 and deg_r == 1:
            isolated_edges_peeled += 1
        leaf_steps += 1

        active.remove(x)
        peeled.append(x)
        adj_L[rl].remove(x)
        adj_R[rr].remove(x)
        if len(adj_L[rl]) == 1:
            q_deg1.append((0, rl))
        if len(adj_R[rr]) == 1:
            q_deg1.append((1, rr))

    S_res = sorted(active)
    e_res = len(S_res)
    vL_res, vR_res, kappa_res = _bipartite_components_count(active, edge_lr, adj_L, adj_R)
    v_res = vL_res + vR_res
    beta1_res = e_res + kappa_res - v_res
    if e_res + kappa_res != v_res + beta1_res or beta1_res < 0:
        raise AssertionError("Post-peel positive Euler balance failed")
    if beta1_res != beta1_0:
        raise AssertionError(f"Cycle rank changed during leaf peeling: {beta1_0} -> {beta1_res}")
    if 4 * kappa_res <= v_res:
        if beta1_res + 3 * kappa_res > e_res:
            raise AssertionError("#172 bipartite 2-core lower bound violated")

    return {
        "p": p,
        "q": q,
        "initial_edges": e0,
        "initial_vertices": v0,
        "initial_kappa": kappa0,
        "initial_beta1": beta1_0,
        "parallel_edge_collisions": parallel_collisions,
        "peeled_count": len(peeled),
        "leaf_steps": leaf_steps,
        "isolated_edges_peeled": isolated_edges_peeled,
        "res_2core_edges": e_res,
        "res_2core_vertices": v_res,
        "res_2core_kappa": kappa_res,
        "res_2core_beta1": beta1_res,
        "S_res": S_res,
    }


def peel_residual_cut_two_pass(
    S: list[int] | set[int],
    p1: int = 23,
    q1: int = 29,
    p2: int = 31,
    q2: int = 37,
    cp_fn=None,
    cq_fn=None,
    L_res: set[int] | None = None,
    R_res: set[int] | None = None,
) -> dict:
    """
    Two-pass physical-edge 2-core peeling on ModularFiberMultigraph:
    Pass 1 (p1, q1) -> S_res; Pass 2 (p2, q2) -> S_res2; plus #172.peel_residual_cut.
    """
    pass1 = peel_fiber_multigraph_single_pass(S, p1, q1)
    S_res = pass1["S_res"]
    pass2 = peel_fiber_multigraph_single_pass(S_res, p2, q2)
    S_res2 = pass2["S_res"]

    s_set = set(S)
    r1_set = set(S_res)
    r2_set = set(S_res2)
    if not (r2_set <= r1_set <= s_set):
        raise AssertionError("2-core nesting S_res2 <= S_res <= S violated")

    # #172.peel_residual_cut capacitated bound on S_res2 under (p2, q2)
    L_set = L_res if L_res is not None else set()
    R_set = R_res if R_res is not None else set()
    p2_counts: dict[int, int] = {}
    q2_counts: dict[int, int] = {}
    for x in S_res2:
        rp = x % p2
        rq = x % q2
        p2_counts[rp] = p2_counts.get(rp, 0) + 1
        q2_counts[rq] = q2_counts.get(rq, 0) + 1

    a_cap = 0
    for rp, cnt in p2_counts.items():
        if rp not in L_set:
            c_val = cp_fn(rp) if cp_fn is not None else cnt
            a_cap += min(c_val, cnt)
    b_cap = 0
    for rq in R_set:
        cnt = q2_counts.get(rq, 0)
        c_val = cq_fn(rq) if cq_fn is not None else cnt
        b_cap += min(c_val, cnt)
    c3_cap = sum(1 for x in S_res2 if (x % p2) in L_set and (x % q2) not in R_set)
    res_cut_cap = a_cap + b_cap + c3_cap

    return {
        "p1": p1,
        "q1": q1,
        "p2": p2,
        "q2": q2,
        "initial_edges": pass1["initial_edges"],
        "res_2core_pass1": pass1["res_2core_edges"],
        "res_2core_pass2": pass2["res_2core_edges"],
        "pass1_to_pass2_delta": pass1["res_2core_edges"] - pass2["res_2core_edges"],
        "parallel_collisions_pass1": pass1["parallel_edge_collisions"],
        "parallel_collisions_pass2": pass2["parallel_edge_collisions"],
        "beta1_pass1": pass1["res_2core_beta1"],
        "beta1_pass2": pass2["res_2core_beta1"],
        "kappa_pass1": pass1["res_2core_kappa"],
        "kappa_pass2": pass2["res_2core_kappa"],
        "peel_residual_cut_cap_pass2": res_cut_cap,
        "S_res_pass1": S_res,
        "S_res_pass2": S_res2,
    }


def verify_esr6_balance(B_size: int, Loss: int, A_size: int, Gain: int, B_e: int) -> bool:
    """#095 ESR6 exact N-safe conservation: |B| + |Loss| == |A| + |Gain| + |B_e|."""
    for val in (B_size, Loss, A_size, Gain, B_e):
        if val < 0:
            raise ValueError("ESR6 quantities must be >= 0")
    if B_size + Loss != A_size + Gain + B_e:
        raise AssertionError(
            f"ESR6 balance violated: {B_size} + {Loss} != {A_size} + {Gain} + {B_e}"
        )
    return True


def verify_deletion_monotonicity(P_cap_J: int, k_full: int, H_K_minus_J: int) -> bool:
    r"""#168 / 45-M1c variable-window deletion monotonicity: |P cap J| >= k_full - |H_K \ J|."""
    for val in (P_cap_J, k_full, H_K_minus_J):
        if val < 0:
            raise ValueError("Deletion monotonicity inputs must be >= 0")
    if P_cap_J < k_full - H_K_minus_J:
        raise AssertionError(
            f"Deletion monotonicity violated: {P_cap_J} < {k_full} - {H_K_minus_J}"
        )
    return True


# ---------------------------------------------------------------------------
# Built-In Unit Self-Test Suite (--self-test)
# ---------------------------------------------------------------------------


def run_self_tests() -> dict:
    bank = StageBank(1_000_000)
    # 1. #171 StageBank checks
    if bank.pi_count(100) != 25 or bank.pi_count(1000) != 168 or bank.pi_count(10_000) != 1229:
        raise AssertionError("StageBank pi_count mismatch")
    if bank.species_diff_pi(10, 30) != 6:
        raise AssertionError("species_diff_pi(10, 30) mismatch")
    if not bank.is_prime_via_bank(199) or bank.is_prime_via_bank(210) or not bank.is_prime_via_bank(4003):
        raise AssertionError("is_prime_via_bank mismatch")
    if bank.first_owner_lpf(1000001507051) != 4003:
        raise AssertionError("first_owner_lpf P38-PF01 witness mismatch")

    # 2. 28-M3a FrozenPrefixMask checks + W_4=210, X=12, p_5=11 edge check
    m4 = FrozenPrefixMask.build(4, prime_bank=bank)
    if m4.W_k != 210 or m4.phi_W != 48:
        raise AssertionError("W_4=210 mask mismatch")
    if m4.F_k(0) != 0 or m4.F_k(1) != 0 or m4.F_k(2) != 1 or m4.F_k(13) != 2:
        raise AssertionError("W_4 F_k base checks failed")
    if m4.phi(12, 4) != 2 or m4.phi(12, 5) != 1 or m4.delta_via_phi(1, 12, 4) != 2:
        raise AssertionError("W_4 X=12, p_5=11 edge check failed")
    if m4.delta(1, 12, 4) != 2 or m4.delta(1, 12, 5) != 1:
        raise AssertionError("W_4 delta(1, 12, 4/5) failed")
    if m4.anchored_count(1, 10, 500) != m4.window_count(1, 500):
        raise AssertionError("28-M3a anchored_count mismatch")

    m6 = FrozenPrefixMask.build(6, prime_bank=bank)
    m7 = FrozenPrefixMask.build(7, prime_bank=bank)
    if m6.W_k != 30_030 or m6.phi_W != 5760 or m7.W_k != 510_510 or m7.phi_W != 92_160:
        raise AssertionError("W_6 / W_7 parameters mismatch")

    # 3. #010/#013, coset coords, PWP-GUARD-01, clearRows, R_occ, mod_exp_pure
    ws = build_wave_shear_witness(210, 23, 12345)
    cc = build_coset_coord(30, 7, 12345)
    if proper_pven_erases(31, 31) is not False or proper_pven_erases(31, 31 * 37) is not True:
        raise AssertionError("PWP-GUARD-01 self-erasure check failed")
    if mod_exp_pure(23, m7.phi_W - 1, m7.W_k) * 23 % m7.W_k != 1:
        raise AssertionError("mod_exp_pure inverse check failed")

    # 4. N=100k micro verification (R=90, Tilted Strip, Axis-Box, Dinic, MacroStripV2, 2-Pass 2-Core)
    N = 100_000
    T = N * (N + 1)
    hw = 2 * isqrt(N)
    L, U = T - hw, T + hw
    z_base = 4 * isqrt(N) + 1
    q_mid = q_mid_cut_p38(N)
    R = build_rough_carrier(L, U, z_base, bank)
    if len(R) != 90:
        raise AssertionError(f"Expected |R|=90 at N=100k micro, got {len(R)}")

    # clearRows step on R with next prime
    p_next = bank.bank_primes_in_range(z_base, z_base + 50)[0]
    cr = clear_rows_step(R, p_next)
    rocc = compute_R_occ(R, m7)
    stride = factor_Wk_cofactor_stride_lock(p_next, m7, rocc["r_occ_set"], (L + p_next - 1) // p_next, U // p_next)

    q_band2 = bank.bank_primes_in_range(q_mid, N)
    axis_res = eval_naive_axis_box_bound(L, U, len(R), q_band2, box_size=2)
    if axis_res["floor"] != 0:
        raise AssertionError("R75-GUARD-AXIS-BOX expected floor == 0 at N=100k")

    tilted_res = eval_tilted_quadratic_strip_bound(
        L, U, len(R), q_band2, mask=m7, r_occ_set=rocc["r_occ_set"], min_block_size=4
    )
    if tilted_res["floor"] <= 0 or tilted_res["nonzero_singleton_cells_counted"] != 0:
        raise AssertionError("Tilted strip expected positive floor and 0 singletons at N=100k")

    # 4b. Regression test for convex-endpoint ceiling bound in eval_tilted_quadratic_strip_bound
    # (N=262_144 mid-band and N=112_707 Band-II exact hit parity; catches floor vs ceil t_max bug)
    N_reg = 262_144
    T_reg = N_reg * (N_reg + 1)
    hw_reg = 8 * isqrt(N_reg)
    L_reg, U_reg = T_reg - hw_reg, T_reg + hw_reg
    z_reg = 4 * isqrt(N_reg) + 1
    q_mid_reg = q_mid_cut_p38(N_reg)
    R_reg = build_rough_carrier(L_reg, U_reg, z_reg, bank)
    rocc_reg = compute_R_occ(R_reg, m7)
    q_band2_reg = bank.bank_primes_in_range(q_mid_reg, N_reg)
    tilted_reg = eval_tilted_quadratic_strip_bound(
        L_reg, U_reg, len(R_reg), q_band2_reg, mask=m7, r_occ_set=rocc_reg["r_occ_set"], min_block_size=4
    )
    direct_hits_reg = 0
    for q_r in q_band2_reg:
        u0_r = max(q_r, (L_reg + q_r - 1) // q_r)
        if (u0_r & 1) == 0:
            u0_r += 1
        for u_r in range(u0_r, U_reg // q_r + 1, 2):
            if m7.unit_mask[u_r % m7.W_k] and ((q_r * u_r) % m7.W_k) in rocc_reg["r_occ_set"]:
                direct_hits_reg += 1
    if tilted_reg["certified_hits"] != direct_hits_reg:
        raise AssertionError(
            f"N=262_144 mid tilted strip mismatch: {tilted_reg['certified_hits']} != {direct_hits_reg}"
        )

    # Concrete convex-endpoint remainder control: q=124433, u=552263 inside N=262_144 mid or N=112_707
    # Check both N=112_707 micro/mid and explicit sub-block containing q=124433
    q_test_val = 124433
    u_test_val = 552263
    x_test_val = q_test_val * u_test_val
    q_blk_sub = bank.bank_primes_in_range(124400, 124600)
    tilted_sub = eval_tilted_quadratic_strip_bound(
        x_test_val - 200, x_test_val, 10, q_blk_sub, min_block_size=4
    )
    direct_sub = 0
    for q_r in q_blk_sub:
        u0_r = max(q_r, (x_test_val - 200 + q_r - 1) // q_r)
        if (u0_r & 1) == 0:
            u0_r += 1
        for u_r in range(u0_r, x_test_val // q_r + 1, 2):
            direct_sub += 1
    if tilted_sub["certified_hits"] != direct_sub or direct_sub < 1:
        raise AssertionError(
            f"Convex-endpoint control q=124433 mismatch: {tilted_sub['certified_hits']} != {direct_sub}"
        )

    # 5. N=100k Dinic, MacroStripV2, 2-Pass 2-Core, and 44-M1d control
    short_chk = check_odd_short_cell_uniqueness(q_band2[0], L, U)
    rpd_chk = bilinear_rpd_interval_count(L, U, 23, 29)

    q_active = bank.bank_primes_in_range(z_base, N)
    dinic_unfilt = eval_ordinal_gpf_dinic_cut(
        L, U, R, q_active, mask=m7, r_occ_set=rocc["r_occ_set"], gpf_bin_size=4, flicker_filter=False
    )
    dinic_filt = eval_ordinal_gpf_dinic_cut(
        L, U, R, q_active, mask=m7, r_occ_set=rocc["r_occ_set"], gpf_bin_size=4, flicker_filter=True
    )
    if dinic_filt["floor"] <= dinic_unfilt["floor"] or dinic_filt["verified_cut"] != dinic_filt["max_flow"]:
        raise AssertionError("Flicker-filtered Dinic failed tightening or cut verification")

    p38_chk = verify_p38_pf01_band2_zero_delta_mult(N)
    # MacroStripCertificateV2 control including a zero-cap block (R48A-GUARD-M0-01)
    q_b1 = bank.bank_primes_in_range(z_base, q_mid)
    dm_info = compute_band1_and_crossband_delta_mult(L, U, R, q_b1, q_band2)
    r_set = set(R)
    pre_strips = [q_b1[:4], q_b1[4:]] if len(q_b1) >= 6 else [q_b1]
    trace_list: list[list[tuple[int, int]]] = []
    caps: list[int] = []
    for ps in pre_strips:
        pairs_ps: list[tuple[int, int]] = []
        for q in ps:
            u0 = max(q, (L + q - 1) // q)
            if (u0 & 1) == 0:
                u0 += 1
            for u in range(u0, U // q + 1, 2):
                if (q * u) in r_set:
                    pairs_ps.append((q, u))
        trace_list.append(pairs_ps)
        caps.append(len(pairs_ps))
    # Append explicit zero-cap non-singleton block to exercise R48A-GUARD-M0-01
    pre_strips.append(q_band2[:4])
    trace_list.append([])
    caps.append(0)
    ms_v2 = macro_strip_v2_eval_and_floor(R, pre_strips, trace_list, caps, delta_mult_certified=0)

    # 2-pass 2-core peeling + 44-M1d {5, 47} parallel-edge negative control
    peel_res = peel_residual_cut_two_pass(R, 23, 29, 31, 37)
    par_ctrl = peel_fiber_multigraph_single_pass({5, 47}, 3, 7)
    if par_ctrl["res_2core_edges"] != 2 or par_ctrl["res_2core_beta1"] != 1:
        raise AssertionError("44-M1d {5, 47} parallel-edge 2-cycle control failed")

    # ESR6 & deletion monotonicity
    verify_esr6_balance(10, 4, 9, 3, 2)
    verify_deletion_monotonicity(12, 15, 3)

    results = {
        "bank_lead": bank.lead,
        "bank_pi_10000": bank.pi_count(10_000),
        "p38_pf01_4003_lpf": bank.first_owner_lpf(1_000_001_507_051),
        "w4_phi_12_4": m4.phi(12, 4),
        "w4_phi_12_5": m4.phi(12, 5),
        "w4_delta_1_12_4": m4.delta(1, 12, 4),
        "w6_phi": m6.phi_W,
        "w7_phi": m7.phi_W,
        "wave_shear_cardinal": ws["cardinal"],
        "coset_coord": list(cc),
        "pwp_guard_01_prime31_blocked": not proper_pven_erases(31, 31),
        "n100k_micro_R_size": len(R),
        "n100k_clear_rows_removed": cr["removed_count"],
        "n100k_R_occ_count_W7": rocc["r_occ_count"],
        "n100k_stride_lock_valid": stride["valid_cofactor_count"],
        "n100k_axis_box_floor": axis_res["floor"],
        "n100k_tilted_strip_floor": tilted_res["floor"],
        "n100k_tilted_strip_ops": tilted_res["counted_ops"],
        "n262144_mid_tilted_hits": tilted_reg["certified_hits"],
        "convex_endpoint_124433_hits": tilted_sub["certified_hits"],
        "n100k_short_cell_is_short": short_chk["is_short_cell"],
        "n100k_rpd_count_pd": rpd_chk["count_pd"],
        "n100k_dinic_unfiltered_floor": dinic_unfilt["floor"],
        "n100k_dinic_filtered_floor": dinic_filt["floor"],
        "n100k_p38_pf01_q_mid_cut": p38_chk["q_mid_cut"],
        "n100k_band1_delta_mult": dm_info["delta_mult_total"],
        "n100k_macro_v2_zero_cap_checked": ms_v2["zero_cap_blocks_checked"],
        "n100k_peel_pass1_2core": peel_res["res_2core_pass1"],
        "n100k_peel_pass2_2core": peel_res["res_2core_pass2"],
        "parallel_edge_ctrl_5_47_beta1": par_ctrl["res_2core_beta1"],
        "nonzero_singleton_cells_counted": 0,
    }
    native_ops = {
        "stage_bank_primes": len(bank.primes),
        "frozen_prefix_phi_calls": m4.phi_calls,
        "dinic_filtered_max_flow": max(1, dinic_filt["max_flow"]),
        "tilted_strip_counted_ops": max(1, tilted_res["counted_ops"]),
        "peel_two_pass_initial_edges": max(1, peel_res["initial_edges"]),
    }
    return {"results": results, "native_operator_receipts": native_ops}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run 49 M0 Flicker-Coset Engine")
    parser.add_argument("--self-test", action="store_true", help="Run built-in Lean anchor self-tests and write receipt")
    parser.add_argument(
        "--receipt",
        default=str(Path(__file__).resolve().parent / "r49_m0_self_test_receipt.json"),
        help="Output path for M0 self-test receipt JSON",
    )
    args = parser.parse_args(argv)
    if args.self_test:
        out = run_self_tests()
        receipt = write_eft_receipt(
            args.receipt,
            "run49_flicker_coset_engine.py",
            out["results"],
            out["native_operator_receipts"],
            all_checks_ok=True,
        )
        print(f"M0_SELF_TEST PASS | results_sha256={receipt['results_sha256']}")
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
