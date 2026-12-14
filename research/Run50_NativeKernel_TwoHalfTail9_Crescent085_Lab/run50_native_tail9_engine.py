#!/usr/bin/env python3
"""
Run 50 M0 Shared Native Tail-9 & Crescent #085 Kernel (`run50_native_tail9_engine.py`).

Pure Python-3 stdlib integer arithmetic (`NFF-LAW-2c+`):
- 0 external imports (`numpy`, `scipy`, `sympy`, `mpmath`, `csv` forbidden).
- 0 floating-point literals, 0 `float()` calls, 0 JSON floats.
- 0 `pow(a, b, m)` 3-arg calls (pure iterative `mod_pow_iter`).
- 0 `math.gcd`, 0 `fractions.gcd`, 0 Euclidean `while` swaps.
- 0 variable-step slices, 0 flat `lpf`/`spf` tables, 0 target peeking in forecasts.

Canonical Anchors:
- `#010` / `#013`: `GridCoord`, `WaveShearQuotientWitness`
- `#030` / `#031` / `#162`: Klein-4 Mod-12 Rails (`R1, R5, R7, R11`) & `W+`/`W-` chiral lanes
- `#125`: `w_orth_z`, `parseval_e2q_check` / `parseval_e2q_identity` (`1/q` denominator)
- `#170`: `linear_mirrored_gram_eval` (`O(D)` shared-array mirrored valuation Gram matvec)
- `#171`: `extend_bank_square_frontier`, `generate_primes_up_to`, `is_prime_by_bank`
- `26-M3c`: `jordan_totient_j2`
"""
from __future__ import annotations

import bisect
import hashlib
import inspect
import json
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple, Union


# ---------------------------------------------------------------------------
# Operator Instrumentation & Guardrail Exceptions
# ---------------------------------------------------------------------------


class AntiDriftViolation(ValueError):
    """Raised when an anti-drift or NFF-LAW-2c+ guardrail is violated."""


class OperatorMeter:
    """Deterministic operation and canonical EFT operator counter (`R50-ANTI-DRIFT-01/03`)."""

    def __init__(self) -> None:
        self.native_operator_receipts: Dict[str, int] = {}
        self.op_count: int = 0

    def record_op(self, name: str, count: int = 1, prim_ops: int = 1) -> None:
        if count <= 0:
            raise AntiDriftViolation(f"Operator count must be positive for {name}: {count}")
        self.native_operator_receipts[name] = self.native_operator_receipts.get(name, 0) + count
        self.op_count += prim_ops

    def add_prim_ops(self, delta: int) -> None:
        if delta < 0:
            raise AntiDriftViolation(f"Negative prim_ops delta: {delta}")
        self.op_count += delta

    def snapshot(self) -> Dict[str, Any]:
        return {
            "op_count": self.op_count,
            "native_operator_receipts": dict(sorted(self.native_operator_receipts.items())),
        }


DEFAULT_METER = OperatorMeter()


def _tick(meter: Optional[OperatorMeter], name: str, count: int = 1, prim_ops: int = 1) -> None:
    if meter is not None:
        meter.record_op(name, count=count, prim_ops=prim_ops)


# ---------------------------------------------------------------------------
# Guardrails (`R48A-GUARD-M0-01`, `C34-G3`, `R50-ANTI-DRIFT-02/04`)
# ---------------------------------------------------------------------------


def guard_no_zero_cap_trace(cap_value: int, trace_len: int) -> None:
    """`R48A-GUARD-M0-01`: Reject zero-cap or empty-trace evaluator bypasses."""
    if cap_value <= 0 or trace_len <= 0:
        raise AntiDriftViolation(
            f"R48A-GUARD-M0-01 violation: zero-cap/empty-trace bypass rejected (cap={cap_value}, trace={trace_len})"
        )


def guard_open_shell_strict(lo: int, hi: int, n_val: int) -> None:
    """`C34-G3`: Enforce open square-shell bounds `(N^2, N^2 + 2N]` (`[N^2 + 1, N^2 + 2N]`)."""
    expected_lo = n_val * n_val + 1
    expected_hi = n_val * n_val + 2 * n_val
    if lo != expected_lo or hi != expected_hi:
        raise AntiDriftViolation(
            f"C34-G3 violation: expected open shell [{expected_lo}, {expected_hi}], got [{lo}, {hi}]"
        )


def guard_no_centered_pronic_primary(target_kind: str) -> None:
    """`R50-ANTI-DRIFT-02`: Block centered-pronic micro-sliver primary runs."""
    low = target_kind.lower()
    if "pronic" in low or "micro_sliver" in low or "microsliver" in low:
        raise AntiDriftViolation(f"R50-ANTI-DRIFT-02 violation: forbidden primary target `{target_kind}`")


def guard_forecast_no_postopen_peeking() -> None:
    """`R50-ANTI-DRIFT-04`: Ensure forecast execution frames do not sit inside `postopen_verify_*`."""
    for frame in inspect.stack()[1:]:
        if frame.function.startswith("postopen_verify"):
            raise AntiDriftViolation(
                f"R50-ANTI-DRIFT-04 violation: forecast primitive invoked from `{frame.function}`"
            )


# ---------------------------------------------------------------------------
# Pure Integer Roots, Iterative Modular Exponentiation & Primorials
# ---------------------------------------------------------------------------


def isqrt(n: int) -> int:
    """Exact integer floor square root `floor(sqrt(n))` for `n >= 0`."""
    if n < 0:
        raise ValueError("isqrt requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def iroot(n: int, k: int) -> int:
    """Exact integer floor `k`-th root `floor(n^(1/k))` for `n >= 0, k >= 1`."""
    if n < 0 or k < 1:
        raise ValueError("iroot requires n >= 0 and k >= 1")
    if k == 1 or n < 2:
        return n
    if k == 2:
        return isqrt(n)
    lo = 1
    hi = 1 << ((n.bit_length() + k - 1) // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) >> 1
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def mod_pow_iter(base: int, exp: int, mod: int, meter: Optional[OperatorMeter] = DEFAULT_METER) -> int:
    """
    Pure iterative square-and-multiply modular exponentiation (`NFF-LAW-2c+`).
    Replaces banned 3-arg `pow(base, exp, mod)`.
    """
    if mod <= 0:
        raise ValueError("mod must be positive")
    if exp < 0:
        raise ValueError("exp must be non-negative")
    if mod == 1:
        _tick(meter, "mod_pow_iter", 1, 1)
        return 0
    result = 1
    cur = base % mod
    e = exp
    steps = 0
    while e > 0:
        if e & 1:
            result = (result * cur) % mod
        cur = (cur * cur) % mod
        e >>= 1
        steps += 1
    _tick(meter, "mod_pow_iter", 1, max(1, steps))
    return result


# ---------------------------------------------------------------------------
# `#171` Constructive Prime-Bank Generator (`extend_bank_square_frontier`)
# ---------------------------------------------------------------------------


def is_prime_by_bank(x: int, bank: Sequence[int], meter: Optional[OperatorMeter] = DEFAULT_METER) -> bool:
    """
    `#171` exact square-bounded primality predicate checking `p * p <= x` and `x % p != 0`
    against an existing `#171` prime bank (zero `gcd`, zero target peeking).
    """
    if x < 2:
        _tick(meter, "is_prime_by_bank", 1, 1)
        return False
    checks = 0
    for p in bank:
        checks += 1
        if p * p > x:
            _tick(meter, "is_prime_by_bank", 1, checks)
            return True
        if x % p == 0:
            _tick(meter, "is_prime_by_bank", 1, checks)
            return x == p
    if bank:
        last = bank[-1]
        if last * last >= x:
            _tick(meter, "is_prime_by_bank", 1, max(1, checks))
            return True
        raise ValueError(f"Prime bank ceiling {last} insufficient for square-frontier check on x={x}")
    raise ValueError("Empty prime bank")


def extend_bank_square_frontier(
    bank: List[int],
    current_limit: int,
    target_limit: int,
    meter: Optional[OperatorMeter] = DEFAULT_METER,
) -> Tuple[List[int], int]:
    """
    `#171` (`extendBankLead` / `generatedBank_square_extension_exact`):
    Extend `bank` from `current_limit` up to `target_limit` purely by recursive square-frontier
    steps `[B + 1, min(target_limit, B^2)]` filtering out multiples `q * m` with `q in bank`, `q^2 <= x`.
    Uses zero flat `lpf`/`spf` tables, zero variable-step slices, and zero `gcd`.
    """
    guard_forecast_no_postopen_peeking()
    if target_limit <= current_limit:
        _tick(meter, "extend_bank_square_frontier", 1, 1)
        return bank, current_limit

    out = list(bank)
    cur = current_limit
    total_ops = 0
    while cur < target_limit:
        sq_cap = cur * cur
        hi = sq_cap if sq_cap < target_limit else target_limit
        span = hi - cur
        if span <= 0:
            break
        if span <= 64:
            # Small-frontier direct `#171` survivor check
            for x in range(cur + 1, hi + 1):
                total_ops += 1
                if is_prime_by_bank(x, out, meter=None):
                    out.append(x)
        else:
            # Exact `#171` block filter over `(cur, hi]` (zero variable-step slices, zero `lpf`/`spf` tables)
            base = cur + 1
            survivor_flags = bytearray(b"\x01") * span
            for q in out:
                q_sq = q * q
                if q_sq > hi:
                    break
                start = ((cur // q) + 1) * q
                if start < q_sq:
                    start = q_sq
                if q == 2:
                    for m in range(start - base, span, 2):
                        survivor_flags[m] = 0
                    total_ops += (span - (start - base) + 1) >> 1
                else:
                    if start % 2 == 0:
                        start += q
                    step2 = q + q
                    idx = start - base
                    for m in range(idx, span, step2):
                        survivor_flags[m] = 0
                    total_ops += (span - idx + step2 - 1) // step2
            start_odd = 0 if (base % 2 == 1) else 1
            for idx in range(start_odd, span, 2):
                if survivor_flags[idx]:
                    out.append(base + idx)
            total_ops += span >> 1
        cur = hi
    _tick(meter, "extend_bank_square_frontier", 1, max(1, total_ops))
    return out, cur


def generate_primes_up_to(limit: int, meter: Optional[OperatorMeter] = DEFAULT_METER) -> List[int]:
    """
    Generate all primes `<= limit` strictly via `#171` square-frontier extension seeded from `P_0 = [2]`.
    """
    if limit < 2:
        _tick(meter, "generate_primes_up_to", 1, 1)
        return []
    if limit == 2:
        _tick(meter, "generate_primes_up_to", 1, 1)
        return [2]
    bank, _ = extend_bank_square_frontier([2], 2, limit, meter=meter)
    _tick(meter, "generate_primes_up_to", 1, 1)
    return bank


def pi_bank(x: int, bank: Sequence[int], meter: Optional[OperatorMeter] = DEFAULT_METER) -> int:
    """Exact prime count `pi(x)` from a `#171` prime bank covering `>= x`."""
    if x < 2:
        _tick(meter, "pi_bank", 1, 1)
        return 0
    cnt = bisect.bisect_right(bank, x)
    _tick(meter, "pi_bank", 1, max(1, len(bank).bit_length()))
    return cnt


def bank_mod12_split(
    bank: Sequence[int], meter: Optional[OperatorMeter] = DEFAULT_METER
) -> Dict[str, List[int]]:
    """Partition a `#171` prime bank into sorted Mod-12 unit rail lists `{R1, R5, R7, R11}`."""
    rails: Dict[str, List[int]] = {"R1": [], "R5": [], "R7": [], "R11": []}
    for p in bank:
        r = _RESIDUE_TO_RAIL.get(p % 12)
        if r is not None:
            rails[r].append(p)
    _tick(meter, "bank_mod12_split", 1, max(1, len(bank)))
    return rails


def pi_bank_mod12(
    x: int,
    rail: str,
    mod12_banks: Mapping[str, Sequence[int]],
    meter: Optional[OperatorMeter] = DEFAULT_METER,
) -> int:
    """Exact count of primes `p <= x` in Mod-12 rail `rail` from a split `#171` bank."""
    if x < 5:
        _tick(meter, "pi_bank_mod12", 1, 1)
        return 0
    arr = mod12_banks[rail]
    cnt = bisect.bisect_right(arr, x)
    _tick(meter, "pi_bank_mod12", 1, max(1, len(arr).bit_length()))
    return cnt


def primorial_and_totient(k: int, meter: Optional[OperatorMeter] = DEFAULT_METER) -> Tuple[int, int, List[int]]:
    """
    Compute `k`-th primorial `W_k = prod_{i=1}^k p_i`, exact totient `phi(W_k) = prod_{i=1}^k (p_i - 1)`,
    and the prime list `[p_1, ..., p_k]` strictly using the `#171` bank generator.
    """
    if k < 1:
        raise ValueError("primorial_and_totient requires k >= 1")
    # Upper bound for k-th prime (generous pure-int cap covering k <= 200+)
    bound = 40 if k <= 12 else k * (k.bit_length() + 4) * 2
    primes = generate_primes_up_to(bound, meter=None)
    while len(primes) < k:
        bound *= 2
        primes = generate_primes_up_to(bound, meter=None)
    head = primes[:k]
    w_k = 1
    phi_w = 1
    for p in head:
        w_k *= p
        phi_w *= (p - 1)
    _tick(meter, "primorial_and_totient", 1, k)
    return w_k, phi_w, head


def mod_inv_primorial(q: int, w_k: int, phi_w: int, meter: Optional[OperatorMeter] = DEFAULT_METER) -> int:
    """
    Compute `q^{-1} mod W_k` purely via Euler's theorem `mod_pow_iter(q, phi_w - 1, w_k)`.
    Valid whenever `q` is coprime to `W_k` (zero `gcd`, zero Euclidean `while`, zero 3-arg `pow`).
    """
    if phi_w < 1:
        raise ValueError("phi_w must be >= 1")
    inv = mod_pow_iter(q % w_k, phi_w - 1, w_k, meter=meter)
    if (q * inv) % w_k != 1 % w_k:
        raise ValueError(f"q={q} is not coprime to W={w_k}")
    _tick(meter, "mod_inv_primorial", 1, 1)
    return inv


def mod_inv_prime(a: int, p: int, meter: Optional[OperatorMeter] = DEFAULT_METER) -> int:
    """Compute `a^{-1} mod p` for prime `p` not dividing `a` via `mod_pow_iter(a, p - 2, p)`."""
    if p < 2 or a % p == 0:
        raise ValueError(f"Cannot invert a={a} modulo p={p}")
    inv = mod_pow_iter(a % p, p - 2, p, meter=meter)
    _tick(meter, "mod_inv_prime", 1, 1)
    return inv


# ---------------------------------------------------------------------------
# Open Square-Shell & `#010` / `#013` Coordinate Carriers
# ---------------------------------------------------------------------------


def open_square_shell(n_val: int, meter: Optional[OperatorMeter] = DEFAULT_METER) -> Tuple[int, int]:
    """Return open square shell `I_N = [N^2 + 1, N^2 + 2N]` (disjoint from `N^2` and `(N+1)^2`)."""
    if n_val < 1:
        raise ValueError("N must be >= 1")
    lo = n_val * n_val + 1
    hi = n_val * n_val + 2 * n_val
    _tick(meter, "open_square_shell", 1, 2)
    return lo, hi


@dataclass(frozen=True)
class GridCoord:
    """`#010` 2D anchor-grid coordinate `(A, t_wave, r_slot)` with `n = A * t_wave + r_slot`."""

    A: int
    t_wave: int
    r_slot: int

    def __post_init__(self) -> None:
        if self.A < 1:
            raise ValueError(f"GridCoord requires A >= 1, got {self.A}")
        if not (0 <= self.r_slot < self.A):
            raise ValueError(f"GridCoord requires 0 <= r_slot < A, got r_slot={self.r_slot}, A={self.A}")

    @property
    def cardinal(self) -> int:
        return self.A * self.t_wave + self.r_slot

    @property
    def is_prefix(self) -> bool:
        return self.t_wave == 0


@dataclass(frozen=True)
class WaveShearQuotientWitness:
    """
    `#013` (`GUARD-44`) Mandatory Wave-Shear Quotient Witness:
    `A * t_wave + r_slot = d * u_cof + rem` with `0 <= r_slot < A` and `0 <= rem < d`.
    """

    A: int
    t_wave: int
    r_slot: int
    d: int
    u_cof: int
    rem: int

    def __post_init__(self) -> None:
        if self.A < 1 or self.d < 1:
            raise ValueError(f"Requires A >= 1 and d >= 1, got A={self.A}, d={self.d}")
        if not (0 <= self.r_slot < self.A):
            raise ValueError(f"Requires 0 <= r_slot < A ({self.r_slot} vs {self.A})")
        if not (0 <= self.rem < self.d):
            raise ValueError(f"Requires 0 <= rem < d ({self.rem} vs {self.d})")
        if self.A * self.t_wave + self.r_slot != self.d * self.u_cof + self.rem:
            raise ValueError(
                f"WaveShear identity failed: {self.A}*{self.t_wave}+{self.r_slot} != {self.d}*{self.u_cof}+{self.rem}"
            )

    @property
    def cardinal(self) -> int:
        return self.A * self.t_wave + self.r_slot

    @property
    def is_zero_fiber_hit(self) -> bool:
        return self.rem == 0


def make_grid_coord(A: int, n: int, meter: Optional[OperatorMeter] = DEFAULT_METER) -> GridCoord:
    if A < 1:
        raise ValueError("A must be >= 1")
    t_wave, r_slot = divmod(n, A)
    _tick(meter, "grid_coord_encode", 1, 2)
    return GridCoord(A=A, t_wave=t_wave, r_slot=r_slot)


def make_wave_shear_witness(
    A: int, d: int, n: int, meter: Optional[OperatorMeter] = DEFAULT_METER
) -> WaveShearQuotientWitness:
    if A < 1 or d < 1:
        raise ValueError("A and d must be >= 1")
    t_wave, r_slot = divmod(n, A)
    u_cof, rem = divmod(n, d)
    _tick(meter, "wave_shear_witness", 1, 4)
    return WaveShearQuotientWitness(A=A, t_wave=t_wave, r_slot=r_slot, d=d, u_cof=u_cof, rem=rem)


def verify_wave_shear_witness(w: WaveShearQuotientWitness, meter: Optional[OperatorMeter] = DEFAULT_METER) -> bool:
    ok = (
        w.A >= 1
        and w.d >= 1
        and 0 <= w.r_slot < w.A
        and 0 <= w.rem < w.d
        and (w.A * w.t_wave + w.r_slot == w.d * w.u_cof + w.rem)
    )
    _tick(meter, "verify_wave_shear_witness", 1, 4)
    return ok


# ---------------------------------------------------------------------------
# Klein-4 Mod-12 Rail Classifier (`#030` / `#031` / `#162`)
# ---------------------------------------------------------------------------


MOD12_RAILS: Tuple[str, ...] = ("R1", "R5", "R7", "R11")
MOD12_RESIDUES: Tuple[int, ...] = (1, 5, 7, 11)
_RESIDUE_TO_RAIL: Dict[int, str] = {1: "R1", 5: "R5", 7: "R7", 11: "R11"}
_RAIL_TO_RESIDUE: Dict[str, int] = {"R1": 1, "R5": 5, "R7": 7, "R11": 11}


def classify_mod12_rail(n: int, meter: Optional[OperatorMeter] = DEFAULT_METER) -> Optional[str]:
    """Classify integer `n` into Klein-4 Mod-12 unit rail `{R1, R5, R7, R11}` or `None`."""
    rail = _RESIDUE_TO_RAIL.get(n % 12)
    _tick(meter, "classify_mod12_rail", 1, 1)
    return rail


def mod12_rail_residue(rail: str) -> int:
    if rail not in _RAIL_TO_RESIDUE:
        raise ValueError(f"Unknown Mod-12 rail: {rail!r}")
    return _RAIL_TO_RESIDUE[rail]


def chiral_lane(n: int, meter: Optional[OperatorMeter] = DEFAULT_METER) -> Optional[str]:
    """Chiral mod-4 lane (`37-M1c` / `#162`): `W+` iff `n % 4 == 1`, `W-` iff `n % 4 == 3`."""
    r4 = n % 4
    _tick(meter, "chiral_lane", 1, 1)
    if r4 == 1:
        return "W+"
    if r4 == 3:
        return "W-"
    return None


def mul_mod12_rail(r1: str, r2: str, meter: Optional[OperatorMeter] = DEFAULT_METER) -> str:
    """Klein-4 group multiplication `(Z/12Z)^x` on `{R1, R5, R7, R11}`."""
    prod_res = (_RAIL_TO_RESIDUE[r1] * _RAIL_TO_RESIDUE[r2]) % 12
    _tick(meter, "mul_mod12_rail", 1, 1)
    return _RESIDUE_TO_RAIL[prod_res]


def inv_mod12_rail(r: str, meter: Optional[OperatorMeter] = DEFAULT_METER) -> str:
    """Every unit rail `{R1, R5, R7, R11}` is self-inverse in `(Z/12Z)^x`."""
    if r not in _RAIL_TO_RESIDUE:
        raise ValueError(f"Unknown Mod-12 rail: {r!r}")
    _tick(meter, "inv_mod12_rail", 1, 1)
    return r


def mod12_target_partner_rail(
    target_rail: str, source_rail: str, meter: Optional[OperatorMeter] = DEFAULT_METER
) -> str:
    """For `q in source_rail`, return the unique cofactor rail `u` with `q * u in target_rail`."""
    inv_s = inv_mod12_rail(source_rail, meter=None)
    partner = mul_mod12_rail(target_rail, inv_s, meter=meter)
    return partner


def is_square_immune_mod12(rail: str) -> bool:
    """True iff no integer square `k^2` can lie in `rail` (`R5, R7, R11` are all square-immune)."""
    return rail in ("R5", "R7", "R11")


def is_doubly_square_immune_mod12(rail: str) -> bool:
    """`R11` is simultaneously `3 mod 4` (`W-`) and `5 mod 6` (doubly square-immune)."""
    return rail == "R11"


# ---------------------------------------------------------------------------
# Exact Integer Rational Arithmetic (`(num, den)`, zero runtime `gcd`, zero floats)
# ---------------------------------------------------------------------------


Rat = Tuple[int, int]


def rat_make(num: int, den: int = 1) -> Rat:
    """Construct pure-integer rational `(num, den)` with `den > 0` and zero runtime `gcd`."""
    if den == 0:
        raise ZeroDivisionError("Rational denominator cannot be 0")
    if num == 0:
        return (0, 1)
    if den < 0:
        num = -num
        den = -den
    if den == 1:
        return (num, 1)
    if num % den == 0:
        return (num // den, 1)
    abs_num = -num if num < 0 else num
    if den % abs_num == 0:
        sign = -1 if num < 0 else 1
        return (sign, den // abs_num)
    return (num, den)


def rat_reduce_by_primes(r: Rat, primes: Sequence[int] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)) -> Rat:
    """Optional deterministic prime-list reduction without `gcd` or Euclidean `while`."""
    num, den = rat_make(r[0], r[1])
    if num == 0 or den == 1:
        return (num, den)
    for p in primes:
        while num % p == 0 and den % p == 0:
            num //= p
            den //= p
        if den == 1:
            break
    return (num, den)


def rat_add(a: Rat, b: Rat) -> Rat:
    if a[0] == 0:
        return rat_make(b[0], b[1])
    if b[0] == 0:
        return rat_make(a[0], a[1])
    if a[1] == b[1]:
        return rat_make(a[0] + b[0], a[1])
    return rat_make(a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def rat_sub(a: Rat, b: Rat) -> Rat:
    if b[0] == 0:
        return rat_make(a[0], a[1])
    if a[0] == 0:
        return rat_make(-b[0], b[1])
    if a[1] == b[1]:
        return rat_make(a[0] - b[0], a[1])
    return rat_make(a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def rat_mul(a: Rat, b: Rat) -> Rat:
    if a[0] == 0 or b[0] == 0:
        return (0, 1)
    return rat_make(a[0] * b[0], a[1] * b[1])


def rat_div(a: Rat, b: Rat) -> Rat:
    if b[0] == 0:
        raise ZeroDivisionError("Rational division by zero")
    if a[0] == 0:
        return (0, 1)
    return rat_make(a[0] * b[1], a[1] * b[0])


def rat_neg(a: Rat) -> Rat:
    return (-a[0], a[1])


def rat_pow(a: Rat, exp: int) -> Rat:
    if exp < 0:
        return rat_pow(rat_div((1, 1), a), -exp)
    if exp == 0:
        return (1, 1)
    res = (1, 1)
    base = rat_make(a[0], a[1])
    e = exp
    while e > 0:
        if e & 1:
            res = rat_mul(res, base)
        base = rat_mul(base, base)
        e >>= 1
    return res


def rat_le(a: Rat, b: Rat) -> bool:
    return a[0] * b[1] <= b[0] * a[1]


def rat_lt(a: Rat, b: Rat) -> bool:
    return a[0] * b[1] < b[0] * a[1]


def rat_eq(a: Rat, b: Rat) -> bool:
    return a[0] * b[1] == b[0] * a[1]


def rat_floor(a: Rat) -> int:
    return a[0] // a[1]


def rat_ceil(a: Rat) -> int:
    return -((-a[0]) // a[1])


# ---------------------------------------------------------------------------
# `#125` `w_orth_z` & `parseval_e2q`, `#170` `O(D)` Mirrored Gram, `26-M3c` `J_2`
# ---------------------------------------------------------------------------


def w_orth_z(q: int, n: int, meter: Optional[OperatorMeter] = DEFAULT_METER) -> int:
    """
    `#125` centered orthogonal FTDM channel `wOrthZ q n = q - 1` if `q | n` else `-1`.
    Lives strictly outside `parseval`/`e2q`-named functions (`BANNED_PARSEVAL_Q_MINUS_1_*`).
    """
    if q < 1:
        raise ValueError("q must be >= 1")
    val = (q - 1) if (n % q == 0) else -1
    _tick(meter, "w_orth_z", 1, 1)
    return val


def parseval_e2q_identity(
    R_list: Sequence[int], Q_list: Sequence[int], meter: Optional[OperatorMeter] = DEFAULT_METER
) -> Dict[str, Any]:
    """
    `#125` (`parsevalE2Q` & `parsevalE2Q_expand`) exact rational Parseval energy using `1/q` denominator:
      `E_2(R, Q) = sum_{q in Q} (h_q(R) - |R| / q)^2`
                 `= sum h_q^2 - 2*|R|*sum(h_q / q) + |R|^2 * sum(1 / q^2)`.
    """
    card_r = len(R_list)
    direct = (0, 1)
    sum_hq_sq = 0
    sum_hq_over_q = (0, 1)
    sum_inv_q_sq = (0, 1)
    ops = 0

    for q in Q_list:
        if q < 1:
            raise ValueError("All q in Q_list must be >= 1")
        hq = 0
        for n in R_list:
            ops += 1
            if n % q == 0:
                hq += 1
        # Direct term: ((hq * q - card_r) / q)^2, denominator q^2
        diff_num = hq * q - card_r
        term_direct = rat_make(diff_num * diff_num, q * q)
        direct = rat_reduce_by_primes(rat_add(direct, term_direct))

        # Expanded terms (using strictly `1/q` and `1/q^2`)
        sum_hq_sq += hq * hq
        sum_hq_over_q = rat_reduce_by_primes(rat_add(sum_hq_over_q, rat_make(hq, q)))
        sum_inv_q_sq = rat_reduce_by_primes(rat_add(sum_inv_q_sq, rat_make(1, q * q)))

    expanded = rat_add(
        rat_sub((sum_hq_sq, 1), rat_mul((2 * card_r, 1), sum_hq_over_q)),
        rat_mul((card_r * card_r, 1), sum_inv_q_sq),
    )
    expanded = rat_reduce_by_primes(expanded)
    identity_exact = rat_eq(direct, expanded)
    nonneg_ok = rat_le((0, 1), direct)
    _tick(meter, "parseval_e2q", 1, max(1, ops))
    return {
        "direct": direct,
        "expanded": expanded,
        "identity_exact": identity_exact,
        "nonneg_ok": nonneg_ok,
        "card_R": card_r,
        "card_Q": len(Q_list),
    }


def parseval_e2q_check(
    R_list: Sequence[int], Q_list: Sequence[int], meter: Optional[OperatorMeter] = DEFAULT_METER
) -> bool:
    """Boolean exact check of `#125` `parsevalE2Q_expand` with `1/q` denominator."""
    res = parseval_e2q_identity(R_list, Q_list, meter=meter)
    return bool(res["identity_exact"] and res["nonneg_ok"])


def depth_pulse(p: int, e: int, x: int) -> int:
    """`depthPulse p e x`: `1` iff `p^e | x` else `0`."""
    if p < 2 or e < 0:
        raise ValueError("Requires p >= 2 and e >= 0")
    if e == 0:
        return 1
    return 1 if (x % (p ** e) == 0) else 0


def depth_band(p: int, k: int, x: int) -> int:
    """`depthBand p k x = p * depthPulse p (k+1) x - depthPulse p k x`."""
    return p * depth_pulse(p, k + 1, x) - depth_pulse(p, k, x)


def _padic_val_capped(x: int, p: int, cap: int) -> int:
    if x == 0:
        return cap
    ax = -x if x < 0 else x
    v = 0
    while v < cap and ax % p == 0:
        ax //= p
        v += 1
    return v


def _padic_val_exact(x: int, p: int) -> int:
    if x == 0:
        raise ValueError("p-adic valuation of 0 is unbounded")
    ax = -x if x < 0 else x
    v = 0
    while ax % p == 0:
        ax //= p
        v += 1
    return v


def _prefix_scan(vals: Sequence[int]) -> List[int]:
    pref = [0] * (len(vals) + 1)
    acc = 0
    for i, val in enumerate(vals):
        acc += val
        pref[i + 1] = acc
    return pref


def linear_mirrored_gram_matvec_from_arrays(
    C: Sequence[int],
    dL: Sequence[int],
    dR: Sequence[int],
    x_vec: Sequence[int],
    p: int,
    v: int,
    D: int,
    meter: Optional[OperatorMeter] = DEFAULT_METER,
) -> List[int]:
    """
    `#170` (`linearMirroredGramMatvec`): Exact `O(D)` shared-array mirrored valuation Gram matvec.
    Requires `len(C) >= D`, `len(dL) >= D`, `len(dR) >= D`, `len(x_vec) >= D`.
    """
    prefX = _prefix_scan(x_vec[:D])
    prefR = _prefix_scan([dR[l] * x_vec[l] for l in range(D)])
    totalR = prefR[D]
    outerR = (totalR - prefR[v + 1]) if (v + 1 <= D) else 0
    tailDot = (p - 1) * prefX[min(D, v)] - (x_vec[v] if v < D else 0)

    out = [0] * D
    p_m1 = p - 1
    p_m2 = p - 2
    for k in range(D):
        if k < v:
            out[k] = (
                p_m1 * dL[k] * prefX[k]
                + (p_m1 * C[k] + p_m2 * dL[k]) * x_vec[k]
                + p_m1 * (totalR - prefR[k + 1])
            )
        elif k == v:
            out[k] = p_m1 * dL[v] * prefX[v] + (-C[v] - dL[v] - dR[v]) * x_vec[v] - outerR
        else:
            out[k] = dL[k] * tailDot
    _tick(meter, "linear_mirrored_gram_eval", 1, max(1, 18 * D + 16))
    return out


def linear_mirrored_gram_eval(
    S_list: Sequence[int],
    E: int,
    p: int,
    D: int,
    x_vec: Sequence[int],
    meter: Optional[OperatorMeter] = DEFAULT_METER,
) -> List[int]:
    """
    `#170` (`linearMirroredGramMatvec_exact`): Evaluate `(M_E * x)[0..D-1]` in `O(|S| + D)` time
    where `M_E[k, l] = sum_{s in S} depthBand(p, k, s) * depthBand(p, l, E - s)`.
    """
    if p < 2 or D < 0 or len(x_vec) < D:
        raise ValueError("Invalid arguments to linear_mirrored_gram_eval")
    if E == 0:
        raise ValueError("E must be nonzero so v_p(E) is finite")
    v = _padic_val_exact(E, p)

    # Compute maskedDepthCount C[0..D] and C_R[0..D] via O(|S| + D) difference arrays
    diff_L = [0] * (D + 2)
    diff_R = [0] * (D + 2)
    cap = D + 1
    for s in S_list:
        vL = _padic_val_capped(s, p, cap)
        diff_L[0] += 1
        diff_L[vL + 1] -= 1
        vR = _padic_val_capped(E - s, p, cap)
        diff_R[0] += 1
        diff_R[vR + 1] -= 1

    C = [0] * (D + 1)
    C_R = [0] * (D + 1)
    accL = 0
    accR = 0
    for k in range(D + 1):
        accL += diff_L[k]
        accR += diff_R[k]
        C[k] = accL
        C_R[k] = accR

    dL = [p * C[k + 1] - C[k] for k in range(D)]
    dR = [p * C_R[k + 1] - C_R[k] for k in range(D)]
    if meter is not None:
        meter.add_prim_ops(len(S_list) + 2 * D)
    return linear_mirrored_gram_matvec_from_arrays(C[:D], dL, dR, x_vec, p, v, D, meter=meter)


def naive_mirrored_gram_matvec(
    S_list: Sequence[int], E: int, p: int, D: int, x_vec: Sequence[int]
) -> List[int]:
    """Reference `O(|S| * D^2)` direct evaluator for `#170` bit-exact self-tests."""
    out = [0] * D
    for k in range(D):
        row_acc = 0
        for l in range(D):
            entry = 0
            for s in S_list:
                entry += depth_band(p, k, s) * depth_band(p, l, E - s)
            row_acc += entry * x_vec[l]
        out[k] = row_acc
    return out


def jordan_totient_j2(
    prime_factors: Union[Mapping[int, int], Iterable[Union[int, Tuple[int, int]]]],
    meter: Optional[OperatorMeter] = DEFAULT_METER,
) -> int:
    """
    `26-M3c` Second Jordan Totient `J_2(f) = prod_{p^e || f} p^(2e - 2) * (p^2 - 1)`.
    Accepts `{p: e}`, `[(p, e), ...]`, or squarefree `[p_1, p_2, ...]`.
    """
    result = 1
    steps = 0
    if isinstance(prime_factors, Mapping):
        items = prime_factors.items()
    else:
        items = []
        for item in prime_factors:
            if isinstance(item, tuple):
                items.append(item)
            else:
                items.append((int(item), 1))
    for p, e in items:
        if p < 2 or e < 1:
            raise ValueError(f"Invalid prime power ({p}, {e}) in jordan_totient_j2")
        steps += 1
        term = (p * p - 1)
        if e > 1:
            term *= p ** (2 * e - 2)
        result *= term
    _tick(meter, "jordan_totient_j2", 1, max(1, steps))
    return result


# ---------------------------------------------------------------------------
# Quarantined Post-Open Verifier (`R50-ANTI-DRIFT-04`)
# ---------------------------------------------------------------------------


def postopen_verify_lpf_gpf(
    n: int, bank: Sequence[int], meter: Optional[OperatorMeter] = DEFAULT_METER
) -> Dict[str, Any]:
    """
    STRICTLY QUARANTINED post-open factorization / LPF / GPF verifier.
    Never called by forecast routines (`guard_forecast_no_postopen_peeking`).
    """
    if n < 2:
        raise ValueError(f"postopen_verify_lpf_gpf requires n >= 2, got {n}")
    rem = n
    factors: List[Tuple[int, int]] = []
    ops = 0
    for p in bank:
        ops += 1
        if p * p > rem:
            break
        if rem % p == 0:
            exp = 0
            while rem % p == 0:
                rem //= p
                exp += 1
                ops += 1
            factors.append((p, exp))
    if rem > 1:
        # Either rem is prime (if bank covered isqrt(n)) or bank was too small
        if bank and bank[-1] * bank[-1] >= rem:
            factors.append((rem, 1))
        elif isqrt(n) <= (bank[-1] if bank else 1):
            factors.append((rem, 1))
        else:
            raise ValueError(f"Bank ceiling insufficient to factor n={n} completely (rem={rem})")
    lpf = factors[0][0]
    gpf = factors[-1][0]
    omega = len(factors)
    big_omega = sum(e for _, e in factors)
    _tick(meter, "postopen_verify_lpf_gpf", 1, max(1, ops))
    return {
        "n": n,
        "lpf": lpf,
        "gpf": gpf,
        "omega": omega,
        "big_omega": big_omega,
        "is_prime": (omega == 1 and big_omega == 1),
        "factors": factors,
    }


# ---------------------------------------------------------------------------
# Deterministic M0 Self-Test & Receipt Emitter
# ---------------------------------------------------------------------------


def _canonical_sha256(obj: Any) -> str:
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def _bad_q_minus_1_energy(R_list: Sequence[int], Q_list: Sequence[int]) -> Rat:
    """Negative-control helper only: heuristic `(q - 1)` denominator (kept outside `parseval`/`e2q`)."""
    card_r = len(R_list)
    acc = (0, 1)
    for q in Q_list:
        hq = sum(1 for n in R_list if n % q == 0)
        diff_num = hq * (q - 1) - card_r
        term = rat_make(diff_num * diff_num, (q - 1) * (q - 1))
        acc = rat_reduce_by_primes(rat_add(acc, term))
    return acc


def postopen_verify_peeking_probe() -> bool:
    """Negative control: verifies `guard_forecast_no_postopen_peeking` blocks calls from `postopen_verify_*`."""
    try:
        guard_forecast_no_postopen_peeking()
        return False
    except AntiDriftViolation:
        return True


def self_test_m0(receipt_path: Optional[Path] = None) -> Dict[str, Any]:
    """Run all M0 unit checks and negative controls, writing `r50_m0_self_test_receipt.json`."""
    t0 = time.perf_counter_ns()
    meter = OperatorMeter()
    checks: Dict[str, bool] = {}

    # 1. `#171` prime bank exactness up to 10_000 and fast extension up to 200_000
    bank_10k = generate_primes_up_to(10_000, meter=meter)
    checks["bank_10k_count_1229"] = (len(bank_10k) == 1229 and bank_10k[0] == 2 and bank_10k[-1] == 9973)
    bank_100 = generate_primes_up_to(100, meter=meter)
    checks["bank_100_count_25"] = (len(bank_100) == 25 and pi_bank(97, bank_100, meter=meter) == 25)
    m12_100 = bank_mod12_split(bank_100, meter=meter)
    checks["bank_mod12_split_100"] = (
        pi_bank_mod12(100, "R1", m12_100, meter=meter)
        + pi_bank_mod12(100, "R5", m12_100, meter=meter)
        + pi_bank_mod12(100, "R7", m12_100, meter=meter)
        + pi_bank_mod12(100, "R11", m12_100, meter=meter)
        == 23  # 25 primes minus {2, 3}
    )
    # Cross-check is_prime_by_bank on [2..300]
    expected_small = set(generate_primes_up_to(300, meter=meter))
    checks["is_prime_by_bank_exact_300"] = all(
        is_prime_by_bank(x, bank_100, meter=meter) == (x in expected_small) for x in range(2, 301)
    )
    bank_200k = generate_primes_up_to(200_000, meter=meter)
    checks["bank_200k_count_17984"] = (len(bank_200k) == 17984 and bank_200k[-1] == 199999)

    # 2. Primorials & Euler modular inverse (W_4..W_12)
    w4, phi4, _ = primorial_and_totient(4, meter=meter)
    w7, phi7, _ = primorial_and_totient(7, meter=meter)
    w12, phi12, _ = primorial_and_totient(12, meter=meter)
    checks["primorial_W4_210"] = (w4 == 210 and phi4 == 48)
    checks["primorial_W7_510510"] = (w7 == 510510 and phi7 == 92160)
    checks["primorial_W12_13digits"] = (w12 == 7420738134810 and len(str(w12)) == 13 and phi12 == 1103619686400)
    inv_41_w12 = mod_inv_primorial(41, w12, phi12, meter=meter)
    checks["mod_inv_primorial_W12_exact"] = ((41 * inv_41_w12) % w12 == 1)
    inv_7_97 = mod_inv_prime(7, 97, meter=meter)
    checks["mod_inv_prime_97_exact"] = ((7 * inv_7_97) % 97 == 1)

    # 3. Open square-shell & `#010` / `#013` coordinate witnesses
    l4, u4 = open_square_shell(4, meter=meter)
    checks["open_shell_N4"] = (l4 == 17 and u4 == 24)
    gc = make_grid_coord(210, 10007, meter=meter)
    ws = make_wave_shear_witness(210, 97, 10007, meter=meter)
    checks["grid_and_wave_shear_010_013"] = (
        gc.cardinal == 10007 and ws.cardinal == 10007 and verify_wave_shear_witness(ws, meter=meter)
    )
    # Negative control: closed [16, 25] violates strict open square-shell guard
    closed_16_25_caught = False
    try:
        guard_open_shell_strict(16, 25, 4)
    except AntiDriftViolation:
        closed_16_25_caught = True
    checks["c34_g3_closed_16_25_rejected"] = closed_16_25_caught

    # 4. Klein-4 Mod-12 rails & chiral square immunity
    checks["mod12_self_inverse"] = all(inv_mod12_rail(r, meter=meter) == r for r in MOD12_RAILS)
    checks["mod12_w_minus_times_w_minus_eq_w_plus"] = (
        mul_mod12_rail("R7", "R11", meter=meter) == "R5"
        and chiral_lane(5, meter=meter) == "W+"
        and chiral_lane(7, meter=meter) == "W-"
        and chiral_lane(11, meter=meter) == "W-"
        and mod12_target_partner_rail("R11", "R7", meter=meter) == "R5"
        and mod12_target_partner_rail("R11", "R5", meter=meter) == "R7"
        and is_doubly_square_immune_mod12("R11")
    )
    checks["mod12_squares_never_in_R5_R7_R11"] = all(
        classify_mod12_rail(k * k, meter=meter) in (None, "R1") for k in range(1, 200)
    )

    # 5. `#125` `w_orth_z` & `parseval_e2q` + negative control against `q - 1`
    R_sample = [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35]
    Q_sample = [3, 5, 7, 11]
    p_res = parseval_e2q_identity(R_sample, Q_sample, meter=meter)
    w_orth_sum_q7 = sum(w_orth_z(7, r, meter=meter) for r in range(7))
    bad_e2q = _bad_q_minus_1_energy(R_sample, Q_sample)
    bad_denom_disagrees = not rat_eq(p_res["direct"], bad_e2q)
    checks["parseval_e2q_1_over_q_exact"] = (
        bool(p_res["identity_exact"]) and bool(p_res["nonneg_ok"]) and w_orth_sum_q7 == 0 and bad_denom_disagrees
    )

    # 6. `#170` `O(D)` linear mirrored Gram vs naive `O(D^2)` across `v = 0, 0 < v < D, v >= D`
    S_gram = [3, 5, 6, 9, 12, 18, 27, 41]
    x_gram = [2, -3, 5, 7, -11, 13, 17, -19, 23]
    gram_cases_ok = True
    for E_val in (28, 36, 243):  # v_3(28)=0, v_3(36)=2 < D=6, v_3(243)=5 >= D=4
        D_val = 4 if E_val == 243 else 6
        fast_y = linear_mirrored_gram_eval(S_gram, E_val, 3, D_val, x_gram, meter=meter)
        naive_y = naive_mirrored_gram_matvec(S_gram, E_val, 3, D_val, x_gram)
        if fast_y != naive_y:
            gram_cases_ok = False
    checks["linear_mirrored_gram_170_exact"] = gram_cases_ok

    # 7. `26-M3c` Jordan totient `J_2(30)` (`3*8*24 = 576`) and `J_2(12)` (`2^2*(4-1)*(9-1) = 96`)
    j2_30 = jordan_totient_j2([2, 3, 5], meter=meter)
    j2_12 = jordan_totient_j2({2: 2, 3: 1}, meter=meter)
    checks["jordan_totient_j2_exact"] = (j2_30 == 576 and j2_12 == 96)

    # 8. Exact integer rational ops (0 floats, 0 gcd)
    ra = rat_make(3, 4)
    rb = rat_make(5, 6)
    checks["rational_exact_no_gcd"] = (
        rat_eq(rat_add(ra, rb), (19, 12))
        and rat_eq(rat_sub(rb, ra), (1, 12))
        and rat_eq(rat_mul(ra, rb), (5, 8))
        and rat_eq(rat_div(ra, rb), (9, 10))
        and rat_floor((19, 12)) == 1
        and rat_ceil((19, 12)) == 2
    )

    # 9. Quarantined `postopen_verify_lpf_gpf` & negative controls
    f_60 = postopen_verify_lpf_gpf(60, bank_100, meter=meter)
    checks["postopen_verify_60"] = (
        f_60["lpf"] == 2 and f_60["gpf"] == 5 and f_60["omega"] == 3 and f_60["big_omega"] == 4
    )
    checks["postopen_peeking_guard_rejected"] = postopen_verify_peeking_probe()
    zero_cap_rejected = False
    try:
        guard_no_zero_cap_trace(0, 5)
    except AntiDriftViolation:
        zero_cap_rejected = True
    checks["r48a_guard_m0_01_zero_cap_rejected"] = zero_cap_rejected

    pronic_rejected = False
    try:
        guard_no_centered_pronic_primary("centered_pronic_micro_sliver")
    except AntiDriftViolation:
        pronic_rejected = True
    checks["r50_anti_drift_02_pronic_rejected"] = pronic_rejected

    all_ok = all(checks.values())
    meter_snap = meter.snapshot()
    results_payload = {
        "schema_id": "R50_M0_SELF_TEST_V1",
        "checks": checks,
        "bank_10k_len": len(bank_10k),
        "bank_200k_len": len(bank_200k),
        "w12_digits": len(str(w12)),
        "j2_30": j2_30,
        "j2_12": j2_12,
        "parseval_direct_num": p_res["direct"][0],
        "parseval_direct_den": p_res["direct"][1],
    }
    elapsed_ns = time.perf_counter_ns() - t0
    elapsed_ms_whole, elapsed_ms_frac = divmod(elapsed_ns // 10_000, 100)
    elapsed_ms_str = f"{elapsed_ms_whole}.{elapsed_ms_frac:02d}"

    receipt: Dict[str, Any] = {
        "module": "M0_run50_native_tail9_engine",
        "all_checks_ok": all_ok,
        "op_count": meter_snap["op_count"],
        "native_operator_receipts": meter_snap["native_operator_receipts"],
        "elapsed_ms_str": elapsed_ms_str,
        "results": results_payload,
        "results_sha256": _canonical_sha256(results_payload),
    }

    if receipt_path is not None:
        receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return receipt


if __name__ == "__main__":
    out_path = Path(__file__).resolve().parent / "r50_m0_self_test_receipt.json"
    rec = self_test_m0(receipt_path=out_path)
    print(
        json.dumps(
            {
                "module": rec["module"],
                "all_checks_ok": rec["all_checks_ok"],
                "op_count": rec["op_count"],
                "elapsed_ms_str": rec["elapsed_ms_str"],
                "results_sha256": rec["results_sha256"],
                "receipt_path": str(out_path),
            },
            indent=2,
        )
    )
    raise SystemExit(0 if rec["all_checks_ok"] else 1)
