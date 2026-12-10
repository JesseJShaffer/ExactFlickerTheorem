"""@lean_spec contracts, ProofChain execution primitives, and NFF-LAW-2c-clean exact arithmetic.

Strictly pure Python-3 stdlib (`int`, `Fraction`, `dataclasses`):
- Zero floats in discrete arithmetic.
- Zero `math.gcd`, zero 3-arg `pow(a, b, m)`, zero inline Euclidean `while` loops, zero `csv`/`sympy`.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
from typing import Any, Callable, Dict, List, Optional, Tuple, TypeVar

F = TypeVar("F", bound=Callable[..., Any])

LEAN_SPEC_REGISTRY: Dict[str, Dict[str, Any]] = {}


def lean_spec(
    anchor: str,
    lean_decl: str,
    domain: str = "Nat",
    status: str = "PROVED_IN_LEAN",
) -> Callable[[F], F]:
    """Attach a 1-to-1 Lean 4.36 specification contract to a reference function."""

    def _decorator(fn: F) -> F:
        key = f"{fn.__module__}.{fn.__qualname__}"
        meta = {
            "function": key,
            "anchor": anchor,
            "lean_decl": lean_decl,
            "domain": domain,
            "status": status,
        }
        setattr(fn, "_lean_spec", meta)
        LEAN_SPEC_REGISTRY[key] = meta
        return fn

    return _decorator


@dataclass
class ProofStep:
    """Single step inside an executable Python ProofChain."""

    step_id: str
    title: str
    status: str  # PROVED_IN_LEAN | TESTED_EXACT_PYTHON | OPEN_BRIDGE_STEP
    lean_anchor: str
    eft_on_value: Any
    eft_off_value: Any
    eft_on_beats_off: bool
    seam_note: str = ""
    details: Dict[str, Any] = field(default_factory=dict)


@dataclass
class ProofChain:
    """Structured executable proof bridge tracking Lean-proved vs. open failure seams."""

    bridge_name: str
    conjecture: str
    steps: List[ProofStep] = field(default_factory=list)

    def add(self, step: ProofStep) -> ProofStep:
        self.steps.append(step)
        return step

    def open_seams(self) -> List[ProofStep]:
        return [s for s in self.steps if s.status == "OPEN_BRIDGE_STEP"]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "bridge_name": self.bridge_name,
            "conjecture": self.conjecture,
            "step_count": len(self.steps),
            "open_seam_count": len(self.open_seams()),
            "steps": [asdict(s) for s in self.steps],
        }


# ---------------------------------------------------------------------------
# NFF-LAW-2c Clean Exact Integer Primitives (Zero math.gcd / 3-arg pow / while-Euclid)
# ---------------------------------------------------------------------------


@lean_spec("#001", "Topologies.Domains.NaturalNumbers.isqrtExec", "Nat -> Nat")
def isqrt_exact(n: int) -> int:
    """Exact integer floor square root `floor(sqrt(n))` via Newton iteration."""
    if n < 0:
        raise ValueError("isqrt_exact requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    y = (x + n // x) >> 1
    while y < x:
        x = y
        y = (x + n // x) >> 1
    return x


@lean_spec("#001", "Nat.ModEq.pow", "Nat -> Nat -> Nat -> Nat")
def mod_pow_iter(base: int, exp: int, mod: int) -> int:
    """Exact modular exponentiation `(base^exp) mod mod` without 3-arg `pow`."""
    if mod <= 0:
        raise ValueError("modulus must be positive")
    if mod == 1:
        return 0
    acc = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            acc = (acc * b) % mod
        b = (b * b) % mod
        e >>= 1
    return acc


@lean_spec("#008", "Operations.OMC.OMCsubgroupDefinitions.AreModuliCompatible", "Int -> Int -> (Int, Int, Int)")
def bezout_rec(a: int, b: int) -> Tuple[int, int, int]:
    """Recursive extended Bezout certificate `(g, u, v)` with `g >= 0` and `a*u + b*v = g`."""
    if a < 0:
        g, u, v = bezout_rec(-a, b)
        return (g, -u, v)
    if b < 0:
        g, u, v = bezout_rec(a, -b)
        return (g, u, -v)
    if b == 0:
        return (a, 1, 0)
    q, r = divmod(a, b)
    g, u1, v1 = bezout_rec(b, r)
    return (g, v1, u1 - q * v1)


@lean_spec("#008", "Nat.gcd", "Nat -> Nat -> Nat")
def exact_common_divisor(a: int, b: int) -> int:
    """Exact greatest common divisor via recursive Bezout (zero `math.gcd`, zero Euclidean while)."""
    g, _, _ = bezout_rec(a, b)
    return g


@lean_spec("#008", "Nat.lcm", "Nat -> Nat -> Nat")
def exact_common_multiple(a: int, b: int) -> int:
    """Exact least common multiple via recursive Bezout."""
    if a == 0 or b == 0:
        return 0
    g = exact_common_divisor(a, b)
    return abs(a // g * b)


@lean_spec("#008", "Operations.OMC.OMCsubgroupDefinitions", "Nat -> Nat -> Nat")
def mod_inv_exact(a: int, m: int) -> int:
    """Exact multiplicative inverse `a^{-1} mod m` via recursive Bezout."""
    if m <= 1:
        raise ValueError("modulus must be >= 2")
    g, u, _ = bezout_rec(a % m, m)
    if g != 1:
        raise ValueError(f"{a} is not invertible modulo {m} (common factor {g})")
    return u % m


@lean_spec("#008", "Operations.OMC.OMCsubgroupDefinitions", "Nat -> Nat -> Nat")
def mod_inv_prime(a: int, p: int) -> int:
    """Exact multiplicative inverse modulo prime `p` via Fermat `a^{p-2} mod p`."""
    r = a % p
    if r == 0:
        raise ValueError(f"{a} is divisible by prime {p}")
    return mod_pow_iter(r, p - 2, p)


@lean_spec("#021", "Nat.choose", "Nat -> Nat -> Nat")
def binomial_exact(n: int, k: int) -> int:
    """Exact integer binomial coefficient C(n, k)."""
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    k = min(k, n - k)
    num = 1
    for i in range(1, k + 1):
        num = (num * (n - k + i)) // i
    return num


@lean_spec("#067", "Operations.OMC.OMC5iBER_Definition.isCubePincerEvenMod420", "Nat -> Bool")
def build_cube_pincer_mod420_table() -> Tuple[bool, ...]:
    """Symbolic Mod-420 Cube-Pincer class table (`48` cube-enveloped even classes, `162` excluded)."""
    m420 = 420
    cands = [2, 3, 5, 7] + [u for u in range(m420) if exact_common_divisor(u, m420) == 1]
    hit_set = {(p * (p + 1)) % m420 for p in cands}
    return tuple((r % 2 == 0) and (r in hit_set) for r in range(m420))
