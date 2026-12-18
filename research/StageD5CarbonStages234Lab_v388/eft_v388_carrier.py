#!/usr/bin/env python3
"""
Pure-stdlib Native ExactFlickerTheorem Carrier for `StageD5CarbonStages234Lab_v388` (`v3.88-research`):
- Zero `gcd`, zero flat lookup tables, zero external libraries.
- Full `#010/#013` `(t_wave, r_slot, u_cof, rem)` GridCoord & WaveShearQuotientWitness.
- Exact `#163` lifted quotient shear `R_{pd} = R_d + d * (Q_d mod p)`.
- Exact `#024/#162` `e_depth_exec`, `indexed_rsc5`, and `exact_species_14` (`UNIT` + 13 species).
- Exact `#125/#167` `korial`, `primorial_up_to`, `lcm_range`, `minimal_lock_anchor`, `flog`, `plog`, `sq_flog`.
- Exact `A.4 §3` maximal aligned factorial telescoping `factorial_telescope_tiles`.
"""
from __future__ import annotations

import math
import resource
from typing import Dict, List, Tuple


def peak_rss_mb() -> float:
    return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 2)


def isqrt_nat(n: int) -> int:
    return math.isqrt(n) if n >= 0 else 0


def grid_coord_010_013(A: int, x: int, d: int) -> Tuple[int, int, int, int]:
    """Full `#010` `GridCoord A` + `#013` `WaveShearQuotientWitness`:
    `A * t_wave + r_slot == x == d * u_cof + rem`."""
    t_wave, r_slot = divmod(x, A)
    u_cof, rem = divmod(x, d)
    assert A * t_wave + r_slot == x
    assert d * u_cof + rem == x
    return t_wave, r_slot, u_cof, rem


def lifted_quotient_shear_163(x: int, d: int, p: int) -> Tuple[int, int, int, int]:
    """Exact `#163` `R_{pd} = R_d + d * (Q_d mod p)` and `Q_{pd} = Q_d // p`."""
    q_d, r_d = divmod(x, d)
    q_pd, q_mod = divmod(q_d, p)
    r_pd = r_d + d * q_mod
    assert (p * d) * q_pd + r_pd == x and 0 <= r_pd < p * d
    return q_d, r_d, q_pd, r_pd


def e_depth_exec(x: int, p: int) -> int:
    """Exact p-adic valuation `eDepthExec x p` (returns 0 if x == 0 or p < 2)."""
    if x == 0 or p < 2:
        return 0
    e = 0
    v = x
    while v % p == 0:
        v //= p
        e += 1
    return e


def build_pulse_owners_and_primes(limit: int) -> Tuple[Dict[int, int], List[int]]:
    """Zero-`gcd` ExactFlicker first-owner pulse generator (no flat array lookup)."""
    owner_pulse: Dict[int, int] = {}
    primes: List[int] = []
    for n in range(2, limit + 1):
        if n not in owner_pulse:
            owner_pulse[n] = n
            primes.append(n)
            # Emit first-owner pulses p * u (u >= p) owned by p if not already owned by a smaller prime
            for mult in range(n * n, limit + 1, n):
                if mult not in owner_pulse:
                    owner_pulse[mult] = n
    return owner_pulse, primes


def coprime_to_bank(x: int, bank: Tuple[int, ...]) -> bool:
    """Zero-`gcd` residue coprimality check against an explicit prime bank."""
    return all(x % p != 0 for p in bank)


def factorize_via_owners(n: int, owner_pulse: Dict[int, int]) -> List[Tuple[int, int]]:
    """Exact prime-power factorization via disjoint first-owner pulse chain (zero `gcd`)."""
    if n <= 1:
        return []
    out: List[Tuple[int, int]] = []
    v = n
    while v > 1:
        p = owner_pulse[v]
        e = 0
        while v % p == 0:
            v //= p
            e += 1
        out.append((p, e))
    return out


def prime_ex_decomp(e: int) -> Tuple[int, int, int, int, int]:
    """Exact `PrimeExDefinitions` decomposition `(linExp, sqExp, cbExp, sqInd, sharedInd)`."""
    if e <= 0:
        return (0, 0, 0, 0, 0)
    if e == 1:
        return (1, 0, 0, 0, 0)
    if e % 2 == 0:
        return (0, e // 2, 0, 1, 0)
    b = (e - 3) // 2
    sq_i = 1 if b >= 1 else 0
    return (0, b, 1, sq_i, sq_i)


def indexed_rsc5_from_facs(facs: List[Tuple[int, int]]) -> Dict[str, int]:
    """Exact `RSC_canonicalDefinitions.indexedRSC5Of` from prime-power pairs `(p, e)`."""
    k = j = ell = s = B = 0
    for _, e in facs:
        lin, sq, cb, sq_i, sh_i = prime_ex_decomp(e)
        k += lin
        j += sq_i
        ell += cb
        s += sh_i
        B += sq
    return {"k": k, "j": j, "j0": j - s, "ell": ell, "c0": ell - s, "s": s, "B": B}


def classify_5tuple(I: Dict[str, int]) -> str:
    """Verbatim `ExactSpecies_canonicalDefinitions.classify5Tuple` (`UNIT` + 13 species)."""
    k, j, j0, ell, s, B = I["k"], I["j"], I["j0"], I["ell"], I["s"], I["B"]
    if k == 0 and j == 0 and ell == 0:
        return "UNIT"
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        return ("SQ_A" if B == 1 else "SQ_B") if j == 1 else "SQ_SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            return "C_A" if s == 0 else ("SQ_A_C_A" if B == 1 else "SQ_B_C_A")
        return "C_C"
    if ell == 0:
        return "P_SQ"
    if j0 == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def exact_species_14(n: int, owner_pulse: Dict[int, int]) -> str:
    """Verbatim `ExactSpecies_canonicalDefinitions.exactSpeciesOf` (`UNIT` + 13 nonunit species)."""
    if n <= 1:
        return "UNIT"
    return classify_5tuple(indexed_rsc5_from_facs(factorize_via_owners(n, owner_pulse)))


def korial(a: int, L: int) -> int:
    """Exact K-orial `K(a, L) = prod_{i=0}^{L-1} (a + i)`."""
    res = 1
    for i in range(L):
        res *= (a + i)
    return res


def flog_nat(X: int) -> int:
    """Exact inverse factorial cut `flog(X) = max {k : k! <= X}` (0 for X = 0)."""
    if X <= 0:
        return 0
    k = 1
    f = 1
    while f * (k + 1) <= X:
        k += 1
        f *= k
    return k


def sq_flog_nat(X: int) -> int:
    return flog_nat(isqrt_nat(X))


def plog_nat(X: int, primes: List[int]) -> int:
    """Exact inverse primorial cut `plog(X) = max {k : P_k# <= X}` (0 for X = 0 or 1)."""
    if X <= 1:
        return 0
    k = 0
    prod = 1
    for p in primes:
        if prod * p > X:
            break
        prod *= p
        k += 1
    return k


def primorial_up_to(N: int, primes: List[int]) -> int:
    prod = 1
    for p in primes:
        if p > N:
            break
        prod *= p
    return prod


def lcm_range(B: int, primes: List[int]) -> int:
    """Zero-`gcd` exact `lcm(1..B)` via prime-power maximal exponents `p^{floor(log_p B)}`."""
    res = 1
    for p in primes:
        if p > B:
            break
        pk = p
        while pk * p <= B:
            pk *= p
        res *= pk
    return res


def minimal_lock_anchor(H: int, B: int, primes: List[int]) -> int:
    return primorial_up_to(H, primes) * lcm_range(B, primes)


def factorial_telescope_tiles(a: int, b: int) -> List[Tuple[int, int, int]]:
    """Exact maximal aligned factorial telescoping of `[a, b)` into disjoint `(k, start, end)` tiles
    with `end - start = k!` and `k! | start`, ordered left-climb -> top core -> right-descent."""
    assert 0 <= a <= b
    if a == b:
        return []
    L = b - a
    f = flog_nat(L)

    def decompose(lo: int, hi: int, max_k: int) -> List[Tuple[int, int, int]]:
        if lo >= hi:
            return []
        for k in range(max_k, 0, -1):
            step = math.factorial(k)
            first = ((lo + step - 1) // step) * step
            last = (hi // step) * step
            if first < last:
                left = decompose(lo, first, k - 1)
                mid = [(k, s, s + step) for s in range(first, last, step)]
                right = decompose(last, hi, k - 1)
                return left + mid + right
        return []

    return decompose(a, b, f)
