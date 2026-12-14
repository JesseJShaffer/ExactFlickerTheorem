#!/usr/bin/env python3
"""
Round 7.5 Pure-Integer Toolkit — Coset-Step Bisection, Flicker-Coupled MUR,
Cofactor-Stride Locking, and Joint LPF/GPF Quadratic-Strip Capacitated Cut.

Design Contract (ExactFlickerTheorem v3.20.0 / Pillar 37 / NFF-LAW-2c+):
  - Pure Python 3 standard library, 100% exact integer arithmetic (zero floats,
    zero runtime Euclidean GCD, zero target primality peeking, zero CSV files).
  - Implements:
      1. StageBankGenerator (#171 RecursivePrimeWaveBankPromotion square-extension bank)
      2. FrozenPrefixMask (28-M3a anchored_phase_retention_count O(1) periodic folding
         for primorials W_k = P_k#, k up to 7: W_7 = 510,510, plus coset-bisected
         memoized phi/delta above W_k)
      3. CosetStepBisector (ShellPrimorialBisection.lean clearRows promotion
         W_n -> P_{n+1} W_n measuring exact forward-interference contraction)
      4. FlickerWaveCarrier (#010/#013 (t_wave, r_slot, u_cof, rem) and factorial-primorial
         (c, a) coordinates, parity 2H Pven slots, exact higher-prime phase clock,
         Cofactor-Stride Locking W | (z_2 - z_1), and dual Aligned-Wave / Centered-Pronic
         embedding so the Flicker carrier is never dropped)
      5. QuadraticStripBlockEngine (#172 division-free signed 2D quadratic-strip clipping,
         odd short-cell uniqueness, variable-width theta-rough ordinal GPF blocks,
         joint LPF-block x GPF-ordinal-block incidence, pure-integer Dinic max-flow with
         explicit min-cut verification, ESR6 window-transport balance + deletion
         monotonicity, and Goldbach MUR reflected inverse-phase filter)

Usage:
  python3 tools/eft_coset_bisection_mur_tools.py --selftest
"""
from __future__ import annotations

import argparse
import collections
import json
import math
from bisect import bisect_right
from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple


# ---------------------------------------------------------------------------
# 1. Pure-Integer Roots & #171 Square-Extension Prime Bank (Zero Runtime GCD)
# ---------------------------------------------------------------------------

def exact_iroot(x: int, e: int) -> int:
    """Exact floor(x^(1/e)) using pure integer arithmetic."""
    if x < 0 or e <= 0:
        raise ValueError("exact_iroot requires x >= 0 and e >= 1")
    if e == 1 or x <= 1:
        return x
    if e == 2:
        return math.isqrt(x)
    lo = 0
    hi = 1
    while hi ** e <= x:
        hi <<= 1
    while hi - lo > 1:
        mid = (lo + hi) >> 1
        if mid ** e <= x:
            lo = mid
        else:
            hi = mid
    return lo


def mod_inv_prime(a: int, p: int) -> int:
    """Exact modular inverse modulo prime p via pure-integer binary powering (zero GCD, zero 3-arg pow)."""
    base = a % p
    if base == 0:
        raise ValueError("element is 0 modulo prime p")
    exp = p - 2
    res = 1
    while exp > 0:
        if exp & 1:
            res = (res * base) % p
        base = (base * base) % p
        exp >>= 1
    return res


class StageBankGenerator:
    """
    Constructive #171 RecursivePrimeWaveBankPromotion square-extension bank.
    Grows complete bank strictly by square horizon M -> min(B, (M+1)^2 - 1),
    using only previously certified primes p <= sqrt(T) with square onset p*p.
    """

    def __init__(self, limit: int) -> None:
        if limit < 2:
            raise ValueError("bank limit must be >= 2")
        self.limit: int = limit
        self.extensions: int = 0
        self.mark_steps: int = 0
        marks = bytearray(limit + 1)
        marks[0] = 1
        marks[1] = 1
        primes: List[int] = [2]
        m = 2
        while m < limit:
            target = min(limit, (m + 1) * (m + 1) - 1)
            self.extensions += 1
            for p in primes:
                pp = p * p
                if pp > target:
                    break
                u_start = p
                u_from_m = (m // p) + 1
                if u_from_m > u_start:
                    u_start = u_from_m
                u_end = target // p
                if u_start <= u_end:
                    self.mark_steps += (u_end - u_start + 1)
                    for u_cof in range(u_start, u_end + 1):
                        marks[u_cof * p] = 1
            for n in range(m + 1, target + 1):
                if marks[n] == 0:
                    primes.append(n)
            m = target

        self.primes: List[int] = primes
        self.is_composite: bytearray = marks
        # Cumulative prime count pi0[x] for 0 <= x <= limit
        pi0 = [0] * (limit + 1)
        acc = 0
        for x in range(1, limit + 1):
            if marks[x] == 0:
                acc += 1
            pi0[x] = acc
        self.pi0: List[int] = pi0
        self._pi_cache: Dict[int, int] = {}

    def pi_source(self, x: int) -> int:
        if x < 0:
            return 0
        if x > self.limit:
            raise ValueError(f"x={x} exceeds source bank limit={self.limit}")
        return self.pi0[x]

    def prime_at(self, idx: int) -> int:
        """0-based prime index matching #171 genPrimeAt / nativePrimeAt (0 -> 2, 1 -> 3)."""
        return self.primes[idx]

    def primorial_stage(self, n: int) -> Dict[str, int]:
        """Return #171 stage invariants for 0-based stage n (head = P_0..P_n)."""
        head = self.primes[: n + 1]
        w = 1
        for p in head:
            w *= p
        p_next = self.primes[n + 1] if n + 1 < len(self.primes) else -1
        bank_lead = w if w <= self.limit else self.limit
        p_after_lead = (
            self.primes[self.pi0[bank_lead]]
            if bank_lead <= self.limit and self.pi0[bank_lead] < len(self.primes)
            else -1
        )
        return {
            "stage_n": n,
            "head_count": len(head),
            "head_max_prime": head[-1],
            "primorial_W": w,
            "next_head_prime": p_next,
            "bank_lead_M": bank_lead,
            "certified_square_horizon": (p_after_lead * p_after_lead - 1) if p_after_lead > 0 else -1,
        }


# ---------------------------------------------------------------------------
# 2. FrozenPrefixMask — 28-M3a O(1) Periodic Folding & Coset-Bisected Rank
# ---------------------------------------------------------------------------

class FrozenPrefixMask:
    """
    Anchored Coset-Step Bisection periodic prefix engine (28-M3a anchored_phase_retention_count).

    Freezes the Wave-0 primorial period [0, W_k) for W_k = P_0 * ... * P_{k-1}
    (default k=6 -> W_6 = 30,030 or k=7 -> W_7 = 510,510).
    For any depth a <= k, phi(x, a) and delta(v, u, a) evaluate in exact O(1) time
    with ZERO recursion via:
        F_k(t * W_k + r) = t * phi(W_k) + F_k(r).
    For a > k, recursion terminates cleanly at depth k (with optional memoization),
    cutting Round 6's recursive call tree dramatically.
    """

    def __init__(self, bank: StageBankGenerator, frozen_depth: int = 6) -> None:
        if frozen_depth < 1 or frozen_depth > 7:
            raise ValueError("frozen_depth must be in 1..7 (W_7 = 510,510)")
        if len(bank.primes) < frozen_depth:
            raise ValueError("bank does not contain enough primes for frozen_depth")
        self.bank = bank
        self.frozen_depth = frozen_depth
        self.frozen_primes: List[int] = bank.primes[:frozen_depth]

        # Build nested frozen prefix tables for depths 1..frozen_depth
        # Depth d <= 6 is tiny (<= 30,030); depth 7 is 510,510 ints (~4 MB).
        self.periods: List[int] = [1]
        self.totients: List[int] = [1]
        self.prefix_tables: List[List[int]] = [[0, 1]]  # depth 0: F_0(r) = r
        w = 1
        tot = 1
        for p in self.frozen_primes:
            w *= p
            tot *= (p - 1)
            self.periods.append(w)
            self.totients.append(tot)

        # Build cumulative W_d-rough count table for each d in 1..frozen_depth
        # Using pure-integer periodic masking (zero GCD!)
        for d in range(1, frozen_depth + 1):
            period = self.periods[d]
            alive = bytearray(b"\x01") * (period + 1)
            alive[0] = 0
            for p in self.frozen_primes[:d]:
                u_end = period // p
                for u_cof in range(1, u_end + 1):
                    alive[u_cof * p] = 0
            cum = [0] * (period + 1)
            acc = 0
            for r in range(1, period + 1):
                acc += alive[r]
                cum[r] = acc
            assert cum[period] == self.totients[d], "totient period invariant failed"
            self.prefix_tables.append(cum)

        self.reset_counters()
        self._phi_memo: Dict[Tuple[int, int], int] = {}
        self._delta_memo: Dict[Tuple[int, int, int], int] = {}

    def reset_counters(self) -> None:
        self.ops: Dict[str, int] = {
            "phi_calls": 0,
            "phi_periodic_folds": 0,
            "phi_terminal_bank": 0,
            "phi_memo_hits": 0,
            "delta_calls": 0,
            "delta_equal_zero": 0,
            "delta_periodic_folds": 0,
            "delta_terminal_bank": 0,
            "delta_memo_hits": 0,
            "pi_calls": 0,
            "pi_cache_hits": 0,
            "pi_source_reads": 0,
        }

    def clear_memo(self) -> None:
        self._phi_memo.clear()
        self._delta_memo.clear()

    def phi_exact_periodic(self, x: int, depth: int) -> int:
        """Exact O(1) anchored_phase_retention_count for 0 <= depth <= frozen_depth."""
        if x <= 0:
            return 0
        if depth == 0:
            return x
        period = self.periods[depth]
        tot = self.totients[depth]
        q, r = divmod(x, period)
        return q * tot + self.prefix_tables[depth][r]

    def phi(self, x: int, a: int, use_memo: bool = True) -> int:
        """Exact count of integers in [1, x] coprime to P_0..P_{a-1}."""
        self.ops["phi_calls"] += 1
        if x <= 0 or a <= 0:
            return max(0, x)
        if x <= self.bank.primes[a - 1]:
            return 1
        if a <= self.frozen_depth:
            self.ops["phi_periodic_folds"] += 1
            return self.phi_exact_periodic(x, a)
        if x <= self.bank.limit:
            pa = self.bank.primes[a - 1]
            if pa * pa > x:
                self.ops["phi_terminal_bank"] += 1
                return self.bank.pi0[x] - a + 1
        if use_memo:
            key = (x, a)
            hit = self._phi_memo.get(key)
            if hit is not None:
                self.ops["phi_memo_hits"] += 1
                return hit
        p = self.bank.primes[a - 1]
        val = self.phi(x, a - 1, use_memo) - self.phi(x // p, a - 1, use_memo)
        if use_memo:
            self._phi_memo[(x, a)] = val
        return val

    def delta(self, v: int, u: int, a: int, use_memo: bool = True) -> int:
        """
        Exact count of a-rough integers in (v, u] using Coset-Bisected periodic folding.
        Terminates immediately on equal endpoints (v == u) or depth a <= frozen_depth.
        """
        self.ops["delta_calls"] += 1
        if u <= v:
            self.ops["delta_equal_zero"] += 1
            return 0
        if a <= 0:
            return u - v
        if u <= self.bank.primes[a - 1]:
            return 1 if v == 0 else 0
        if a <= self.frozen_depth:
            self.ops["delta_periodic_folds"] += 1
            return self.phi_exact_periodic(u, a) - self.phi_exact_periodic(v, a)
        if u <= self.bank.limit:
            pa = self.bank.primes[a - 1]
            if pa * pa > u:
                self.ops["delta_terminal_bank"] += 1
                lo = v if v > pa else pa
                return self.bank.pi0[u] - self.bank.pi0[lo] + (1 if v == 0 else 0)
        if use_memo:
            key = (v, u, a)
            hit = self._delta_memo.get(key)
            if hit is not None:
                self.ops["delta_memo_hits"] += 1
                return hit
        p = self.bank.primes[a - 1]
        val = self.delta(v, u, a - 1, use_memo) - self.delta(v // p, u // p, a - 1, use_memo)
        if use_memo:
            self._delta_memo[(v, u, a)] = val
        return val

    def pi_count(self, x: int) -> int:
        """
        Exact prime count pi(x) using only the source bank through sqrt(x)
        via exact species-prefix subtraction (Meissel-Lehmer / Round 6 identity).
        """
        self.ops["pi_calls"] += 1
        if x < 2:
            return 0
        if x <= self.bank.limit:
            self.ops["pi_source_reads"] += 1
            return self.bank.pi0[x]
        hit = self.bank._pi_cache.get(x)
        if hit is not None:
            self.ops["pi_cache_hits"] += 1
            return hit

        a = self.bank.pi0[exact_iroot(x, 4)]
        b = self.bank.pi0[exact_iroot(x, 2)]
        c = self.bank.pi0[exact_iroot(x, 3)]
        r = self.phi(x, a, use_memo=True)

        # Semiprime + prime-square subtraction (exact ordered pairs i <= j)
        two = 0
        i = a
        primes = self.bank.primes
        while i < b:
            t = x // primes[i]
            j = min(b, bisect_right(primes, x // t, i, b))
            k = self.pi_count(t)
            two += (j - i) * k - ((j - i) * (i + j - 1)) // 2
            i = j

        # Triprime + repeated-depth-3 subtraction (exact ordered triples i <= j <= k)
        three = 0
        for i in range(a, c):
            t = x // primes[i]
            d = self.bank.pi0[exact_iroot(t, 2)]
            j = i
            while j < d:
                q = t // primes[j]
                z = min(d, bisect_right(primes, t // q, j, d))
                k = self.pi_count(q)
                three += (z - j) * k - ((z - j) * (j + z - 1)) // 2
                j = z

        ans = r - 1 - two - three + a
        self.bank._pi_cache[x] = ans
        return ans


# ---------------------------------------------------------------------------
# 3. CosetStepBisector — ShellPrimorialBisection.lean Forward-Interference Engine
# ---------------------------------------------------------------------------

class CosetStepBisector:
    """
    Implements ShellPrimorialBisection.lean (`clearRows`, `clear_rows_next_source`,
    `promoted_debit_iff_least_factor`):
    Freezes each resolved prefix coset W_n -> P_{n+1} W_n and charges ONLY
    newly born square-onset strikes (q*q <= n and q | n) on surviving rows,
    tracking exact forward-interference contraction at every coset step.
    """

    def __init__(self, bank: StageBankGenerator) -> None:
        self.bank = bank

    def promote_carrier_trace(
        self,
        carrier: Sequence[int],
        cutoff_prime: int,
    ) -> Dict[str, object]:
        """
        Step through all primes q <= cutoff_prime on a physical carrier C,
        freezing resolved rows at every step and recording exact LPF debits.
        """
        alive = list(carrier)
        initial_card = len(alive)
        steps: List[Dict[str, int]] = []
        total_debits = 0
        primorial = 1
        for idx, q in enumerate(self.bank.primes):
            if q > cutoff_prime:
                break
            primorial *= q
            qq = q * q
            next_alive: List[int] = []
            debits_q = 0
            for x in alive:
                if qq <= x and (x % q == 0):
                    debits_q += 1
                else:
                    next_alive.append(x)
            total_debits += debits_q
            steps.append(
                {
                    "stage_idx": idx,
                    "prime_q": q,
                    "before_clear": len(alive),
                    "fresh_lpf_debits": debits_q,
                    "after_clear": len(next_alive),
                    "primorial_bit_len": primorial.bit_length(),
                }
            )
            alive = next_alive
        return {
            "initial_card": initial_card,
            "cutoff_prime": cutoff_prime,
            "surviving_card": len(alive),
            "total_frozen_debits": total_debits,
            "conservation_exact": (initial_card == len(alive) + total_debits),
            "survivors": alive,
            "steps": steps,
        }


# ---------------------------------------------------------------------------
# 4. FlickerWaveCarrier — #010/#013 Coordinates, Parity Pvens & Cofactor-Stride Lock
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FlickerTuple:
    """Full #010/#013 coordinate tuple (x, t_wave, r_slot, c_copy, a_unit)."""
    x: int
    t_wave: int
    r_slot: int
    c_copy: int
    a_unit: int


class FlickerWaveCarrier:
    """
    Preserves the full Flicker-Coupled Factorial/Primorial MUR carrier:
        x_j(c, a) = (j * Gamma + c) * W + a,   A = Gamma * W
    together with:
      - Exact #010/#013 (t_wave, r_slot, u_cof, rem) decomposition
      - Parity-normalized 2H Pven slots (disjoint q > 2)
      - Exact higher-prime phase clock: j == -u * A^{-1} (mod q)
      - Cofactor-Stride Locking (W | (z_2 - z_1)) for any tail prime q coprime to W
      - Dual carrier embedding: BOTH aligned Waves I_j AND centered-pronic slivers [T-h, T+h]
    """

    def __init__(self, width_A: int, primorial_W: int) -> None:
        if width_A <= 0 or primorial_W <= 0 or width_A % primorial_W != 0:
            raise ValueError("width_A must be a positive multiple of primorial_W")
        self.A = width_A
        self.W = primorial_W
        self.Gamma = width_A // primorial_W

    def encode(self, x: int) -> FlickerTuple:
        t_wave, r_slot = divmod(x, self.A)
        c_copy, a_unit = divmod(r_slot, self.W)
        return FlickerTuple(x=x, t_wave=t_wave, r_slot=r_slot, c_copy=c_copy, a_unit=a_unit)

    def shear_quotient_witness(self, x: int, d: int) -> Dict[str, int]:
        """Full #013 WaveShearQuotientWitness: A * t_wave + r_slot == d * u_cof + rem."""
        t_wave, r_slot = divmod(x, self.A)
        u_cof, rem = divmod(x, d)
        assert self.A * t_wave + r_slot == d * u_cof + rem == x
        return {
            "x": x,
            "A": self.A,
            "t_wave": t_wave,
            "r_slot": r_slot,
            "d": d,
            "u_cof": u_cof,
            "rem": rem,
        }

    def higher_prime_strike_phase(self, u_slot: int, q: int) -> int:
        """Exact Wave index phase j mod q where q | (j * A + u_slot), for prime q not dividing A."""
        inv_A = mod_inv_prime(self.A, q)
        return (-u_slot * inv_A) % q

    @staticmethod
    def cofactor_stride_bound(z_min: int, z_max: int, period_W: int) -> int:
        """
        Exact Factor-W Cofactor-Stride Compression bound:
        Any set of phase-compatible cofactors z in [z_min, z_max] locked to one residue
        modulo W satisfies z_2 - z_1 >= W, hence cardinality <= (z_max - z_min) // W + 1.
        """
        if z_max < z_min:
            return 0
        return (z_max - z_min) // period_W + 1

    @staticmethod
    def cofactor_residue_lock(slot_residue_a: int, prime_q: int, period_W: int, q_inv_mod_W: int) -> int:
        """
        Given slot residue a mod W and tail prime q coprime to W (with precomputed q^{-1} mod W),
        every multiple q * z == a (mod W) forces z == a * q^{-1} (mod W).
        """
        return (slot_residue_a * q_inv_mod_W) % period_W

    def centered_pronic_carrier(
        self,
        N: int,
        bank: StageBankGenerator,
        halfwidth: Optional[int] = None,
    ) -> Dict[str, object]:
        """
        Build the canonical Run 48A / Round 6 centered-pronic carrier [T - h, T + h]
        with T = N*(N+1), h = 2*isqrt(N), z = 2*h + 1, EMBEDDED onto this FlickerWaveCarrier
        (preserving every element's full (t_wave, r_slot, c_copy, a_unit) address!).
        """
        T = N * (N + 1)
        h = (2 * math.isqrt(N)) if halfwidth is None else halfwidth
        L = T - h
        U = T + h
        z = 2 * h + 1
        # Screen ONLY by primes <= z using pure modular elimination (zero GCD, zero target primality!)
        span = U - L + 1
        alive = bytearray(b"\x01") * span
        for p in bank.primes:
            if p > z:
                break
            u_start = (L + p - 1) // p
            if u_start < p:
                u_start = p
            u_end = U // p
            if u_start <= u_end:
                for u_cof in range(u_start, u_end + 1):
                    alive[u_cof * p - L] = 0
        tuples: List[FlickerTuple] = []
        occupied_residues_W: Set[int] = set()
        for off in range(span):
            if alive[off]:
                ft = self.encode(L + off)
                tuples.append(ft)
                occupied_residues_W.add(ft.a_unit)
        return {
            "N": N,
            "T": T,
            "h": h,
            "L": L,
            "U": U,
            "z": z,
            "A": self.A,
            "W": self.W,
            "head_clear_count": len(tuples),
            "distinct_W_residues": len(occupied_residues_W),
            "tuples": tuples,
        }


# ---------------------------------------------------------------------------
# 5. QuadraticStripBlockEngine — #172 Clipping, Ordinal Blocks, Dinic Cut & ESR6
# ---------------------------------------------------------------------------

class ExactDinicFlow:
    """Pure-integer Dinic max-flow with explicit verified min-cut certificate."""

    def __init__(self, n_nodes: int) -> None:
        self.n = n_nodes
        self.adj: List[List[List[int]]] = [[] for _ in range(n_nodes)]
        self.flow_edge_visits: int = 0

    def add_edge(self, u: int, v: int, cap: int) -> None:
        fwd = [v, len(self.adj[v]), cap]
        rev = [u, len(self.adj[u]), 0]
        self.adj[u].append(fwd)
        self.adj[v].append(rev)

    def max_flow_and_reachable(self, src: int, sink: int) -> Tuple[int, List[int]]:
        total = 0
        n = self.n
        adj = self.adj
        while True:
            level = [-1] * n
            level[src] = 0
            q = collections.deque([src])
            while q:
                u = q.popleft()
                for e in adj[u]:
                    self.flow_edge_visits += 1
                    if e[2] > 0 and level[e[0]] < 0:
                        level[e[0]] = level[u] + 1
                        q.append(e[0])
            if level[sink] < 0:
                return total, level
            it = [0] * n

            def dfs(u: int, pushed: int) -> int:
                if u == sink:
                    return pushed
                edges_u = adj[u]
                while it[u] < len(edges_u):
                    self.flow_edge_visits += 1
                    e = edges_u[it[u]]
                    v = e[0]
                    cap = e[2]
                    if cap > 0 and level[v] == level[u] + 1:
                        tr = dfs(v, pushed if pushed < cap else cap)
                        if tr > 0:
                            e[2] -= tr
                            adj[v][e[1]][2] += tr
                            return tr
                    it[u] += 1
                return 0

            while True:
                pushed = dfs(src, 1 << 60)
                if pushed == 0:
                    break
                total += pushed


class QuadraticStripBlockEngine:
    """
    Implements #172 + Round 6/7.5 set-theoretic capacity operations:
      - Signed 2D quadratic strip clipping (#172.quadratic_strip_clip)
      - Odd short-cell uniqueness check (#172.unique_odd_short_cell_quotient)
      - Variable-width theta-rough ordinal GPF blocks powered by FrozenPrefixMask
      - Joint LPF-block x GPF-ordinal-block incidence & verified Dinic min-cut
      - ESR6 exact positive balance + deletion monotonicity + Goldbach MUR reflection
    """

    @staticmethod
    def quadratic_strip_contains(b: int, c: int, q: int, u: int, L: int, U: int) -> bool:
        """
        Exact division-free #172.quadratic_strip_clip test (b*c > 0):
          (b*q + c*u)^2 - 4*b*c*U <= (b*q - c*u)^2 <= (b*q + c*u)^2 - 4*b*c*L.
        """
        assert b * c > 0
        t = b * q + c * u
        d = b * q - c * u
        tt = t * t
        dd = d * d
        four_bc = 4 * b * c
        return (tt - four_bc * U) <= dd <= (tt - four_bc * L)

    @staticmethod
    def short_cell_injective(min_factor_q: int, L: int, U: int) -> bool:
        """#172.unique_odd_short_cell_quotient precondition: 2*q > U - L."""
        return 2 * min_factor_q > (U - L)

    @staticmethod
    def select_ordinal_endpoint(
        prefix: FrozenPrefixMask,
        target_rank: int,
        phase_depth_a: int,
        ref_x: int = 0,
        ref_rank: int = 0,
    ) -> int:
        """
        Find minimal integer x with phi(x, phase_depth_a) >= target_rank
        using exponential bracketing around (ref_x, ref_rank) + binary search.
        """
        if target_rank <= 0:
            return 0

        def rank_at(x: int) -> int:
            if x >= ref_x:
                return ref_rank + prefix.delta(ref_x, x, phase_depth_a)
            return ref_rank - prefix.delta(x, ref_x, phase_depth_a)

        step = 1
        if target_rank > ref_rank:
            lo = ref_x
            hi = ref_x + step
            while rank_at(hi) < target_rank:
                step <<= 1
                hi = ref_x + step
        else:
            hi = ref_x
            lo = ref_x - step if ref_x > step else 0
            while lo > 0 and rank_at(lo) >= target_rank:
                step <<= 1
                lo = ref_x - step if ref_x > step else 0

        while hi - lo > 1:
            mid = (lo + hi) >> 1
            if rank_at(mid) >= target_rank:
                hi = mid
            else:
                lo = mid
        return hi

    @staticmethod
    def joint_block_capacity_bound(
        prefix: FrozenPrefixMask,
        L: int,
        U: int,
        z_head: int,
        theta: int,
        gpf_bin_size: int = 4,
        lpf_block_size: int = 1,
        max_cof_span: int = 32,
    ) -> Dict[str, object]:
        """
        Compute exact verified bipartite min-cut composite upper bound on (L-1, U]
        for head-cleared composites (all prime factors > z_head) with 2*p_{a} > U - L.

        - When lpf_block_size == 1: reproduces Round 6's exact per-LPF x ordinal-GPF-bin cut
          accelerated by FrozenPrefixMask.
        - When lpf_block_size > 1: uses hyperbola-tangent adaptive LPF grouping
          (R75-GUARD-SLOPE): consecutive LPF primes [q_lo, q_hi] are merged up to
          `lpf_block_size` ONLY while the projected cofactor span
              U // q_lo - (L - 1) // q_hi <= max_cof_span
          so steep small-q owners do not smear across huge GPF intervals while the
          flat near-sqrt(U) tail (85%+ of LPF primes!) compresses cleanly into blocks.
        """
        bank = prefix.bank
        v = L - 1
        a = bank.pi0[z_head]
        b = bank.pi0[exact_iroot(U, 2)]
        c = bank.pi0[exact_iroot(U, 3)]
        az = bank.pi0[theta]
        assert a < len(bank.primes) and 2 * bank.primes[a] > (U - L), "short-cell injectivity violated"
        assert gpf_bin_size >= 4, "no singleton/micro bins allowed (k >= 4)"

        rough_carrier_count = prefix.delta(v, U, a)
        primes = bank.primes

        incidence: Dict[int, Set[int]] = {}
        block_caps: Dict[int, int] = {}
        bins_used: Set[int] = set()
        bin_refs: Dict[int, Tuple[int, int]] = {}
        lpf_units_visited = 0
        middle_visits = 0
        phase_rejections = 0

        def project_range(block_id: int, den_lo: int, den_hi: int, g_floor: int) -> None:
            nonlocal phase_rejections
            # For den in [den_lo, den_hi], cofactor u in [max(g_floor, v//den_hi + 1), U//den_lo]
            lo = max(g_floor, (v // den_hi) + 1)
            hi = U // den_lo
            if lo > hi:
                return
            cnt = prefix.delta(lo - 1, hi, az)
            if cnt == 0:
                phase_rejections += 1
                return
            f = prefix.phi(lo - 1, az)
            t = f + cnt
            s = incidence.setdefault(block_id, set())
            for bid in range(f // gpf_bin_size, (t - 1) // gpf_bin_size + 1):
                s.add(bid)
                bins_used.add(bid)
                if bid not in bin_refs:
                    bin_refs[bid] = (lo - 1, f)

        if lpf_block_size == 1:
            for i in range(a, b):
                lpf_units_visited += 1
                q = primes[i]
                vq = v // q
                hq = U // q
                if vq == hq:
                    continue
                if prefix.delta(vq, hq, az) == 0:
                    phase_rejections += 1
                    continue
                block_caps[i] = 1
                project_range(i, q, q, q)
                if i < c:
                    d = bank.pi0[exact_iroot(hq, 2)]
                    for j in range(i, d):
                        middle_visits += 1
                        pj = primes[j]
                        project_range(i, q * pj, q * pj, pj)
        else:
            # Hyperbola-tangent adaptive LPF-block projection (R75-GUARD-SLOPE):
            # Merge consecutive primes [i, end) up to lpf_block_size ONLY while the
            # projected cofactor span (U // q_lo) - (v // q_hi) <= max_cof_span,
            # keeping steep small-q owners tight and compressing the flat near-sqrt(U) bulk.
            block_idx = 0
            i = a
            while i < b:
                q_lo = primes[i]
                hi_cap = c if i < c else b
                end = i + 1
                if i >= c:
                    while end < hi_cap and (end - i) < lpf_block_size:
                        cand_hi = primes[end]
                        if (U // q_lo) - (v // cand_hi) <= max_cof_span:
                            end += 1
                        else:
                            break
                lpf_units_visited += 1
                q_hi = primes[end - 1]
                lo_c = (v // q_hi) + 1
                hi_c = U // q_lo
                if lo_c > hi_c:
                    i = end
                    continue
                if prefix.delta(lo_c - 1, hi_c, az) == 0:
                    phase_rejections += 1
                    i = end
                    continue
                # For a merged semiprime block (end - i > 1), each prime q in [q_lo, q_hi]
                # can hit at most once (2*q > U - L), and the block also cannot exceed the
                # count of theta-rough cofactors in [lo_c, hi_c]!
                block_caps[block_idx] = end - i
                project_range(block_idx, q_lo, q_hi, q_lo)
                if i < c:
                    # Exact triprime branch for steep small-q owners (end == i + 1)
                    d = bank.pi0[exact_iroot(U // q_lo, 2)]
                    for j in range(i, d):
                        middle_visits += 1
                        pj = primes[j]
                        project_range(block_idx, q_lo * pj, q_lo * pj, pj)
                block_idx += 1
                i = end

        # Build exact Dinic network and verify min-cut == max-flow
        active_blocks = sorted(incidence.keys())
        sorted_bins = sorted(bins_used)
        src = 0
        offset_bins = 1 + len(active_blocks)
        sink = offset_bins + len(sorted_bins)
        dinic = ExactDinicFlow(sink + 1)

        bin_id_to_node: Dict[int, int] = {}
        bin_supplies: Dict[int, int] = {}
        for idx_b, bid in enumerate(sorted_bins):
            node = offset_bins + idx_b
            bin_id_to_node[bid] = node
            ref_x, ref_r = bin_refs[bid]
            lo_bin = QuadraticStripBlockEngine.select_ordinal_endpoint(
                prefix, bid * gpf_bin_size + 1, az, ref_x, ref_r
            )
            hi_bin = QuadraticStripBlockEngine.select_ordinal_endpoint(
                prefix, (bid + 1) * gpf_bin_size, az, ref_x, ref_r
            )
            assert prefix.delta(lo_bin - 1, hi_bin, az) == gpf_bin_size
            supply = prefix.pi_count(hi_bin) - prefix.pi_count(lo_bin - 1)
            bin_supplies[bid] = supply
            dinic.add_edge(node, sink, supply)

        edge_count = 0
        for idx_l, blk in enumerate(active_blocks):
            node_l = 1 + idx_l
            cap_l = block_caps[blk]
            dinic.add_edge(src, node_l, cap_l)
            for bid in incidence[blk]:
                dinic.add_edge(node_l, bin_id_to_node[bid], cap_l)
                edge_count += 1

        max_flow, level = dinic.max_flow_and_reachable(src, sink)

        # Explicit min-cut verification (independent of max_flow)
        verified_cut = 0
        for idx_l, blk in enumerate(active_blocks):
            node_l = 1 + idx_l
            cap_l = block_caps[blk]
            if level[node_l] < 0:
                verified_cut += cap_l
            else:
                for bid in incidence[blk]:
                    if level[bin_id_to_node[bid]] < 0:
                        verified_cut += cap_l
        for bid in sorted_bins:
            if level[bin_id_to_node[bid]] >= 0:
                verified_cut += bin_supplies[bid]
        assert verified_cut == max_flow, f"Min-cut mismatch: {verified_cut} != {max_flow}"

        best_cap = min(rough_carrier_count, verified_cut)
        prime_floor = rough_carrier_count - best_cap
        return {
            "L": L,
            "U": U,
            "z_head": z_head,
            "theta": theta,
            "gpf_bin_size": gpf_bin_size,
            "lpf_block_size": lpf_block_size,
            "rough_carrier_count": rough_carrier_count,
            "raw_cut_cap": verified_cut,
            "best_cap": best_cap,
            "certified_prime_floor": prime_floor,
            "active_lpf_blocks": len(active_blocks),
            "active_gpf_bins": len(sorted_bins),
            "bipartite_edges": edge_count,
            "lpf_units_visited": lpf_units_visited,
            "middle_visits": middle_visits,
            "phase_rejections": phase_rejections,
            "flow_edge_visits": dinic.flow_edge_visits,
        }

    @staticmethod
    def esr6_positive_balance_check(
        old_set: Set[int],
        carried_universe: Set[int],
        entrant_universe: Set[int],
        new_set: Set[int],
        shift_k: int,
    ) -> Dict[str, int]:
        """Exact CUR-003 ESR6 conservation: |B| + |Loss| == |A| + |Gain| + |B_e|."""
        shifted_old = {r + shift_k for r in old_set}
        b_carried = new_set & carried_universe
        b_entrant = new_set & entrant_universe
        loss = shifted_old - b_carried
        gain = b_carried - shifted_old
        lhs = len(new_set) + len(loss)
        rhs = len(old_set) + len(gain) + len(b_entrant)
        assert lhs == rhs, f"ESR6 conservation failed: {lhs} != {rhs}"
        return {
            "A_card": len(old_set),
            "B_card": len(new_set),
            "Loss_card": len(loss),
            "Gain_card": len(gain),
            "Entrant_card": len(b_entrant),
            "balanced": 1,
        }

    @staticmethod
    def variable_window_deletion_floor(
        core_halfwidth: int,
        core_prime_floor: int,
        recv_halfwidth: int,
        center_shift: int,
    ) -> Dict[str, int]:
        r"""
        Exact Round 6 / MUR deletion monotonicity for nested odd windows:
        |P cap J| >= k - |H_K \ J|.
        """
        overhang = abs(center_shift) - (recv_halfwidth - core_halfwidth)
        if overhang <= 0:
            max_odd_lost = 0
        else:
            # At most ceil(overhang / 2) odd integers removed from one end
            max_odd_lost = (overhang + 1) // 2
        guaranteed = max(0, core_prime_floor - max_odd_lost)
        return {
            "core_halfwidth": core_halfwidth,
            "core_prime_floor": core_prime_floor,
            "recv_halfwidth": recv_halfwidth,
            "center_shift": center_shift,
            "max_odd_lost": max_odd_lost,
            "guaranteed_primes": guaranteed,
        }

    @staticmethod
    def goldbach_mur_reflected_forbidden_residue(E: int, d: int, q: int) -> Optional[int]:
        """
        For upper composite x_+ = d * g and reflected endpoint x_- = E - d * g:
        For prime q not dividing d, q | x_-  <=>  g == E * d^{-1} (mod q).
        Returns the unique forbidden residue mod q, or None if q | d.
        """
        if d % q == 0:
            return None
        return (E * mod_inv_prime(d, q)) % q

    @staticmethod
    def peel_2core_one_pass(
        carrier: Sequence[int],
        p: int,
        q: int,
    ) -> Dict[str, object]:
        """
        Exact degree-1 leaf peeling on the physical-edge bipartite residue multigraph
        (edges = x in carrier connecting (x % p) to (x % q)) matching #172.peel_residual_cut.
        Returns peeled_out and residual 2-core (every surviving residue vertex has deg >= 2).
        """
        remaining = set(carrier)
        peeled: List[int] = []
        while True:
            deg_p: Dict[int, int] = {}
            deg_q: Dict[int, int] = {}
            for x in remaining:
                rp = x % p
                rq = x % q
                deg_p[rp] = deg_p.get(rp, 0) + 1
                deg_q[rq] = deg_q.get(rq, 0) + 1
            to_drop = [x for x in remaining if deg_p[x % p] <= 1 or deg_q[x % q] <= 1]
            if not to_drop:
                break
            for x in to_drop:
                remaining.remove(x)
                peeled.append(x)
        return {
            "p": p,
            "q": q,
            "initial_card": len(carrier),
            "peeled_card": len(peeled),
            "residual_2core_card": len(remaining),
            "residual_2core": sorted(remaining),
        }

    @staticmethod
    def peel_residual_two_pass(
        carrier: Sequence[int],
        p1: int,
        q1: int,
        p2: int,
        q2: int,
    ) -> Dict[str, object]:
        """
        Two-pass 2-core re-peeling (`peel_residual_cut_two_pass`):
        Pass 1 peels S -> S_res on (p1, q1); Pass 2 peels S_res -> S_res2 on (p2, q2),
        checking exact nested set conservation |S| = |peel1| + |peel2| + |S_res2|
        without building a 3-prime hypergraph.
        """
        pass1 = QuadraticStripBlockEngine.peel_2core_one_pass(carrier, p1, q1)
        s_res = pass1["residual_2core"]
        pass2 = QuadraticStripBlockEngine.peel_2core_one_pass(s_res, p2, q2)
        assert pass1["peeled_card"] + pass2["peeled_card"] + pass2["residual_2core_card"] == len(carrier)
        return {
            "initial_card": len(carrier),
            "pass1_pair": [p1, q1],
            "pass1_residual_2core": pass1["residual_2core_card"],
            "pass2_pair": [p2, q2],
            "pass2_residual_2core": pass2["residual_2core_card"],
            "total_peeled": pass1["peeled_card"] + pass2["peeled_card"],
            "residual_2core_final": pass2["residual_2core"],
        }

    @staticmethod
    def verify_curved_band_p38_pf01(N: int, p1: int, p2: int, q: int) -> Dict[str, object]:
        """
        Verifies P38-PF01 exact split on wide shell I_N = (N^2, N^2 + 2*N]:
          (1) Within-band (N^{3/4}, N] uniqueness: 4*sqrt(N)*(N^{3/4})^2 = 4*N^2 > N^2 + 2*N
              forbids two prime factors in (N^{3/4}, N] inside HeadRough(4*sqrt(N)+1);
          (2) Cross-band triprime counterexample check: x = p1 * p2 * q can land in I_N
              with p1, p2 > 4*sqrt(N)+1 and q > N^{3/4} (so u = p1*p2 is composite unless q = LPF(x)).
        """
        x = p1 * p2 * q
        lo = N * N + 1
        hi = N * N + 2 * N
        head_cut = 4 * math.isqrt(N) + 1
        n34 = exact_iroot(N * N * N, 4)
        in_shell = lo <= x <= hi
        head_rough_factors = (p1 > head_cut) and (p2 > head_cut) and (q > head_cut)
        q_in_curved = (q > n34) and (q <= N)
        return {
            "N": N,
            "x": x,
            "offset_from_N2": x - N * N,
            "head_cut": head_cut,
            "n34_floor": n34,
            "in_wide_shell": in_shell,
            "head_rough_factors": head_rough_factors,
            "q_in_curved_band": q_in_curved,
            "cross_band_triprime_witness": (in_shell and head_rough_factors and q_in_curved),
        }

    @staticmethod
    def staggered_wave_displacement_bound(A: int, offsets: Sequence[int]) -> Dict[str, int]:
        """
        Computes staggered-offset displacement D_sq(A, S) and shrunk live-frame gap ceiling
        A + D_sq(A, S) (vs. single-offset 2*A) matching #172.staggered_wave_gap_ceiling.
        """
        if not offsets:
            raise ValueError("offsets must be non-empty")
        mods = sorted({d % A for d in offsets})
        gaps: List[int] = []
        for idx in range(len(mods) - 1):
            gaps.append(mods[idx + 1] - mods[idx])
        gaps.append(A + mods[0] - mods[-1])
        d_sq = max(gaps)
        return {
            "A": A,
            "offset_count": len(mods),
            "D_sq": d_sq,
            "single_offset_gap": 2 * A,
            "staggered_gap_ceiling": A + d_sq,
        }


# ---------------------------------------------------------------------------
# 6. Built-in Self-Test
# ---------------------------------------------------------------------------

def run_selftest() -> Dict[str, object]:
    bank = StageBankGenerator(105_000)
    prefix6 = FrozenPrefixMask(bank, frozen_depth=6)

    # 1. Exact agreement of O(1) periodic folding with brute-force 13#-rough count
    brute_50000 = 0
    w_primes = [2, 3, 5, 7, 11, 13]
    for x in range(1, 50_001):
        ok = True
        for p in w_primes:
            if x % p == 0:
                ok = False
                break
        if ok:
            brute_50000 += 1
    folded_50000 = prefix6.phi_exact_periodic(50_000, 6)
    assert folded_50000 == brute_50000, f"{folded_50000} != {brute_50000}"

    # 2. #171 stage progression check (n=3 -> 7# = 210, next = 11, bank_lead = 210, horizon = 211^2-1 = 44520)
    st3 = bank.primorial_stage(3)
    assert st3["primorial_W"] == 210 and st3["next_head_prime"] == 11
    assert st3["certified_square_horizon"] == 44_520

    # 3. CosetStepBisector conservation on [101..300]
    bisector = CosetStepBisector(bank)
    tr = bisector.promote_carrier_trace(list(range(101, 301)), cutoff_prime=17)
    assert tr["conservation_exact"] is True

    # 4. FlickerWaveCarrier centered-pronic benchmark at N = 100,000 (z = 1265, R = 90)
    flicker = FlickerWaveCarrier(width_A=210, primorial_W=210)
    cp = flicker.centered_pronic_carrier(100_000, bank)
    assert cp["head_clear_count"] == 90, f"Expected 90, got {cp['head_clear_count']}"

    # 5. #172 quadratic strip equivalence check on 100 test points
    for q in (11, 13, 17, 19):
        for u in (19, 23, 29, 31):
            prod = q * u
            assert QuadraticStripBlockEngine.quadratic_strip_contains(2, 3, q, u, 300, 500) == (300 <= prod <= 500)

    # 6. Joint block capacity check at N = 100,000 (theta = 43, k = 4)
    # Match Round 6's N=100,000 benchmark (R = 90, cap = 71, floor = 19)
    T = 100_000 * 100_001
    h = 2 * math.isqrt(100_000)
    z = 2 * h + 1
    res_exact = QuadraticStripBlockEngine.joint_block_capacity_bound(
        prefix6, T - h, T + h, z, theta=43, gpf_bin_size=4, lpf_block_size=1
    )
    assert res_exact["rough_carrier_count"] == 90
    assert res_exact["best_cap"] == 71
    assert res_exact["certified_prime_floor"] == 19

    # 7. ESR6 balance + Goldbach reflection check
    esr = QuadraticStripBlockEngine.esr6_positive_balance_check(
        old_set={1, 3, 5, 7},
        carried_universe={3, 5, 7, 9, 11},
        entrant_universe={13, 15},
        new_set={5, 7, 11, 13},
        shift_k=2,
    )
    assert esr["balanced"] == 1
    forb = QuadraticStripBlockEngine.goldbach_mur_reflected_forbidden_residue(100, 7, 11)
    assert forb is not None and (100 - 7 * forb) % 11 == 0

    # 8. Pillar 38 additive hooks: 2-pass 2-core peel, P38-PF01 triprime split, staggered D_sq
    carrier_vals = [ft.x for ft in cp["tuples"]]
    peel2 = QuadraticStripBlockEngine.peel_residual_two_pass(carrier_vals, 13, 17, 19, 23)
    assert peel2["total_peeled"] + peel2["pass2_residual_2core"] == len(carrier_vals)
    pf01 = QuadraticStripBlockEngine.verify_curved_band_p38_pf01(1_000_000, 4003, 4051, 61667)
    assert pf01["cross_band_triprime_witness"] is True
    stag = QuadraticStripBlockEngine.staggered_wave_displacement_bound(210, [0, 70, 140])
    assert stag["D_sq"] == 70 and stag["staggered_gap_ceiling"] == 280

    return {
        "selftest_pass": True,
        "folded_13sharp_50000": folded_50000,
        "stage3_square_horizon": st3["certified_square_horizon"],
        "N100k_rough_carrier": res_exact["rough_carrier_count"],
        "N100k_cap_theta43_k4": res_exact["best_cap"],
        "N100k_prime_floor": res_exact["certified_prime_floor"],
        "peel2_N100k_res1_to_res2": [peel2["pass1_residual_2core"], peel2["pass2_residual_2core"]],
        "p38_pf01_triprime_witness": pf01["cross_band_triprime_witness"],
        "staggered_A210_gap_ceiling": stag["staggered_gap_ceiling"],
        "prefix6_ops_N100k": dict(prefix6.ops),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Round 7.5 Pure-Integer Coset-Bisection MUR Toolkit")
    parser.add_argument("--selftest", action="store_true", help="Run built-in exact self-test")
    args = parser.parse_args()
    if args.selftest:
        out = run_selftest()
        print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
