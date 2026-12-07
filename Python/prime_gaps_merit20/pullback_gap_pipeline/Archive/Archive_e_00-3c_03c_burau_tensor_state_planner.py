#!/usr/bin/env python3
"""
03c_burau_tensor_state_planner.py
Computes commuting Burau Tensor State phase locks (q_j, u_lock) that maximize
multi-hit resonant obstructions (u_b - u_a = 2*k*q_j) across the surviving
core slots of P_m# // D.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import importlib.util
import sys
from pathlib import Path
from typing import Dict, List, Set, Tuple

# In 03c_burau_tensor_state_planner.py, replace sieve_primes(limit) with:


def _load_scout():
    p = Path(__file__).resolve().parent / "01_lucas_pullback_scout.py"
    spec = importlib.util.spec_from_file_location("lucas_pullback_scout", str(p))
    mod = importlib.util.module_from_spec(spec)
    sys.modules["lucas_pullback_scout"] = mod
    spec.loader.exec_module(mod)
    return mod

SCOUT_MOD = _load_scout()
sieve_primes = SCOUT_MOD.wave_horizon_primes


def get_surviving_core_offsets(p_max: int, odd_divisor: int, radius: int) -> List[int]:
    primes = sieve_primes(p_max)
    active_primes = [p for p in primes if p != 2 and odd_divisor % p != 0]
    return [
        u for u in range(-radius + 1, radius, 2)
        if all(u % p != 0 for p in active_primes)
    ]


def solve_bipartite_inner_tensor_state(
    surviving_u: List[int],
    lock_primes: List[int],
    corridor_min: int,
    corridor_max: int,
) -> Tuple[List[Tuple[int, int]], int, int]:
    """
    Seals the L innermost surviving offsets around 0 (preserving 100% of the
    guaranteed inner gap floor) while finding the optimal permutation pi in S_L
    that maximizes resonant periodic multi-hits inside [corridor_min, corridor_max].
    """
    L = len(lock_primes)
    inner_sorted = sorted(surviving_u, key=lambda u: (abs(u), u))
    mandatory_targets = inner_sorted[:L]
    corridor_set = {u for u in surviving_u if corridor_min <= u <= corridor_max}

    # Precompute resonant hit sets for each (q, u_target)
    hit_map: Dict[Tuple[int, int], Set[int]] = {}
    for q in lock_primes:
        for u0 in mandatory_targets:
            hit_map[(q, u0)] = {u for u in corridor_set if (u - u0) % q == 0}

    best_pairing: List[Tuple[int, int]] = []
    best_union_size = -1

    if L <= 8:
        for perm in itertools.permutations(mandatory_targets):
            covered: Set[int] = set()
            for q, u0 in zip(lock_primes, perm):
                covered |= hit_map[(q, u0)]
            if len(covered) > best_union_size:
                best_union_size = len(covered)
                best_pairing = list(zip(lock_primes, perm))
    else:
        # Greedy maximum marginal gain for L > 8
        remaining_targets = set(mandatory_targets)
        covered = set()
        for q in lock_primes:
            best_u0 = max(
                remaining_targets,
                key=lambda u0: len(hit_map[(q, u0)] - covered),
            )
            remaining_targets.remove(best_u0)
            covered |= hit_map[(q, best_u0)]
            best_pairing.append((q, best_u0))
        best_union_size = len(covered)

    # Compute guaranteed inner gap floor after applying best_pairing
    all_killed = {
        u for u in surviving_u
        if any((u - u0) % q == 0 for q, u0 in best_pairing)
    }
    remaining = [u for u in surviving_u if u not in all_killed]
    neg_max = max(u for u in remaining if u < 0)
    pos_min = min(u for u in remaining if u > 0)
    floor_gap = pos_min - neg_max

    return best_pairing, best_union_size, floor_gap


def solve_resonant_corridor_tensor_state(
    surviving_u: List[int],
    lock_primes: List[int],
    corridor_min: int,
    corridor_max: int,
) -> Tuple[List[Tuple[int, int, List[int]]], int]:
    """
    Finds the unconstrained commuting Burau tensor state |r_1, ..., r_L>
    where each prime q_j kills the maximum number of uncovered survivors in
    [corridor_min, corridor_max] via resonant chords u_b - u_a = 2*k*q_j.
    """
    uncovered = {u for u in surviving_u if corridor_min <= u <= corridor_max}
    state_locks: List[Tuple[int, int, List[int]]] = []

    for q in lock_primes:
        best_hits: List[int] = []
        best_u0 = 0
        for u_cand in sorted(uncovered, key=lambda x: abs(x)):
            hits = sorted(v for v in uncovered if (v - u_cand) % q == 0)
            if len(hits) > len(best_hits):
                best_hits = hits
                best_u0 = u_cand
        uncovered -= set(best_hits)
        state_locks.append((q, best_u0, best_hits))

    total_corridor = len([u for u in surviving_u if corridor_min <= u <= corridor_max])
    return state_locks, total_corridor - len(uncovered)


def main() -> None:
    parser = argparse.ArgumentParser(description="Burau Tensor State Phase Optimizer")
    parser.add_argument("--primorial-p", type=int, default=37)
    parser.add_argument("--odd-divisor", type=int, default=1)
    parser.add_argument("--locks", type=int, default=8)
    parser.add_argument("--core-radius", type=int, default=1100)
    parser.add_argument("--corridor-min", type=int, default=-600)
    parser.add_argument("--corridor-max", type=int, default=600)
    args = parser.parse_args()

    all_primes = sieve_primes(500)
    p_idx = all_primes.index(args.primorial_p)
    lock_primes = all_primes[p_idx + 1 : p_idx + 1 + args.locks]

    surviving_u = get_surviving_core_offsets(
        args.primorial_p, args.odd_divisor, args.core_radius
    )
    corridor_u = [u for u in surviving_u if args.corridor_min <= u <= args.corridor_max]

    print(f"=== BURAU TENSOR STATE PLANNER | p={args.primorial_p}# // {args.odd_divisor} ===")
    print(f"Core Radius: [-{args.core_radius}, +{args.core_radius}] ({len(surviving_u)} surviving offsets)")
    print(f"Target Corridor: [{args.corridor_min}, +{args.corridor_max}] ({len(corridor_u)} surviving offsets)")
    print(f"Commuting Strand Primes (L={args.locks}): {lock_primes}\n")

    # 1. Bipartite Inner-Core Tensor State
    bip_pairs, bip_kills, floor_gap = solve_bipartite_inner_tensor_state(
        surviving_u, lock_primes, args.corridor_min, args.corridor_max
    )
    print(f"[1] BIPARTITE INNER-SEAL TENSOR STATE (Guaranteed Inner Floor = {floor_gap}):")
    print(f"    Total Corridor Survivors Killed by {args.locks} Strands: {bip_kills} / {len(corridor_u)}")
    for q, u0 in bip_pairs:
        hits = [u for u in corridor_u if (u - u0) % q == 0]
        print(f"      Strand q={q:3d} -> lock u={u0:4d} | Resonant hits ({len(hits)}): {hits}")

    # 2. Unconstrained Multi-Hit Resonant Corridor Tensor State
    res_locks, res_kills = solve_resonant_corridor_tensor_state(
        surviving_u, lock_primes, args.corridor_min, args.corridor_max
    )
    print(f"\n[2] MULTI-HIT RESONANT CORRIDOR TENSOR STATE:")
    print(f"    Total Corridor Survivors Killed by {args.locks} Strands: {res_kills} / {len(corridor_u)}")
    for q, u0, hits in res_locks:
        print(f"      Strand q={q:3d} -> lock u={u0:4d} | Resonant hits ({len(hits)}): {hits}")

    out_path = Path("pullback_gap_pipeline") / f"burau_tensor_p{args.primorial_p}_L{args.locks}.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8") as fh:
        json.dump({
            "primorial_p": args.primorial_p,
            "odd_divisor": args.odd_divisor,
            "core_radius": args.core_radius,
            "corridor": [args.corridor_min, args.corridor_max],
            "bipartite_floor_gap": floor_gap,
            "bipartite_shear_locks": [[q, u0] for q, u0 in bip_pairs],
            "resonant_corridor_locks": [[q, u0] for q, u0, _ in res_locks],
        }, fh, indent=2)
    print(f"\nSaved tensor state lock table -> {out_path}")


if __name__ == "__main__":
    main()