#!/usr/bin/env python3
"""Surgical v2.1 patch for fiveiber_targeted_resolver_v2.py."""
from pathlib import Path
import re

path = Path("fiveiber_targeted_resolver_v2.py")
src = path.read_text(encoding="utf-8")

# 1. Respect small max_geodesic_steps in unit tests & use unbalanced 47d semiprime
src = src.replace(
    "per_seed = max(4_096, max_geodesic_steps // 4)",
    "per_seed = max(1, max_geodesic_steps // 4) if max_geodesic_steps < 4_096 else (max_geodesic_steps // 4)",
    1,
)
src = src.replace(
    "hard_semi = 100_000_000_000_000_000_039 * 100_000_000_000_000_000_129",
    "hard_semi = 101412319996363309069 * ((1 << 89) - 1)  # unbalanced 47d (21d * 27d)",
    1,
)

# 2. Fix even-midpoint K_scan parity skip (resolves 2*F_150 K_min = 2247)
src = src.replace(
    "K_scan = k_limit + 2",
    "K_scan = (k_limit + 1) if (((k_limit + 1) & 1) == k_start) else (k_limit + 2)",
    1,
)

# 3. Upgrade gap hunter to Greedy Multi-Hit Coset Ray Alignment
NEW_HUNT = '''def hunt_primorial_shear_gaps(
    lighthouse: PrimorialLighthouseTree,
    primorial_p: int = 37,
    shear_pairs: int = 4,
    trials: int = 12,
    decompose_best: bool = False,
) -> Dict[str, object]:
    """
    Greedy Multi-Hit 5iBER Coset Ray Gap Hunter:
    Each unassigned prime q in the external shear pool locks onto the innermost
    surviving coprime W-wheel offset u_inner whose coset (v == u_inner mod q)
    simultaneously annihilates the maximum weighted bonus survivors across [-R_win, +R_win].
    """
    t0 = time.perf_counter()
    base_primes = [p for p in lighthouse.primes if p <= primorial_p]
    if not base_primes:
        raise ValueError(f"primorial_p={primorial_p} must be >= 2")
    W = math.prod(base_primes)

    ext_idx = len(base_primes)
    pool_size = 2 * max(1, shear_pairs)
    remaining_q = list(lighthouse.primes[ext_idx : ext_idx + pool_size])
    if len(remaining_q) < pool_size:
        raise ValueError("Increase --lighthouse-b for larger shear_pairs")

    R_win = max(240, 16 * primorial_p)
    unhit = {
        u for u in range(-R_win, R_win + 1)
        if u != 0 and math.gcd(abs(u), W) == 1
    }

    k_crt, M_shear = 0, 1
    shear_schedule: List[Dict[str, object]] = []
    while remaining_q and unhit:
        u_inner = min(unhit, key=lambda u: (abs(u), 0 if u < 0 else 1))
        best_q = remaining_q[0]
        best_score = -1.0
        best_hits: List[int] = [u_inner]

        for q in remaining_q:
            rem_target = u_inner % q
            hits = [v for v in unhit if (v % q) == rem_target]
            score = sum(1000.0 / (30.0 + abs(v)) for v in hits)
            if score > best_score:
                best_score = score
                best_q = q
                best_hits = hits

        r_k = ((-u_inner) * pow(W, -1, best_q)) % best_q
        k_crt, M_shear = _crt_combine(k_crt, M_shear, r_k, best_q)
        for h in best_hits:
            unhit.discard(h)
        remaining_q.remove(best_q)
        shear_schedule.append({
            "prime_q": best_q,
            "inner_target_u": u_inner,
            "window_survivors_struck": len(best_hits),
            "sample_offsets": sorted(best_hits, key=abs)[:6],
        })

    if k_crt == 0:
        k_crt = M_shear

    events: List[Dict[str, object]] = []
    best_event: Optional[Dict[str, object]] = None

    for j in range(trials):
        k_j = k_crt + j * M_shear
        X0 = k_j * W

        cand_l = X0 - 1 if ((X0 - 1) & 1) == 1 else X0 - 2
        while cand_l > 3:
            if math.gcd(cand_l, lighthouse.fast_wheel_prod) == 1:
                is_comp, _ = prove_composite_witness(cand_l)
                if not is_comp:
                    ok_l, _ = certify_prime_bls_torus(cand_l, lighthouse)
                    if ok_l:
                        break
                    cand_l = -1
                    break
            cand_l -= 2
        if cand_l <= 3:
            continue

        cand_r = X0 + 1 if ((X0 + 1) & 1) == 1 else X0 + 2
        while True:
            if math.gcd(cand_r, lighthouse.fast_wheel_prod) == 1:
                is_comp, _ = prove_composite_witness(cand_r)
                if not is_comp:
                    ok_r, _ = certify_prime_bls_torus(cand_r, lighthouse)
                    if ok_r:
                        break
                    cand_r = -1
                    break
            cand_r += 2
        if cand_r <= 0:
            continue

        delta = cand_r - cand_l
        interior_proven = True
        w210_nodes = [cand_l]
        for x_int in range(cand_l + 2, cand_r, 2):
            if math.gcd(x_int, 210) == 1:
                w210_nodes.append(x_int)
            if math.gcd(x_int, lighthouse.root_prod) == 1:
                comp_ok, _ = prove_composite_witness(x_int)
                if not comp_ok:
                    interior_proven = False
                    break
        w210_nodes.append(cand_r)
        if not interior_proven:
            continue

        w210_energy = sum(
            (w210_nodes[i + 1] - w210_nodes[i]) ** 2 for i in range(len(w210_nodes) - 1)
        )
        merit = delta / math.log(cand_l)
        ev = {
            "trial": j,
            "left_prime": str(cand_l),
            "right_prime": str(cand_r),
            "digits": len(str(cand_l)),
            "gap_delta": delta,
            "odd_interior_composites": delta // 2 - 1,
            "cramer_shanks_merit": round(merit, 4),
            "wheel210_survivors_removed": len(w210_nodes) - 2,
            "burau_coalescence_energy_gain": delta * delta - w210_energy,
            "endpoints_bls_torus_certified": True,
            "interior_100pct_proven_composite": True,
        }
        events.append(ev)
        if best_event is None or merit > float(best_event["cramer_shanks_merit"]):
            best_event = ev

    if decompose_best and best_event is not None:
        lo_b = int(best_event["left_prime"])
        hi_b = int(best_event["right_prime"])
        recs_b = [decompose_target_int(x, lighthouse) for x in range(lo_b + 2, hi_b, 2)]
        best_event["best_gap_interior_species_histogram"] = dict(
            Counter(r.species_13 for r in recs_b)
        )

    return {
        "primorial_base_p": primorial_p,
        "primorial_W_digits": len(str(W)),
        "shear_pairs": shear_pairs,
        "shear_modulus_digits": len(str(M_shear)),
        "total_pre_struck_window_survivors": sum(
            int(s["window_survivors_struck"]) for s in shear_schedule
        ),
        "shear_schedule": shear_schedule,
        "trials_certified": len(events),
        "best_gap_event": best_event,
        "events": events,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


'''

src, n_sub = re.subn(
    r"def hunt_primorial_shear_gaps\(.*?(?=def fibonacci_val\()",
    NEW_HUNT,
    src,
    count=1,
    flags=re.DOTALL,
)
assert n_sub == 1, "Failed to locate hunt_primorial_shear_gaps block!"
path.write_text(src, encoding="utf-8")
print("Applied v2.1 surgical fixes to fiveiber_targeted_resolver_v2.py.")
