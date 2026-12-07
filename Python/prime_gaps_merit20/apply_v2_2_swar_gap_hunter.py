#!/usr/bin/env python3
"""Upgrades fiveiber_targeted_resolver_v2.py with 6-Core Outward Phase-Ray Gap Hunting."""
from pathlib import Path
import re

path = Path("fiveiber_targeted_resolver_v2.py")
src = path.read_text(encoding="utf-8")

if "from concurrent.futures import ProcessPoolExecutor" not in src:
    src = src.replace(
        "import argparse\n",
        "import argparse\nfrom concurrent.futures import ProcessPoolExecutor\nimport os\n",
        1,
    )

SWAR_HUNT_BLOCK = '''def _swar_sieve_gap_chunk(task: Tuple[object, ...]) -> List[Tuple[float, int, int, int, int]]:
    """
    Worker task: casts L3-resident modular phase rays across `chunk_len` CRT-sheared
    corridors and walks outward from X0 to find the exact first-survivor span on every trial.
    """
    (
        t_start,
        chunk_len,
        k_crt,
        M_shear,
        W,
        left_offsets,
        right_offsets,
        sieve_primes,
        fast_wheel_prod,
        top_keep,
    ) = task
    try:
        os.nice(5)
    except OSError:
        pass

    all_offsets = list(left_offsets) + list(right_offsets)
    n_left = len(left_offsets)
    n_all = len(all_offsets)
    bufs = [bytearray(chunk_len) for _ in range(n_all)]
    ones_slice = bytes([1]) * chunk_len

    k_chunk_0 = k_crt + t_start * M_shear
    kW_0 = k_chunk_0 * W
    MW = M_shear * W

    for q in sieve_primes:
        mw_mod = MW % q
        if mw_mod == 0:
            continue
        inv_mw = pow(mw_mod, -1, q)
        neg_inv_mw = q - inv_mw
        j_base = ((-(kW_0 % q)) * inv_mw) % q
        for idx, u in enumerate(all_offsets):
            j_first = (j_base + u * neg_inv_mw) % q
            if j_first < chunk_len:
                cnt = (chunk_len - 1 - j_first) // q + 1
                bufs[idx][j_first : chunk_len : q] = ones_slice[:cnt]

    l_bufs = bufs[:n_left]
    r_bufs = bufs[n_left:]
    l_edge = left_offsets[-1] - 2 if left_offsets else -1
    r_edge = right_offsets[-1] + 2 if right_offsets else 1

    best_cands: List[Tuple[float, int, int, int, int]] = []
    min_merit_gate = 0.0

    for i in range(chunk_len):
        trial_j = t_start + i
        X0 = (k_crt + trial_j * M_shear) * W

        # Walk left outward through pre-sieved unhit offsets, then beyond if needed
        cand_l = 0
        for k_idx, u_l in enumerate(left_offsets):
            if not l_bufs[k_idx][i]:
                x_cand = X0 + u_l
                if pow(2, x_cand - 1, x_cand) == 1:
                    cand_l = x_cand
                    break
        if cand_l == 0:
            x_cand = X0 + l_edge
            if (x_cand & 1) == 0:
                x_cand -= 1
            while x_cand > 3:
                if math.gcd(x_cand, fast_wheel_prod) == 1 and pow(2, x_cand - 1, x_cand) == 1:
                    cand_l = x_cand
                    break
                x_cand -= 2
        if cand_l <= 3:
            continue

        # Walk right outward through pre-sieved unhit offsets, then beyond if needed
        cand_r = 0
        for k_idx, u_r in enumerate(right_offsets):
            if not r_bufs[k_idx][i]:
                x_cand = X0 + u_r
                if pow(2, x_cand - 1, x_cand) == 1:
                    cand_r = x_cand
                    break
        if cand_r == 0:
            x_cand = X0 + r_edge
            if (x_cand & 1) == 0:
                x_cand += 1
            while True:
                if math.gcd(x_cand, fast_wheel_prod) == 1 and pow(2, x_cand - 1, x_cand) == 1:
                    cand_r = x_cand
                    break
                x_cand += 2

        delta = cand_r - cand_l
        merit_est = delta / math.log(cand_l)
        if merit_est > min_merit_gate:
            best_cands.append((merit_est, delta, trial_j, cand_l, cand_r))
            if len(best_cands) > top_keep * 2:
                best_cands.sort(reverse=True)
                del best_cands[top_keep:]
                min_merit_gate = best_cands[-1][0]

    best_cands.sort(reverse=True)
    return best_cands[:top_keep]


def hunt_primorial_shear_gaps(
    lighthouse: PrimorialLighthouseTree,
    primorial_p: int = 37,
    shear_pairs: int = 4,
    trials: int = 12,
    decompose_best: bool = False,
    workers: int = 6,
    sieve_prime_limit: int = 25_000,
) -> Dict[str, object]:
    """
    Greedy Merit-Normalized 5iBER Coset Ray + 6-Core Phase-Ray Gap Hunter.
    """
    t0 = time.perf_counter()
    base_primes = [p for p in lighthouse.primes if p <= primorial_p]
    if not base_primes:
        raise ValueError(f"primorial_p={primorial_p} must be >= 2")
    W = math.prod(base_primes)

    ext_idx = len(base_primes)
    target_moduli = 2 * max(1, shear_pairs)
    pool_size = target_moduli + 10
    candidate_q = list(lighthouse.primes[ext_idx : ext_idx + pool_size])
    if len(candidate_q) < target_moduli:
        raise ValueError("Increase --lighthouse-b for larger shear_pairs")

    R_win = max(480, 16 * primorial_p)
    unhit = {
        u for u in range(-R_win, R_win + 1)
        if u != 0 and math.gcd(abs(u), W) == 1
    }

    k_crt, M_shear = 0, 1
    shear_schedule: List[Dict[str, object]] = []
    shear_used: set[int] = set()
    for _ in range(target_moduli):
        if not candidate_q or not unhit:
            break
        u_inner = min(unhit, key=lambda u: (abs(u), 0 if u < 0 else 1))
        best_q = candidate_q[0]
        best_score = -1.0
        best_hits: List[int] = [u_inner]

        for q in candidate_q:
            rem_target = u_inner % q
            hits = [v for v in unhit if (v % q) == rem_target]
            # Normalize by ln(q) to maximize eliminated inner obstacles per nat added to ln(p)
            score = sum(1000.0 / (24.0 + abs(v)) for v in hits) / math.log(q)
            if score > best_score:
                best_score = score
                best_q = q
                best_hits = hits

        r_k = ((-u_inner) * pow(W, -1, best_q)) % best_q
        k_crt, M_shear = _crt_combine(k_crt, M_shear, r_k, best_q)
        for h in best_hits:
            unhit.discard(h)
        candidate_q.remove(best_q)
        shear_used.add(best_q)
        shear_schedule.append({
            "prime_q": best_q,
            "inner_target_u": u_inner,
            "window_survivors_struck": len(best_hits),
            "sample_offsets": sorted(best_hits, key=abs)[:6],
        })

    if k_crt == 0:
        k_crt = M_shear

    def _certify_corridor_trial(j: int) -> Optional[Dict[str, object]]:
        X0 = (k_crt + j * M_shear) * W
        cand_l = X0 - 1 if ((X0 - 1) & 1) == 1 else X0 - 2
        while cand_l > 3:
            if math.gcd(cand_l, lighthouse.fast_wheel_prod) == 1:
                is_comp, _ = prove_composite_witness(cand_l)
                if not is_comp:
                    ok_l, _ = certify_prime_bls_torus(cand_l, lighthouse)
                    if ok_l:
                        break
                    return None
            cand_l -= 2
        if cand_l <= 3:
            return None

        cand_r = X0 + 1 if ((X0 + 1) & 1) == 1 else X0 + 2
        while True:
            if math.gcd(cand_r, lighthouse.fast_wheel_prod) == 1:
                is_comp, _ = prove_composite_witness(cand_r)
                if not is_comp:
                    ok_r, _ = certify_prime_bls_torus(cand_r, lighthouse)
                    if ok_r:
                        break
                    return None
            cand_r += 2

        delta = cand_r - cand_l
        w210_nodes = [cand_l]
        for x_int in range(cand_l + 2, cand_r, 2):
            if math.gcd(x_int, 210) == 1:
                w210_nodes.append(x_int)
            if math.gcd(x_int, lighthouse.root_prod) == 1:
                comp_ok, _ = prove_composite_witness(x_int)
                if not comp_ok:
                    return None
        w210_nodes.append(cand_r)

        w210_energy = sum(
            (w210_nodes[i + 1] - w210_nodes[i]) ** 2 for i in range(len(w210_nodes) - 1)
        )
        merit = delta / math.log(cand_l)
        return {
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

    events: List[Dict[str, object]] = []
    best_event: Optional[Dict[str, object]] = None

    if trials <= 256:
        trial_indices = list(range(trials))
    else:
        R_core = min(420, R_win)
        left_core = sorted([u for u in unhit if -R_core <= u < 0], key=abs)
        right_core = sorted([u for u in unhit if 0 < u <= R_core], key=abs)
        sieve_primes = [
            p for p in lighthouse.primes
            if primorial_p < p <= sieve_prime_limit and p not in shear_used
        ]
        n_workers = max(1, min(workers, trials))
        chunk_sz = min(8_192, (trials + n_workers - 1) // n_workers)
        tasks = []
        for t_s in range(0, trials, chunk_sz):
            c_len = min(chunk_sz, trials - t_s)
            tasks.append((
                t_s,
                c_len,
                k_crt,
                M_shear,
                W,
                left_core,
                right_core,
                sieve_primes,
                lighthouse.fast_wheel_prod,
                16,
            ))
        pooled_cands: List[Tuple[float, int, int, int, int]] = []
        with ProcessPoolExecutor(max_workers=n_workers) as pool:
            for chunk_res in pool.map(_swar_sieve_gap_chunk, tasks):
                pooled_cands.extend(chunk_res)
        pooled_cands.sort(reverse=True)
        seen_t: set[int] = set()
        trial_indices = []
        for _, _, tj, _, _ in pooled_cands:
            if tj not in seen_t:
                seen_t.add(tj)
                trial_indices.append(tj)
            if len(trial_indices) >= 24:
                break

    for j in trial_indices:
        ev = _certify_corridor_trial(j)
        if ev is not None:
            events.append(ev)
            if best_event is None or float(ev["cramer_shanks_merit"]) > float(best_event["cramer_shanks_merit"]):
                best_event = ev

    events.sort(key=lambda e: float(e["cramer_shanks_merit"]), reverse=True)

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
        "total_trials_scanned": trials,
        "swar_multicore_mode": trials > 256,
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
    r"(?:def _swar_sieve_gap_chunk\(|def hunt_primorial_shear_gaps\().*?(?=def fibonacci_val\()",
    lambda _m: SWAR_HUNT_BLOCK,
    src,
    count=1,
    flags=re.DOTALL,
)
assert n_sub == 1, "Could not locate hunt_primorial_shear_gaps!"

if '"--workers"' not in src:
    src = src.replace(
        '    parser.add_argument("--decompose-best-gap", action="store_true", help="Decompose species of best found gap")\n',
        '    parser.add_argument("--decompose-best-gap", action="store_true", help="Decompose species of best found gap")\n'
        '    parser.add_argument("--workers", type=int, default=6, help="Physical CPU workers for SWAR gap scan")\n',
        1,
    )
    src = src.replace(
        "            decompose_best=args.decompose_best_gap,\n        )",
        "            decompose_best=args.decompose_best_gap,\n            workers=args.workers,\n        )",
        1,
    )

path.write_text(src, encoding="utf-8")
print("Applied v2.2 6-Core Outward Phase-Ray Gap Hunter patch cleanly.")
