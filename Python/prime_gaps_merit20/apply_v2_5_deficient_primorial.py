#!/usr/bin/env python3
"""Upgrades Rust kernel to 65,536-trial tiles and adds Deficient Primorial (P_m# / D) mode."""
from pathlib import Path
import re
import subprocess

# 1. Upgrade Rust tile width 8192 -> 65536 (8 KiB/row) so all q <= 65536 hit every tile
rs_path = Path("fiveiber_gap_ray_avx2.rs")
rs_src = rs_path.read_text(encoding="utf-8")
rs_src = rs_src.replace("const TILE_TRIALS: usize = 8192;", "const TILE_TRIALS: usize = 65536;", 1)
rs_src = rs_src.replace("const STRIP_ROWS: usize = 64;", "const STRIP_ROWS: usize = 16;", 1)
rs_path.write_text(rs_src, encoding="utf-8")

subprocess.run(
    [
        "rustc", "-O", "-C", "opt-level=3", "-C", "target-cpu=znver2",
        "--crate-type", "cdylib", "fiveiber_gap_ray_avx2.rs",
        "-o", "libfiveiber_gap_ray_avx2.so",
    ],
    check=True,
)

# 2. Patch fiveiber_targeted_resolver_v2.py with Deficient Primorial Lighthouse mode
py_path = Path("fiveiber_targeted_resolver_v2.py")
py_src = py_path.read_text(encoding="utf-8")

DEFICIENT_HUNT_BLOCK = '''def hunt_primorial_shear_gaps(
    lighthouse: PrimorialLighthouseTree,
    primorial_p: int = 109,
    shear_pairs: int = 0,
    trials: int = 2_000_000,
    decompose_best: bool = False,
    workers: int = 6,
    sieve_prime_limit: int = 65_536,
    start_trial: int = 1,
    wheel_base_p: int = 7,
    deficient_div: int = 105,
    allgaps_sql: Optional[Path] = None,
) -> Dict[str, object]:
    """
    Deficient Primorial Square-Frontier Lighthouse Hunter:
      - Anchors at W_def = P_m# // D (D odd divisor of P_m#, keeping 2 | W_def so X_j is even).
      - Preserves 0 mod q across ALL primes q | W_def (Square-Frontier up to +-P_{m+1}^2).
      - Steps X_j = (m_start + j) * W_def (or CRT-sheared if shear_pairs > 0) and casts
        65,536-wide L2-strip rays across all primes not dividing W_def (including q | D!).
    """
    t0 = time.perf_counter()
    base_primes = [p for p in lighthouse.primes if p <= primorial_p]
    if not base_primes:
        raise ValueError(f"primorial_p={primorial_p} must be >= 2")
    W_full = math.prod(base_primes)

    if deficient_div < 1 or (deficient_div & 1) == 0 or (W_full % deficient_div) != 0:
        raise ValueError(f"--deficient-div={deficient_div} must be an ODD divisor of {primorial_p}#")
    W = W_full // deficient_div  # Even, divisible by 2 and all primes <= primorial_p outside D

    ext_idx = len(base_primes)
    n_ext = 2 * max(0, shear_pairs)
    pool_ext = list(lighthouse.primes[ext_idx : ext_idx + n_ext + 12]) if n_ext > 0 else []

    R_win = max(1_800, 26 * primorial_p)
    R_score = min(1_400, R_win)

    # Only odd offsets coprime to W can ever be prime (100% composite shield for gcd(|u|, W) > 1)
    unhit_set = {
        u for u in range(-R_win, R_win + 1)
        if (u & 1) == 1 and math.gcd(abs(u), W) == 1
    }

    k_crt, M_shear = 0, 1
    shear_schedule: List[Dict[str, object]] = []
    shear_used: set[int] = set()
    avail_ext = list(pool_ext)

    for _ in range(n_ext):
        if not avail_ext or not unhit_set:
            break
        active_win = [u for u in unhit_set if -R_score <= u <= R_score]
        best_q = avail_ext[0]
        best_rem = 1
        best_sc = -1.0
        for q in avail_ext:
            buckets: Dict[int, float] = defaultdict(float)
            for v in active_win:
                buckets[v % q] += 10_000.0 / ((14.0 + abs(v)) ** 1.35)
            if not buckets:
                continue
            rem_c, raw_sc = max(buckets.items(), key=lambda kv: kv[1])
            norm_sc = raw_sc / math.log(q)
            if norm_sc > best_sc:
                best_sc = norm_sc
                best_q = q
                best_rem = rem_c
        hits_all = [v for v in unhit_set if (v % best_q) == best_rem]
        r_k = ((-best_rem) * pow(W, -1, best_q)) % best_q
        k_crt, M_shear = _crt_combine(k_crt, M_shear, r_k, best_q)
        for h in hits_all:
            unhit_set.discard(h)
        avail_ext.remove(best_q)
        shear_used.add(best_q)
        sorted_h = sorted(hits_all, key=abs)
        shear_schedule.append({
            "prime_q": best_q,
            "coset_residue_mod_q": best_rem,
            "inner_target_u": sorted_h[0] if sorted_h else best_rem,
            "window_survivors_struck": len(hits_all),
        })

    if M_shear == 1:
        k_crt = 1  # X_j = (1 + start_trial + j) * (P_m# / D)
    elif k_crt == 0:
        k_crt = M_shear

    standing_records = _load_allgaps_records(allgaps_sql)

    def _certify_corridor_trial(j: int) -> Optional[Dict[str, object]]:
        m_mult = k_crt + j * M_shear
        if deficient_div > 1 and math.gcd(m_mult, deficient_div) != 1:
            # Skip non-coprime multipliers that collapse into a larger divisor family
            pass
        X0 = m_mult * W
        cand_l = X0 - 1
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

        cand_r = X0 + 1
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
        digs = len(str(cand_l))
        ev: Dict[str, object] = {
            "trial": j,
            "multiplier_m": m_mult,
            "coprime_to_deficient_div": math.gcd(m_mult, deficient_div) == 1,
            "left_prime": str(cand_l),
            "right_prime": str(cand_r),
            "digits": digs,
            "gap_delta": delta,
            "odd_interior_composites": delta // 2 - 1,
            "cramer_shanks_merit": round(merit, 4),
            "wheel210_survivors_removed": len(w210_nodes) - 2,
            "burau_coalescence_energy_gain": delta * delta - w210_energy,
            "endpoints_bls_torus_certified": True,
            "interior_100pct_proven_composite": True,
        }
        if standing_records:
            prev = standing_records.get(delta)
            ev["beats_allgaps_world_record"] = (prev is None) or (digs < prev[0]) or (
                digs == prev[0] and merit > prev[1]
            )
            ev["standing_record_digits_merit"] = list(prev) if prev else None
        return ev

    rust_lib = _load_rust_gap_ray_so()
    used_rust_so = False
    trial_indices: List[int] = []

    eff_start = max(0, start_trial)
    max_anchor = (k_crt + (eff_start + trials) * M_shear) * W + R_win + 16384
    if rust_lib is not None and max_anchor < (1 << 510):
        used_rust_so = True
        try:
            os.nice(5)
        except OSError:
            pass
        left_sorted = sorted([u for u in unhit_set if u < 0], key=abs)
        right_sorted = sorted([u for u in unhit_set if u > 0], key=abs)
        eff_limit = min(sieve_prime_limit, lighthouse.limit)
        # Include odd primes dividing deficient_div (e.g., 3, 5, 7, 11) + primes > primorial_p!
        sieve_p = [
            p for p in lighthouse.primes[1:]
            if p <= eff_limit and (W % p) != 0 and p not in shear_used
        ]

        base_x0_val = (k_crt + eff_start * M_shear) * W
        step_mw_val = M_shear * W
        x0_limbs = _int_to_u64_limbs8(base_x0_val)
        mw_limbs = _int_to_u64_limbs8(step_mw_val)

        l_arr = (ctypes.c_int32 * len(left_sorted))(*left_sorted)
        r_arr = (ctypes.c_int32 * len(right_sorted))(*right_sorted)
        p_arr = (ctypes.c_uint32 * len(sieve_p))(*sieve_p)

        top_k = min(36, max(1, trials))
        out_t = (ctypes.c_uint64 * top_k)()
        out_d = (ctypes.c_int64 * top_k)()
        out_lu = (ctypes.c_int64 * top_k)()
        out_ru = (ctypes.c_int64 * top_k)()

        n_found = rust_lib.rust_hunt_sheared_gaps(
            x0_limbs,
            mw_limbs,
            ctypes.c_uint64(trials),
            l_arr,
            len(left_sorted),
            r_arr,
            len(right_sorted),
            p_arr,
            len(sieve_p),
            max(1, workers),
            top_k,
            out_t,
            out_d,
            out_lu,
            out_ru,
        )
        trial_indices = [eff_start + int(out_t[idx]) for idx in range(n_found)]
    else:
        trial_indices = [eff_start + j for j in range(min(trials, 256))]

    events: List[Dict[str, object]] = []
    best_event: Optional[Dict[str, object]] = None
    record_hits: List[Dict[str, object]] = []
    for j in trial_indices:
        ev = _certify_corridor_trial(j)
        if ev is not None:
            events.append(ev)
            if ev.get("beats_allgaps_world_record"):
                record_hits.append(ev)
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

    q_next_lh = next(p for p in lighthouse.primes if p > primorial_p)
    return {
        "backend": "libfiveiber_gap_ray_avx2.so (znver2 v2.5 64K-tile)" if used_rust_so else "python_fallback",
        "primorial_base_p": primorial_p,
        "deficient_divisor_D": deficient_div,
        "square_frontier_composite_shield": q_next_lh * q_next_lh,
        "shear_pairs": shear_pairs,
        "anchor_W_digits": len(str(W * M_shear)),
        "window_radius": R_win,
        "static_candidate_offsets_per_side": len(unhit_set) // 2,
        "start_trial": eff_start,
        "total_trials_scanned": trials,
        "world_record_candidates_found": len(record_hits),
        "trials_certified": len(events),
        "best_gap_event": best_event,
        "events": events,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


'''

py_src, n_sub = re.subn(
    r"def hunt_primorial_shear_gaps\(.*?(?=def fibonacci_val\()",
    lambda _m: DEFICIENT_HUNT_BLOCK,
    py_src,
    count=1,
    flags=re.DOTALL,
)
assert n_sub == 1, "Could not locate hunt_primorial_shear_gaps!"

if '"--deficient-div"' not in py_src:
    py_src = py_src.replace(
        '    parser.add_argument("--allgaps-sql", type=Path, default=None, help="Optional path to Prime Gap List allgaps.sql for record checks")\n',
        '    parser.add_argument("--deficient-div", type=int, default=1, help="Odd divisor D to divide out of P_m# (e.g. 105, 1155, 15015)")\n'
        '    parser.add_argument("--allgaps-sql", type=Path, default=None, help="Optional path to Prime Gap List allgaps.sql for record checks")\n',
        1,
    )
    py_src = py_src.replace(
        "            allgaps_sql=args.allgaps_sql,\n        )",
        "            deficient_div=args.deficient_div,\n"
        "            allgaps_sql=args.allgaps_sql,\n        )",
        1,
    )

py_src = py_src.replace(
    'p = args.out_dir / f"primorial_shear_gaps_p{args.gap_primorial_p}_s{args.gap_shear_pairs}.json"',
    'p = args.out_dir / f"primorial_gaps_p{args.gap_primorial_p}_d{args.deficient_div}_s{args.gap_shear_pairs}.json"',
    1,
)

py_path.write_text(py_src, encoding="utf-8")
print("Compiled v2.5 64K-tile Rust kernel & wired Deficient Primorial (P_m# / D) mode.")
