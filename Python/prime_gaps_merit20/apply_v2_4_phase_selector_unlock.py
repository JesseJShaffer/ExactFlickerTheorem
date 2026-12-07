#!/usr/bin/env python3
"""Wires v1 D_q + Catalan Coordinate-Descent Phase Selector & allgaps.sql record check."""
from pathlib import Path
import re

path = Path("fiveiber_targeted_resolver_v2.py")
src = path.read_text(encoding="utf-8")

PHASE_UNLOCK_BLOCK = '''def _load_allgaps_records(sql_path: Optional[Path]) -> Dict[int, Tuple[int, float]]:
    """
    Parses Prime Gap List `allgaps.sql` (INSERT INTO gaps VALUES (gapsize, ..., merit, primedigits, ...))
    to return {gap_delta: (standing_prime_digits, standing_merit)} for instant record detection.
    """
    if sql_path is None or not sql_path.is_file():
        return {}
    records: Dict[int, Tuple[int, float]] = {}
    num_pat = re.compile(r"\\(\\s*(\\d+)\\s*,[^,]*,[^,]*,[^,]*,\\s*([0-9.]+)\\s*,\\s*(\\d+)")
    for line in sql_path.read_text(encoding="utf-8", errors="ignore").splitlines():
        if "INSERT" not in line and not line.lstrip().startswith("("):
            continue
        for m in num_pat.finditer(line):
            g_sz = int(m.group(1))
            merit_v = float(m.group(2))
            p_dig = int(m.group(3))
            if g_sz not in records or p_dig < records[g_sz][0]:
                records[g_sz] = (p_dig, merit_v)
    return records


def hunt_primorial_shear_gaps(
    lighthouse: PrimorialLighthouseTree,
    primorial_p: int = 37,
    shear_pairs: int = 4,
    trials: int = 12,
    decompose_best: bool = False,
    workers: int = 6,
    sieve_prime_limit: int = 250_000,
    start_trial: int = 0,
    wheel_base_p: int = 7,
    polish_passes: int = 3,
    allgaps_sql: Optional[Path] = None,
) -> Dict[str, object]:
    """
    5UP v1 D_q + Catalan Coordinate-Descent Phase Selector + Rust znver2 AVX2 Gap Hunter:
      1. Locks only primes <= wheel_base_p (default 7 -> W0 = 210) at 0 mod q.
      2. Unlocks ALL mid-primes (wheel_base_p < q <= primorial_p) PLUS 2*shear_pairs
         external primes so none waste their strike in a pileup at u = 0.
      3. Runs `polish_passes` of coordinate descent minimizing v1 survivor deficit D_q
         weighted by v1 positional Catalan energy 1 / (8 + |u|)^2 across [-R_win, +R_win].
    """
    t0 = time.perf_counter()
    eff_wheel_p = max(2, min(wheel_base_p, primorial_p))
    wheel_primes = [p for p in lighthouse.primes if p <= eff_wheel_p]
    W = math.prod(wheel_primes)

    unlocked_base_q = [p for p in lighthouse.primes if eff_wheel_p < p <= primorial_p]
    ext_idx = len(wheel_primes) + len(unlocked_base_q)
    n_ext = 2 * max(0, shear_pairs)
    pool_ext = list(lighthouse.primes[ext_idx : ext_idx + n_ext + 14]) if n_ext > 0 else []
    if len(pool_ext) < n_ext:
        raise ValueError("Increase --lighthouse-b for larger shear_pairs")

    total_phase_moduli = len(unlocked_base_q) + n_ext
    R_win = max(1_500, 32 * max(primorial_p, 37))
    R_score = min(1_150, R_win)

    base_coprime = sorted(
        [u for u in range(-R_win, R_win + 1) if u != 0 and math.gcd(abs(u), W) == 1],
        key=abs,
    )
    # Precompute v1 Catalan-inspired central obstacle weights w(u) = 10000 / (10 + |u|)^1.45
    cat_weight: Dict[int, float] = {
        u: (10_000.0 / ((10.0 + abs(u)) ** 1.45)) if abs(u) <= R_score else 0.0
        for u in base_coprime
    }

    # Pass 0: Greedy initialization across unlocked_base_q (mandatory) + best n_ext from pool_ext
    hit_count: Counter[int] = Counter()
    chosen_residues: Dict[int, int] = {}

    for q in unlocked_base_q:
        buckets: Dict[int, float] = defaultdict(float)
        for v in base_coprime:
            if hit_count[v] == 0 and cat_weight[v] > 0.0:
                buckets[v % q] += cat_weight[v]
        best_rem = max(buckets.items(), key=lambda kv: kv[1])[0] if buckets else (1 % q)
        chosen_residues[q] = best_rem
        for v in base_coprime:
            if (v % q) == best_rem:
                hit_count[v] += 1

    avail_ext = list(pool_ext)
    for _ in range(n_ext):
        best_q = avail_ext[0]
        best_rem = 1
        best_sc = -1.0
        for q in avail_ext:
            buckets = defaultdict(float)
            for v in base_coprime:
                if hit_count[v] == 0 and cat_weight[v] > 0.0:
                    buckets[v % q] += cat_weight[v]
            if not buckets:
                continue
            rem_c, raw_sc = max(buckets.items(), key=lambda kv: kv[1])
            norm_sc = raw_sc / math.log(q)
            if norm_sc > best_sc:
                best_sc = norm_sc
                best_q = q
                best_rem = rem_c
        chosen_residues[best_q] = best_rem
        for v in base_coprime:
            if (v % best_q) == best_rem:
                hit_count[v] += 1
        avail_ext.remove(best_q)

    # Passes 1..polish_passes: Exact Coordinate-Descent v1 Deficit + Catalan Polish
    active_q_list = sorted(chosen_residues.keys())
    for p_iter in range(polish_passes):
        order = reversed(active_q_list) if (p_iter & 1) == 0 else active_q_list
        for q in order:
            old_rem = chosen_residues[q]
            for v in base_coprime:
                if (v % q) == old_rem:
                    hit_count[v] -= 1
            buckets = defaultdict(float)
            for v in base_coprime:
                if hit_count[v] == 0 and cat_weight[v] > 0.0:
                    buckets[v % q] += cat_weight[v]
            new_rem = max(buckets.items(), key=lambda kv: kv[1])[0] if buckets else old_rem
            chosen_residues[q] = new_rem
            for v in base_coprime:
                if (v % q) == new_rem:
                    hit_count[v] += 1

    # Assemble exact CRT shift k_crt mod M_shear
    k_crt, M_shear = 0, 1
    shear_schedule: List[Dict[str, object]] = []
    shear_used: set[int] = set(active_q_list)
    for q in active_q_list:
        rem_c = chosen_residues[q]
        r_k = ((-rem_c) * pow(W, -1, q)) % q
        k_crt, M_shear = _crt_combine(k_crt, M_shear, r_k, q)
        q_hits = [v for v in base_coprime if (v % q) == rem_c]
        shear_schedule.append({
            "prime_q": q,
            "coset_residue_mod_q": rem_c,
            "inner_target_u": q_hits[0] if q_hits else rem_c,
            "window_survivors_struck": len(q_hits),
            "sample_offsets": q_hits[:6],
        })

    if k_crt == 0:
        k_crt = M_shear

    unhit = [v for v in base_coprime if hit_count[v] == 0]
    min_guaranteed_left = min((v for v in unhit if v < 0), key=abs, default=-R_win)
    min_guaranteed_right = min((v for v in unhit if v > 0), key=abs, default=R_win)
    guaranteed_min_delta = min_guaranteed_right - min_guaranteed_left

    standing_records = _load_allgaps_records(allgaps_sql)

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
        digs = len(str(cand_l))
        ev: Dict[str, object] = {
            "trial": j,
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

    max_anchor = (k_crt + (start_trial + trials) * M_shear) * W + R_win + 16384
    if rust_lib is not None and max_anchor < (1 << 510):
        used_rust_so = True
        try:
            os.nice(5)
        except OSError:
            pass
        left_sorted = sorted([u for u in unhit if u < 0], key=abs)
        right_sorted = sorted([u for u in unhit if u > 0], key=abs)
        eff_limit = min(sieve_prime_limit, lighthouse.limit)
        sieve_p = [
            p for p in lighthouse.primes
            if eff_wheel_p < p <= eff_limit and p not in shear_used
        ]

        base_x0_val = (k_crt + start_trial * M_shear) * W
        step_mw_val = M_shear * W
        x0_limbs = _int_to_u64_limbs8(base_x0_val)
        mw_limbs = _int_to_u64_limbs8(step_mw_val)

        l_arr = (ctypes.c_int32 * len(left_sorted))(*left_sorted)
        r_arr = (ctypes.c_int32 * len(right_sorted))(*right_sorted)
        p_arr = (ctypes.c_uint32 * len(sieve_p))(*sieve_p)

        top_k = min(28, max(1, trials))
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
        trial_indices = [start_trial + int(out_t[idx]) for idx in range(n_found)]
    else:
        trial_indices = [start_trial + j for j in range(min(trials, 256))]

    events: List[Dict[str, object]] = []
    best_event: Optional[Dict[str, object]] = None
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
        "backend": "libfiveiber_gap_ray_avx2.so (znver2 v2.4)" if used_rust_so else "python_fallback",
        "wheel_base_p": eff_wheel_p,
        "primorial_base_p": primorial_p,
        "shear_pairs": shear_pairs,
        "phase_selected_moduli_count": total_phase_moduli,
        "total_modulus_digits": len(str(W * M_shear)),
        "guaranteed_min_gap_floor": guaranteed_min_delta,
        "unique_window_survivors_killed": len(base_coprime) - len(unhit),
        "remaining_unhit_in_window": len(unhit),
        "start_trial": start_trial,
        "total_trials_scanned": trials,
        "shear_schedule": shear_schedule,
        "trials_certified": len(events),
        "best_gap_event": best_event,
        "events": events,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


'''

if "import re\n" not in src:
    src = src.replace("import os\n", "import os\nimport re\n", 1)

src, n_sub = re.subn(
    r"(?:def _load_allgaps_records\(|def hunt_primorial_shear_gaps\().*?(?=def fibonacci_val\()",
    lambda _m: PHASE_UNLOCK_BLOCK,
    src,
    count=1,
    flags=re.DOTALL,
)
assert n_sub == 1, "Could not locate hunt_primorial_shear_gaps!"

if '"--wheel-base-p"' not in src:
    src = src.replace(
        '    parser.add_argument("--gap-start-trial", type=int, default=0, help="Starting CRT trial offset")\n',
        '    parser.add_argument("--gap-start-trial", type=int, default=0, help="Starting CRT trial offset")\n'
        '    parser.add_argument("--wheel-base-p", type=int, default=7, help="Primes <= this stay at 0 mod q; higher primes unlock v1 Phase Selection")\n'
        '    parser.add_argument("--allgaps-sql", type=Path, default=None, help="Optional path to Prime Gap List allgaps.sql for record checks")\n',
        1,
    )
    src = src.replace(
        "            start_trial=args.gap_start_trial,\n        )",
        "            start_trial=args.gap_start_trial,\n"
        "            wheel_base_p=args.wheel_base_p,\n"
        "            allgaps_sql=args.allgaps_sql,\n        )",
        1,
    )

path.write_text(src, encoding="utf-8")
print("Applied v2.4 (v1 D_q + Catalan Coordinate-Descent Phase Selector + allgaps.sql check).")