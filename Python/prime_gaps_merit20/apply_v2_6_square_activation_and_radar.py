#!/usr/bin/env python3
"""Upgrades v2.6: Square-Activation Coset Split + SQLite allgaps.sql Radar + Atomic Gate."""
from pathlib import Path
import re
import subprocess

# 1. Patch Rust kernel with cross-thread AtomicI64 gate + optional L1d inner-zero filter
rs_path = Path("fiveiber_gap_ray_avx2.rs")
rs_src = rs_path.read_text(encoding="utf-8")

if "AtomicI64" not in rs_src:
    rs_src = rs_src.replace(
        "use std::slice;\nuse std::thread;",
        "use std::slice;\nuse std::sync::atomic::{AtomicI64, Ordering};\nuse std::thread;",
        1,
    )
    rs_src = rs_src.replace(
        "    primes: &[u32],\n    top_k: usize,\n) -> Vec<GapHit> {",
        "    primes: &[u32],\n    top_k: usize,\n    shared_gate: &AtomicI64,\n    max_inner_zeros: u32,\n) -> Vec<GapHit> {",
        1,
    )
    rs_src = rs_src.replace(
        "    let mut min_delta_gate: i64 = 0;",
        "    let mut min_delta_gate: i64 = shared_gate.load(Ordering::Relaxed);",
        1,
    )
    rs_src = rs_src.replace(
        "            for b in 0..bits_in_word {\n                let mask = 1u64 << b;",
        "            min_delta_gate = min_delta_gate.max(shared_gate.load(Ordering::Relaxed));\n"
        "            let l_chk = n_left.min(32);\n"
        "            let r_chk = n_right.min(32);\n"
        "            for b in 0..bits_in_word {\n"
        "                let mask = 1u64 << b;\n"
        "                if max_inner_zeros < u32::MAX {\n"
        "                    let mut zc = 0u32;\n"
        "                    for k in 0..l_chk { zc += ((col_l[k] & mask) == 0) as u32; }\n"
        "                    for k in 0..r_chk { zc += ((col_r[k] & mask) == 0) as u32; }\n"
        "                    if zc > max_inner_zeros { continue; }\n"
        "                }",
        1,
    )
    rs_src = rs_src.replace(
        "                        min_delta_gate = best_hits.last().map(|h| h.delta).unwrap_or(0);",
        "                        min_delta_gate = best_hits.last().map(|h| h.delta).unwrap_or(0);\n"
        "                        shared_gate.fetch_max(min_delta_gate, Ordering::Relaxed);",
        1,
    )
    rs_src = rs_src.replace(
        "    workers: usize,\n    top_k: usize,",
        "    workers: usize,\n    top_k: usize,\n    initial_min_delta: i64,\n    max_inner_zeros: u32,",
        1,
    )
    rs_src = rs_src.replace(
        "    let mut all_hits: Vec<GapHit> = Vec::new();\n    thread::scope(|s| {",
        "    let shared_gate = AtomicI64::new(initial_min_delta.max(0));\n"
        "    let sg_ref = &shared_gate;\n"
        "    let mut all_hits: Vec<GapHit> = Vec::new();\n    thread::scope(|s| {",
        1,
    )
    rs_src = rs_src.replace(
        "                    base_x0, step_mw, t_start, t_len, l_slice, r_slice, p_slice, top_k,\n                )",
        "                    base_x0, step_mw, t_start, t_len, l_slice, r_slice, p_slice, top_k, sg_ref, max_inner_zeros,\n                )",
        1,
    )
    rs_path.write_text(rs_src, encoding="utf-8")

subprocess.run(
    [
        "rustc", "-O", "-C", "opt-level=3", "-C", "target-cpu=znver2",
        "--crate-type", "cdylib", "fiveiber_gap_ray_avx2.rs",
        "-o", "libfiveiber_gap_ray_avx2.so",
    ],
    check=True,
)

# 2. Patch Python controller with SQLite allgaps.sql radar + Square-Activation Coset Polish
py_path = Path("fiveiber_targeted_resolver_v2.py")
py_src = py_path.read_text(encoding="utf-8")

if "import sqlite3\n" not in py_src:
    py_src = py_src.replace("import os\n", "import os\nimport sqlite3\n", 1)

py_src = py_src.replace(
    "        ctypes.c_size_t,\n        ctypes.c_size_t,\n        ctypes.POINTER(ctypes.c_uint64),",
    "        ctypes.c_size_t,\n        ctypes.c_size_t,\n        ctypes.c_int64,\n        ctypes.c_uint32,\n        ctypes.POINTER(ctypes.c_uint64),",
    1,
)

V26_BLOCK = '''def _load_allgaps_records(sql_path: Optional[Path]) -> Dict[int, Tuple[int, float, str]]:
    """Loads Prime Gap List `allgaps.sql` via in-memory SQLite3 (with tuple fallback)."""
    if sql_path is None or not sql_path.is_file():
        return {}
    raw_sql = sql_path.read_text(encoding="utf-8", errors="ignore")
    records: Dict[int, Tuple[int, float, str]] = {}
    try:
        conn = sqlite3.connect(":memory:")
        conn.executescript(raw_sql)
        cols = [r[1].lower() for r in conn.execute("PRAGMA table_info(gaps)").fetchall()]
        g_col = next(c for c in cols if "gap" in c and "cert" not in c)
        m_col = next(c for c in cols if "merit" in c)
        d_col = next(c for c in cols if "digit" in c)
        c_col = next((c for c in cols if "cert" in c), None)
        q_sql = f"SELECT {g_col}, {d_col}, {m_col}" + (f", {c_col}" if c_col else "") + " FROM gaps"
        for row in conn.execute(q_sql):
            g_sz = int(row[0])
            p_dig = int(row[1])
            merit_v = float(row[2])
            cert_s = str(row[3]) if c_col and len(row) > 3 else "?"
            records[g_sz] = (p_dig, merit_v, cert_s)
        conn.close()
        if records:
            return records
    except Exception:
        pass

    # Fallback tuple parser if SQL dialect differs
    tup_pat = re.compile(r"\\(([^()]+)\\)")
    for m in tup_pat.finditer(raw_sql):
        parts = [p.strip().strip("'\\"") for p in m.group(1).split(",")]
        if len(parts) >= 8 and parts[0].isdigit():
            try:
                g_sz = int(parts[0])
                floats = [(idx, float(x)) for idx, x in enumerate(parts[1:], 1) if "." in x]
                ints = [(idx, int(x)) for idx, x in enumerate(parts[1:], 1) if x.isdigit()]
                if floats and ints:
                    merit_v = floats[0][1]
                    p_dig = ints[-1][1]
                    records[g_sz] = (p_dig, merit_v, parts[1])
            except ValueError:
                continue
    return records


def inspect_allgaps_soft_targets(sql_path: Path, max_digits: int = 152) -> Dict[str, object]:
    """Finds the softest standing world records in `allgaps.sql` reachable within `max_digits`."""
    recs = _load_allgaps_records(sql_path)
    if not recs:
        raise RuntimeError(f"Could not parse records from {sql_path}")

    # Filter post-2^64 gaps (gap >= 1856) where standing record has <= max_digits + 25
    reachable = [
        {"gap_delta": g, "standing_digits": d, "standing_merit": round(m, 4), "cert": c}
        for g, (d, m, c) in recs.items()
        if g >= 1856 and d <= max_digits + 25
    ]
    reachable.sort(key=lambda x: (x["standing_merit"], x["gap_delta"]))

    bands = {}
    for lo_g, hi_g in ((1856, 3000), (3002, 5000), (5002, 8000), (8002, 12000)):
        sub = [
            {"gap_delta": g, "standing_digits": d, "standing_merit": round(m, 4), "cert": c}
            for g, (d, m, c) in recs.items()
            if lo_g <= g <= hi_g
        ]
        sub.sort(key=lambda x: x["standing_merit"])
        if sub:
            bands[f"delta_{lo_g}_{hi_g}"] = {
                "count": len(sub),
                "min_merit_record": sub[0],
                "softest_5": sub[:5],
            }

    missing_even = [g for g in range(1856, 12000, 2) if g not in recs]
    return {
        "total_records_loaded": len(recs),
        "missing_even_gaps_below_12000": missing_even[:20],
        "softest_overall_near_512bit_limit": reachable[:15],
        "softest_by_delta_band": bands,
    }


def hunt_primorial_shear_gaps(
    lighthouse: PrimorialLighthouseTree,
    primorial_p: int = 37,
    shear_pairs: int = 8,
    trials: int = 2_000_000,
    decompose_best: bool = False,
    workers: int = 6,
    sieve_prime_limit: int = 65_536,
    start_trial: int = 0,
    wheel_base_p: int = 7,
    deficient_div: int = 1,
    min_merit: float = 0.0,
    turbo_top_pct: float = 100.0,
    allgaps_sql: Optional[Path] = None,
) -> Dict[str, object]:
    """
    5UP Square-Activation Coset Split + 4-Pass Coordinate-Descent Polish:
      - Keeps ALL primes <= primorial_p (divided only by deficient_div, default 1) at 0 mod p.
      - Places 2 * shear_pairs external primes q > primorial_p strictly onto NON-ZERO cosets
        c_q in {1..q-1} and runs 4 passes of coordinate-descent overlap elimination.
    """
    t0 = time.perf_counter()
    base_primes = [p for p in lighthouse.primes if p <= primorial_p]
    if not base_primes:
        raise ValueError(f"primorial_p={primorial_p} must be >= 2")
    W_full = math.prod(base_primes)
    if deficient_div < 1 or (deficient_div & 1) == 0 or (W_full % deficient_div) != 0:
        raise ValueError(f"--deficient-div={deficient_div} must be an ODD divisor of {primorial_p}#")
    W = W_full // deficient_div

    ext_idx = len(base_primes)
    n_ext = 2 * max(0, shear_pairs)
    pool_ext = list(lighthouse.primes[ext_idx : ext_idx + n_ext + 14]) if n_ext > 0 else []
    if len(pool_ext) < n_ext:
        raise ValueError("Increase --lighthouse-b for larger shear_pairs")

    R_win = max(1_800, 36 * max(primorial_p, 37))
    R_score = min(1_350, R_win)

    base_coprime = sorted(
        [u for u in range(-R_win, R_win + 1) if (u & 1) == 1 and math.gcd(abs(u), W) == 1],
        key=abs,
    )
    weights = {
        u: (10_000.0 / ((12.0 + abs(u)) ** 1.38)) if abs(u) <= R_score else 0.0
        for u in base_coprime
    }

    # Pass 0: Greedy non-zero coset selection (strictly forbids rem == 0 waste!)
    hit_count: Counter[int] = Counter()
    chosen_residues: Dict[int, int] = {}
    avail_ext = list(pool_ext)

    for _ in range(n_ext):
        best_q = avail_ext[0]
        best_rem = 1
        best_sc = -1.0
        for q in avail_ext:
            buckets: Dict[int, float] = defaultdict(float)
            for v in base_coprime:
                if hit_count[v] == 0 and weights[v] > 0.0:
                    r_v = v % q
                    if r_v != 0:
                        buckets[r_v] += weights[v]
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

    # Passes 1..4: Exact Coordinate-Descent Overlap Elimination across chosen shear primes
    active_q_list = sorted(chosen_residues.keys())
    for p_iter in range(4):
        order = reversed(active_q_list) if (p_iter & 1) == 0 else active_q_list
        for q in order:
            old_rem = chosen_residues[q]
            for v in base_coprime:
                if (v % q) == old_rem:
                    hit_count[v] -= 1
            buckets = defaultdict(float)
            for v in base_coprime:
                if hit_count[v] == 0 and weights[v] > 0.0:
                    r_v = v % q
                    if r_v != 0:
                        buckets[r_v] += weights[v]
            new_rem = max(buckets.items(), key=lambda kv: kv[1])[0] if buckets else old_rem
            chosen_residues[q] = new_rem
            for v in base_coprime:
                if (v % q) == new_rem:
                    hit_count[v] += 1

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

    if M_shear == 1:
        k_crt = 1
    elif k_crt == 0:
        k_crt = M_shear

    unhit = [v for v in base_coprime if hit_count[v] == 0]
    min_l = min((v for v in unhit if v < 0), key=abs, default=-R_win)
    min_r = min((v for v in unhit if v > 0), key=abs, default=R_win)
    guaranteed_floor = min_r - min_l

    standing_records = _load_allgaps_records(allgaps_sql)

    def _certify_corridor_trial(j: int) -> Optional[Dict[str, object]]:
        m_mult = k_crt + j * M_shear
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
            ev["standing_record_digits_merit_cert"] = list(prev) if prev else None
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
        left_sorted = sorted([u for u in unhit if u < 0], key=abs)
        right_sorted = sorted([u for u in unhit if u > 0], key=abs)
        eff_limit = min(sieve_prime_limit, lighthouse.limit)
        sieve_p = [
            p for p in lighthouse.primes[1:]
            if p <= eff_limit and (W % p) != 0 and p not in shear_used
        ]

        base_x0_val = (k_crt + eff_start * M_shear) * W
        step_mw_val = M_shear * W
        x0_limbs = _int_to_u64_limbs8(base_x0_val)
        mw_limbs = _int_to_u64_limbs8(step_mw_val)

        init_delta = int(min_merit * math.log(max(base_x0_val, 3))) if min_merit > 0.0 else 0
        if 0.0 < turbo_top_pct < 100.0:
            n_chk = min(32, len(left_sorted)) + min(32, len(right_sorted))
            p_surv = 1.0
            for q_s in sieve_p:
                p_surv *= 1.0 - (1.0 / q_s)
            mu_z = n_chk * p_surv
            sd_z = math.sqrt(max(1e-9, n_chk * p_surv * (1.0 - p_surv)))
            # Normal quantile approximation for binomial tail
            frac = max(1e-4, min(0.999, turbo_top_pct / 100.0))
            t_q = math.sqrt(-2.0 * math.log(min(frac, 1.0 - frac)))
            z_norm = t_q - (2.515517 + 0.802853 * t_q + 0.010328 * t_q * t_q) / (
                1.0 + 1.432788 * t_q + 0.189269 * t_q * t_q + 0.001308 * t_q * t_q * t_q
            )
            if frac < 0.5:
                z_norm = -z_norm
            max_z = max(1, int(round(mu_z + z_norm * sd_z)))
        else:
            max_z = 0xFFFF_FFFF

        l_arr = (ctypes.c_int32 * len(left_sorted))(*left_sorted)
        r_arr = (ctypes.c_int32 * len(right_sorted))(*right_sorted)
        p_arr = (ctypes.c_uint32 * len(sieve_p))(*sieve_p)

        top_k = min(32, max(1, trials))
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
            ctypes.c_int64(init_delta),
            ctypes.c_uint32(max_z),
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

    return {
        "backend": "libfiveiber_gap_ray_avx2.so (znver2 v2.6 Square-Activation)" if used_rust_so else "python_fallback",
        "primorial_base_p": primorial_p,
        "deficient_divisor_D": deficient_div,
        "shear_pairs": shear_pairs,
        "anchor_W_digits": len(str(W * M_shear)),
        "guaranteed_min_gap_floor": guaranteed_floor,
        "shear_killed_survivors": len(base_coprime) - len(unhit),
        "turbo_top_pct": turbo_top_pct,
        "start_trial": eff_start,
        "total_trials_scanned": trials,
        "world_record_candidates_found": len(record_hits),
        "world_record_events": record_hits,
        "trials_certified": len(events),
        "best_gap_event": best_event,
        "events": events,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


'''

py_src, n_sub = re.subn(
    r"def _load_allgaps_records\(.*?(?=def fibonacci_val\()",
    lambda _m: V26_BLOCK,
    py_src,
    count=1,
    flags=re.DOTALL,
)
assert n_sub == 1, "Failed to replace _load_allgaps_records..hunt_primorial_shear_gaps!"

if '"--inspect-records"' not in py_src:
    py_src = py_src.replace(
        '    parser.add_argument("--allgaps-sql", type=Path, default=None, help="Optional path to Prime Gap List allgaps.sql for record checks")\n',
        '    parser.add_argument("--allgaps-sql", type=Path, default=None, help="Optional path to Prime Gap List allgaps.sql for record checks")\n'
        '    parser.add_argument("--inspect-records", action="store_true", help="Analyze allgaps.sql for softest world-record gap bands")\n'
        '    parser.add_argument("--min-merit", type=float, default=0.0, help="Initial merit floor for instant early abort")\n'
        '    parser.add_argument("--turbo-top-pct", type=float, default=100.0, help="Scan top X%% lowest-deficit corridors (100 = exhaustive)")\n',
        1,
    )
    py_src = py_src.replace(
        "    has_action = any(\n        [args.target_int, args.target_window, args.target_even, args.fib_even, args.hunt_gaps]\n    )",
        "    has_action = any(\n        [args.target_int, args.target_window, args.target_even, args.fib_even, args.hunt_gaps, args.inspect_records]\n    )",
        1,
    )
    py_src = py_src.replace(
        "    if args.hunt_gaps:",
        '    if args.inspect_records:\n'
        '        sql_p = args.allgaps_sql or Path("allgaps.sql")\n'
        '        radar = inspect_allgaps_soft_targets(sql_p)\n'
        '        out_r = args.out_dir / "allgaps_soft_targets_radar.json"\n'
        '        out_r.write_text(json.dumps(radar, indent=2), encoding="utf-8")\n'
        '        print(f"\\nLoaded {radar[\'total_records_loaded\']:,} official records from {sql_p}:")\n'
        '        for b_name, b_info in radar["softest_by_delta_band"].items():\n'
        '            m0 = b_info["min_merit_record"]\n'
        '            print(f"  {b_name}: softest Delta={m0[\'gap_delta\']} (Merit={m0[\'standing_merit\']}, {m0[\'standing_digits\']}d, cert={m0[\'cert\']})")\n'
        '        print(f"Saved full radar -> {out_r}")\n\n'
        '    if args.hunt_gaps:',
        1,
    )
    py_src = py_src.replace(
        "            deficient_div=args.deficient_div,\n            allgaps_sql=args.allgaps_sql,\n        )",
        "            deficient_div=args.deficient_div,\n"
        "            min_merit=args.min_merit,\n"
        "            turbo_top_pct=args.turbo_top_pct,\n"
        "            allgaps_sql=args.allgaps_sql,\n        )",
        1,
    )
    py_src = py_src.replace(
        '            print(f"  Right Prime: {best[\'right_prime\']}")',
        '            print(f"  Right Prime: {best[\'right_prime\']}")\n'
        '            if "beats_allgaps_world_record" in best:\n'
        '                print(f"  World Record Check: beats_record={best[\'beats_allgaps_world_record\']} (standing={best[\'standing_record_digits_merit_cert\']})")',
        1,
    )

py_path.write_text(py_src, encoding="utf-8")
print("Applied v2.6 (Square-Activation Coset Split + SQLite allgaps.sql Radar + Atomic Gate).")
