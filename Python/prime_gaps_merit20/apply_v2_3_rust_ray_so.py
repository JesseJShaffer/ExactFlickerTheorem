#!/usr/bin/env python3
"""Wires libfiveiber_gap_ray_avx2.so + Full-Residue Coset Shear into fiveiber_targeted_resolver_v2.py."""
from pathlib import Path
import re

path = Path("fiveiber_targeted_resolver_v2.py")
src = path.read_text(encoding="utf-8")

if "import ctypes\n" not in src:
    src = src.replace("import argparse\n", "import argparse\nimport ctypes\n", 1)

RUST_INTEGRATION_BLOCK = '''def _int_to_u64_limbs8(val: int) -> ctypes.Array:
    if val < 0 or val >= (1 << 512):
        raise ValueError(f"Anchor {val} outside 512-bit Rust limb envelope")
    arr = (ctypes.c_uint64 * 8)()
    cur = val
    for idx in range(8):
        arr[idx] = cur & 0xFFFF_FFFF_FFFF_FFFF
        cur >>= 64
    return arr


def _load_rust_gap_ray_so() -> Optional[ctypes.CDLL]:
    so_path = Path(__file__).resolve().parent / "libfiveiber_gap_ray_avx2.so"
    if not so_path.exists():
        return None
    lib = ctypes.CDLL(str(so_path))
    lib.rust_hunt_sheared_gaps.argtypes = [
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.rust_hunt_sheared_gaps.restype = ctypes.c_size_t
    return lib


def hunt_primorial_shear_gaps(
    lighthouse: PrimorialLighthouseTree,
    primorial_p: int = 37,
    shear_pairs: int = 4,
    trials: int = 12,
    decompose_best: bool = False,
    workers: int = 6,
    sieve_prime_limit: int = 250_000,
    start_trial: int = 0,
) -> Dict[str, object]:
    """
    Full-Residue 5iBER Coset Ray + Rust znver2 AVX2 Phase-Ray Gap Hunter.
    Evaluates all q residue phases per candidate prime to maximize inner-corridor
    annihilation, scans millions of trials via libfiveiber_gap_ray_avx2.so, and
    certifies the winning gaps with 100% deterministic BLS-Torus & interior proofs.
    """
    t0 = time.perf_counter()
    base_primes = [p for p in lighthouse.primes if p <= primorial_p]
    if not base_primes:
        raise ValueError(f"primorial_p={primorial_p} must be >= 2")
    W = math.prod(base_primes)

    ext_idx = len(base_primes)
    target_moduli = 2 * max(1, shear_pairs) if shear_pairs > 0 else 0
    pool_size = target_moduli + 14
    candidate_q = list(lighthouse.primes[ext_idx : ext_idx + pool_size])
    if len(candidate_q) < target_moduli:
        raise ValueError("Increase --lighthouse-b for larger shear_pairs")

    R_win = max(1_200, 28 * primorial_p)
    unhit = {
        u for u in range(-R_win, R_win + 1)
        if u != 0 and math.gcd(abs(u), W) == 1
    }

    # Full-Residue Center-Weighted Coset Selection across all c in 0..q-1
    k_crt, M_shear = 0, 1
    shear_schedule: List[Dict[str, object]] = []
    shear_used: set[int] = set()
    R_score = min(900, R_win)

    for _ in range(target_moduli):
        if not candidate_q or not unhit:
            break
        active_window = [u for u in unhit if -R_score <= u <= R_score]
        best_q = candidate_q[0]
        best_rem = 1
        best_score = -1.0

        for q in candidate_q:
            buckets: Dict[int, float] = defaultdict(float)
            for v in active_window:
                buckets[v % q] += 10_000.0 / ((14.0 + abs(v)) ** 1.32)
            if not buckets:
                continue
            rem_c, raw_sc = max(buckets.items(), key=lambda kv: kv[1])
            norm_sc = raw_sc / math.log(q)
            if norm_sc > best_score:
                best_score = norm_sc
                best_q = q
                best_rem = rem_c

        hits_all = [v for v in unhit if (v % best_q) == best_rem]
        r_k = ((-best_rem) * pow(W, -1, best_q)) % best_q
        k_crt, M_shear = _crt_combine(k_crt, M_shear, r_k, best_q)
        for h in hits_all:
            unhit.discard(h)
        candidate_q.remove(best_q)
        shear_used.add(best_q)
        sorted_hits = sorted(hits_all, key=abs)
        shear_schedule.append({
            "prime_q": best_q,
            "coset_residue_mod_q": best_rem,
            "inner_target_u": sorted_hits[0] if sorted_hits else best_rem,
            "window_survivors_struck": len(hits_all),
            "sample_offsets": sorted_hits[:8],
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

    rust_lib = _load_rust_gap_ray_so()
    used_rust_so = False
    trial_indices: List[int] = []

    max_anchor = (k_crt + (start_trial + trials) * M_shear) * W + R_win + 8192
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
            if primorial_p < p <= eff_limit and p not in shear_used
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
        "backend": "libfiveiber_gap_ray_avx2.so (znver2)" if used_rust_so else "python_fallback",
        "primorial_base_p": primorial_p,
        "primorial_W_digits": len(str(W)),
        "shear_pairs": shear_pairs,
        "shear_modulus_digits": len(str(M_shear)),
        "start_trial": start_trial,
        "total_trials_scanned": trials,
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
    r"(?:def _int_to_u64_limbs8\(|def _swar_sieve_gap_chunk\(|def hunt_primorial_shear_gaps\().*?(?=def fibonacci_val\()",
    lambda _m: RUST_INTEGRATION_BLOCK,
    src,
    count=1,
    flags=re.DOTALL,
)
assert n_sub == 1, "Could not locate hunt_primorial_shear_gaps block!"

if '"--gap-start-trial"' not in src:
    src = src.replace(
        '    parser.add_argument("--workers", type=int, default=6, help="Physical CPU workers for SWAR gap scan")\n',
        '    parser.add_argument("--workers", type=int, default=6, help="Physical CPU workers for Rust gap scan")\n'
        '    parser.add_argument("--gap-start-trial", type=int, default=0, help="Starting CRT trial offset")\n',
        1,
    )
    src = src.replace(
        "            workers=args.workers,\n        )",
        "            workers=args.workers,\n            start_trial=args.gap_start_trial,\n        )",
        1,
    )

path.write_text(src, encoding="utf-8")
print("Applied v2.3 Rust znver2 .so + Full-Residue Coset Shear integration cleanly.")
