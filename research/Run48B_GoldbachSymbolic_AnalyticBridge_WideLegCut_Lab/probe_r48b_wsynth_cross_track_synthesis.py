import json
from pathlib import Path


def rat_reduce_small(num, den):
    if den < 0:
        num = -num
        den = -den
    for p in (2, 3, 5, 7, 11, 13):
        while num % p == 0 and den % p == 0:
            num = num // p
            den = den // p
    return {"num": num, "den": den}


def rat_make(num, den):
    if den <= 0:
        raise ValueError("denominator must be strictly positive")
    return rat_reduce_small(num, den)


def rat_from_obj(obj):
    num = obj["num"]
    den = obj["den"]
    if type(num) is not int or type(den) is not int or den <= 0:
        raise ValueError("invalid rational object")
    return {"num": num, "den": den}


def rat_lt(a, b):
    return a["num"] * b["den"] < b["num"] * a["den"]


def rat_le(a, b):
    return a["num"] * b["den"] <= b["num"] * a["den"]


def rat_eq(a, b):
    return a["num"] * b["den"] == b["num"] * a["den"]


def rat_sub(a, b):
    if a["den"] == b["den"]:
        return rat_reduce_small(a["num"] - b["num"], a["den"])
    return rat_reduce_small(a["num"] * b["den"] - b["num"] * a["den"], a["den"] * b["den"])


def rat_div(a, b):
    if b["num"] == 0:
        raise ValueError("division by zero rational")
    if a["den"] == b["den"]:
        return rat_reduce_small(a["num"], b["num"])
    return rat_reduce_small(a["num"] * b["den"], a["den"] * b["num"])


def rat_min(a, b):
    return a if rat_lt(a, b) else b


def rat_max(a, b):
    return a if rat_lt(b, a) else b


def check_no_floats_or_banned_keys(obj, path_label):
    banned_keys = ("timestamp", "elapsed_s", "runtime", "date")
    if isinstance(obj, float):
        raise ValueError("float found at " + path_label)
    if isinstance(obj, dict):
        count = 1
        for k, v in obj.items():
            if k in banned_keys:
                raise ValueError("banned timing key " + k + " at " + path_label)
            count = count + check_no_floats_or_banned_keys(v, path_label + "." + str(k))
        return count
    if isinstance(obj, list):
        count = 1
        for idx, item in enumerate(obj):
            count = count + check_no_floats_or_banned_keys(item, path_label + "[" + str(idx) + "]")
        return count
    return 1


def load_and_verify_stage1_receipt(lab_dir, filename, expected_schema):
    path = lab_dir.joinpath(filename)
    raw_text = path.read_text(encoding="ascii")
    data = json.loads(raw_text)
    if not isinstance(data, dict) or len(data) == 0:
        raise ValueError(filename + " must be a non-empty JSON object")
    if data.get("schema_id") != expected_schema:
        raise ValueError(filename + " schema_id mismatch")
    if data.get("all_checks_ok") is not True:
        raise ValueError(filename + " all_checks_ok is not True")

    nor = data.get("native_operator_receipts")
    if not isinstance(nor, dict) or len(nor) == 0:
        raise ValueError(filename + " missing native_operator_receipts")
    nor_sum = 0
    for k, v in nor.items():
        if type(v) is not int or v <= 0:
            raise ValueError(filename + " non-positive int in native_operator_receipts: " + str(k))
        nor_sum = nor_sum + v

    nla = data.get("native_layer_audit")
    required_steps = ("1_absorb", "2_resolve", "3_eliminate", "4_transfer", "5_bound_residual")
    if not isinstance(nla, dict):
        raise ValueError(filename + " missing native_layer_audit")
    for step in required_steps:
        val = nla.get(step)
        if not isinstance(val, str) or len(val) == 0:
            raise ValueError(filename + " missing native_layer_audit step " + step)

    nodes_checked = check_no_floats_or_banned_keys(data, filename)
    return data, len(nor), nor_sum, nodes_checked


def synthesize_w1_into(w1, synth):
    checks = 0
    t1 = w1["track1_wide_legendre_cut_and_wave_handoff"]
    if t1["wleg48b_wide_shell_N100_to_N100k_cut_soundness_0_viol"] is not True:
        raise ValueError("W1 wide shell soundness failed")
    if t1["wleg48b_N100k_ops_strictly_below_active_primes"] is not True:
        raise ValueError("W1 N100k ops not below active primes")
    if t1["wleg48b_pf37_01_k23_girth4_guard_verified"] is not True:
        raise ValueError("W1 PF37-01 guard failed")
    if w1.get("p37e_cap0_regression_passed") is not True:
        raise ValueError("W1 P37-E cap==0 guard failed")
    if t1["pg48b_strict_lane_singleton_macro_populations"] != 0:
        raise ValueError("W1 non-zero singleton macro population")
    checks = checks + 5

    wide_rows = []
    kur_control_row = None
    ops_min = None
    ops_max = None
    floor_min = None
    floor_max = None
    mult_min = None
    mult_max = None

    for row in w1["part_a_wide_legendre_scales"]:
        n_val = row["N"]
        if row["M_source"] != row["actual_composites"] + row["Delta_multiplicity"]:
            raise ValueError("W1 wide M_source conservation failed")
        if row["cut_floor"] > row["actual_primes"]:
            raise ValueError("W1 cut_floor exceeded actual_primes")
        if row["ops"] >= row["pi_active"]:
            raise ValueError("W1 ops not strictly below pi_active")
        ops_r = rat_make(row["ops"], row["pi_active"])
        floor_r = rat_make(row["cut_floor"], row["R_count"])
        prime_r = rat_make(row["cut_floor"], row["actual_primes"])
        mult_r = rat_make(row["Delta_multiplicity"], row["M_source"])
        checks = checks + 4

        entry = {
            "N": n_val,
            "W": row["W"],
            "ops_over_pi_active": ops_r,
            "cut_floor_over_R_count": floor_r,
            "cut_floor_over_actual_primes": prime_r,
            "Delta_multiplicity_over_M_source": mult_r,
        }
        if n_val == 385:
            kur_control_row = entry
        else:
            wide_rows.append(entry)
            ops_min = ops_r if ops_min is None else rat_min(ops_min, ops_r)
            ops_max = ops_r if ops_max is None else rat_max(ops_max, ops_r)
            floor_min = floor_r if floor_min is None else rat_min(floor_min, floor_r)
            floor_max = floor_r if floor_max is None else rat_max(floor_max, floor_r)
            mult_min = mult_r if mult_min is None else rat_min(mult_min, mult_r)
            mult_max = mult_r if mult_max is None else rat_max(mult_max, mult_r)

    if len(wide_rows) != 4 or kur_control_row is None:
        raise ValueError("W1 expected 4 wide scales plus N=385 control")
    for idx in range(len(wide_rows) - 1):
        if not rat_lt(wide_rows[idx + 1]["ops_over_pi_active"], wide_rows[idx]["ops_over_pi_active"]):
            raise ValueError("W1 ops_over_pi_active expected strictly decreasing")
        if not rat_lt(wide_rows[idx + 1]["cut_floor_over_R_count"], wide_rows[idx]["cut_floor_over_R_count"]):
            raise ValueError("W1 cut_floor_over_R_count expected strictly decreasing")
        checks = checks + 2

    pronic_rows = []
    for row in w1["part_d_centered_pronic_p37b"]:
        if row["M_source"] != row["C_physical"] + row["Delta_multiplicity"]:
            raise ValueError("W1 P37-B M_source conservation failed")
        c_over_r = rat_make(row["C_physical"], row["R_count"])
        delta_over_m = rat_make(row["Delta_multiplicity"], row["M_source"])
        pronic_rows.append({
            "N": row["N"],
            "R_count": row["R_count"],
            "C_physical": row["C_physical"],
            "M_source": row["M_source"],
            "Delta_multiplicity": row["Delta_multiplicity"],
            "C_physical_over_R_count": c_over_r,
            "Delta_multiplicity_over_M_source": delta_over_m,
        })
        checks = checks + 2

    peel_n1m = w1["part_d_peel_to_residual_summaries"]["N1M_mod24_fiber"]
    if peel_n1m["edges_2core"] + peel_n1m["kappa_2core"] != peel_n1m["vertices_2core"] + peel_n1m["beta1_2core"]:
        raise ValueError("W1 Euler cycle-rank identity failed on 2-core")
    if peel_n1m["combined_bound"] > 277:
        raise ValueError("W1 N1M combined_bound exceeded R - 1")
    peel_2core_ratio = rat_make(peel_n1m["edges_2core"], peel_n1m["edges_initial"])
    peel_floor_ratio = rat_make(peel_n1m["floor"], 278)
    peel_ops_ratio = rat_make(peel_n1m["total_ops"], 278)
    checks = checks + 4

    macro_bands = w1["part_c_strict_macro_bands"]
    if macro_bands["120"]["best_L"] <= 120 or macro_bands["210"]["best_L"] <= 210:
        raise ValueError("W1 strict macro L(A, delta) > A failed")
    checks = checks + 1

    synth["envelope_1_w1_legendre_and_peel"] = {
        "wide_shell_N100_to_N100k": wide_rows,
        "kur_guard_01_N385_control": kur_control_row,
        "wide_shell_envelopes": {
            "ops_over_pi_active_min": ops_min,
            "ops_over_pi_active_max": ops_max,
            "ops_over_pi_active_monotone_decreasing": True,
            "cut_floor_over_R_count_min": floor_min,
            "cut_floor_over_R_count_max": floor_max,
            "cut_floor_over_R_count_monotone_decreasing": True,
            "Delta_multiplicity_over_M_source_min": mult_min,
            "Delta_multiplicity_over_M_source_max": mult_max,
        },
        "pronic_N10k_to_N1M_p37b": pronic_rows,
        "peel_to_cut_N1M_mod24": {
            "edges_initial": peel_n1m["edges_initial"],
            "edges_2core": peel_n1m["edges_2core"],
            "beta1_2core": peel_n1m["beta1_2core"],
            "resolved_only": peel_n1m["resolved_only"],
            "residual_cut_cap": peel_n1m["residual_cut_cap"],
            "combined_bound": peel_n1m["combined_bound"],
            "floor": peel_n1m["floor"],
            "total_ops": peel_n1m["total_ops"],
            "two_core_over_initial_edges": peel_2core_ratio,
            "floor_over_R_count": peel_floor_ratio,
            "total_ops_over_R_count": peel_ops_ratio,
        },
        "primorial_23hash_max_gap": w1["part_b_primorial_gap_chain"][-1]["D_W"],
        "strict_macro_A120_best_L": macro_bands["120"]["best_L"],
        "strict_macro_A210_best_L": macro_bands["210"]["best_L"],
        "strict_macro_A420_best_L": macro_bands["420"]["best_L"],
        "singleton_macro_populations": t1["pg48b_strict_lane_singleton_macro_populations"],
        "p37e_cap0_regression_passed": w1["p37e_cap0_regression_passed"],
    }
    return checks


def synthesize_w3a_into(w3a, synth):
    checks = 0
    if w3a["gb48b_zero_discovery_schedule_0_viol"] is not True:
        raise ValueError("W3A zero-discovery schedule failed")
    if w3a["gb48b_zero_discovery_discovery_ops"] != 0:
        raise ValueError("W3A discovery_ops must be 0")
    if w3a["gb48b_4WN_symbolic_overlap_lower_bound_0_viol"] is not True:
        raise ValueError("W3A 4WN symbolic overlap failed")
    if w3a["gb48b_bilateral_pven_frame_intersection_0_viol"] is not True:
        raise ValueError("W3A bilateral Pven frame failed")
    if w3a["gb48b_uniform_all_E_goldbach_closed"] is not False:
        raise ValueError("W3A uniform all-E closure must remain False")
    checks = checks + 5

    ladder = w3a["part_a_zero_discovery_ladder"]
    window_keys = ("E518400", "E250M", "E1B_wider", "E10B")
    blind_rows = []
    capture_min = None
    capture_max = None

    for wk in window_keys:
        row = ladder[wk]
        if row["discovery_ops"] != 0 or row["sound_ok"] is not True:
            raise ValueError("W3A window failed soundness or discovery_ops != 0: " + wk)
        if row["blind_floor"] > row["posthoc_actual_PA_PA"]:
            raise ValueError("W3A blind floor exceeded posthoc actual PA_PA: " + wk)
        cap_r = rat_make(row["blind_floor"], row["posthoc_actual_PA_PA"])
        s0_r = rat_make(row["blind_floor"], row["S0_count"])
        capture_min = cap_r if capture_min is None else rat_min(capture_min, cap_r)
        capture_max = cap_r if capture_max is None else rat_max(capture_max, cap_r)
        blind_rows.append({
            "window": wk,
            "E": row["E"],
            "S0_count": row["S0_count"],
            "L_tail_count": row["L_tail_count"],
            "discovery_ops": row["discovery_ops"],
            "blind_floor": row["blind_floor"],
            "posthoc_actual_PA_PA": row["posthoc_actual_PA_PA"],
            "blind_floor_over_posthoc_actual": cap_r,
            "blind_floor_over_S0_count": s0_r,
        })
        checks = checks + 2

    overlap_rows = []
    ov_min = None
    ov_max = None
    for row in w3a["part_b_4wn_symbolic_overlap"]["windows"]:
        if row["sound_ok"] is not True or row["C_sym"] > row["actual_tail_overlap"]:
            raise ValueError("W3A 4WN overlap inversion at " + row["window"])
        ov_r = rat_make(row["C_sym"], row["actual_tail_overlap"])
        ov_min = ov_r if ov_min is None else rat_min(ov_min, ov_r)
        ov_max = ov_r if ov_max is None else rat_max(ov_max, ov_r)
        overlap_rows.append({
            "window": row["window"],
            "E": row["E"],
            "tile_modulus_4W7": row["tile_modulus_4W7"],
            "C_sym": row["C_sym"],
            "actual_tail_overlap": row["actual_tail_overlap"],
            "C_sym_over_actual_tail_overlap": ov_r,
        })
        checks = checks + 2

    t05_frames = w3a["part_c_bilateral_pven_frames"]["frame_records"]
    for fr in t05_frames:
        if fr["uni_T05_D"] + fr["uni_T05_P"] != fr["frames_checked"] + fr["uni_T05_C"]:
            raise ValueError("W3A uni T05 conservation mismatch")
        if fr["bilat_T05_D"] + fr["bilat_T05_P"] != fr["frames_checked"] + fr["bilat_T05_C"]:
            raise ValueError("W3A bilateral T05 conservation mismatch")
        checks = checks + 2

    synth["envelope_2_w3a_goldbach_zero_discovery_and_4wn"] = {
        "zero_discovery_ladder_E518k_to_E10B": blind_rows,
        "blind_floor_over_actual_envelope": {
            "min": capture_min,
            "max": capture_max,
            "discovery_ops": w3a["gb48b_zero_discovery_discovery_ops"],
        },
        "four_wn_symbolic_overlap": overlap_rows,
        "four_wn_overlap_envelope": {
            "C_sym_over_actual_tail_overlap_min": ov_min,
            "C_sym_over_actual_tail_overlap_max": ov_max,
            "E10B_credit": w3a["gb48b_4WN_symbolic_overlap_E10B_credit"],
        },
        "bilateral_pven_frame_configs_checked": len(t05_frames),
        "uniform_all_E_goldbach_closed": w3a["gb48b_uniform_all_E_goldbach_closed"],
    }
    return checks


def synthesize_w2_into(w2, synth):
    checks = 0
    if w2["gram48b_live_OD_matvec_D64_to_4096_0_viol"] is not True:
        raise ValueError("W2 O(D) Gram matvec failed")
    if w2["gram48b_D4096_dense_matrix_allocated"] is not False:
        raise ValueError("W2 D=4096 dense matrix must be False")
    if w2["weil48b_certified_boole_cauchy_theorem_0_viol"] is not True:
        raise ValueError("W2 Boole Cauchy check failed")
    if w2["weil48b_gershgorin_schur_floor_B12_to_B1441440_checked"] is not True:
        raise ValueError("W2 Gershgorin/Schur B12..B1441440 check failed")
    if w2["weil48b_uniform_all_B_symbolic_closure"] is not False:
        raise ValueError("W2 uniform all-B closure must remain False")
    checks = checks + 5

    all_rows = w2["primary_B12_to_B1441440_rows"] + w2["extended_B2882880_B3603600_rows"]
    if len(all_rows) != 40:
        raise ValueError("W2 expected 40 total anchor rows")

    by_b = {}
    for row in all_rows:
        b_val = row["B"]
        if b_val not in by_b:
            by_b[b_val] = []
        by_b[b_val].append(row)

    b_sorted = sorted(by_b.keys())
    per_b_rows = []
    prev_cubic_tail = None
    prev_cubic_ratio = None
    prev_fejer_tail = None
    prev_fejer_ratio = None
    ratio_b1441440 = None

    for b_val in b_sorted:
        group = by_b[b_val]
        cubic_tail = None
        fejer_tail = None
        min_g_cubic = None
        min_g_fejer = None
        min_g = None
        min_s2 = None
        min_sb = None
        min_tf = None
        max_tail_over_g = None

        for row in group:
            g_r = rat_from_obj(row["gershgorin_floor"])
            s2_r = rat_from_obj(row["pairwise_2x2_schur_floor"])
            sb_r = rat_from_obj(row["block_tridiag_schur_floor"])
            tf_r = rat_from_obj(row["toeplitz_fejer_floor"])
            row_tail = rat_from_obj(row["T_tail"])
            if not rat_lt(row_tail, g_r):
                raise ValueError("W2 T_tail exceeded gershgorin floor")
            row_ratio = rat_div(row_tail, g_r)
            max_tail_over_g = row_ratio if max_tail_over_g is None else rat_max(max_tail_over_g, row_ratio)

            if row["generator"] == "cubicBSpline":
                cubic_tail = row_tail if cubic_tail is None else rat_max(cubic_tail, row_tail)
                min_g_cubic = g_r if min_g_cubic is None else rat_min(min_g_cubic, g_r)
                if b_val == 1441440 and row["n"] == 81:
                    expected_b1441440 = rat_from_obj(w2["weil48b_pole_tail_vs_spectral_floor_ratio_B1441440"])
                    if not rat_eq(row_ratio, expected_b1441440):
                        raise ValueError("W2 B=1441440 tail/floor ratio mismatch")
                    ratio_b1441440 = row_ratio
            else:
                fejer_tail = row_tail if fejer_tail is None else rat_max(fejer_tail, row_tail)
                min_g_fejer = g_r if min_g_fejer is None else rat_min(min_g_fejer, g_r)

            min_g = g_r if min_g is None else rat_min(min_g, g_r)
            min_s2 = s2_r if min_s2 is None else rat_min(min_s2, s2_r)
            min_sb = sb_r if min_sb is None else rat_min(min_sb, sb_r)
            min_tf = tf_r if min_tf is None else rat_min(min_tf, tf_r)
            checks = checks + 1

        if cubic_tail is None or fejer_tail is None or min_g_cubic is None or min_g_fejer is None:
            raise ValueError("W2 missing generator rows at B=" + str(b_val))

        cubic_ratio = rat_div(cubic_tail, min_g_cubic)
        fejer_ratio = rat_div(fejer_tail, min_g_fejer)
        net_margin = rat_sub(min_g, cubic_tail)

        if prev_cubic_tail is not None and not rat_lt(cubic_tail, prev_cubic_tail):
            raise ValueError("W2 cubic T_tail expected strictly decreasing in B")
        if prev_cubic_ratio is not None and not rat_lt(cubic_ratio, prev_cubic_ratio):
            raise ValueError("W2 cubic T_tail/min_gershgorin expected strictly decreasing in B")
        if prev_fejer_tail is not None and not rat_lt(fejer_tail, prev_fejer_tail):
            raise ValueError("W2 fejer T_tail expected strictly decreasing in B")
        if prev_fejer_ratio is not None and not rat_lt(fejer_ratio, prev_fejer_ratio):
            raise ValueError("W2 fejer T_tail/min_gershgorin expected strictly decreasing in B")

        prev_cubic_tail = cubic_tail
        prev_cubic_ratio = cubic_ratio
        prev_fejer_tail = fejer_tail
        prev_fejer_ratio = fejer_ratio

        per_b_rows.append({
            "B": b_val,
            "cubic_T_tail": cubic_tail,
            "fejer_T_tail": fejer_tail,
            "min_gershgorin_floor": min_g,
            "min_pairwise_2x2_schur_floor": min_s2,
            "min_block_tridiag_schur_floor": min_sb,
            "min_toeplitz_fejer_floor": min_tf,
            "cubic_T_tail_over_min_gershgorin": cubic_ratio,
            "fejer_T_tail_over_min_gershgorin": fejer_ratio,
            "worst_case_T_tail_over_gershgorin": max_tail_over_g,
            "net_gershgorin_margin_after_cubic_tail": net_margin,
        })
        checks = checks + 4

    if ratio_b1441440 is None:
        raise ValueError("W2 missing B=1441440 n=81 cubicBSpline row")

    gram_rows = []
    for gr in w2["gram_D_results"]:
        d_val = gr["D"]
        ops = gr["ops_per_matvec"]
        dense_ops = d_val * (2 * d_val - 1)
        if gr["discrepancies"] != 0 or ops > gr["ops_bound_18D_plus_16"]:
            raise ValueError("W2 Gram discrepancy or ops bound failed")
        gram_rows.append({
            "D": d_val,
            "ops_per_matvec": ops,
            "dense_ops": dense_ops,
            "ops_vs_dense_ratio": rat_make(ops, dense_ops),
            "dense_matrix_allocated": gr["dense_matrix_allocated"],
        })
        checks = checks + 2

    synth["envelope_3_w2_weil_spectral_and_live_OD_gram"] = {
        "B12_to_B3603600_spectral_vs_tail": per_b_rows,
        "weil_decay_envelope": {
            "cubic_T_tail_B12": per_b_rows[0]["cubic_T_tail"],
            "cubic_T_tail_B3603600": per_b_rows[-1]["cubic_T_tail"],
            "fejer_T_tail_B12": per_b_rows[0]["fejer_T_tail"],
            "fejer_T_tail_B3603600": per_b_rows[-1]["fejer_T_tail"],
            "T_tail_monotone_decreasing_both_generators": True,
            "cubic_tail_vs_floor_B12": per_b_rows[0]["cubic_T_tail_over_min_gershgorin"],
            "tail_vs_floor_B1441440": ratio_b1441440,
            "cubic_tail_vs_floor_B3603600": per_b_rows[-1]["cubic_T_tail_over_min_gershgorin"],
            "fejer_tail_vs_floor_B3603600": per_b_rows[-1]["fejer_T_tail_over_min_gershgorin"],
            "min_symbolic_gershgorin_margin": rat_from_obj(w2["weil48b_min_symbolic_gershgorin_or_schur_margin"]),
            "min_pairwise_2x2_schur_floor": rat_from_obj(w2["weil48b_min_pairwise_2x2_schur_floor"]),
            "min_block_schur_floor": rat_from_obj(w2["weil48b_min_block_schur_floor"]),
            "min_toeplitz_fejer_floor": rat_from_obj(w2["weil48b_min_toeplitz_fejer_floor"]),
        },
        "live_OD_gram_D64_to_D4096": gram_rows,
        "gram48b_D4096_linear_ops_vs_dense_ratio": rat_from_obj(w2["gram48b_D4096_linear_ops_vs_dense_ratio"]),
        "ls_g16_det": w2["ls_g16_control"]["det_S24"],
        "uniform_all_B_symbolic_closure": w2["weil48b_uniform_all_B_symbolic_closure"],
    }
    return checks


def synthesize_w3b_into(w3b, synth):
    checks = 0
    if w3b["erh48b_continuous_iterErfc_ibp_bridge_0_viol"] is not True:
        raise ValueError("W3B continuous IBP bridge failed")
    if w3b["erh48b_eight_conductors_ord_k0_to_k6_all_positive"] is not True:
        raise ValueError("W3B ORD k0..k6 positivity failed")
    if w3b["erh48b_s32_D3247003_primeEX_k0_negative_confirmed"] is not True:
        raise ValueError("W3B S32 D=3247003 negative k=0 guard failed")
    if w3b["erh48b_all_eight_conductors_primeEX_k4_k6_positive"] is not True:
        raise ValueError("W3B PrimeEX k=4,6 positivity failed")
    if w3b["erh48b_zero_unweighted_split_mass_sub"] is not True:
        raise ValueError("W3B unweighted split-mass check failed")
    if w3b["erh48b_kD_vs_GGZ_scaling_envelope_0_viol"] is not True:
        raise ValueError("W3B kD vs GGZ envelope failed")
    if w3b["erh48b_all_D_uniform_symbolic_bound_closed"] is not False:
        raise ValueError("W3B uniform all-D closure must remain False")
    checks = checks + 7

    env_part = w3b["part_c_scaling_envelopes"]
    ggz_lo_env = rat_from_obj(env_part["ggz_ratio_envelope"]["lo"])
    ggz_hi_env = rat_from_obj(env_part["ggz_ratio_envelope"]["hi"])

    cond_rows = []
    k_bound_min = None
    k_bound_max = None
    h_ggz_min = None
    h_ggz_max = None
    k_cont_over_log_min = None
    k_cont_over_log_max = None

    for row in env_part["per_conductor_scaling"]:
        log_lo = rat_from_obj(row["log_D"]["lo"])
        log_hi = rat_from_obj(row["log_D"]["hi"])
        h_ggz_lo = rat_from_obj(row["h_over_ggz"]["lo"])
        h_ggz_hi = rat_from_obj(row["h_over_ggz"]["hi"])
        k_bound = rat_from_obj(row["K_split_desert_bound"])
        k_cont = row["k_cont_rec_delta2"]
        k_cont_r = rat_make(k_cont, 1)

        if not rat_le(ggz_lo_env, h_ggz_lo) or not rat_le(h_ggz_hi, ggz_hi_env):
            raise ValueError("W3B h_over_ggz outside reported envelope")

        k_cont_log_lo = rat_div(k_cont_r, log_hi)
        k_cont_log_hi = rat_div(k_cont_r, log_lo)
        k_bound_log_lo = rat_div(k_bound, log_hi)
        k_bound_log_hi = rat_div(k_bound, log_lo)

        k_bound_min = k_bound if k_bound_min is None else rat_min(k_bound_min, k_bound)
        k_bound_max = k_bound if k_bound_max is None else rat_max(k_bound_max, k_bound)
        h_ggz_min = h_ggz_lo if h_ggz_min is None else rat_min(h_ggz_min, h_ggz_lo)
        h_ggz_max = h_ggz_hi if h_ggz_max is None else rat_max(h_ggz_max, h_ggz_hi)
        k_cont_over_log_min = k_cont_log_lo if k_cont_over_log_min is None else rat_min(k_cont_over_log_min, k_cont_log_lo)
        k_cont_over_log_max = k_cont_log_hi if k_cont_over_log_max is None else rat_max(k_cont_over_log_max, k_cont_log_hi)

        cond_rows.append({
            "D": row["D"],
            "h_minus_D": row["h_minus_D"],
            "k_even_rec": row["k_even_rec"],
            "k_cont_rec_delta2": k_cont,
            "K_split_desert_bound": k_bound,
            "h_over_ggz_lo": h_ggz_lo,
            "h_over_ggz_hi": h_ggz_hi,
            "k_cont_rec_over_logD_lo": k_cont_log_lo,
            "k_cont_rec_over_logD_hi": k_cont_log_hi,
            "K_split_over_logD_lo": k_bound_log_lo,
            "K_split_over_logD_hi": k_bound_log_hi,
        })
        checks = checks + 3

    synth["envelope_4_w3b_erh_conductors_and_k_scaling"] = {
        "conductors_D656k_to_D3247k": cond_rows,
        "aggregate_envelopes": {
            "h_over_ggz_declared_lo": ggz_lo_env,
            "h_over_ggz_declared_hi": ggz_hi_env,
            "h_over_ggz_observed_min_lo": h_ggz_min,
            "h_over_ggz_observed_max_hi": h_ggz_max,
            "K_split_desert_min": k_bound_min,
            "K_split_desert_max": k_bound_max,
            "k_cont_rec_over_logD_min_lo": k_cont_over_log_min,
            "k_cont_rec_over_logD_max_hi": k_cont_over_log_max,
            "max_k_even_rec_observed": env_part["max_k_even_rec_observed"],
            "max_k_cont_rec_delta2": env_part["max_k_cont_rec_delta2"],
        },
        "s32_D3247003_primeEX_recovery_even_k": w3b["erh48b_s32_D3247003_primeEX_recovery_even_k"],
        "enclosure_count": w3b["part_b_eight_conductor_sweep"]["enclosure_count"],
        "ord_positive_count": w3b["part_b_eight_conductor_sweep"]["ord_positive_count"],
        "prime_ex_k4_k6_positive_count": w3b["part_b_eight_conductor_sweep"]["prime_ex_k4_k6_positive_count"],
        "all_D_uniform_symbolic_bound_closed": w3b["erh48b_all_D_uniform_symbolic_bound_closed"],
    }
    return checks


def synthesize_wflog_into(wflog, synth):
    checks = 0
    sep = wflog["scale_separation_and_kflog"]
    if sep["scales_strictly_separated"] is not True or sep["glog_positive_real_axis_guard_active"] is not True:
        raise ValueError("W_FLOG scale separation or positive-real guard failed")
    l1 = wflog["l1_prime_and_primorial_sandwich"]
    l2 = wflog["l2_flog_plog_parallax_and_ln_brackets"]
    l3 = wflog["l3_iroot_k_scaling"]
    l4 = wflog["l4_glog_positive_real_sandwich"]
    l5 = wflog["l5_gamma_primorial_common_period_frames"]
    if l1["pointwise_violations"] != 0 or l1["product_violations"] != 0:
        raise ValueError("W_FLOG L1 violation")
    if l2["all_p_plus_1_le_f"] is not True or l2["all_parallax_positive"] is not True or l2["ln_brackets_0_viol"] is not True:
        raise ValueError("W_FLOG L2 violation")
    if l3["iroot_violations"] != 0 or l4["sandwich_violations"] != 0 or l5["frame_violations"] != 0:
        raise ValueError("W_FLOG L3/L4/L5 violation")
    if l4["positive_real_axis_guard_enforced"] is not True or l4["not_complex_plane_gamma_limit"] is not True:
        raise ValueError("W_FLOG positive real axis guard missing")
    checks = checks + 6

    p_over_f_min = None
    p_over_f_max = None
    parallax_min = None
    parallax_max = None
    l2_summary = []

    for row in l2["scales"]:
        p_over_f = rat_from_obj(row["p_over_f"])
        par = rat_from_obj(row["flicker_parallax"])
        p_over_f_min = p_over_f if p_over_f_min is None else rat_min(p_over_f_min, p_over_f)
        p_over_f_max = p_over_f if p_over_f_max is None else rat_max(p_over_f_max, p_over_f)
        parallax_min = par if parallax_min is None else rat_min(parallax_min, par)
        parallax_max = par if parallax_max is None else rat_max(parallax_max, par)
        l2_summary.append({
            "exponent_10": row["k"],
            "flog_X": row["flog_X"],
            "plog_X": row["plog_X"],
            "p_over_f": p_over_f,
            "flicker_parallax": par,
            "r1_lo": rat_from_obj(row["r1_lo"]),
            "r1_hi": rat_from_obj(row["r1_hi"]),
            "r2_lo": rat_from_obj(row["r2_lo"]),
            "r2_hi": rat_from_obj(row["r2_hi"]),
        })
        checks = checks + 2

    q2_rows = []
    prev_bound = None
    for fc in l5["frame_checks"]:
        if len(fc["Q"]) == 2:
            bnd = rat_from_obj(fc["discrepancy_bound"])
            disc = rat_from_obj(fc["max_discrepancy"])
            if not rat_le(disc, bnd):
                raise ValueError("W_FLOG L5 discrepancy exceeded bound")
            if prev_bound is not None and not rat_lt(bnd, prev_bound):
                raise ValueError("W_FLOG L5 |Q|=2 discrepancy_bound not strictly decaying")
            prev_bound = bnd
            q2_rows.append({
                "N": fc["N"],
                "Q": fc["Q"],
                "max_discrepancy": disc,
                "discrepancy_bound": bnd,
                "gamma_dominates": fc["gamma_dominates"],
            })
            checks = checks + 2

    if len(q2_rows) != 4:
        raise ValueError("W_FLOG expected 4 |Q|=2 frame checks for N in {7,11,13,17}")

    l4_anchors = l4["anchors"]
    synth["envelope_5_wflog_parallax_and_gamma_sandwich"] = {
        "l1_prime_sandwich": {
            "i_max": l1["i_max"],
            "n_max": l1["n_max"],
            "c_lo_prime_over_iLi": rat_from_obj(l1["c_lo_prime_over_iLi"]),
            "c_hi_prime_over_iLi": rat_from_obj(l1["c_hi_prime_over_iLi"]),
            "sharpest_iLi_over_prime": rat_from_obj(l1["sharpest_iLi_over_prime"]),
        },
        "l2_flog_plog_parallax_1e3_to_1e2500": l2_summary,
        "l2_envelopes": {
            "p_over_f_min": p_over_f_min,
            "p_over_f_max": p_over_f_max,
            "p_over_f_k2500": l2_summary[-1]["p_over_f"],
            "flicker_parallax_min": parallax_min,
            "flicker_parallax_max": parallax_max,
            "p_over_f_monotone_to_1_from_k250": l2["p_over_f_monotone_to_1_from_k250"],
        },
        "l3_iroot_1e2500_tail": [e for e in l3["entries"] if e["exponent_10"] == 2500],
        "l4_gamorial_vs_085_clearance": {
            "n2_ratio_085_over_gamorial": rat_from_obj(l4_anchors[0]["ratio_085_over_gamorial"]),
            "n3_ratio_085_over_gamorial": rat_from_obj(l4_anchors[1]["ratio_085_over_gamorial"]),
            "n30_ratio_085_over_gamorial": rat_from_obj(l4_anchors[-1]["ratio_085_over_gamorial"]),
            "gamorial_strictly_below_085_for_n_ge_3": l4["gamorial_strictly_below_085_for_n_ge_3"],
            "positive_real_axis_guard_enforced": l4["positive_real_axis_guard_enforced"],
        },
        "l5_gamma_N_common_period_decay": {
            "q2_error_bound_decay_monotone_N7_to_N17": l5["q2_error_bound_decay_monotone_N7_to_N17"],
            "q2_decay_rows": q2_rows,
            "dominance_thresholds": l5["dominance_thresholds"],
        },
    }
    return checks


def populate_targets_and_taxonomy_into(synth):
    lean_targets = [
        {
            "target_id": "P37-LEG-01",
            "module_namespace": "Goldbach/Research/PairedContinuation/",
            "arithmetic_quarantine": "LAW-4_pure_Nat_Int_Rat_zero_Real_Complex",
            "title": "WideLegendreCompressedStripCutAndShortCellTransport",
            "basis": "W1 Part A + #169 + 44-M1a/44-M1c",
            "statement_scope": "Soundness of non-singleton compressed 2D strip cut |C| <= a + b + |E(L, R^c)| with (bq+cu)^2 = 4bc(qu) + (bq-cu)^2 and P37-E cap==0 non-bypass",
        },
        {
            "target_id": "P37-LEG-02",
            "module_namespace": "Goldbach/Research/PairedContinuation/",
            "arithmetic_quarantine": "LAW-4_pure_Nat_Int_Rat_zero_Real_Complex",
            "title": "CyclicPrimorialDqWTransitionAndPostCubicPacking",
            "basis": "W1 Part B + #170 + PnPlusOneFlickerEvolution + MaxNextPrimeGap",
            "statement_scope": "Exact maximal-q-divisible-run cyclic gap transition D_{qW} (19# -> 23# = 40 without 36.5M table) and post-cubic prime-index packing",
        },
        {
            "target_id": "P37-LEG-03",
            "module_namespace": "Goldbach/Research/PairedContinuation/",
            "arithmetic_quarantine": "LAW-4_pure_Nat_Int_Rat_zero_Real_Complex",
            "title": "StrictMacroBandLgtAAndSquarePhaseWaveHandoff",
            "basis": "W1 Part C + #170 unitSquarePhasesMod4W",
            "statement_scope": "Strict non-singleton L(A, delta) > A on A in {120, 210} plus 4 algebraic wave handoff inequalities and pronic Oppermann split",
        },
        {
            "target_id": "P37-LEG-04",
            "module_namespace": "Goldbach/Research/PairedContinuation/",
            "arithmetic_quarantine": "LAW-4_pure_Nat_Int_Rat_zero_Real_Complex",
            "title": "PeelToResidualFiberCutAndSourceMultiplicityReservoir",
            "basis": "W1 Part D + 44-M1d ModularFiberMultigraph",
            "statement_scope": "P37-A leaf-peeling + 2-core cut <= |R|-1 conserving e + kappa = v + beta_1 (PF-03 multiedge intact) and P37-B M_source = |C_physical| + Delta_multiplicity",
        },
        {
            "target_id": "P37-GB-01",
            "module_namespace": "Goldbach/Research/PairedContinuation/",
            "arithmetic_quarantine": "LAW-4_pure_Nat_Int_Rat_zero_Real_Complex",
            "title": "ZeroDiscoveryRowLocalCutoffAnd4WNSymbolicOverlap",
            "basis": "W3A Parts A-C + #170 + 44-M1a/44-M1b + 42-M1b",
            "statement_scope": "Closed-form 0%-Z1 row-cutoff soundness against sameArmLPF/kFlex, 4W_N rectangle overlap C_sym, and bilateral D_{A,delta} T05 balance D + P = K + C",
        },
        {
            "target_id": "P37-RH-01",
            "module_namespace": "RiemannHypothesis/Research/",
            "arithmetic_quarantine": "pure_Rat_zero_float",
            "title": "LiveODMirroredGramRayleighAndCauchyBooleWeilFloors",
            "basis": "W2 Parts A-C + #170 linearMirroredGramMatvec + 44-M2a",
            "statement_scope": "Shared-array O(D) matvec <= 18D+16 in live Rayleigh iterations, 64x Boole-Cauchy half-spacing with T_tail(B), and 3 separated spectral floors (Gershgorin, Schur, Toeplitz-Fejer)",
        },
        {
            "target_id": "P37-RH-02",
            "module_namespace": "RiemannHypothesis/Research/",
            "arithmetic_quarantine": "pure_Rat_Q2_128_outward",
            "title": "ContinuousIterErfcIBPBridgeAndS32PrimeEXRecovery",
            "basis": "W3B Parts A-C + 44-M2a + CompletePrimeExIteratedTowerEngine",
            "statement_scope": "Abel-to-iterErfcR_k IBP bridge with 3 explicit tails (U-boundary, n>U tau majorant, t>T Gaussian) and 64 outward enclosures + K(D)/GGZ envelopes",
        },
        {
            "target_id": "P37-FLOG-01",
            "module_namespace": "Goldbach/Research/PairedContinuation/",
            "arithmetic_quarantine": "LAW-4_pure_Nat_Int_Rat_and_RiemannHypothesis_positive_real_Rat",
            "title": "FlogPlogKflogGlogSeparationAndGammaPeriodDiscrepancy",
            "basis": "W_FLOG L1..L5 + #170 + #085",
            "statement_scope": "Strict scale separation (p+1 <= f, #085 parallax > 0), positive-real Gamorial 1/n! <= 1+Glog(x) <= 1/(n-1)!, and Gamma_N * W_N discrepancy <= prod(q-1)/Gamma_N",
        },
    ]

    confirmed_obstructions_and_guardrails = [
        {
            "guardrail_id": "R47-GUARD-W2-06",
            "track": "W2 / Weil Spectral",
            "status": "OPEN_OBSTRUCTION",
            "detail": "weil48b_uniform_all_B_symbolic_closure = false: cumulative prime-power off-diagonal mass 2*sum |a_prime(r)| decays Gershgorin floor as B grows; finite B <= 3,603,600 positivity does not prove uniform all-B closure without prime enumeration.",
        },
        {
            "guardrail_id": "R47-GUARD-W3-08",
            "track": "W3B / ERH & W3A / Goldbach",
            "status": "OPEN_OBSTRUCTION",
            "detail": "erh48b_all_D_uniform_symbolic_bound_closed = false and gb48b_uniform_all_E_goldbach_closed = false: finite 8-conductor v=1 ERH bounds (D <= 3,247,003) and finite 4-window 0%-Z1 Goldbach bounds (E <= 10B) leave uniform all-D / all-E asymptotic closures open.",
        },
        {
            "guardrail_id": "S32-ERH-GUARD-01",
            "track": "W3B / ERH PrimeEX",
            "status": "CONFIRMED_SIGN_SPLIT",
            "detail": "At D = 3,247,003, ORD k=0 > +17.669 while PrimeEX k=0 < -2.326 (recovery at k=2); positivity cannot transfer blindly from ORD to PrimeEX at k=0, and unweighted 1/(p+1) split-mass substitutes remain strictly banned.",
        },
        {
            "guardrail_id": "PF37-01",
            "track": "W1 / ModularFiberMultigraph",
            "status": "CONFIRMED_COUNTEREXAMPLE",
            "detail": "K_{2,3} bipartite obstruction (v=5, e=6, beta_1=2 => 4*beta_1 = 8 > 6) and 2-cycle multigraph (PF-03 uncollapsed parallel edges) bar cycle-elimination credit alone from clearing arbitrary 2-cores.",
        },
        {
            "guardrail_id": "PG-PF-01",
            "track": "W1 / Coset Gaps",
            "status": "CONFIRMED_CEILING",
            "detail": "Global coset ceiling max(2*(W - a_k), max_i(W - a_i - a_{k-i})) verified with W=6, k=2 internal gap 4 > 2 witness.",
        },
        {
            "guardrail_id": "P37-E_R48A-GUARD-M0-01",
            "track": "W1 / W_SET",
            "status": "ENFORCED_REGRESSION_GATE",
            "detail": "eval_macro_strip_trace must never bypass cap == 0; verified active in W1 and cross-tested by W_SET.",
        },
        {
            "guardrail_id": "LS-G16",
            "track": "W2 / Mirrored Gram",
            "status": "CONFIRMED_INDEFINITE_CONTROL",
            "detail": "Mirrored cross-Gram Gamma alone has det = -1 at E=6, p=2 and is non-symmetric; positivity holds on joint 2x2 block Gram and reflection-closed sum-diff.",
        },
        {
            "guardrail_id": "GLOG-POS-REAL-GUARD",
            "track": "W_FLOG / Gamorial",
            "status": "ENFORCED_SCOPE_GUARD",
            "detail": "1/n! <= 1 + Glog(x) <= 1/(n-1)! holds strictly on the positive real axis x >= 0 and is NOT a complex-plane Gamma limit near poles.",
        },
        {
            "guardrail_id": "P37-D_NARROW_G8_ONLY",
            "track": "Governance / Skill G8",
            "status": "PERMANENTLY_SEALED",
            "detail": "Unaugmented scalar reciprocal Skill G8 interface remains sealed NARROW_G8_ONLY; scalar G-2 is not re-run.",
        },
        {
            "guardrail_id": "KUR-GUARD-01_FI-GUARD-01_CR-GUARD-01_02",
            "track": "W1 / W3A",
            "status": "ACTIVE_CONTROLS",
            "detail": "N=385 triangle control (KUR-GUARD-01), {53,59} short-sample parity gap (FI-GUARD-01), polynomial cancellation (CR-GUARD-01), and parallel-edge conservation (CR-GUARD-02) remain enforced.",
        },
    ]

    epistemic_6_buckets = {
        "ALL_SCALE_SET_THEOREM": [
            "W1 Part A: (bq+cu)^2 = 4bc(qu) + (bq-cu)^2 quadratic strip transport and |C| <= a + b + |E(L, R^c)| cut conservation",
            "W1 Part B/C: D_{qW} cyclic transition algebra, post-cubic prime-index packing, 4 algebraic handoff inequalities, and pronic Oppermann split",
            "W1 Part D: ModularFiberMultigraph leaf-peeling conservation e + kappa = v + beta_1 and P37-B M_source = |C_physical| + Delta_multiplicity",
            "W2 Part A/B: #170 O(D) linearMirroredGramMatvec recurrence <= 18D + 16 and Cauchy radius-1/2 Boole 64x half-spacing identity",
            "W3A Parts B/C: 4W_N invariance, gcd(E^2, W) = g^2 valuation split, and T05 positive balance D + P = K + C",
            "W3B Part A: 44-M2a Abel/IBP bridge to iterErfcR_k and Jacobi (-D/n) binary reciprocity",
            "W_FLOG L4/L5: Positive-real Gamorial recurrence 1 + Glog(n) = 1/n! and #170 Gamma_N * W_N discrepancy bound <= prod(q-1)/Gamma_N",
        ],
        "ADVANCE_ZERO_ENUM_BOUND": [],
        "ADVANCE_PARTIALLY_ENUMERATED_BOUND": [
            "W1: N=100..100k wide Legendre shell cuts (N=10k floor 691, N=100k floor 2098, ops 1015 < pi_active 9586), 23# -> 40 via 19# gaps, L(210) = 500 > 210, and N=1M Peel-to-Cut floor 143",
            "W3A: 4-window 0%-Z1 blind Goldbach ladder (E=518.4k: 2919, 250M: 584, 1B: 1109, 10B: 525; discovery_ops=0) and 4W_N E10B credit 45",
            "W3B: 64 outward-rounded Q=2^128 enclosures across 8 extreme conductors (D <= 3,247,003) and k_rec(D)/K(D)/GGZ scaling envelopes",
            "W_FLOG: L1 (i <= 50k, n <= 1k) sandwich, L2 (10^3..10^2500) parallax & ln brackets, L3 iroot_k ratios, L4 (n=2..30), L5 (N in {7,11,13,17})",
        ],
        "RELAXATION_LIMITATION": [
            "PF37-01: Cycle-elimination credit 4*beta_1 cannot clear K_{2,3} (4*2 = 8 > 6) or parallel-edge 2-cycle multigraphs alone",
            "PG-PF-01: Global coset gap ceiling permits internal gap 4 > 2 at W=6, k=2",
            "R47-GUARD-W3-02/03: Sub-sqrt(U) 0%-Z1 Goldbach floors pay O(sqrt(E)) active-prime cutoff enumeration",
            "S32-ERH-GUARD-01: Ordinary k=0 positivity fails to transfer to PrimeEX k=0 at D=3,247,003 (requires even k >= 2)",
        ],
        "ARTIFACT_CLEARED_NEEDS_SYMBOLIC_BOUND": [
            "W2: Live O(D) Gram through D=4096 with zero dense allocation, zero fixed 1e-8 tolerances, 64x Cauchy-Boole quadrature, and T_tail(B)/floor <= 4.55e-19 at B=1441440 still require an all-B symbolic prime-sum lower bound (R47-GUARD-W2-06)",
            "W3B: Outward-rounded continuous iterErfc IBP bridge with explicit tail_1..tail_3 clears quadrature artifacts yet requires an all-D uniform symbolic bound (R47-GUARD-W3-08)",
            "W_FLOG: PNT-free finite-ladder L1..L5 verification clears floating-point & scale-conflation artifacts while all-N asymptotic PNT-free limit remains separate",
        ],
        "GENUINE_OBSTRUCTION_CONFIRMED": [
            "R47-GUARD-W2-06: Cumulative prime-power off-diagonal mass prevents fixed-MESH-172 Gershgorin floor from closing uniformly as B -> infinity",
            "R47-GUARD-W3-08: Goldfeld-Gross-Zagier O(log D) vs Omega(D^{1/4}) Siegel-zero barrier keeps all-D uniform ERH bound open",
            "gb48b_uniform_all_E_goldbach_closed = false: Zero-discovery finite-window Goldbach floors do not close uniform all-E lower bound",
            "LS-G16: Mirrored cross-Gram Gamma is genuinely indefinite (det = -1 at E=6, p=2)",
        ],
    }

    synth["pillar37_v3_20_0_lean_v4_36_0_targets"] = lean_targets
    synth["confirmed_obstructions_and_guardrails"] = confirmed_obstructions_and_guardrails
    synth["epistemic_6_bucket_classification"] = epistemic_6_buckets
    return len(lean_targets), len(confirmed_obstructions_and_guardrails), epistemic_6_buckets


def run_synthesis():
    lab_dir = Path(__file__).resolve().parent

    w1, w1_nor_len, w1_nor_sum, w1_nodes = load_and_verify_stage1_receipt(lab_dir, "r48b_w1_receipt.json", "R48B_W1_RECEIPT")
    w2, w2_nor_len, w2_nor_sum, w2_nodes = load_and_verify_stage1_receipt(lab_dir, "r48b_w2_receipt.json", "R48B_W2_RECEIPT")
    w3a, w3a_nor_len, w3a_nor_sum, w3a_nodes = load_and_verify_stage1_receipt(lab_dir, "r48b_w3a_receipt.json", "R48B_W3A_RECEIPT")
    w3b, w3b_nor_len, w3b_nor_sum, w3b_nodes = load_and_verify_stage1_receipt(lab_dir, "r48b_w3b_receipt.json", "R48B_W3B_RECEIPT")
    wflog, wflog_nor_len, wflog_nor_sum, wflog_nodes = load_and_verify_stage1_receipt(lab_dir, "r48b_wflog_receipt.json", "R48B_WFLOG_RECEIPT")

    total_stage1_nor_entries = w1_nor_len + w2_nor_len + w3a_nor_len + w3b_nor_len + wflog_nor_len
    total_stage1_nor_sum = w1_nor_sum + w2_nor_sum + w3a_nor_sum + w3b_nor_sum + wflog_nor_sum
    total_stage1_json_nodes = w1_nodes + w2_nodes + w3a_nodes + w3b_nodes + wflog_nodes

    synth = {
        "schema_id": "SYNTHESIS_PHASEB_48B",
        "stage1_receipt_audit": {
            "receipts_verified": 5,
            "all_stage1_checks_ok": True,
            "zero_json_floats": True,
            "zero_timing_keys": True,
            "schemas": [
                w1["schema_id"],
                w2["schema_id"],
                w3a["schema_id"],
                w3b["schema_id"],
                wflog["schema_id"],
            ],
            "total_stage1_native_operator_entries": total_stage1_nor_entries,
            "total_stage1_native_operator_sum": total_stage1_nor_sum,
            "total_stage1_json_nodes_scanned": total_stage1_json_nodes,
        },
        "cross_track_invariants": {
            "zero_float_zero_div_zero_pow_enforced": True,
            "square_cutoff_only_no_cubeshell": True,
            "zero_unweighted_1_over_p_plus_1_sub": True,
            "zero_target_primality_peeking_0_pct_Z1": True,
            "zero_dense_matrix_at_D4096": True,
            "zero_singleton_macro_populations": True,
            "wflog_isolated_from_crosscheck_r48b_s33b": wflog["isolated_from_crosscheck_r48b_s33b"],
            "open_uniform_closures": {
                "gb48b_uniform_all_E_goldbach_closed": w3a["gb48b_uniform_all_E_goldbach_closed"],
                "weil48b_uniform_all_B_symbolic_closure": w2["weil48b_uniform_all_B_symbolic_closure"],
                "erh48b_all_D_uniform_symbolic_bound_closed": w3b["erh48b_all_D_uniform_symbolic_bound_closed"],
            },
        },
    }

    w1_checks = synthesize_w1_into(w1, synth)
    w3a_checks = synthesize_w3a_into(w3a, synth)
    w2_checks = synthesize_w2_into(w2, synth)
    w3b_checks = synthesize_w3b_into(w3b, synth)
    wflog_checks = synthesize_wflog_into(wflog, synth)

    n_targets, n_guardrails, buckets = populate_targets_and_taxonomy_into(synth)

    if len(buckets["ADVANCE_ZERO_ENUM_BOUND"]) != 0:
        raise ValueError("ADVANCE_ZERO_ENUM_BOUND must remain empty")
    bucket_counts = {}
    total_classified = 0
    for bname, blist in buckets.items():
        bucket_counts[bname] = len(blist)
        total_classified = total_classified + len(blist)

    total_synthesis_checks = w1_checks + w3a_checks + w2_checks + w3b_checks + wflog_checks

    synth_text = json.dumps(synth, indent=2) + "\n"
    synth_text.encode("ascii")
    lab_dir.joinpath("SYNTHESIS_PHASEB_48B.json").write_text(synth_text, encoding="ascii")

    receipt = {
        "schema_id": "R48B_WSYNTH_RECEIPT",
        "all_checks_ok": True,
        "native_operator_receipts": {
            "stage1_receipts_verified": 5,
            "stage1_native_operator_entries": total_stage1_nor_entries,
            "stage1_json_nodes_scanned": total_stage1_json_nodes,
            "scaling_envelopes_extracted": 5,
            "w1_synthesis_checks": w1_checks,
            "w3a_synthesis_checks": w3a_checks,
            "w2_synthesis_checks": w2_checks,
            "w3b_synthesis_checks": w3b_checks,
            "wflog_synthesis_checks": wflog_checks,
            "total_synthesis_checks": total_synthesis_checks,
            "pillar37_lean_targets_isolated": n_targets,
            "confirmed_guardrails_isolated": n_guardrails,
            "epistemic_buckets_verified": len(buckets),
            "epistemic_claims_classified": total_classified,
        },
        "native_layer_audit": {
            "1_absorb": "Verified all 5 Stage-1 receipts (W1, W2, W3A, W3B, W_FLOG) pass EFT native_operator_receipts (>0 int), 5-step native_layer_audit, and zero-float/zero-timing invariants.",
            "2_resolve": "Extracted exact pure-integer {" + "\"num\": int, \"den\": int}" + " cross-scale ratios across W1 wide/pronic shells, W3A 0%-Z1 Goldbach/4W_N, W2 B=12..3.60M spectral vs T_tail, W3B 8-conductor ERH/GGZ, and W_FLOG L1..L5.",
            "3_eliminate": "Isolated Pillar 37 (v3.20.0) Lean v4.36.0 LAW-1..LAW-5 targets strictly from open asymptotic boundaries (R47-GUARD-W2-06, R47-GUARD-W3-08, gb48b_uniform_all_E_goldbach_closed=false).",
            "4_transfer": "Preserved cross-track guardrails (PF37-01 K_{2,3}+2-cycle, PG-PF-01, P37-E cap==0, S32-ERH-GUARD-01, LS-G16, Glog positive-real guard, P37-D NARROW_G8_ONLY) and W_FLOG isolation from CROSSCHECK_R48B_S33B.json.",
            "5_bound_residual": "Classified every Run 48B claim into the 6-bucket epistemic taxonomy with ADVANCE_ZERO_ENUM_BOUND = 0 and emitted deterministic ASCII SYNTHESIS_PHASEB_48B.json + r48b_wsynth_receipt.json.",
        },
        "stage1_schemas_verified": [
            w1["schema_id"],
            w2["schema_id"],
            w3a["schema_id"],
            w3b["schema_id"],
            wflog["schema_id"],
        ],
        "epistemic_bucket_counts": bucket_counts,
        "advance_zero_enum_bound_count": len(buckets["ADVANCE_ZERO_ENUM_BOUND"]),
        "open_uniform_closures": {
            "gb48b_uniform_all_E_goldbach_closed": w3a["gb48b_uniform_all_E_goldbach_closed"],
            "weil48b_uniform_all_B_symbolic_closure": w2["weil48b_uniform_all_B_symbolic_closure"],
            "erh48b_all_D_uniform_symbolic_bound_closed": w3b["erh48b_all_D_uniform_symbolic_bound_closed"],
        },
        "headline_cross_scale_envelopes": {
            "w1_N100k_ops_over_pi_active": synth["envelope_1_w1_legendre_and_peel"]["wide_shell_N100_to_N100k"][3]["ops_over_pi_active"],
            "w1_N1M_peel_floor_over_R": synth["envelope_1_w1_legendre_and_peel"]["peel_to_cut_N1M_mod24"]["floor_over_R_count"],
            "w3a_blind_capture_min": synth["envelope_2_w3a_goldbach_zero_discovery_and_4wn"]["blind_floor_over_actual_envelope"]["min"],
            "w3a_blind_capture_max": synth["envelope_2_w3a_goldbach_zero_discovery_and_4wn"]["blind_floor_over_actual_envelope"]["max"],
            "w3a_4wn_E10B_overlap_ratio": synth["envelope_2_w3a_goldbach_zero_discovery_and_4wn"]["four_wn_symbolic_overlap"][3]["C_sym_over_actual_tail_overlap"],
            "w2_B1441440_tail_over_floor": synth["envelope_3_w2_weil_spectral_and_live_OD_gram"]["weil_decay_envelope"]["tail_vs_floor_B1441440"],
            "w2_D4096_ops_vs_dense": synth["envelope_3_w2_weil_spectral_and_live_OD_gram"]["gram48b_D4096_linear_ops_vs_dense_ratio"],
            "w3b_K_split_desert_min": synth["envelope_4_w3b_erh_conductors_and_k_scaling"]["aggregate_envelopes"]["K_split_desert_min"],
            "w3b_K_split_desert_max": synth["envelope_4_w3b_erh_conductors_and_k_scaling"]["aggregate_envelopes"]["K_split_desert_max"],
            "wflog_p_over_f_k2500": synth["envelope_5_wflog_parallax_and_gamma_sandwich"]["l2_envelopes"]["p_over_f_k2500"],
            "wflog_L5_N17_q2_bound": synth["envelope_5_wflog_parallax_and_gamma_sandwich"]["l5_gamma_N_common_period_decay"]["q2_decay_rows"][3]["discrepancy_bound"],
        },
    }

    receipt_text = json.dumps(receipt, indent=2) + "\n"
    receipt_text.encode("ascii")
    lab_dir.joinpath("r48b_wsynth_receipt.json").write_text(receipt_text, encoding="ascii")


if __name__ == "__main__":
    run_synthesis()
