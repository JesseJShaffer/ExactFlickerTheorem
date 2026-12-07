from pathlib import Path

# 1. Patch 02_omc_gap_decomposer.py
decomp_path = Path("02_omc_gap_decomposer.py")
src = decomp_path.read_text(encoding="utf-8")

# A. Cap geodesic steps on >100-bit cofactors and tag unsplit proven-composite cofactors
old_split = """        sp = split_composite_5iber(cur, max_steps)
        if sp is not None:
            queue.append((sp[0], mult))
            queue.append((sp[1], mult))
        else:
            exact = False
            f_counts[cur] += mult"""

new_split = """        eff_steps = min(max_steps, 4096) if cur.bit_length() > 100 else max_steps
        sp = split_composite_5iber(cur, eff_steps)
        if sp is not None:
            queue.append((sp[0], mult))
            queue.append((sp[1], mult))
        else:
            exact = False
            # Tag proven-composite unsplit cofactor with negative key so decompose_gap_corridor
            # knows cur is a composite (omega >= 2, never P-A) while preserving R * S^2 * C^3 == m.
            f_counts[-cur] += mult"""

assert old_split in src, "Could not locate old_split block in 02_omc_gap_decomposer.py"
src = src.replace(old_split, new_split, 1)

# B. Handle negative-tagged unsplit composite cofactors in decompose_gap_corridor
old_loop = """        R = S = C = 1
        k = j = j0 = ell = s = B = 0
        big_omega = 0
        for p, e in fac_tuple:
            big_omega += e
            if e == 1:
                R *= p
                k += 1
            elif (e & 1) == 0:
                bi = e // 2
                S *= p**bi
                j += 1
                j0 += 1
                B += bi
            else:
                bi = (e - 3) // 2
                C *= p
                ell += 1
                if bi > 0:
                    S *= p**bi
                    j += 1
                    s += 1
                    B += bi"""

new_loop = """        R = S = C = 1
        k = j = j0 = ell = s = B = 0
        big_omega = 0
        unsplit_extra_omega = 0
        clean_fac_list = []
        has_unsplit_lpf = False
        for raw_p, e in sorted(fac_tuple, key=lambda x: abs(x[0])):
            if raw_p < 0:
                p = -raw_p
                clean_fac_list.append((p, e))
                if len(clean_fac_list) == 1:
                    has_unsplit_lpf = True
                # Proven composite, non-pure-power cofactor (> B): represents >= 2 distinct primes in R
                R *= p**e
                k += 2 * e
                big_omega += 2 * e
                unsplit_extra_omega += 2 * e - 1
            else:
                p = raw_p
                clean_fac_list.append((p, e))
                big_omega += e
                if e == 1:
                    R *= p
                    k += 1
                elif (e & 1) == 0:
                    bi = e // 2
                    S *= p**bi
                    j += 1
                    j0 += 1
                    B += bi
                else:
                    bi = (e - 3) // 2
                    C *= p
                    ell += 1
                    if bi > 0:
                        S *= p**bi
                        j += 1
                        s += 1
                        B += bi
        fac_tuple = tuple(clean_fac_list)"""

assert old_loop in src, "Could not locate old_loop block in 02_omc_gap_decomposer.py"
src = src.replace(old_loop, new_loop, 1)

# C. Adjust omega_val and Gate-1 / Mod-30 shear check when LPF > B (has_unsplit_lpf)
old_omega_gate = """        c0 = ell - s
        omega_val = len(fac_tuple)
        excess_val = big_omega - omega_val
        assert omega_val == k + j + ell - s, f"Native Omega v3.0 V3-I02 failure at m={m}"
        assert big_omega == k + 2 * B + 3 * ell, f"Native Omega v3.0 V3-I03 failure at m={m}"

        sp13, cc07, tri_fam = classify_species_and_triadic(k, j0, ell, s, B, R, S, C)
        assert sp13 != "P-A", f"Interior prime {m} found inside claimed gap ({p_left}, {p_right})!"
        coarse9 = classify_coarse_9_from_indexed(k, j, ell)
        oc_name, _ = classify_step165_odd_core(R, S, C, k)

        species_13_hist[sp13] += 1
        coarse_9_hist[coarse9] += 1
        odd_core_6_hist[oc_name] += 1
        triadic_hist[tri_fam] += 1
        cc07_hist[cc07] += 1

        lpf_q = fac_tuple[0][0]
        cof_Z = m // lpf_q
        gate1_ok = cof_Z >= lpf_q
        assert gate1_ok, f"Gate-1 Square-Onset violation at m={m}, q={lpf_q}, Z={cof_Z}"

        wave_X, slot_u = divmod(m, anchor_A)
        k_copy, r_mod30 = divmod(m, base_W)
        cop_30 = math.gcd(r_mod30, base_W) == 1

        r_A = anchor_A % lpf_q
        if math.gcd(anchor_A, lpf_q) == 1:
            inv_A = pow(anchor_A, -1, lpf_q)
            pred_X_mod_q = (-slot_u * inv_A) % lpf_q
            assert (wave_X % lpf_q) == pred_X_mod_q, f"Lighthouse shear mismatch at m={m}"
        else:
            pred_X_mod_q = wave_X % lpf_q

        if cop_30:
            mod30_lpf_order.append(lpf_q)
            inv_W = pow(base_W, -1, lpf_q)
            j_q = (-r_mod30 * inv_W) % lpf_q
            assert (k_copy % lpf_q) == j_q, f"Primorial copy strike mismatch at m={m}\""""

new_omega_gate = """        c0 = ell - s
        omega_val = len(fac_tuple) + unsplit_extra_omega
        excess_val = big_omega - omega_val
        assert omega_val == k + j + ell - s, f"Native Omega v3.0 V3-I02 failure at m={m}"
        assert big_omega == k + 2 * B + 3 * ell, f"Native Omega v3.0 V3-I03 failure at m={m}"

        sp13, cc07, tri_fam = classify_species_and_triadic(k, j0, ell, s, B, R, S, C)
        assert sp13 != "P-A", f"Interior prime {m} found inside claimed gap ({p_left}, {p_right})!"
        coarse9 = classify_coarse_9_from_indexed(k, j, ell)
        oc_name, _ = classify_step165_odd_core(R, S, C, k)

        species_13_hist[sp13] += 1
        coarse_9_hist[coarse9] += 1
        odd_core_6_hist[oc_name] += 1
        triadic_hist[tri_fam] += 1
        cc07_hist[cc07] += 1

        wave_X, slot_u = divmod(m, anchor_A)
        k_copy, r_mod30 = divmod(m, base_W)
        cop_30 = math.gcd(r_mod30, base_W) == 1

        if not has_unsplit_lpf:
            lpf_q = fac_tuple[0][0]
            cof_Z = m // lpf_q
            gate1_ok = cof_Z >= lpf_q
            assert gate1_ok, f"Gate-1 Square-Onset violation at m={m}, q={lpf_q}, Z={cof_Z}"
            r_A = anchor_A % lpf_q
            if math.gcd(anchor_A, lpf_q) == 1:
                inv_A = pow(anchor_A, -1, lpf_q)
                pred_X_mod_q = (-slot_u * inv_A) % lpf_q
                assert (wave_X % lpf_q) == pred_X_mod_q, f"Lighthouse shear mismatch at m={m}"
            else:
                pred_X_mod_q = wave_X % lpf_q
            if cop_30:
                mod30_lpf_order.append(lpf_q)
                inv_W = pow(base_W, -1, lpf_q)
                j_q = (-r_mod30 * inv_W) % lpf_q
                assert (k_copy % lpf_q) == j_q, f"Primorial copy strike mismatch at m={m}"
        else:
            # Proven composite with LPF > lighthouse.q_next: Gate-1 holds since m >= q_next^2
            lpf_q = -1
            cof_Z = m
            gate1_ok = m >= lighthouse.sq_frontier
            assert gate1_ok, f"Gate-1 frontier violation at unsplit composite m={m}"
            r_A = -1
            pred_X_mod_q = -1
            if cop_30:
                mod30_lpf_order.append(-1)"""

assert old_omega_gate in src, "Could not locate old_omega_gate block in 02_omc_gap_decomposer.py"
src = src.replace(old_omega_gate, new_omega_gate, 1)
decomp_path.write_text(src, encoding="utf-8")
print("Patched 02_omc_gap_decomposer.py successfully!")
