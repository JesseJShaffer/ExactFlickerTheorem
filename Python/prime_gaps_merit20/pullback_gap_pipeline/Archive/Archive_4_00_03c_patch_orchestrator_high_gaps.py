from pathlib import Path

orch_path = Path("00_pullback_orchestrator.py")
src = orch_path.read_text(encoding="utf-8")

old_print_block = """            c = rep["certified_earliest_gap"]
            if c:
                print(
                    f"[Pullback g={g}] Earliest Certified: {c['p_left']:,} -> {c['p_right']:,} "
                    f"(g={c['gap_g']}, Stage F_{c['stage_n']}, kappa={rep['observed_kappa_ln_p1_over_sqrt_ln_Pseq']}) "
                    f"| Species={c['species_13_histogram']} ({rep['elapsed_ms']} ms)"
                )"""

new_print_block = """            c = rep["certified_earliest_gap"]
            if c:
                print(
                    f"[Pullback g={g}] Earliest Certified: {c['p_left']:,} -> {c['p_right']:,} "
                    f"(g={c['gap_g']}, Stage F_{c['stage_n']}, kappa={rep['observed_kappa_ln_p1_over_sqrt_ln_Pseq']}) "
                    f"| Species={c['species_13_histogram']} ({rep['elapsed_ms']} ms)"
                )
            else:
                sqrt_th = rep["sqrt_ln_Pseq"]
                est_ln_p1 = 1.28 * sqrt_th
                est_digits = int(round(est_ln_p1 / 2.302585093))
                rec_p = min(409, max(53, int(round(est_ln_p1 * 1.05))))
                print(
                    f"[Pullback g={g}] Exceeds contiguous O(sqrt(X)) ceiling (ln(P_seq)={rep['sequential_primorial_ln_Pseq']:.1f}, "
                    f"sqrt(ln P_seq)={sqrt_th:.2f} -> target scale ~{est_digits} digits). "
                    f"Route to Script 4: python3 03_primorial_shear_record_hunter.py --mode primorial-shear --primorial-p {rec_p}"
                )"""

assert old_print_block in src, "Could not locate print block in 00_pullback_orchestrator.py"
src = src.replace(old_print_block, new_print_block, 1)
orch_path.write_text(src, encoding="utf-8")
print("Patched 00_pullback_orchestrator.py successfully!")
