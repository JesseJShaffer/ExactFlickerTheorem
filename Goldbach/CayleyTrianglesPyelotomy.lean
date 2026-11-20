module

public import Goldbach.SecantParabola
public import Operations.ReciprocityRules.ModularComplementRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.CayleyTrianglesPyelotomy

@[expose] public section

/-- Pyelotomy cofactor wedge for odd divisor `d` on `[M + a, M + b_hi]`: `{u : ℕ | M + a ≤ d * u ∧ d * u ≤ M + b_hi ∧ u % 2 = 1}`. -/
def pyelotomyOddCofactorWedge (M a b_hi d : ℕ) : Finset ℕ :=
  (Finset.Icc ((M + a + d - 1) / d) ((M + b_hi) / d)).filter (fun u => d ≤ u ∧ u % 2 = 1)

theorem upper_composite_lpf_maps_into_pyelotomyWedge
    {M a b_hi r : ℕ} (hr : a ≤ r ∧ r ≤ b_hi) (hOdd : (M + r) % 2 = 1)
    (hc : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r)) :
    let d := (M + r).minFac
    (M + r) / d ∈ pyelotomyOddCofactorWedge M a b_hi d := by
  dsimp only
  obtain ⟨hMr2, hnp⟩ := hc
  set d := (M + r).minFac
  set u := (M + r) / d
  have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
  have hd_pos : 0 < d := hd_pr.pos
  have hdu : d * u = M + r := Nat.mul_div_cancel' (Nat.minFac_dvd (M + r))
  have hsq : d * d ≤ d * u := by
    rw [hdu]
    simpa [sq] using Nat.minFac_sq_le_self (by linarith : 0 < M + r) hnp
  have hd_le_u : d ≤ u := le_of_mul_le_mul_left hsq hd_pos
  have hu_odd : u % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
    · exfalso
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hu0
      have hev : (M + r) % 2 = 0 := by
        have : M + r = 2 * (d * k) := by rw [← hdu, hk]; ring
        rw [this, Nat.mul_mod_right]
      rw [hOdd] at hev; norm_num at hev
    · exact hu1
  unfold pyelotomyOddCofactorWedge
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hd_le_u, hu_odd⟩
  · apply (Nat.div_le_iff_le_mul_add_pred hd_pos).mpr
    rw [Nat.add_sub_assoc hd_pos]
    have hMa : M + a ≤ d * u := by rw [hdu]; linarith [hr.1]
    exact Nat.add_le_add_right hMa (d - 1)
  · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by nlinarith [hr.2])

/-- **`Step33` Contracts `H04` & `H08` (`mod12_ordinary_radius_classes` & `cayley_retained_source_tangent_transport`):** -/
theorem cayley_retained_source_tangent_and_mod12_radius_classes
    {M r k : ℕ} (hM : 0 < M) (hr : r ≤ M)
    (hodd : (M - r) % 2 = 1) (h3L : (M - r) % 3 ≠ 0) (h3U : (M + r) % 3 ≠ 0) :
    (r + k) * M - r * (M + k) = k * (M - r) ∧
    (((r : ℚ) + (k : ℚ)) / ((M : ℚ) + (k : ℚ))) - ((r : ℚ) / (M : ℚ)) =
      ((k : ℚ) * ((M : ℚ) - (r : ℚ))) / (((M : ℚ) + (k : ℚ)) * (M : ℚ)) ∧
    ((2 * M) % 12 = 0 → r % 6 = 1 ∨ r % 6 = 5) ∧
    ((2 * M) % 12 = 2 ∨ (2 * M) % 12 = 10 → r % 6 = 0) ∧
    ((2 * M) % 12 = 4 ∨ (2 * M) % 12 = 8 → r % 6 = 3) ∧
    ((2 * M) % 12 = 6 → r % 6 = 2 ∨ r % 6 = 4) := by
  have hsub : M - r + r = M := Nat.sub_add_cancel hr
  have htan_nat : (r + k) * M - r * (M + k) = k * (M - r) := by
    apply Nat.sub_eq_of_eq_add
    nlinarith
  have hM_q_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hMk_q_pos : (0 : ℚ) < (M : ℚ) + (k : ℚ) := by
    have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    linarith
  have htan_rat :
      (((r : ℚ) + (k : ℚ)) / ((M : ℚ) + (k : ℚ))) - ((r : ℚ) / (M : ℚ)) =
        ((k : ℚ) * ((M : ℚ) - (r : ℚ))) / (((M : ℚ) + (k : ℚ)) * (M : ℚ)) := by
    have hM_nz : (M : ℚ) ≠ 0 := ne_of_gt hM_q_pos
    have hMk_nz : (M : ℚ) + (k : ℚ) ≠ 0 := ne_of_gt hMk_q_pos
    field_simp [hM_nz, hMk_nz]
    ring
  have h2M_mod12 : (2 * M) % 12 = 2 * (M % 6) := by
    have hd := Nat.div_add_mod M 6
    have hlt : M % 6 < 6 := Nat.mod_lt M (by norm_num)
    have hform : 2 * M = 2 * (M % 6) + 12 * (M / 6) := by linarith
    rw [hform, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by linarith)]
  have hb_eq : M + r = (M - r) + 2 * r := by linarith
  have hM_eq : M = (M - r) + r := hsub.symm
  set u := M % 6
  set v := r % 6
  have hu_lt : u < 6 := Nat.mod_lt M (by norm_num)
  have hv_lt : v < 6 := Nat.mod_lt r (by norm_num)
  have hr2 : r % 2 = v % 2 := by
    have hd := Nat.div_add_mod r 6
    have : r = v + 2 * (3 * (r / 6)) := by dsimp [v]; linarith
    rw [this, Nat.add_mul_mod_self_left]
  have hr3 : r % 3 = v % 3 := by
    have hd := Nat.div_add_mod r 6
    have : r = v + 3 * (2 * (r / 6)) := by dsimp [v]; linarith
    rw [this, Nat.add_mul_mod_self_left]
  have hM_mod2 : M % 2 = (1 + v) % 2 := by
    conv_lhs => rw [hM_eq, Nat.add_mod, hodd, hr2]
    conv_rhs => rw [Nat.add_mod]
  have hM_mod3 : M % 3 = ((M - r) % 3 + v % 3) % 3 := by
    conv_lhs => rw [hM_eq, Nat.add_mod, hr3]
  have hU_mod3 : (M + r) % 3 = ((M - r) % 3 + (2 % 3 * (v % 3)) % 3) % 3 := by
    conv_lhs => rw [hb_eq, Nat.add_mod, Nat.mul_mod, hr3]
  have hu_mod2 : M % 2 = u % 2 := by
    have hd := Nat.div_add_mod M 6
    have : M = u + 2 * (3 * (M / 6)) := by dsimp [u]; linarith
    rw [this, Nat.add_mul_mod_self_left]
  have hu_mod3 : M % 3 = u % 3 := by
    have hd := Nat.div_add_mod M 6
    have : M = u + 3 * (2 * (M / 6)) := by dsimp [u]; linarith
    rw [this, Nat.add_mul_mod_self_left]
  have ha3_cases : (M - r) % 3 = 1 ∨ (M - r) % 3 = 2 := by
    have hlt : (M - r) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rcases eq_or_lt_of_le (Nat.zero_le ((M - r) % 3)) with h0 | hp1
    · exact False.elim (h3L h0.symm)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp1) with h1 | hp2
      · exact Or.inl h1.symm
      · exact Or.inr (by linarith)
  have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by
    rcases eq_or_lt_of_le (Nat.zero_le v) with h0 | g0
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g0) with h1 | g1
      · exact Or.inr (Or.inl h1.symm)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g1) with h2 | g2
        · exact Or.inr (Or.inr (Or.inl h2.symm))
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g2) with h3 | g3
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3.symm)))
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g3) with h4 | g4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4.symm))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))
  refine ⟨htan_nat, htan_rat, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hu0 : u = 0 := by rw [h2M_mod12] at h0; linarith
    rw [hu0] at hu_mod2 hu_mod3
    rcases hv_cases with hv0 | hv1 | hv2 | hv3 | hv4 | hv5
    · exfalso; rw [hv0, hu_mod2] at hM_mod2; norm_num at hM_mod2
    · exact Or.inl hv1
    · exfalso; rw [hv2, hu_mod2] at hM_mod2; norm_num at hM_mod2
    · exfalso
      rcases ha3_cases with ha1 | ha2
      · rw [hv3, hu_mod3, ha1] at hM_mod3; norm_num at hM_mod3
      · rw [hv3, hu_mod3, ha2] at hM_mod3; norm_num at hM_mod3
    · exfalso; rw [hv4, hu_mod2] at hM_mod2; norm_num at hM_mod2
    · exact Or.inr hv5
  · intro h2_10
    have hu15 : u = 1 ∨ u = 5 := by
      rw [h2M_mod12] at h2_10
      rcases h2_10 with h2 | h10
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hM2_1 : M % 2 = 1 := by rcases hu15 with hu1 | hu5 <;> rw [hu_mod2] <;> [rw [hu1]; rw [hu5]]
    have hM3_nz : M % 3 ≠ 0 := by rcases hu15 with hu1 | hu5 <;> rw [hu_mod3] <;> [rw [hu1]; rw [hu5]] <;> norm_num
    rcases hv_cases with hv0 | hv1 | hv2 | hv3 | hv4 | hv5
    · exact hv0
    · exfalso; rw [hv1, hM2_1] at hM_mod2; norm_num at hM_mod2
    · exfalso
      rcases ha3_cases with ha1 | ha2
      · apply hM3_nz; rw [hM_mod3, ha1, hv2]
      · apply h3U; rw [hU_mod3, ha2, hv2]
    · exfalso; rw [hv3, hM2_1] at hM_mod2; norm_num at hM_mod2
    · exfalso
      rcases ha3_cases with ha1 | ha2
      · apply h3U; rw [hU_mod3, ha1, hv4]
      · apply hM3_nz; rw [hM_mod3, ha2, hv4]
    · exfalso; rw [hv5, hM2_1] at hM_mod2; norm_num at hM_mod2
  · intro h4_8
    have hu24 : u = 2 ∨ u = 4 := by
      rw [h2M_mod12] at h4_8
      rcases h4_8 with h4 | h8
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hM2_0 : M % 2 = 0 := by rcases hu24 with hu2 | hu4 <;> rw [hu_mod2] <;> [rw [hu2]; rw [hu4]]
    have hM3_nz : M % 3 ≠ 0 := by rcases hu24 with hu2 | hu4 <;> rw [hu_mod3] <;> [rw [hu2]; rw [hu4]] <;> norm_num
    rcases hv_cases with hv0 | hv1 | hv2 | hv3 | hv4 | hv5
    · exfalso; rw [hv0, hM2_0] at hM_mod2; norm_num at hM_mod2
    · exfalso
      rcases ha3_cases with ha1 | ha2
      · apply h3U; rw [hU_mod3, ha1, hv1]
      · apply hM3_nz; rw [hM_mod3, ha2, hv1]
    · exfalso; rw [hv2, hM2_0] at hM_mod2; norm_num at hM_mod2
    · exact hv3
    · exfalso; rw [hv4, hM2_0] at hM_mod2; norm_num at hM_mod2
    · exfalso
      rcases ha3_cases with ha1 | ha2
      · apply hM3_nz; rw [hM_mod3, ha1, hv5]
      · apply h3U; rw [hU_mod3, ha2, hv5]
  · intro h6
    have hu3 : u = 3 := by rw [h2M_mod12] at h6; linarith
    rw [hu3] at hu_mod2 hu_mod3
    rcases hv_cases with hv0 | hv1 | hv2 | hv3 | hv4 | hv5
    · exfalso
      rcases ha3_cases with ha1 | ha2
      · rw [hv0, hu_mod3, ha1] at hM_mod3; norm_num at hM_mod3
      · rw [hv0, hu_mod3, ha2] at hM_mod3; norm_num at hM_mod3
    · exfalso; rw [hv1, hu_mod2] at hM_mod2; norm_num at hM_mod2
    · exact Or.inl hv2
    · exfalso; rw [hv3, hu_mod2] at hM_mod2; norm_num at hM_mod2
    · exact Or.inr hv4
    · exfalso; rw [hv5, hu_mod2] at hM_mod2; norm_num at hM_mod2

end
end ExactFlickerTheorem.Goldbach.CayleyTrianglesPyelotomy
