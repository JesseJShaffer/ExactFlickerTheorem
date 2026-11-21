module

public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation

@[expose] public section

open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau

/-! ## 1. Lighthouse Wave-Block Definitions & Multipole Tail Envelope -/

/-- Unscreened Lighthouse wave block at period `A` and wave index `j`. -/
noncomputable def rawLighthouseWaveBlock (A j : ℕ) (s : ℂ) : ℂ :=
  ∑ u ∈ lighthouseCoprimeSlots A, ((j * A + u : ℕ) : ℂ) ^ (-s)

/-- Monopole-screened Lighthouse wave block (cancels `O(j^{-σ})` monopole and `O(j^{-(σ+1)})` dipole). -/
noncomputable def screenedWaveBlock (A j : ℕ) (s : ℂ) : ℂ :=
  let center : ℂ := ((j : ℂ) + (1 / 2 : ℂ)) * (A : ℂ)
  ∑ u ∈ lighthouseCoprimeSlots A,
    (((j * A + u : ℕ) : ℂ) ^ (-s) - center ^ (-s))

/-- Anti-symmetric signed-character Lighthouse wave block (`χ(A - u) = -χ(u)` cancels the monopole directly). -/
noncomputable def signedLighthouseWaveBlock (A j : ℕ) (χ : ℕ → ℤ) (s : ℂ) : ℂ :=
  ∑ u ∈ lighthouseCoprimeSlots A, (χ u : ℂ) * ((j * A + u : ℕ) : ℂ) ^ (-s)

/-- Closed telescoping upper envelope `C / ((p_exp - 1) * j₀^(p_exp - 1))` for `p_exp > 1`. -/
noncomputable def multipoleClosedEnvelope (p_exp C : ℝ) (j₀ : ℕ) : ℝ :=
  C / ((p_exp - 1) * ((j₀ : ℝ) ^ (p_exp - 1)))

/-! ## 2. Private Mirror-Pairing & Two-Step Mean-Value Helpers -/

private theorem mem_lighthouseCoprimeSlots_mirror_local {A u : ℕ}
    (hu : u ∈ lighthouseCoprimeSlots A) : (A - u) ∈ lighthouseCoprimeSlots A := by
  obtain ⟨hioo, hcop⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu0, huA⟩ := Finset.mem_Ioo.mp hioo
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt huA, Nat.sub_lt (by linarith) hu0⟩, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  have hsum : (A - u) + u = A := Nat.sub_add_cancel huA.le
  have hgcd : Nat.gcd (A - u) A = Nat.gcd u A := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (A - u) A)
      have hd1 : Nat.gcd (A - u) A ∣ A - u := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (A - u) A ∣ (A - u) + u := by
        rw [hsum]; exact Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right hd1).mp hd2
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right u A)
      have hd1 : Nat.gcd u A ∣ u := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd u A ∣ (A - u) + u := by
        rw [hsum]; exact Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_left hd1).mp hd2
  rw [hgcd, hcop]

private theorem lighthouse_mirror_sum_complex {A : ℕ} (f : ℕ → ℂ) :
    (∑ u ∈ lighthouseCoprimeSlots A, f (A - u)) = ∑ u ∈ lighthouseCoprimeSlots A, f u := by
  refine Finset.sum_bij (fun u _ => A - u) ?_ ?_ ?_ ?_
  · intro u hu; exact mem_lighthouseCoprimeSlots_mirror_local hu
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₁).1).2
    have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₂).1).2
    have s1 : (A - u₁) + u₁ = A := Nat.sub_add_cancel h1.le
    have s2 : (A - u₂) + u₂ = A := Nat.sub_add_cancel h2.le
    linarith
  · intro v hv
    refine ⟨A - v, mem_lighthouseCoprimeSlots_mirror_local hv, ?_⟩
    exact Nat.sub_sub_self (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2.le
  · intro _ _; rfl

private theorem hasDerivAt_ofReal_one_add_cpow (α : ℂ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y : ℝ => (((1 + y : ℝ) : ℂ) ^ α))
      (α * (((1 + x : ℝ) : ℂ) ^ (α - 1))) x := by
  have hslit : ((1 + x : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx))
  have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) + z) (1 : ℂ) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_add (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => z ^ α) (α * ((1 + x : ℝ) : ℂ) ^ (α - 1)) ((1 : ℂ) + (x : ℂ)) := by
    simpa [Complex.ofReal_add, Complex.ofReal_one] using
      (Complex.hasStrictDerivAt_cpow_const (c := α) hslit).hasDerivAt
  have h3 := (h2.comp (x : ℂ) h1).comp_ofReal
  have hfun : (fun y : ℝ => (((1 + y : ℝ) : ℂ) ^ α)) =
      (fun y : ℝ => ((fun z : ℂ => z ^ α) ∘ (fun z : ℂ => (1 : ℂ) + z)) (y : ℂ)) := by
    ext y; simp
  rw [hfun]
  convert h3 using 1
  ring

private theorem hasDerivAt_ofReal_one_sub_cpow (α : ℂ) {x : ℝ} (hx : 0 < 1 - x) :
    HasDerivAt (fun y : ℝ => (((1 - y : ℝ) : ℂ) ^ α))
      (-α * (((1 - x : ℝ) : ℂ) ^ (α - 1))) x := by
  have hslit : ((1 - x : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx))
  have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1 : ℂ) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => z ^ α) (α * ((1 - x : ℝ) : ℂ) ^ (α - 1)) ((1 : ℂ) - (x : ℂ)) := by
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using
      (Complex.hasStrictDerivAt_cpow_const (c := α) hslit).hasDerivAt
  have h3 := (h2.comp (x : ℂ) h1).comp_ofReal
  have hfun : (fun y : ℝ => (((1 - y : ℝ) : ℂ) ^ α)) =
      (fun y : ℝ => ((fun z : ℂ => z ^ α) ∘ (fun z : ℂ => (1 : ℂ) - z)) (y : ℂ)) := by
    ext y; simp
  rw [hfun]
  convert h3 using 1
  ring

private theorem norm_ofReal_cpow_le_on_half_three_halves (α : ℂ) (u : ℝ)
    (hu_lo : (1 / 2 : ℝ) ≤ u) (hu_hi : u ≤ 3 / 2) :
    ‖((u : ℝ) : ℂ) ^ α‖ ≤ max ((1 / 2 : ℝ) ^ α.re) ((3 / 2 : ℝ) ^ α.re) := by
  have hu_pos : 0 < u := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
  by_cases hre : 0 ≤ α.re
  · exact (Real.rpow_le_rpow hu_pos.le hu_hi hre).trans (le_max_right _ _)
  · have hneg : α.re ≤ 0 := le_of_not_ge hre
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hu_lo hneg).trans
      (le_max_left _ _)

/-- Elementary 2-step MVT quadrupole bound: `‖(1 + x)^(-s) + (1 - x)^(-s) - 2‖ ≤ M₂(s) * x^2` on `|x| ≤ 1/2`. -/
private theorem symm_cpow_quadrupole_bound (s : ℂ) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x : ℝ, |x| ≤ 1 / 2 →
      ‖(((1 + x : ℝ) : ℂ) ^ (-s)) + (((1 - x : ℝ) : ℂ) ^ (-s)) - 2‖ ≤ M₂ * x ^ 2 := by
  let B2 : ℝ := max ((1 / 2 : ℝ) ^ ((-s - 2).re)) ((3 / 2 : ℝ) ^ ((-s - 2).re))
  let M₂ : ℝ := 2 * ‖s * (s + 1)‖ * B2
  have hB2_nonneg : 0 ≤ B2 :=
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _).trans (le_max_left _ _)
  have hM₂_nonneg : 0 ≤ M₂ := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hB2_nonneg
  refine ⟨M₂, hM₂_nonneg, fun x hx => ?_⟩
  let g : ℝ → ℂ := fun y => (((1 + y : ℝ) : ℂ) ^ (-s)) + (((1 - y : ℝ) : ℂ) ^ (-s)) - 2
  let g' : ℝ → ℂ := fun y => (-s) * ((((1 + y : ℝ) : ℂ) ^ (-s - 1)) - (((1 - y : ℝ) : ℂ) ^ (-s - 1)))
  let g'' : ℝ → ℂ := fun y =>
    (s * (s + 1)) * ((((1 + y : ℝ) : ℂ) ^ (-s - 2)) + (((1 - y : ℝ) : ℂ) ^ (-s - 2)))
  have hg'_deriv : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivWithinAt g' (g'' y) (Set.Icc (-(1 / 2)) (1 / 2)) y := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := hasDerivAt_ofReal_one_add_cpow (-s - 1) (by linarith)
    have h2 := hasDerivAt_ofReal_one_sub_cpow (-s - 1) (by linarith)
    have hsub := (h1.sub h2).const_mul (-s)
    have hrew :
        (-s) * ((-s - 1) * ((1 + y : ℝ) : ℂ) ^ (-s - 1 - 1) -
          -(-s - 1) * ((1 - y : ℝ) : ℂ) ^ (-s - 1 - 1)) = g'' y := by
      dsimp only [g'']
      have he : (-s - 1 - 1 : ℂ) = -s - 2 := by ring
      rw [he]; ring
    rw [hrew] at hsub
    exact hsub.hasDerivWithinAt
  have hg''_bound : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖g'' y‖ ≤ M₂ := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := norm_ofReal_cpow_le_on_half_three_halves (-s - 2) (1 + y) (by linarith) (by linarith)
    have h2 := norm_ofReal_cpow_le_on_half_three_halves (-s - 2) (1 - y) (by linarith) (by linarith)
    calc ‖g'' y‖ = ‖s * (s + 1)‖ * ‖(((1 + y : ℝ) : ℂ) ^ (-s - 2)) + (((1 - y : ℝ) : ℂ) ^ (-s - 2))‖ :=
          norm_mul _ _
      _ ≤ ‖s * (s + 1)‖ * (‖(((1 + y : ℝ) : ℂ) ^ (-s - 2))‖ + ‖(((1 - y : ℝ) : ℂ) ^ (-s - 2))‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ ‖s * (s + 1)‖ * (B2 + B2) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (norm_nonneg _)
      _ = M₂ := by dsimp only [M₂]; ring
  have hg'_bound : ∀ y ∈ Set.Icc (-|x|) |x|, ‖g' y‖ ≤ M₂ * |x| := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have hy_in : y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have h0_in : (0 : ℝ) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hg'_deriv hg''_bound (convex_Icc (-(1 / 2)) (1 / 2)) h0_in hy_in
    have hg'0 : g' 0 = 0 := by simp [g']
    rw [hg'0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    have habs_y : |y| ≤ |x| := abs_le.mpr ⟨hy1, hy2⟩
    exact hmv.trans (mul_le_mul_of_nonneg_left habs_y hM₂_nonneg)
  have hg_deriv : ∀ y ∈ Set.Icc (-|x|) |x|, HasDerivWithinAt g (g' y) (Set.Icc (-|x|) |x|) y := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := hasDerivAt_ofReal_one_add_cpow (-s) (by linarith)
    have h2 := hasDerivAt_ofReal_one_sub_cpow (-s) (by linarith)
    have hadd := (h1.add h2).sub_const (2 : ℂ)
    have hrew : (-s) * ((1 + y : ℝ) : ℂ) ^ (-s - 1) + -(-s) * ((1 - y : ℝ) : ℂ) ^ (-s - 1) = g' y := by
      dsimp only [g']; ring
    rw [hrew] at hadd
    exact hadd.hasDerivWithinAt
  have hx_in : x ∈ Set.Icc (-|x|) |x| := abs_le.mp (le_refl |x|)
  have h0_in : (0 : ℝ) ∈ Set.Icc (-|x|) |x| := ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
  have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg'_bound (convex_Icc (-|x|) |x|) h0_in hx_in
  have hg0 : g 0 = 0 := by simp [g]; ring
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv2
  calc ‖g x‖ ≤ (M₂ * |x|) * |x| := hmv2
    _ = M₂ * x ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Elementary 1-step MVT dipole bound: `‖(1 + x)^(-s) - (1 - x)^(-s)‖ ≤ M₁(s) * |x|` on `|x| ≤ 1/2`. -/
private theorem antisymm_cpow_dipole_bound (s : ℂ) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ x : ℝ, |x| ≤ 1 / 2 →
      ‖(((1 + x : ℝ) : ℂ) ^ (-s)) - (((1 - x : ℝ) : ℂ) ^ (-s))‖ ≤ M₁ * |x| := by
  let B1 : ℝ := max ((1 / 2 : ℝ) ^ ((-s - 1).re)) ((3 / 2 : ℝ) ^ ((-s - 1).re))
  let M₁ : ℝ := 2 * ‖s‖ * B1
  have hB1_nonneg : 0 ≤ B1 :=
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _).trans (le_max_left _ _)
  have hM₁_nonneg : 0 ≤ M₁ := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hB1_nonneg
  refine ⟨M₁, hM₁_nonneg, fun x hx => ?_⟩
  let h : ℝ → ℂ := fun y => (((1 + y : ℝ) : ℂ) ^ (-s)) - (((1 - y : ℝ) : ℂ) ^ (-s))
  let h' : ℝ → ℂ := fun y => (-s) * ((((1 + y : ℝ) : ℂ) ^ (-s - 1)) + (((1 - y : ℝ) : ℂ) ^ (-s - 1)))
  have hh_deriv : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivWithinAt h (h' y) (Set.Icc (-(1 / 2)) (1 / 2)) y := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := hasDerivAt_ofReal_one_add_cpow (-s) (by linarith)
    have h2 := hasDerivAt_ofReal_one_sub_cpow (-s) (by linarith)
    have hsub := h1.sub h2
    have hrew : (-s) * ((1 + y : ℝ) : ℂ) ^ (-s - 1) - -(-s) * ((1 - y : ℝ) : ℂ) ^ (-s - 1) = h' y := by
      dsimp only [h']; ring
    rw [hrew] at hsub
    exact hsub.hasDerivWithinAt
  have hh'_bound : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖h' y‖ ≤ M₁ := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := norm_ofReal_cpow_le_on_half_three_halves (-s - 1) (1 + y) (by linarith) (by linarith)
    have h2 := norm_ofReal_cpow_le_on_half_three_halves (-s - 1) (1 - y) (by linarith) (by linarith)
    calc ‖h' y‖ = ‖-s‖ * ‖(((1 + y : ℝ) : ℂ) ^ (-s - 1)) + (((1 - y : ℝ) : ℂ) ^ (-s - 1))‖ :=
          norm_mul _ _
      _ = ‖s‖ * ‖(((1 + y : ℝ) : ℂ) ^ (-s - 1)) + (((1 - y : ℝ) : ℂ) ^ (-s - 1))‖ := by rw [norm_neg]
      _ ≤ ‖s‖ * (B1 + B1) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
      _ = M₁ := by dsimp only [M₁]; ring
  have hx_in : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := abs_le.mp hx
  have h0_in : (0 : ℝ) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hh_deriv hh'_bound (convex_Icc (-(1 / 2)) (1 / 2)) h0_in hx_in
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
  exact hmv

private theorem center_cpow_norm_le {A j : ℕ} (hA : 1 ≤ A) (hj : 1 ≤ j) (s : ℂ) :
    ‖((((j : ℝ) + 1 / 2) * (A : ℝ) : ℝ) : ℂ) ^ (-s)‖ ≤
      max ((A : ℝ) ^ (-s.re)) ((2 * (A : ℝ)) ^ (-s.re)) * (j : ℝ) ^ (-s.re) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by linarith : 0 < A)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by linarith : 0 < j)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hc_pos : (0 : ℝ) < ((j : ℝ) + 1 / 2) * (A : ℝ) := by positivity
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hc_pos, Complex.neg_re]
  have hlo : (j : ℝ) * (A : ℝ) ≤ ((j : ℝ) + 1 / 2) * (A : ℝ) := by nlinarith
  have hhi : ((j : ℝ) + 1 / 2) * (A : ℝ) ≤ (j : ℝ) * (2 * (A : ℝ)) := by nlinarith
  by_cases hre : 0 ≤ -s.re
  · calc (((j : ℝ) + 1 / 2) * (A : ℝ)) ^ (-s.re)
        ≤ ((j : ℝ) * (2 * (A : ℝ))) ^ (-s.re) := Real.rpow_le_rpow hc_pos.le hhi hre
      _ = (2 * (A : ℝ)) ^ (-s.re) * (j : ℝ) ^ (-s.re) := by
            rw [Real.mul_rpow hj_pos.le (by positivity), mul_comm]
      _ ≤ max ((A : ℝ) ^ (-s.re)) ((2 * (A : ℝ)) ^ (-s.re)) * (j : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hj_pos.le _)
  · have hneg : -s.re ≤ 0 := le_of_not_ge hre
    calc (((j : ℝ) + 1 / 2) * (A : ℝ)) ^ (-s.re)
        ≤ ((j : ℝ) * (A : ℝ)) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hj_pos hA_pos) hlo hneg
      _ = (A : ℝ) ^ (-s.re) * (j : ℝ) ^ (-s.re) := by
            rw [Real.mul_rpow hj_pos.le hA_pos.le, mul_comm]
      _ ≤ max ((A : ℝ) ^ (-s.re)) ((2 * (A : ℝ)) ^ (-s.re)) * (j : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hj_pos.le _)

/-! ## 3. Exported Theorems (`#121`) -/

/-- **Mirror-Pair Exact Complex Dipole Cancellation (`ZetaLighthouseDipoleCancellation`):** -/
theorem lighthouse_mirror_dipole_sum_zero {A j : ℕ} (hA : 3 ≤ A) :
    let center : ℂ := ((j : ℂ) + (1 / 2 : ℂ)) * (A : ℂ)
    (∑ u ∈ lighthouseCoprimeSlots A, (((j * A + u : ℕ) : ℂ) - center)) = 0 := by
  dsimp only
  have hint := (lighthouse_pure_int_odd_and_antisymmetric_moment_cancellation
    hA 0 (fun _ => 0) (fun _ _ => by simp)).1
  have hcast :
      (∑ u ∈ lighthouseCoprimeSlots A, (((j * A + u : ℕ) : ℂ) - ((j : ℂ) + 1 / 2) * (A : ℂ))) =
        (1 / 2 : ℂ) * ((∑ u ∈ lighthouseCoprimeSlots A, lighthouseCenteredDipoleZ A u : ℤ) : ℂ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold lighthouseCenteredDipoleZ
    push_cast
    ring
  rw [hcast]
  have hz : (∑ u ∈ lighthouseCoprimeSlots A, lighthouseCenteredDipoleZ A u) = 0 := by
    simpa [pow_one] using hint
  rw [hz, Int.cast_zero, mul_zero]

/-- **Quadrupole Pairwise Norm Bound `O(j^{-(Re(s) + 2)})` Linked to `#119`'s `lighthouseDipoleSqSumZ A`:** -/
theorem screenedWaveBlock_quadrupole_decay {A : ℕ} (hA : 3 ≤ A) {s : ℂ} (_hs : -1 < s.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
      ‖screenedWaveBlock A j s‖ ≤
        C * ((lighthouseDipoleSqSumZ A : ℝ) + 1) * (j : ℝ) ^ (-(s.re + 2)) := by
  obtain ⟨M₂, hM₂_nonneg, hM₂⟩ := symm_cpow_quadrupole_bound s
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by linarith : 0 < A)
  let K_c : ℝ := max ((A : ℝ) ^ (-s.re)) ((2 * (A : ℝ)) ^ (-s.re))
  have hKc_nonneg : 0 ≤ K_c :=
    (Real.rpow_nonneg hA_pos.le _).trans (le_max_left _ _)
  let C : ℝ := K_c * M₂ / (8 * (A : ℝ) ^ 2)
  have hC_nonneg : 0 ≤ C := div_nonneg (mul_nonneg hKc_nonneg hM₂_nonneg) (by positivity)
  refine ⟨C, hC_nonneg, fun j hj => ?_⟩
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by linarith : 0 < j)
  let centerR : ℝ := ((j : ℝ) + 1 / 2) * (A : ℝ)
  have hcenterR_pos : 0 < centerR := by positivity
  have hcenterC : ((j : ℂ) + (1 / 2 : ℂ)) * (A : ℂ) = (centerR : ℂ) := by
    dsimp only [centerR]; push_cast; ring
  have hpair :
      (2 : ℂ) * screenedWaveBlock A j s =
        ∑ u ∈ lighthouseCoprimeSlots A,
          ((centerR : ℂ) ^ (-s)) *
            ((((1 + ((2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)) : ℝ) : ℂ) ^ (-s)) +
             (((1 - ((2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)) : ℝ) : ℂ) ^ (-s)) - 2) := by
    have h2 :
        (2 : ℂ) * screenedWaveBlock A j s =
          screenedWaveBlock A j s +
            ∑ u ∈ lighthouseCoprimeSlots A,
              (((j * A + (A - u) : ℕ) : ℂ) ^ (-s) - (centerR : ℂ) ^ (-s)) := by
      unfold screenedWaveBlock
      rw [hcenterC, lighthouse_mirror_sum_complex (fun u => ((j * A + u : ℕ) : ℂ) ^ (-s) - (centerR : ℂ) ^ (-s))]
      ring
    rw [h2]
    unfold screenedWaveBlock
    rw [hcenterC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1
    have huA : u ≤ A := hu_ioo.2.le
    let x : ℝ := (2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)
    have hleft_eq : ((j * A + u : ℕ) : ℝ) = centerR * (1 + x) := by
      dsimp only [x, centerR]; push_cast; field_simp [hcenterR_pos.ne']; ring
    have hright_eq : ((j * A + (A - u) : ℕ) : ℝ) = centerR * (1 - x) := by
      dsimp only [x, centerR]; push_cast [Nat.cast_sub huA]; field_simp [hcenterR_pos.ne']; ring
    have hcp1 : ((j * A + u : ℕ) : ℂ) ^ (-s) = (centerR : ℂ) ^ (-s) * (((1 + x : ℝ) : ℂ) ^ (-s)) := by
      rw [← Complex.ofReal_natCast, hleft_eq, Complex.ofReal_mul,
        Complex.ofReal_mul_cpow hcenterR_pos.le]
    have hcp2 : ((j * A + (A - u) : ℕ) : ℂ) ^ (-s) = (centerR : ℂ) ^ (-s) * (((1 - x : ℝ) : ℂ) ^ (-s)) := by
      rw [← Complex.ofReal_natCast, hright_eq, Complex.ofReal_mul,
        Complex.ofReal_mul_cpow hcenterR_pos.le]
    rw [hcp1, hcp2]
    ring
  have hnorm2 :
      2 * ‖screenedWaveBlock A j s‖ ≤
        ‖(centerR : ℂ) ^ (-s)‖ * (M₂ / (4 * (A : ℝ) ^ 2 * (j : ℝ) ^ 2)) *
          (lighthouseDipoleSqSumZ A : ℝ) := by
    have h2n : 2 * ‖screenedWaveBlock A j s‖ = ‖(2 : ℂ) * screenedWaveBlock A j s‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    rw [h2n, hpair]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ u ∈ lighthouseCoprimeSlots A,
          ‖(centerR : ℂ) ^ (-s) *
            ((((1 + (2 * (u : ℝ) - (A : ℝ)) / (2 * centerR) : ℝ) : ℂ) ^ (-s)) +
             (((1 - (2 * (u : ℝ) - (A : ℝ)) / (2 * centerR) : ℝ) : ℂ) ^ (-s)) - 2)‖
        ≤ ∑ u ∈ lighthouseCoprimeSlots A,
            ‖(centerR : ℂ) ^ (-s)‖ *
              (M₂ * ((2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)) ^ 2) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hu_ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1
          have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_ioo.1
          have huA : (u : ℝ) < (A : ℝ) := by exact_mod_cast hu_ioo.2
          have habs_le : |(2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * centerR)]
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            have habs_num : |2 * (u : ℝ) - (A : ℝ)| ≤ (A : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
            have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            dsimp only [centerR]
            nlinarith
          exact hM₂ _ habs_le
      _ ≤ ∑ u ∈ lighthouseCoprimeSlots A,
            ‖(centerR : ℂ) ^ (-s)‖ * (M₂ / (4 * (A : ℝ) ^ 2 * (j : ℝ) ^ 2)) *
              (2 * (u : ℝ) - (A : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hden_le : 4 * (A : ℝ) ^ 2 * (j : ℝ) ^ 2 ≤ (2 * centerR) ^ 2 := by
            dsimp only [centerR]; nlinarith
          have hsq_le : ((2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)) ^ 2 ≤
              (2 * (u : ℝ) - (A : ℝ)) ^ 2 / (4 * (A : ℝ) ^ 2 * (j : ℝ) ^ 2) := by
            rw [div_pow]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
          have hmul := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq_le hM₂_nonneg) (norm_nonneg ((centerR : ℂ) ^ (-s)))
          calc ‖(centerR : ℂ) ^ (-s)‖ * (M₂ * ((2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)) ^ 2)
              ≤ ‖(centerR : ℂ) ^ (-s)‖ * (M₂ * ((2 * (u : ℝ) - (A : ℝ)) ^ 2 / (4 * (A : ℝ) ^ 2 * (j : ℝ) ^ 2))) := hmul
            _ = ‖(centerR : ℂ) ^ (-s)‖ * (M₂ / (4 * (A : ℝ) ^ 2 * (j : ℝ) ^ 2)) * (2 * (u : ℝ) - (A : ℝ)) ^ 2 := by ring
      _ = ‖(centerR : ℂ) ^ (-s)‖ * (M₂ / (4 * (A : ℝ) ^ 2 * (j : ℝ) ^ 2)) *
            (lighthouseDipoleSqSumZ A : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          unfold lighthouseDipoleSqSumZ lighthouseCenteredDipoleZ
          push_cast
          rfl
  have hdip_nonneg : (0 : ℝ) ≤ (lighthouseDipoleSqSumZ A : ℝ) := by
    unfold lighthouseDipoleSqSumZ
    have hz : (0 : ℤ) ≤ ∑ u ∈ lighthouseCoprimeSlots A, (lighthouseCenteredDipoleZ A u) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact_mod_cast hz
  have hc_le := center_cpow_norm_le (by linarith : 1 ≤ A) hj s
  have hpow_comb : (j : ℝ) ^ (-s.re) / (j : ℝ) ^ 2 = (j : ℝ) ^ (-(s.re + 2)) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast (j : ℝ) 2, ← Real.rpow_neg hj_pos.le,
      ← Real.rpow_add hj_pos]
    congr 1; push_cast; ring
  have hstep1 :
      ‖(centerR : ℂ) ^ (-s)‖ * (M₂ / (4 * (A : ℝ) ^ 2 * (j : ℝ) ^ 2)) *
          (lighthouseDipoleSqSumZ A : ℝ) ≤
        2 * (C * ((lighthouseDipoleSqSumZ A : ℝ) + 1) * (j : ℝ) ^ (-(s.re + 2))) := by
    have h1 := mul_le_mul_of_nonneg_right hc_le
      (div_nonneg hM₂_nonneg (by positivity : (0 : ℝ) ≤ 4 * (A : ℝ) ^ 2 * (j : ℝ) ^ 2))
    have h2 := mul_le_mul_of_nonneg_right h1 hdip_nonneg
    refine h2.trans ?_
    have hrew :
        K_c * (j : ℝ) ^ (-s.re) * (M₂ / (4 * (A : ℝ) ^ 2 * (j : ℝ) ^ 2)) *
            (lighthouseDipoleSqSumZ A : ℝ) =
          2 * (C * (lighthouseDipoleSqSumZ A : ℝ) * (j : ℝ) ^ (-(s.re + 2))) := by
      rw [← hpow_comb]; dsimp only [C]; ring
    rw [hrew]
    have hCpow : 0 ≤ C * (j : ℝ) ^ (-(s.re + 2)) := mul_nonneg hC_nonneg (Real.rpow_nonneg hj_pos.le _)
    nlinarith
  linarith

/-- **Absolute Summability Down to `Re(s) > -1` (`RH-GUARD-02`: Continuation Only, Not Zero Exclusion):** -/
theorem screenedWaveBlock_summable_of_neg_one_lt_re {A : ℕ} (hA : 3 ≤ A) {s : ℂ} (hs : -1 < s.re) :
    Summable (fun j : ℕ => ‖screenedWaveBlock A (j + 1) s‖) := by
  obtain ⟨C, _, hC⟩ := screenedWaveBlock_quadrupole_decay hA hs
  have hp1 : 1 < s.re + 2 := by linarith
  have hps : Summable (fun j : ℕ => ((j : ℝ) ^ (s.re + 2))⁻¹) := Real.summable_nat_rpow_inv.mpr hp1
  have hshift : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ (s.re + 2))⁻¹) :=
    (summable_nat_add_iff 1).mpr hps
  have hmajor : Summable (fun j : ℕ =>
      (C * ((lighthouseDipoleSqSumZ A : ℝ) + 1)) * (((j + 1 : ℕ) : ℝ) ^ (s.re + 2))⁻¹) :=
    hshift.mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hmajor
  have h1 := hC (j + 1) (Nat.succ_pos j)
  have hjpos : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.rpow_neg hjpos] at h1
  exact h1

/-- **Anti-Symmetric Character Monopole Cancellation (`Re(s) > 0` Absolute Summability):** -/
theorem signedLighthouseWaveBlock_summable_of_pos_re
    {A : ℕ} (hA : 3 ≤ A) {χ : ℕ → ℤ}
    (h_anti : ∀ u ∈ lighthouseCoprimeSlots A, χ (A - u) = -χ u)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun j : ℕ => ‖signedLighthouseWaveBlock A (j + 1) χ s‖) := by
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := antisymm_cpow_dipole_bound s
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by linarith : 0 < A)
  let K_c : ℝ := max ((A : ℝ) ^ (-s.re)) ((2 * (A : ℝ)) ^ (-s.re))
  let W_chi : ℝ := ∑ u ∈ lighthouseCoprimeSlots A, |(χ u : ℝ)|
  have hW_nonneg : 0 ≤ W_chi := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C : ℝ := K_c * M₁ * W_chi / 4
  have hps : Summable (fun j : ℕ => ((j : ℝ) ^ (s.re + 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hmajor : Summable (fun j : ℕ => C * (((j + 1 : ℕ) : ℝ) ^ (s.re + 1))⁻¹) :=
    ((summable_nat_add_iff 1).mpr hps).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hmajor
  set m : ℕ := j + 1
  have hm1 : 1 ≤ m := Nat.succ_pos j
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let centerR : ℝ := ((m : ℝ) + 1 / 2) * (A : ℝ)
  have hcenterR_pos : 0 < centerR := by positivity
  have hpair :
      (2 : ℂ) * signedLighthouseWaveBlock A m χ s =
        ∑ u ∈ lighthouseCoprimeSlots A,
          (χ u : ℂ) * ((centerR : ℂ) ^ (-s)) *
            ((((1 + ((2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)) : ℝ) : ℂ) ^ (-s)) -
             (((1 - ((2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)) : ℝ) : ℂ) ^ (-s))) := by
    have h2 :
        (2 : ℂ) * signedLighthouseWaveBlock A m χ s =
          signedLighthouseWaveBlock A m χ s +
            ∑ u ∈ lighthouseCoprimeSlots A, (χ (A - u) : ℂ) * ((m * A + (A - u) : ℕ) : ℂ) ^ (-s) := by
      unfold signedLighthouseWaveBlock
      rw [lighthouse_mirror_sum_complex (fun u => (χ u : ℂ) * ((m * A + u : ℕ) : ℂ) ^ (-s))]
      ring
    rw [h2]
    unfold signedLighthouseWaveBlock
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1
    have huA : u ≤ A := hu_ioo.2.le
    let x : ℝ := (2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)
    have hleft_eq : ((m * A + u : ℕ) : ℝ) = centerR * (1 + x) := by
      dsimp only [x, centerR]; push_cast; field_simp [hcenterR_pos.ne']; ring
    have hright_eq : ((m * A + (A - u) : ℕ) : ℝ) = centerR * (1 - x) := by
      dsimp only [x, centerR]; push_cast [Nat.cast_sub huA]; field_simp [hcenterR_pos.ne']; ring
    have hcp1 : ((m * A + u : ℕ) : ℂ) ^ (-s) = (centerR : ℂ) ^ (-s) * (((1 + x : ℝ) : ℂ) ^ (-s)) := by
      rw [← Complex.ofReal_natCast, hleft_eq, Complex.ofReal_mul,
        Complex.ofReal_mul_cpow hcenterR_pos.le]
    have hcp2 : ((m * A + (A - u) : ℕ) : ℂ) ^ (-s) = (centerR : ℂ) ^ (-s) * (((1 - x : ℝ) : ℂ) ^ (-s)) := by
      rw [← Complex.ofReal_natCast, hright_eq, Complex.ofReal_mul,
        Complex.ofReal_mul_cpow hcenterR_pos.le]
    rw [h_anti u hu, Int.cast_neg, hcp1, hcp2]
    ring
  have h2n : 2 * ‖signedLighthouseWaveBlock A m χ s‖ = ‖(2 : ℂ) * signedLighthouseWaveBlock A m χ s‖ := by
    rw [norm_mul, Complex.norm_ofNat]
  have hbound2 :
      2 * ‖signedLighthouseWaveBlock A m χ s‖ ≤
        ‖(centerR : ℂ) ^ (-s)‖ * (M₁ / (2 * (m : ℝ))) * W_chi := by
    rw [h2n, hpair]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ u ∈ lighthouseCoprimeSlots A,
          ‖(χ u : ℂ) * (centerR : ℂ) ^ (-s) *
            ((((1 + (2 * (u : ℝ) - (A : ℝ)) / (2 * centerR) : ℝ) : ℂ) ^ (-s)) -
             (((1 - (2 * (u : ℝ) - (A : ℝ)) / (2 * centerR) : ℝ) : ℂ) ^ (-s)))‖
        ≤ ∑ u ∈ lighthouseCoprimeSlots A,
            |(χ u : ℝ)| * ‖(centerR : ℂ) ^ (-s)‖ * (M₁ / (2 * (m : ℝ))) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [norm_mul, norm_mul, Complex.norm_intCast]
          have hchi_nn : 0 ≤ |(χ u : ℝ)| * ‖(centerR : ℂ) ^ (-s)‖ :=
            mul_nonneg (abs_nonneg _) (norm_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ hchi_nn
          have hu_ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1
          have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_ioo.1
          have huA : (u : ℝ) < (A : ℝ) := by exact_mod_cast hu_ioo.2
          have habs_num : |2 * (u : ℝ) - (A : ℝ)| ≤ (A : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
          have habs_x : |(2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)| ≤ 1 / (2 * (m : ℝ)) := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * centerR)]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            dsimp only [centerR]; nlinarith
          have habs_half : |(2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)| ≤ 1 / 2 := by
            refine habs_x.trans ?_
            have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            linarith
          exact (hM₁ _ habs_half).trans (by
            calc M₁ * |(2 * (u : ℝ) - (A : ℝ)) / (2 * centerR)|
                ≤ M₁ * (1 / (2 * (m : ℝ))) := mul_le_mul_of_nonneg_left habs_x hM₁_nonneg
              _ = M₁ / (2 * (m : ℝ)) := by ring)
      _ = ‖(centerR : ℂ) ^ (-s)‖ * (M₁ / (2 * (m : ℝ))) * W_chi := by
          dsimp only [W_chi]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
  have hc_le : ‖(centerR : ℂ) ^ (-s)‖ ≤ K_c * (m : ℝ) ^ (-s.re) :=
    center_cpow_norm_le (by linarith : 1 ≤ A) hm1 s
  have hpow_comb : (m : ℝ) ^ (-s.re) / (m : ℝ) = ((m : ℝ) ^ (s.re + 1))⁻¹ := by
    calc (m : ℝ) ^ (-s.re) / (m : ℝ)
        = (m : ℝ) ^ (-s.re) * (m : ℝ) ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ = (m : ℝ) ^ (-(s.re + 1)) := by rw [← Real.rpow_add hm_pos]; congr 1; ring
      _ = ((m : ℝ) ^ (s.re + 1))⁻¹ := Real.rpow_neg hm_pos.le (s.re + 1)
  have hstep :
      ‖(centerR : ℂ) ^ (-s)‖ * (M₁ / (2 * (m : ℝ))) * W_chi ≤
        K_c * (m : ℝ) ^ (-s.re) * (M₁ / (2 * (m : ℝ))) * W_chi :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc_le (div_nonneg hM₁_nonneg (by positivity))) hW_nonneg
  have hrew : K_c * (m : ℝ) ^ (-s.re) * (M₁ / (2 * (m : ℝ))) * W_chi =
      2 * (C * ((m : ℝ) ^ (s.re + 1))⁻¹) := by
    rw [← hpow_comb]; dsimp only [C]; ring
  rw [hrew] at hstep
  linarith

/-- **Multipole Real-Power Tail Telescoping Bound (`Step30` Analytic Continuation Envelope):** -/
theorem multipole_tail_telescoping_bound {p_exp C : ℝ} {j₀ N : ℕ}
    (hp : 1 < p_exp) (hC : 0 ≤ C) (hj₀ : 1 ≤ j₀) :
    (∑ j ∈ Finset.Icc j₀ (j₀ + N), C * (j : ℝ) ^ (-p_exp)) ≤
      C * (j₀ : ℝ) ^ (-p_exp) + multipoleClosedEnvelope p_exp C j₀ := by
  have hp1_pos : 0 < p_exp - 1 := by linarith
  let f : ℝ → ℝ := fun t => -(t ^ (1 - p_exp)) / (p_exp - 1)
  have hstep : ∀ k : ℕ, 1 ≤ k → ((k + 1 : ℕ) : ℝ) ^ (-p_exp) ≤ f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.div_const ?_ _
      refine ContinuousOn.neg ?_
      exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by linarith [ht.1]))
    have hdiff : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt f (t ^ (-p_exp)) t := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hd := (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := 1 - p_exp)).neg.div_const (p_exp - 1)
      have he : (1 - p_exp - 1 : ℝ) = -p_exp := by ring
      have hcoef : -((1 - p_exp) * t ^ (1 - p_exp - 1)) / (p_exp - 1) = t ^ (-p_exp) := by
        rw [he]; field_simp [hp1_pos.ne']; ring
      exact hcoef ▸ hd
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-p_exp)) hlt hcont hdiff
    have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hc_eq
    rw [← hc_eq]
    have hc_pos : 0 < c := by linarith [hc_mem.1]
    exact Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
  have htail :
      (∑ j ∈ Finset.Icc j₀ (j₀ + N), (j : ℝ) ^ (-p_exp)) ≤
        (j₀ : ℝ) ^ (-p_exp) + (f ((j₀ + N : ℕ) : ℝ) - f (j₀ : ℝ)) := by
    induction N with
    | zero => simp
    | succ m ih =>
      have hle : j₀ ≤ j₀ + m + 1 := by linarith
      have heq : j₀ + (m + 1) = j₀ + m + 1 := by ring
      rw [heq, Finset.sum_Icc_succ_top hle]
      have hs := hstep (j₀ + m) (by linarith)
      linarith
  have hf_neg : f ((j₀ + N : ℕ) : ℝ) ≤ 0 := by
    dsimp only [f]
    have hpos : (0 : ℝ) ≤ ((j₀ + N : ℕ) : ℝ) ^ (1 - p_exp) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos) hp1_pos.le
  have hj₀_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast hj₀
  have hneg_fj0 : -f (j₀ : ℝ) = 1 / ((p_exp - 1) * (j₀ : ℝ) ^ (p_exp - 1)) := by
    dsimp only [f]
    have hpow : (j₀ : ℝ) ^ (1 - p_exp) = ((j₀ : ℝ) ^ (p_exp - 1))⁻¹ := by
      rw [← Real.rpow_neg hj₀_pos.le]; congr 1; ring
    rw [neg_div, neg_neg, hpow, inv_eq_one_div, div_div, mul_comm]
  have htail2 :
      (∑ j ∈ Finset.Icc j₀ (j₀ + N), (j : ℝ) ^ (-p_exp)) ≤
        (j₀ : ℝ) ^ (-p_exp) + 1 / ((p_exp - 1) * (j₀ : ℝ) ^ (p_exp - 1)) := by
    linarith
  rw [← Finset.mul_sum]
  calc C * ∑ j ∈ Finset.Icc j₀ (j₀ + N), (j : ℝ) ^ (-p_exp)
      ≤ C * ((j₀ : ℝ) ^ (-p_exp) + 1 / ((p_exp - 1) * (j₀ : ℝ) ^ (p_exp - 1))) :=
        mul_le_mul_of_nonneg_left htail2 hC
    _ = C * (j₀ : ℝ) ^ (-p_exp) + multipoleClosedEnvelope p_exp C j₀ := by
        unfold multipoleClosedEnvelope; ring

end

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
