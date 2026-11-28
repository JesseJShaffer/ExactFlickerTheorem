module

public import RiemannHypothesis.Research.UnitDiskRoucheAndConjugateRootsPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HerglotzAndLaguerreIBPPrelims

open Complex Real Polynomial Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaHurwitzJensenRHAndGRHBridge PolarDerivAndSzegoEngine
open HigherDegJensenHyperbolicityBridge
open UnitDiskRoucheAndConjugateRootsPrelims

@[expose] public section

/-!
# Herglotz Critical-Point Partial Fraction IFF & Exact Deficit Preliminaries (`GRH59a`)

Provides the exact algebraic and real-analytic foundation for the Herglotz critical-point criterion:
1. `herglotz_partial_fraction_identity`: exact Lagrange-interpolation partial fraction decomposition
   `F(z)/P(z) = α z + β + ∑ i, h_i / (z - r_i)` for `P` with `k` distinct real roots `r_i` and
   `deg F ≤ k + 1`.
2. `herglotz_uhp_im_identity_and_iff`: exact upper-half-plane imaginary-part identity and
   `(∀ i, h_i ≤ 0) ↔ (∀ z, 0 < z.im → 0 < Im(F(z)/P(z)))` (hence `IsHyperbolicRealPoly F`).
3. `herglotz_interval_iff`: necessary and sufficient interval condition on `c` for
   `IsHyperbolicRealPoly (B + C c)` when `B' = (k + 1) P`.
4. `herglotz_nonreal_deficit_eq`: exact nonreal root deficit `b(F) = 2 * #{i : h_i > 0}` when
   `F(r_i) ≠ 0` for all `i`.
-/

lemma prod_X_sub_eq_of_roots {k : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = k)
    {r : Fin k → ℝ} (hr_inj : Function.Injective r) (hr_eval : ∀ i, P.eval (r i) = 0) :
    P = Polynomial.C P.leadingCoeff * ∏ i : Fin k, (Polynomial.X - Polynomial.C (r i)) := by
  have hdvd : ∀ s : Finset (Fin k), (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) ∣ P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      obtain ⟨Q, hQ⟩ := ih
      have ha0 : P.eval (r a) = 0 := hr_eval a
      rw [hQ, Polynomial.eval_mul] at ha0
      have hprod_ne : (∏ i ∈ t, (Polynomial.X - Polynomial.C (r i))).eval (r a) ≠ 0 := by
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        intro j hj h0
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
        exact ha ((hr_inj h0) ▸ hj)
      have hQa : Q.eval (r a) = 0 := (mul_eq_zero.mp ha0).resolve_left hprod_ne
      obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
      refine ⟨R, ?_⟩
      rw [Finset.prod_insert ha, hQ, hR]; ring
  obtain ⟨Q, hQ⟩ := hdvd Finset.univ
  have hmon : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hdeg_prod : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  by_cases hP0 : P = 0
  · subst hP0; simp at hQ ⊢
  · have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hQ, h0, mul_zero])
    have hdeg_add : P.natDegree = k + Q.natDegree := by
      rw [hQ, hmon.natDegree_mul' hQ0, hdeg_prod]
    have hQ_deg0 : Q.natDegree = 0 := by linarith
    have hQ_c : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0
    have hlc : P.leadingCoeff = Q.coeff 0 := by
      have h1 : P.leadingCoeff = (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).leadingCoeff * Q.leadingCoeff := by
        rw [hQ, Polynomial.leadingCoeff_mul' (by
          rw [hmon.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ0)]
      rw [hmon.leadingCoeff, one_mul, hQ_c, Polynomial.leadingCoeff_C] at h1
      exact h1
    nth_rw 1 [hQ, hQ_c]
    rw [← hlc]; ring

lemma deriv_eval_prod_factor {k : ℕ} {P : ℝ[X]} (hP0 : P ≠ 0) {r : Fin k → ℝ}
    (hr_inj : Function.Injective r)
    (hfac : P = Polynomial.C P.leadingCoeff * ∏ i : Fin k, (Polynomial.X - Polynomial.C (r i)))
    (i : Fin k) :
    P.derivative.eval (r i) =
      P.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (r i - r j) ∧
    P.derivative.eval (r i) ≠ 0 := by
  let L : ℝ[X] := Polynomial.C P.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j))
  have hP_eq : P = (Polynomial.X - Polynomial.C (r i)) * L := by
    nth_rw 1 [hfac]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (r j)) (Finset.mem_univ i)]
    dsimp only [L]; ring
  have hderiv : P.derivative = L + (Polynomial.X - Polynomial.C (r i)) * L.derivative := by
    rw [hP_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hev : P.derivative.eval (r i) = L.eval (r i) := by
    rw [hderiv, Polynomial.eval_add]
    nth_rw 2 [Polynomial.eval_mul]
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  have hL_ev : L.eval (r i) = P.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    dsimp only [L]; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1; refine Finset.prod_congr rfl fun j _ => by simp
  have hne : P.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (r i - r j) ≠ 0 := by
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    exact sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (hr_inj heq).symm
  exact ⟨hev.trans hL_ev, (hev.trans hL_ev) ▸ hne⟩

/-- **Herglotz Partial-Fraction Expansion:** For `P : ℝ[X]` (`1 ≤ k = P.natDegree`) with
    distinct real roots `r : Fin k → ℝ`, and `F : ℝ[X]` with `F.natDegree ≤ k + 1`,
    setting `α = F.coeff (k + 1) / P.leadingCoeff`,
    `β = (F.coeff k - α * P.coeff (k - 1)) / P.leadingCoeff`, and `h i = F(r_i) / P'(r_i)`:
    1. `F = (C α * X + C β) * P + ∑ i, C (h i * P.leadingCoeff) * ∏ j ≠ i, (X - C (r j))`;
    2. For all `z : ℂ` with `aeval z P ≠ 0`:
       `aeval z F / aeval z P = α * z + β + ∑ i, (h i : ℂ) / (z - (r i : ℂ))`. -/
theorem herglotz_partial_fraction_identity {k : ℕ} (hk : 1 ≤ k) {P F : ℝ[X]}
    (hP_deg : P.natDegree = k) (hF_deg : F.natDegree ≤ k + 1)
    {r : Fin k → ℝ} (hr_inj : Function.Injective r) (hr_eval : ∀ i, P.eval (r i) = 0) :
    let α : ℝ := F.coeff (k + 1) / P.leadingCoeff
    let β : ℝ := (F.coeff k - α * P.coeff (k - 1)) / P.leadingCoeff
    let h : Fin k → ℝ := fun i => F.eval (r i) / P.derivative.eval (r i)
    F = (Polynomial.C α * Polynomial.X + Polynomial.C β) * P +
      ∑ i : Fin k, Polynomial.C (h i * P.leadingCoeff) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j)) ∧
    ∀ z : ℂ, Polynomial.aeval z P ≠ 0 →
      Polynomial.aeval z F / Polynomial.aeval z P =
        (α : ℂ) * z + (β : ℂ) + ∑ i : Fin k, (h i : ℂ) / (z - (r i : ℂ)) := by
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hP_deg; linarith
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hfac := prod_X_sub_eq_of_roots hP_deg hr_inj hr_eval
  set α : ℝ := F.coeff (k + 1) / P.leadingCoeff
  set β : ℝ := (F.coeff k - α * P.coeff (k - 1)) / P.leadingCoeff
  set h : Fin k → ℝ := fun i => F.eval (r i) / P.derivative.eval (r i)
  let L : Fin k → ℝ[X] := fun i =>
    Polynomial.C P.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j))
  let R : ℝ[X] := F - (Polynomial.C α * Polynomial.X + Polynomial.C β) * P
  let S : ℝ[X] := ∑ i : Fin k, Polynomial.C (h i) * L i
  have hL_deg : ∀ i : Fin k, (L i).natDegree ≤ k - 1 := fun i => by
    dsimp only [L]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hS_deg : S.natDegree < k := by
    by_cases hS0 : S = 0
    · simpa [hS0] using Nat.succ_le_iff.mp hk
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ (fun i => Polynomial.C (h i) * L i)) ?_
      have hle : (Finset.univ : Finset (Fin k)).sup (fun i => (Polynomial.C (h i) * L i).natDegree) ≤ k - 1 := by
        refine Finset.sup_le fun i _ => (Polynomial.natDegree_C_mul_le _ _).trans (hL_deg i)
      exact lt_of_le_of_lt hle (Nat.sub_lt hk zero_lt_one)
  have hR_deg : R.natDegree < k := by
    by_cases hR0 : R = 0
    · simpa [hR0] using Nat.succ_le_iff.mp hk
    · refine (Polynomial.natDegree_lt_iff_degree_lt hR0).mpr ?_
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      dsimp only [R]
      have hXP : (X * P).coeff m = P.coeff (m - 1) := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by linarith : m ≠ 0)
        simp [Polynomial.coeff_X_mul]
      rw [Polynomial.coeff_sub, add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, hXP]
      rcases eq_or_lt_of_le hm with rfl | hm_gt
      · have hcP : P.coeff k = P.leadingCoeff := by rw [← hP_deg]; rfl
        rw [hcP]
        dsimp only [β]; field_simp [hlc]; ring
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_gt) with rfl | hm_gt2
        · have hcP : P.coeff k = P.leadingCoeff := by rw [← hP_deg]; rfl
          have hcP1 : P.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by linarith)
          change F.coeff (k + 1) - (α * P.coeff (k + 1 - 1) + β * P.coeff (k + 1)) = 0
          simp only [Nat.add_sub_cancel, hcP, hcP1, mul_zero, add_zero]
          dsimp only [α]; field_simp [hlc]; ring
        · have hP_m : P.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by linarith)
          have hP_m1 : P.coeff (m - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ m)])
          have hF_m : F.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by linarith)
          simp [hP_m, hP_m1, hF_m]
  have hD_eval : ∀ i : Fin k, (R - S).eval (r i) = 0 := fun i => by
    rw [Polynomial.eval_sub]
    have hRi : R.eval (r i) = F.eval (r i) := by
      dsimp only [R]; rw [Polynomial.eval_sub, Polynomial.eval_mul, hr_eval i, mul_zero, sub_zero]
    have hSi : S.eval (r i) = F.eval (r i) := by
      dsimp only [S]; rw [Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single i]
      · obtain ⟨hP'_eq, hP'_ne⟩ := deriv_eval_prod_factor hP0 hr_inj hfac i
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        have hLi_ev : (L i).eval (r i) = P.derivative.eval (r i) := by
          rw [hP'_eq]; dsimp only [L]; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          congr 1; refine Finset.prod_congr rfl fun j _ => by simp
        rw [hLi_ev]; dsimp only [h]; exact div_mul_cancel₀ _ hP'_ne
      · intro j _ hji
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        have hLj0 : (L j).eval (r i) = 0 := by
          dsimp only [L]; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
          rw [Finset.prod_eq_zero hi_mem (by simp), mul_zero]
        rw [hLj0, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hRi, hSi, sub_self]
  have hRS_eq : R = S := by
    by_contra hne
    have hD0 : R - S ≠ 0 := sub_ne_zero.mpr hne
    have hD_deg : (R - S).natDegree < k :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le R S) (max_lt hR_deg hS_deg)
    have h_card : k ≤ (R - S).roots.card := by
      let T : Finset ℝ := Finset.univ.image r
      have hT_card : T.card = k := by
        dsimp only [T]; rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
      have hT_sub : T ⊆ (R - S).roots.toFinset := fun x hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD0).mpr (hD_eval i))
      exact hT_card ▸ (Finset.card_le_card hT_sub).trans (Multiset.toFinset_card_le _)
    have h_bd := Polynomial.card_roots' (R - S)
    linarith
  have hF_eq : F = (Polynomial.C α * Polynomial.X + Polynomial.C β) * P +
      ∑ i : Fin k, Polynomial.C (h i * P.leadingCoeff) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j)) := by
    have h1 := eq_add_of_sub_eq hRS_eq
    change F = S + (Polynomial.C α * Polynomial.X + Polynomial.C β) * P at h1
    rw [h1, add_comm]
    congr 1
    dsimp only [S, L]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.C_mul, mul_assoc]
  refine ⟨hF_eq, fun z hz => ?_⟩
  have hL_div : ∀ i : Fin k, Polynomial.aeval z (L i) / Polynomial.aeval z P = (z - (r i : ℂ))⁻¹ := fun i => by
    have hP_eq : P = (Polynomial.X - Polynomial.C (r i)) * L i := by
      nth_rw 1 [hfac]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (r j)) (Finset.mem_univ i)]
      dsimp only [L]; ring
    have hzi : z - (r i : ℂ) ≠ 0 := fun h0 => hz (by
      rw [hP_eq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        Complex.real_smul, mul_one, h0, zero_mul])
    have hP_ev : Polynomial.aeval z P = (z - (r i : ℂ)) * Polynomial.aeval z (L i) := by
      nth_rw 1 [hP_eq]; simp [Algebra.algebraMap_eq_smul_one]
    rw [hP_ev]; field_simp [hzi, show Polynomial.aeval z (L i) ≠ 0 from fun h0 => hz (by rw [hP_ev, h0, mul_zero])]
  have hF_ev : Polynomial.aeval z F =
      ((α : ℂ) * z + (β : ℂ)) * Polynomial.aeval z P +
        ∑ i : Fin k, (h i : ℂ) * Polynomial.aeval z (L i) := by
    nth_rw 1 [hF_eq]
    simp only [map_add, map_mul, map_sum, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [L]
    simp only [map_mul, map_prod, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    ring
  rw [hF_ev, add_div, mul_div_cancel_right₀ _ hz, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_assoc, hL_div i, div_eq_mul_inv]

/-- **Herglotz Upper-Half-Plane Sign IFF:**
    For `P` with distinct real roots `r : Fin k → ℝ` (`1 ≤ k`), `F` with `F.natDegree ≤ k + 1`
    and positive top ratio `α = F.coeff (k + 1) / P.leadingCoeff > 0`, letting `h i = F(r i) / P'(r i)`:
    1. `Im((h i : ℂ) / (z - r i)) = -h i * z.im / normSq (z - r i)`;
    2. `Im(F(z)/P(z)) = z.im * (α - ∑ i, h i / normSq (z - r i))` for `z.im ≠ 0`;
    3. `(∀ i, h i ≤ 0) ↔ (∀ z : ℂ, 0 < z.im → 0 < (aeval z F / aeval z P).im)`;
    4. `(∀ i, h i ≤ 0) → IsHyperbolicRealPoly F`. -/
theorem herglotz_uhp_im_identity_and_iff {k : ℕ} (hk : 1 ≤ k) {P F : ℝ[X]}
    (hP_deg : P.natDegree = k) (hF_deg : F.natDegree ≤ k + 1)
    {r : Fin k → ℝ} (hr_inj : Function.Injective r) (hr_eval : ∀ i, P.eval (r i) = 0)
    (hα : 0 < F.coeff (k + 1) / P.leadingCoeff) :
    let h : Fin k → ℝ := fun i => F.eval (r i) / P.derivative.eval (r i)
    (∀ (i : Fin k) (z : ℂ), z.im ≠ 0 →
      ((h i : ℂ) / (z - (r i : ℂ))).im = -h i * z.im / Complex.normSq (z - (r i : ℂ))) ∧
    (∀ z : ℂ, z.im ≠ 0 →
      (Polynomial.aeval z F / Polynomial.aeval z P).im =
        z.im * (F.coeff (k + 1) / P.leadingCoeff -
          ∑ i : Fin k, h i / Complex.normSq (z - (r i : ℂ)))) ∧
    ((∀ i : Fin k, h i ≤ 0) ↔
      (∀ z : ℂ, 0 < z.im → 0 < (Polynomial.aeval z F / Polynomial.aeval z P).im)) ∧
    ((∀ i : Fin k, h i ≤ 0) → IsHyperbolicRealPoly F) := by
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hP_deg; linarith
  have hP_hyp : IsHyperbolicRealPoly P := by
    have hfac := prod_X_sub_eq_of_roots hP_deg hr_inj hr_eval
    intro z hz
    nth_rw 1 [hfac] at hz
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
      map_prod] at hz
    have hlcC : (P.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hlcC)
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Complex.real_smul, mul_one, sub_eq_zero] at hi
    rw [hi, Complex.ofReal_im]
  obtain ⟨_, hpf⟩ := herglotz_partial_fraction_identity hk hP_deg hF_deg hr_inj hr_eval
  set α : ℝ := F.coeff (k + 1) / P.leadingCoeff
  set β : ℝ := (F.coeff k - α * P.coeff (k - 1)) / P.leadingCoeff
  set h : Fin k → ℝ := fun i => F.eval (r i) / P.derivative.eval (r i)
  have him_term : ∀ (i : Fin k) (z : ℂ), z.im ≠ 0 →
      ((h i : ℂ) / (z - (r i : ℂ))).im = -h i * z.im / Complex.normSq (z - (r i : ℂ)) := by
    intro i z hzim
    have hne : z - (r i : ℂ) ≠ 0 := fun h0 => hzim (by simpa using congrArg Complex.im h0)
    rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.inv_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  have him_eq : ∀ z : ℂ, z.im ≠ 0 →
      (Polynomial.aeval z F / Polynomial.aeval z P).im =
        z.im * (α - ∑ i : Fin k, h i / Complex.normSq (z - (r i : ℂ))) := by
    intro z hzim
    have hPz : Polynomial.aeval z P ≠ 0 := fun h0 => hzim (hP_hyp z h0)
    rw [hpf z hPz, Complex.add_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.ofReal_im, add_zero, Complex.im_sum]
    simp_rw [him_term _ z hzim]
    rw [mul_sub, Finset.mul_sum]
    simp_rw [show ∀ i : Fin k, z.im * (h i / Complex.normSq (z - (r i : ℂ))) =
        -(-h i * z.im / Complex.normSq (z - (r i : ℂ))) by intro i; ring]
    rw [Finset.sum_neg_distrib]
    ring
  have hiff : (∀ i : Fin k, h i ≤ 0) ↔
      (∀ z : ℂ, 0 < z.im → 0 < (Polynomial.aeval z F / Polynomial.aeval z P).im) := by
    constructor
    · intro hle z hzim
      rw [him_eq z hzim.ne']
      refine mul_pos hzim ?_
      have hsum_nonpos : ∑ i : Fin k, h i / Complex.normSq (z - (r i : ℂ)) ≤ 0 :=
        Finset.sum_nonpos fun i _ => div_nonpos_of_nonpos_of_nonneg (hle i) (Complex.normSq_nonneg _)
      linarith
    · intro hpos i₀
      by_contra! hgt
      let M : ℝ := α + ∑ j ∈ Finset.univ.erase i₀, |h j| / (r i₀ - r j) ^ 2
      have hM_pos : 0 < M := add_pos_of_pos_of_nonneg hα (Finset.sum_nonneg fun j _ => by positivity)
      let ε : ℝ := Real.sqrt (h i₀ / (2 * M))
      have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hgt (by positivity))
      have hε_sq : ε ^ 2 = h i₀ / (2 * M) := Real.sq_sqrt (div_pos hgt (by positivity)).le
      let z : ℂ := (r i₀ : ℂ) + (ε : ℂ) * Complex.I
      have hzim : z.im = ε := by simp [z]
      have hz_pos : 0 < z.im := hzim ▸ hε_pos
      have hns_i0 : Complex.normSq (z - (r i₀ : ℂ)) = ε ^ 2 := by
        simp [z, Complex.normSq_apply, sq]
      have hsum_other : (∑ j ∈ Finset.univ.erase i₀, h j / Complex.normSq (z - (r j : ℂ))) ≥
          -(∑ j ∈ Finset.univ.erase i₀, |h j| / (r i₀ - r j) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        have hdiff_pos : 0 < (r i₀ - r j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq =>
          hj_ne (hr_inj heq).symm)
        have hns_ge : (r i₀ - r j) ^ 2 ≤ Complex.normSq (z - (r j : ℂ)) := by
          have hz_eq : z - (r j : ℂ) = ((r i₀ - r j : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by
            dsimp only [z]; push_cast; ring
          rw [hz_eq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add]
          nlinarith
        have h1 : -(|h j| / (r i₀ - r j) ^ 2) ≤ h j / (r i₀ - r j) ^ 2 := by
          rw [← neg_div, div_le_div_iff_of_pos_right hdiff_pos]
          exact neg_abs_le (h j)
        have h2 : -(|h j| / Complex.normSq (z - (r j : ℂ))) ≤ h j / Complex.normSq (z - (r j : ℂ)) := by
          rw [← neg_div, div_le_div_iff_of_pos_right (lt_of_lt_of_le hdiff_pos hns_ge)]
          exact neg_abs_le (h j)
        have h3 : |h j| / Complex.normSq (z - (r j : ℂ)) ≤ |h j| / (r i₀ - r j) ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) hdiff_pos hns_ge
        linarith
      have hsplit_sum : ∑ j : Fin k, h j / Complex.normSq (z - (r j : ℂ)) =
          h i₀ / ε ^ 2 + ∑ j ∈ Finset.univ.erase i₀, h j / Complex.normSq (z - (r j : ℂ)) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => h j / Complex.normSq (z - (r j : ℂ)))
          (Finset.mem_univ i₀), hns_i0]
      have him_neg : (Polynomial.aeval z F / Polynomial.aeval z P).im < 0 := by
        rw [him_eq z hz_pos.ne', hsplit_sum]
        have h_eq2M : h i₀ / ε ^ 2 = 2 * M := by rw [hε_sq]; field_simp [hM_pos.ne']
        have hinner : α - (h i₀ / ε ^ 2 + ∑ j ∈ Finset.univ.erase i₀, h j / Complex.normSq (z - (r j : ℂ))) ≤ -M := by
          dsimp only [M] at h_eq2M ⊢
          linarith
        exact mul_neg_of_pos_of_neg hz_pos (by linarith)
      linarith [hpos z hz_pos]
  refine ⟨him_term, him_eq, hiff, fun hle z hz => ?_⟩
  rcases lt_trichotomy z.im 0 with hneg | him0 | hpos
  · have hconj : Polynomial.aeval (starRingEnd ℂ z) F = 0 := by
      have h1 : Polynomial.aeval (starRingEnd ℂ z) F = Complex.conjAe (Polynomial.aeval z F) :=
        Polynomial.aeval_algHom_apply Complex.conjAe z F
      rw [h1, hz, map_zero]
    have him_pos : 0 < (starRingEnd ℂ z).im := by simp; linarith
    have hpos_im := (hiff.mp hle) (starRingEnd ℂ z) him_pos
    rw [hconj, zero_div, Complex.zero_im] at hpos_im
    exact absurd hpos_im (lt_irrefl 0)
  · exact him0
  · have hpos_im := (hiff.mp hle) z hpos
    rw [hz, zero_div, Complex.zero_im] at hpos_im
    exact absurd hpos_im (lt_irrefl 0)

private lemma deriv_div_eq_sum_inv_multiset (c : ℂ) (s : Multiset ℂ) (w : ℂ)
    (hc : c ≠ 0) (hw : ∀ α ∈ s, w ≠ α) :
    (Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod).eval w ≠ 0 ∧
    (Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod).derivative.eval w /
      (Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod).eval w =
      (s.map (fun α => (w - α)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [hc]
  | @cons a t ih =>
    have hwa : w - a ≠ 0 := sub_ne_zero.mpr (hw a (Multiset.mem_cons_self a t))
    have ih' := ih fun α hα => hw α (Multiset.mem_cons_of_mem hα)
    set Q := Polynomial.C c * (t.map (fun α => Polynomial.X - Polynomial.C α)).prod
    have hP_eq : Polynomial.C c * ((a ::ₘ t).map (fun α => Polynomial.X - Polynomial.C α)).prod =
        (Polynomial.X - Polynomial.C a) * Q := by simp only [Multiset.map_cons, Multiset.prod_cons, Q]; ring
    rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine ⟨mul_ne_zero hwa ih'.1, ?_⟩
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul, Polynomial.eval_add]
    conv_lhs => arg 1; arg 2; rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih'.2]
    field_simp [hwa, ih'.1]

/-- **Exact Interval IFF for `F_c = B + C c` (`B' = (k + 1) P`):**
    `IsHyperbolicRealPoly (B + C c)` holds if and only if for every root `r i` of `P`,
    `(B(r i) + c) / P'(r i) ≤ 0` (i.e., `-B(r i) ≤ c` when `P'(r i) < 0` and `c ≤ -B(r i)` when
    `0 < P'(r i)`). -/
theorem herglotz_interval_iff {k : ℕ} (hk : 1 ≤ k) {P B : ℝ[X]}
    (hP_deg : P.natDegree = k) (hB_deriv : B.derivative = Polynomial.C ((k + 1 : ℕ) : ℝ) * P)
    {r : Fin k → ℝ} (hr_inj : Function.Injective r) (hr_eval : ∀ i, P.eval (r i) = 0) (c : ℝ) :
    IsHyperbolicRealPoly (B + Polynomial.C c) ↔
      ∀ i : Fin k, (P.derivative.eval (r i) < 0 → -B.eval (r i) ≤ c) ∧
        (0 < P.derivative.eval (r i) → c ≤ -B.eval (r i)) := by
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hP_deg; linarith
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  let F : ℝ[X] := B + Polynomial.C c
  have hF_deriv : F.derivative = Polynomial.C ((k + 1 : ℕ) : ℝ) * P := by
    dsimp only [F]; rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, hB_deriv]
  have hF_coeff : F.coeff (k + 1) = P.leadingCoeff := by
    have hc := congrArg (fun T : ℝ[X] => T.coeff k) hF_deriv
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul] at hc
    have hkp1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hPc : P.coeff k = P.leadingCoeff := by rw [← hP_deg]; rfl
    rw [hPc] at hc
    exact mul_left_cancel₀ hkp1 (by simpa [mul_comm] using hc)
  have hF_deg : F.natDegree ≤ k + 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    have hc := congrArg (fun T : ℝ[X] => T.coeff (m - 1)) hF_deriv
    have hPm : P.coeff (m - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP_deg]; lia)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by lia), Polynomial.coeff_C_mul,
      hPm, mul_zero] at hc
    have hm0 : ((m - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hc).resolve_right hm0
  have hF_deg_eq : F.natDegree = k + 1 :=
    le_antisymm hF_deg (Polynomial.le_natDegree_of_ne_zero (hF_coeff.symm ▸ hlc))
  have hα : 0 < F.coeff (k + 1) / P.leadingCoeff := by
    rw [hF_coeff, div_self hlc]; exact zero_lt_one
  have hfac := prod_X_sub_eq_of_roots hP_deg hr_inj hr_eval
  have hP'_ne : ∀ i : Fin k, P.derivative.eval (r i) ≠ 0 := fun i =>
    (deriv_eval_prod_factor hP0 hr_inj hfac i).2
  have hdiv_iff : ∀ i : Fin k, F.eval (r i) / P.derivative.eval (r i) ≤ 0 ↔
      (P.derivative.eval (r i) < 0 → -B.eval (r i) ≤ c) ∧
      (0 < P.derivative.eval (r i) → c ≤ -B.eval (r i)) := fun i => by
    have hFe : F.eval (r i) = B.eval (r i) + c := by simp [F]
    rw [hFe]
    rcases lt_or_gt_of_ne (hP'_ne i) with hneg | hpos
    · constructor
      · intro hle
        refine ⟨fun _ => ?_, fun hpos' => absurd hpos' (not_lt.mpr hneg.le)⟩
        have hmul := mul_nonneg_of_nonpos_of_nonpos hle hneg.le
        rw [div_mul_cancel₀ _ hneg.ne] at hmul; linarith
      · intro h; exact div_nonpos_of_nonneg_of_nonpos (by linarith [h.1 hneg]) hneg.le
    · constructor
      · intro hle
        refine ⟨fun hneg' => absurd hneg' (not_lt.mpr hpos.le), fun _ => ?_⟩
        have hmul := mul_nonpos_of_nonpos_of_nonneg hle hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith
      · intro h; exact div_nonpos_of_nonpos_of_nonneg (by linarith [h.2 hpos]) hpos.le
  constructor
  · intro hF_hyp i
    refine (hdiv_iff i).mp ?_
    by_cases hFri : F.eval (r i) = 0
    · rw [hFri, zero_div]
    · have hF0 : F ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hF_deg_eq; linarith
      have hF_spl := real_splits_of_hyperbolic hF_hyp
      have hF_roots_ne : ∀ α ∈ F.roots, r i ≠ α := fun α hα heq =>
        hFri (heq ▸ (Polynomial.mem_roots hF0).mp hα)
      have hF_fac := hF_spl.eq_prod_roots
      have hF_deriv2 : F.derivative.derivative = Polynomial.C ((k + 1 : ℕ) : ℝ) * P.derivative := by
        rw [hF_deriv, Polynomial.derivative_C_mul]
      have hF'_ri : F.derivative.eval (r i) = 0 := by
        rw [hF_deriv, Polynomial.eval_mul, hr_eval i, mul_zero]
      have hlog_fn : ∀ x : ℝ, (∀ α ∈ F.roots, x ≠ α) →
          F.derivative.eval x / F.eval x = (F.roots.map (fun α => (x - α)⁻¹)).sum := by
        intro x hx
        have hFx0 : F.eval x ≠ 0 := fun h0 => hx x ((Polynomial.mem_roots hF0).mpr h0) rfl
        have hC := (deriv_div_eq_sum_inv_multiset (F.leadingCoeff : ℂ) (F.roots.map Complex.ofRealHom)
          (x : ℂ) (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hF0))
          (fun α hα => by
            obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hα
            exact fun heq => hx a ha (Complex.ofReal_injective heq))).2
        have hFC_eq : Polynomial.C (F.leadingCoeff : ℂ) *
            ((F.roots.map Complex.ofRealHom).map (fun α => Polynomial.X - Polynomial.C α)).prod =
            F.map Complex.ofRealHom := by
          change _ = (B + C c).map Complex.ofRealHom
          nth_rw 1 [hF_fac]
          rw [Polynomial.map_mul, Polynomial.map_C, Multiset.map_map]
          congr 1
          induction F.roots using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
              Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
              Function.comp_apply, ih]
        rw [hFC_eq, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map] at hC
        have hre := congrArg Complex.re hC
        have hsum_re : ((F.roots.map Complex.ofRealHom).map (fun α => ((x : ℂ) - α)⁻¹)).sum.re =
            (F.roots.map (fun α => (x - α)⁻¹)).sum := by
          clear hC hre hFC_eq hFx0 hx
          induction F.roots using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ih]
            congr 1
            change (((x : ℂ) - (a : ℂ))⁻¹).re = (x - a)⁻¹
            rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
        rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl] at hre
        change (eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x) F.derivative /
            eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x) F).re = _ at hre
        rw [← Polynomial.aeval_def, ← Polynomial.aeval_def,
          Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply] at hre
        change (((F.derivative.eval x : ℝ) : ℂ) / ((F.eval x : ℝ) : ℂ)).re = _ at hre
        rw [← Complex.ofReal_div, Complex.ofReal_re] at hre
        rw [show (algebraMap ℝ ℂ) x = (x : ℂ) from rfl] at hre
        rw [← hsum_re, ← hre]
      have hderiv_lhs : HasDerivAt (fun x : ℝ => F.derivative.eval x / F.eval x)
          ((F.derivative.derivative.eval (r i) * F.eval (r i) - (F.derivative.eval (r i)) ^ 2) /
            (F.eval (r i)) ^ 2) (r i) := by
        refine (F.derivative.hasDerivAt (r i)).div (F.hasDerivAt (r i)) hFri |>.congr_deriv ?_
        ring
      have hderiv_rhs : HasDerivAt (fun x : ℝ => (F.roots.map (fun α => (x - α)⁻¹)).sum)
          (-(F.roots.map (fun α => ((r i - α) ^ 2)⁻¹)).sum) (r i) := by
        have hterm : ∀ α ∈ F.roots, HasDerivAt (fun x : ℝ => (x - α)⁻¹) (-((r i - α) ^ 2)⁻¹) (r i) := by
          intro α hα
          have hlin : HasDerivAt (fun x : ℝ => x - α) 1 (r i) := by
            simpa using (hasDerivAt_id (r i)).sub_const α
          refine (hlin.inv (sub_ne_zero.mpr (hF_roots_ne α hα))).congr_deriv ?_
          ring
        have hsum_deriv : ∀ s : Multiset ℝ,
            (∀ α ∈ s, HasDerivAt (fun x : ℝ => (x - α)⁻¹) (-((r i - α) ^ 2)⁻¹) (r i)) →
            HasDerivAt (fun x : ℝ => (s.map (fun α => (x - α)⁻¹)).sum)
              (-(s.map (fun α => ((r i - α) ^ 2)⁻¹)).sum) (r i) := by
          intro s hs
          induction s using Multiset.induction_on with
          | empty => simp [hasDerivAt_const]
          | @cons a t ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, neg_add]
            exact (hs a (Multiset.mem_cons_self a t)).add
              (ih fun α hα => hs α (Multiset.mem_cons_of_mem hα))
        exact hsum_deriv F.roots hterm
      have hev_eq : (fun x : ℝ => F.derivative.eval x / F.eval x) =ᶠ[𝓝 (r i)]
          (fun x : ℝ => (F.roots.map (fun α => (x - α)⁻¹)).sum) := by
        have hopen : IsOpen {x : ℝ | F.eval x ≠ 0} := isOpen_ne.preimage F.continuous
        refine Filter.eventually_of_mem (hopen.mem_nhds hFri) fun x hx => ?_
        exact hlog_fn x fun α hα heq => hx (heq ▸ (Polynomial.mem_roots hF0).mp hα)
      have heq_d := (hderiv_lhs.congr_of_eventuallyEq hev_eq.symm).deriv.symm.trans hderiv_rhs.deriv
      rw [hF'_ri, zero_pow two_ne_zero, sub_zero, hF_deriv2, Polynomial.eval_mul, Polynomial.eval_C] at heq_d
      have hcard_pos : 0 < F.roots.card := by
        rw [hF_spl.natDegree_eq_card_roots.symm, hF_deg_eq]; exact Nat.succ_pos k
      obtain ⟨α₀, hα₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
      have hterm_nn : ∀ α ∈ F.roots, 0 ≤ ((r i - α) ^ 2)⁻¹ := fun _ _ => by positivity
      have hsum_pos : 0 < (F.roots.map (fun α => ((r i - α) ^ 2)⁻¹)).sum := by
        have hα₀_pos : 0 < ((r i - α₀) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr (hF_roots_ne α₀ hα₀)))
        exact lt_of_lt_of_le hα₀_pos (Multiset.single_le_sum (fun x hx => by
          obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx; exact hterm_nn α hα) _
          (Multiset.mem_map.mpr ⟨α₀, hα₀, rfl⟩))
      have h_lhs_neg : ((k + 1 : ℕ) : ℝ) * P.derivative.eval (r i) * F.eval (r i) / (F.eval (r i)) ^ 2 < 0 := by
        linarith
      have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hsq_pos : 0 < (F.eval (r i)) ^ 2 := sq_pos_of_ne_zero hFri
      have hmul_neg : P.derivative.eval (r i) * F.eval (r i) < 0 := by
        nlinarith [(div_lt_iff₀ hsq_pos).mp h_lhs_neg]
      rcases lt_or_gt_of_ne (hP'_ne i) with hneg | hpos
      · exact div_nonpos_of_nonneg_of_nonpos (by nlinarith) hneg.le
      · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hpos.le
  · intro h
    exact (herglotz_uhp_im_identity_and_iff hk hP_deg hF_deg hr_inj hr_eval hα).2.2.2
      (fun i => (hdiv_iff i).mpr (h i))

end

#print axioms ExactFlickerTheorem.RiemannHypothesis.Research.HerglotzAndLaguerreIBPPrelims.herglotz_partial_fraction_identity
#print axioms ExactFlickerTheorem.RiemannHypothesis.Research.HerglotzAndLaguerreIBPPrelims.herglotz_uhp_im_identity_and_iff
#print axioms ExactFlickerTheorem.RiemannHypothesis.Research.HerglotzAndLaguerreIBPPrelims.herglotz_interval_iff

end ExactFlickerTheorem.RiemannHypothesis.Research.HerglotzAndLaguerreIBPPrelims
