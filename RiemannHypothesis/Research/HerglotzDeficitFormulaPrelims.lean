module

public import RiemannHypothesis.Research.HerglotzAndLaguerreIBPPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HerglotzDeficitFormulaPrelims

open Complex Real Polynomial Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research
open UnitDiskRoucheAndConjugateRootsPrelims HerglotzAndLaguerreIBPPrelims

@[expose] public section

/-!
# Exact Herglotz Nonreal Root Deficit Formula (`GRH59a`)

Proves `herglotz_nonreal_deficit_eq`: when `P : ℝ[X]` has `k ≥ 1` distinct real roots
`r 0 < ... < r (k - 1)`, `F.derivative = (k + 1) * P`, and `F(r i) ≠ 0` for all `i`,
the nonreal root count of `F` equals twice the number of wrongly signed critical values:
`nonrealRootCount F = 2 * #{i : F(r i) / P'(r i) > 0}`.
-/

private lemma card_fin_gt (k i : ℕ) (_hik : i < k) :
    (Finset.univ.filter (fun j : Fin k => i < j.1)).card = k - 1 - i := by
  refine Finset.card_eq_of_bijective
    (fun a ha => ⟨i + 1 + a, by
      have ha' : a < k - 1 - i := ha
      have hsub : k - 1 - i = k - (i + 1) := by rw [Nat.sub_sub, Nat.add_comm 1 i]
      rw [hsub] at ha'
      exact Nat.add_lt_of_lt_sub' ha'⟩) ?_ ?_ ?_
  · intro b hb
    have hlt : i < b.1 := (Finset.mem_filter.mp hb).2
    refine ⟨b.1 - (i + 1), ?_, ?_⟩
    · have hsub : k - 1 - i = k - (i + 1) := by rw [Nat.sub_sub, Nat.add_comm 1 i]
      rw [hsub]
      exact Nat.sub_lt_sub_right hlt b.isLt
    · ext; exact Nat.add_sub_cancel' hlt
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right (i + 1) a)
  · intro a₁ a₂ _ _ heq
    have h1 := congrArg Fin.val heq
    dsimp only at h1
    exact Nat.add_left_cancel h1

private lemma prod_sign_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (hneg : ∀ x ∈ s, p x → f x < 0) (hpos : ∀ x ∈ s, ¬ p x → 0 < f x) :
    0 < (-1 : ℝ) ^ (s.filter p).card * ∏ x ∈ s, f x := by
  have hprod : ∏ x ∈ s, f x =
      (-1 : ℝ) ^ (s.filter p).card * ∏ x ∈ s, (if p x then -f x else f x) := by
    have heq : ∏ x ∈ s, f x =
        ∏ x ∈ s, ((if p x then (-1 : ℝ) else 1) * (if p x then -f x else f x)) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hx : p x <;> simp [hx]
    rw [heq, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod, ← mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, one_mul]
  refine Finset.prod_pos fun x hx => ?_
  by_cases hx_p : p x
  · simp only [hx_p, ↓reduceIte]; exact neg_pos.mpr (hneg x hx hx_p)
  · simp only [hx_p, ↓reduceIte]; exact hpos x hx hx_p

private lemma finset_card_lt_downward_closed {k : ℕ} {r : Fin k → ℝ} (hr : StrictMono r)
    (x : ℝ) (hx_ne : ∀ i : Fin k, x ≠ r i) :
    let m := (Finset.univ.filter (fun i : Fin k => r i < x)).card
    (∀ i : Fin k, i.1 < m → r i < x) ∧ (∀ i : Fin k, m ≤ i.1 → x < r i) := by
  intro m
  let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => r i < x)
  have hm_eq : m = S.card := rfl
  have hbelow : ∀ i : Fin k, ¬ r i < x → m ≤ i.1 := by
    intro i hnot
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin k => j.1 < i.1) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra! hle
      exact hnot (lt_of_le_of_lt (hr.monotone hle) (Finset.mem_filter.mp hj).2)
    have hcard_lt : (Finset.univ.filter (fun j : Fin k => j.1 < i.1)).card = i.1 := by
      refine Finset.card_eq_of_bijective
        (fun a ha => ⟨a, lt_trans ha i.isLt⟩)
        (fun b hb => ⟨b.1, (Finset.mem_filter.mp hb).2, rfl⟩)
        (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
    calc m = S.card := hm_eq
      _ ≤ (Finset.univ.filter (fun j : Fin k => j.1 < i.1)).card := Finset.card_le_card hsub
      _ = i.1 := hcard_lt
  have h1 : ∀ i : Fin k, i.1 < m → r i < x := by
    intro i hi
    by_contra! hnot
    exact absurd (hbelow i (not_lt_of_ge hnot)) (not_le_of_gt hi)
  have h2 : ∀ i : Fin k, m ≤ i.1 → x < r i := by
    intro i hi
    by_contra! hle
    have hlt : r i < x := lt_of_le_of_ne hle (hx_ne i).symm
    have hsub : Finset.univ.filter (fun j : Fin k => j.1 ≤ i.1) ⊆ S := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (hr.monotone (Finset.mem_filter.mp hj).2) hlt⟩
    have hcard_le : (Finset.univ.filter (fun j : Fin k => j.1 ≤ i.1)).card = i.1 + 1 := by
      refine Finset.card_eq_of_bijective
        (fun a ha => ⟨a, Nat.lt_of_lt_of_le ha i.isLt⟩)
        (fun b hb => ⟨b.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hb).2, rfl⟩)
        (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ ha⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
    have hle_m := (Finset.card_le_card hsub).trans_eq hm_eq.symm
    rw [hcard_le] at hle_m
    exact absurd (Nat.lt_of_succ_le hle_m) (not_lt_of_ge hi)
  exact ⟨h1, h2⟩

private lemma good_interval_sum_identity {k : ℕ} (hk : 1 ≤ k) (B : Finset (Fin k))
    (hno_adj : ∀ {j : ℕ} (hj : j + 1 < k),
      ¬ (⟨j, Nat.lt_of_succ_lt hj⟩ ∈ B ∧ ⟨j + 1, hj⟩ ∈ B)) :
    (Finset.univ.filter (fun j : Fin (k + 1) =>
      if hj0 : j.1 = 0 then ⟨0, hk⟩ ∉ B
      else if hjk : j.1 = k then ⟨k - 1, Nat.sub_lt hk one_pos⟩ ∉ B
      else ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos)
          (Nat.le_of_lt_succ j.isLt)⟩ ∉ B ∧
        ⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjk⟩ ∉ B)).card +
      2 * B.card = k + 1 := by
  let good : Fin (k + 1) → Prop := fun j =>
    if hj0 : j.1 = 0 then ⟨0, hk⟩ ∉ B
    else if hjk : j.1 = k then ⟨k - 1, Nat.sub_lt hk one_pos⟩ ∉ B
    else ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos)
        (Nat.le_of_lt_succ j.isLt)⟩ ∉ B ∧
      ⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjk⟩ ∉ B
  let ind : ℕ → ℤ := fun m => if hm : m < k then if ⟨m, hm⟩ ∈ B then 1 else 0 else 0
  let f : ℕ → ℤ := fun j =>
    if j = 0 then 1 - ind 0
    else if j = k then 1 - ind (k - 1)
    else 1 - ind (j - 1) - ind j
  have hfin_eq : ∀ j : Fin (k + 1), (if good j then (1 : ℤ) else 0) = f j.1 := by
    intro j
    dsimp only [good, f]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte, ↓reduceIte]
      have hk0 : (0 : ℕ) < k := hk
      by_cases h0 : ⟨0, hk0⟩ ∈ B <;> simp [ind, hk0, h0]
    · by_cases hjk : j.1 = k
      · simp only [hjk, ↓reduceDIte, ↓reduceIte, Nat.ne_of_gt hk]
        have hkm : k - 1 < k := Nat.sub_lt hk one_pos
        by_cases hm : ⟨k - 1, hkm⟩ ∈ B <;> simp [ind, hkm, hm]
      · simp only [hj0, hjk, ↓reduceDIte, ↓reduceIte]
        have hm_lt : j.1 - 1 + 1 < k := by
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
          exact lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjk
        have hna := hno_adj hm_lt
        have h1 : j.1 - 1 < k := Nat.lt_of_succ_lt hm_lt
        have h2 : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjk
        have hsub_eq : (⟨j.1 - 1 + 1, hm_lt⟩ : Fin k) = ⟨j.1, h2⟩ := by
          ext; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
        rw [hsub_eq] at hna
        by_cases ha : (⟨j.1 - 1, h1⟩ : Fin k) ∈ B <;>
          by_cases hb : (⟨j.1, h2⟩ : Fin k) ∈ B <;> simp [ind, h1, h2, ha, hb] at hna ⊢
  have hsum_card : ((Finset.univ.filter good).card : ℤ) = ∑ j : Fin (k + 1), f j.1 := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun j _ => hfin_eq j
  have hsum_range : (∑ j : Fin (k + 1), f j.1) = ∑ j ∈ Finset.range (k + 1), f j :=
    Fin.sum_univ_eq_sum_range f (k + 1)
  have hsplit : ∑ j ∈ Finset.range (k + 1), f j =
      f 0 + (∑ m ∈ Finset.range (k - 1), f (m + 1)) + f k := by
    rw [Finset.sum_range_succ]
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => arg 1; rw [hk_eq, Finset.sum_range_succ']
    ring
  have hf0 : f 0 = 1 - ind 0 := by simp [f]
  have hfk : f k = 1 - ind (k - 1) := by simp [f, Nat.ne_of_gt hk]
  have hfm : ∀ m ∈ Finset.range (k - 1), f (m + 1) = 1 - ind m - ind (m + 1) := by
    intro m hm
    have hm_lt : m < k - 1 := Finset.mem_range.mp hm
    have hnek : m + 1 ≠ k := by lia
    simp [f, hnek]
  have hind_sum : ∑ j ∈ Finset.range k, ind j = (B.card : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range ind k, Finset.card_eq_sum_ones]
    push_cast
    calc ∑ j : Fin k, ind j.1 = ∑ j : Fin k, (if j ∈ B then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [ind, j.isLt]
      _ = ∑ j ∈ B, (1 : ℤ) := by rw [← Finset.sum_filter]; simp
  have hsum_mid : ∑ m ∈ Finset.range (k - 1), f (m + 1) =
      ((k - 1 : ℕ) : ℤ) - ∑ m ∈ Finset.range (k - 1), ind m -
        ∑ m ∈ Finset.range (k - 1), ind (m + 1) := by
    rw [Finset.sum_congr rfl hfm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hshift1 : ind 0 + ∑ m ∈ Finset.range (k - 1), ind (m + 1) = ∑ j ∈ Finset.range k, ind j := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_rhs => rw [hk_eq, Finset.sum_range_succ']
    ring
  have hshift2 : (∑ m ∈ Finset.range (k - 1), ind m) + ind (k - 1) = ∑ j ∈ Finset.range k, ind j := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_rhs => rw [hk_eq, Finset.sum_range_succ]
  have hk_int : ((k - 1 : ℕ) : ℤ) + 1 + 1 = (k : ℤ) + 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) (Nat.sub_add_cancel hk)
    push_cast at this ⊢; linarith
  have htot : ((Finset.univ.filter good).card : ℤ) + 2 * (B.card : ℤ) = (k : ℤ) + 1 := by
    rw [hsum_card, hsum_range, hsplit, hf0, hfk, hsum_mid]
    linarith [hshift1, hshift2, hind_sum, hk_int]
  change (Finset.univ.filter good).card + 2 * B.card = k + 1
  exact_mod_cast htot

/-- **Exact Nonreal Root Deficit Formula:**
    When `P` has `k ≥ 1` distinct real roots `r 0 < ... < r (k - 1)`, `F.derivative = (k + 1) P`,
    and `F(r i) ≠ 0` for all `i`, the nonreal root count of `F` equals twice the number of
    wrongly signed extrema: `nonrealRootCount F = 2 * #{i : h_i > 0}`. -/
theorem herglotz_nonreal_deficit_eq {k : ℕ} (hk : 1 ≤ k) {P F : ℝ[X]}
    (hP_deg : P.natDegree = k) (hF_deriv : F.derivative = Polynomial.C ((k + 1 : ℕ) : ℝ) * P)
    {r : Fin k → ℝ} (hr : StrictMono r) (hr_eval : ∀ i, P.eval (r i) = 0)
    (hF_ne_r : ∀ i, F.eval (r i) ≠ 0) :
    nonrealRootCount F =
      2 * (Finset.univ.filter (fun i : Fin k => 0 < F.eval (r i) / P.derivative.eval (r i))).card := by
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hP_deg; linarith
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  let P₀ : ℝ[X] := Polynomial.C P.leadingCoeff⁻¹ * P
  let F₀ : ℝ[X] := Polynomial.C P.leadingCoeff⁻¹ * F
  have hP₀_eq : P₀ = ∏ i : Fin k, (Polynomial.X - Polynomial.C (r i)) := by
    have hfac := prod_X_sub_eq_of_roots hP_deg hr.injective hr_eval
    dsimp only [P₀]
    nth_rw 2 [hfac]
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1, one_mul]
  have hP₀_mon : P₀.Monic := by
    rw [hP₀_eq]; exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP₀_ne : P₀ ≠ 0 := hP₀_mon.ne_zero
  have hP₀_deg : P₀.natDegree = k := by
    rw [hP₀_eq, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]; simp
  have hF₀_deriv : F₀.derivative = Polynomial.C ((k + 1 : ℕ) : ℝ) * P₀ := by
    dsimp only [F₀, P₀]
    rw [Polynomial.derivative_C_mul, hF_deriv]; ring
  have hF₀_deg : F₀.natDegree = k + 1 := by
    have hcoeff : F₀.coeff (k + 1) = 1 := by
      have hc := congrArg (fun T : ℝ[X] => T.coeff k) hF₀_deriv
      have hP₀_rhs : (Polynomial.C ((k + 1 : ℕ) : ℝ) * P₀).coeff k = ((k + 1 : ℕ) : ℝ) := by
        rw [Polynomial.coeff_C_mul, show P₀.coeff k = 1 by rw [← hP₀_deg]; exact hP₀_mon.leadingCoeff, mul_one]
      rw [Polynomial.coeff_derivative, hP₀_rhs] at hc
      have hkp1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      exact mul_left_cancel₀ hkp1 (by push_cast at hc ⊢; linarith)
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_)
      (Polynomial.le_natDegree_of_ne_zero (hcoeff.symm ▸ one_ne_zero))
    have hm1 : 1 ≤ m := by linarith
    have hc := congrArg (fun T : ℝ[X] => T.coeff (m - 1)) hF₀_deriv
    have hP₀_m1 : (Polynomial.C ((k + 1 : ℕ) : ℝ) * P₀).coeff (m - 1) = 0 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP₀_deg]; lia), mul_zero]
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hm1, hP₀_m1] at hc
    exact (mul_eq_zero.mp hc).resolve_right (by positivity)
  have hF₀_ne_r : ∀ i, F₀.eval (r i) ≠ 0 := fun i => by
    dsimp only [F₀]; rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (inv_ne_zero hlc) (hF_ne_r i)
  have hratio_eq : ∀ i, F.eval (r i) / P.derivative.eval (r i) =
      F₀.eval (r i) / P₀.derivative.eval (r i) := fun i => by
    dsimp only [F₀, P₀]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_C]
    have hne : P.derivative.eval (r i) ≠ 0 :=
      (deriv_eval_prod_factor hP0 hr.injective (prod_X_sub_eq_of_roots hP_deg hr.injective hr_eval) i).2
    field_simp [hlc, hne]
  rw [← nonrealRootCount_C_mul (inv_ne_zero hlc) F]
  change nonrealRootCount F₀ = _
  simp_rw [hratio_eq]
  have hsign_P' : ∀ i : Fin k, 0 < (-1 : ℝ) ^ (k - 1 - i.1) * P₀.derivative.eval (r i) := fun i => by
    have hfac := deriv_eval_prod_factor hP₀_ne hr.injective
      (by rw [hP₀_mon.leadingCoeff, Polynomial.C_1, one_mul]; exact hP₀_eq) i
    rw [hfac.1, hP₀_mon.leadingCoeff, one_mul]
    have hcard : (Finset.univ.erase i |>.filter (fun j : Fin k => i.1 < j.1)).card = k - 1 - i.1 := by
      rw [← card_fin_gt k i.1 i.isLt]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨Fin.ne_of_gt h, h⟩⟩
    rw [← hcard]
    refine prod_sign_split (Finset.univ.erase i) (fun j => i.1 < j.1) (fun j => r i - r j) ?_ ?_
    · intro j _ hlt; exact sub_neg.mpr (hr hlt)
    · intro j hj hnot
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      exact sub_pos.mpr (hr (lt_of_le_of_ne (not_lt.mp hnot) hne))
  have hbad_iff : ∀ i : Fin k,
      (0 < F₀.eval (r i) / P₀.derivative.eval (r i)) ↔ 0 < (-1 : ℝ) ^ (k - 1 - i.1) * F₀.eval (r i) := by
    intro i
    have hP'_pos := hsign_P' i
    have hp_ne : P₀.derivative.eval (r i) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hP'_pos; exact lt_irrefl 0 hP'_pos
    have hs_ne : (-1 : ℝ) ^ (k - 1 - i.1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hid : F₀.eval (r i) / P₀.derivative.eval (r i) =
        ((-1 : ℝ) ^ (k - 1 - i.1) * F₀.eval (r i)) /
          ((-1 : ℝ) ^ (k - 1 - i.1) * P₀.derivative.eval (r i)) := by
      field_simp [hp_ne, hs_ne]
    rw [hid, div_pos_iff_of_pos_right hP'_pos]
  let B : Finset (Fin k) :=
    Finset.univ.filter (fun i : Fin k => 0 < (-1 : ℝ) ^ (k - 1 - i.1) * F₀.eval (r i))
  have hB_eq : Finset.univ.filter (fun i : Fin k => 0 < F₀.eval (r i) / P₀.derivative.eval (r i)) = B := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbad_iff, B]
  rw [hB_eq]
  have hP_left : ∀ x < r ⟨0, hk⟩, 0 < (-1 : ℝ) ^ k * P₀.eval x := fun x hx => by
    rw [hP₀_eq, Polynomial.eval_prod]
    simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hcard : (Finset.univ.filter (fun _ : Fin k => True)).card = k := by simp
    have hsplit := prod_sign_split (Finset.univ : Finset (Fin k)) (fun _ => True) (fun j => x - r j)
      (fun j _ _ => sub_neg.mpr (lt_of_lt_of_le hx (hr.monotone (Nat.zero_le j.1))))
      (fun _ _ h => absurd trivial h)
    rwa [hcard] at hsplit
  have hP_mid : ∀ {j : ℕ} (hj : j + 1 < k) (x : ℝ),
      x ∈ Ioo (r ⟨j, Nat.lt_of_succ_lt hj⟩) (r ⟨j + 1, hj⟩) →
      0 < (-1 : ℝ) ^ (k - 1 - j) * P₀.eval x := fun {j} hj x hx => by
    rw [hP₀_eq, Polynomial.eval_prod, ← card_fin_gt k j (Nat.lt_of_succ_lt hj)]
    simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine prod_sign_split Finset.univ (fun m => j < m.1) (fun m => x - r m) ?_ ?_
    · intro m _ hm; exact sub_neg.mpr (lt_of_lt_of_le hx.2 (hr.monotone hm))
    · intro m _ hm; exact sub_pos.mpr (lt_of_le_of_lt (hr.monotone (not_lt.mp hm)) hx.1)
  have hP_right : ∀ x, r ⟨k - 1, Nat.sub_lt hk one_pos⟩ < x → 0 < P₀.eval x := fun x hx => by
    rw [hP₀_eq, Polynomial.eval_prod]
    simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_pos fun m _ => sub_pos.mpr (lt_of_le_of_lt (hr.monotone (Nat.le_sub_one_of_lt m.isLt)) hx)
  have hmono_left : StrictMonoOn (fun x => (-1 : ℝ) ^ k * F₀.eval x) (Iic (r ⟨0, hk⟩)) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic _) ((continuous_const.mul F₀.continuous).continuousOn) ?_
    intro x hx
    rw [interior_Iic] at hx
    have hd : HasDerivAt (fun t => (-1 : ℝ) ^ k * F₀.eval t)
        ((-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * P₀.eval x)) x := by
      have h1 := (F₀.hasDerivAt x).const_mul ((-1 : ℝ) ^ k)
      rw [hF₀_deriv, Polynomial.eval_mul, Polynomial.eval_C] at h1; exact h1
    rw [hd.deriv, mul_left_comm]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) (hP_left x hx)
  have hmono_mid : ∀ {j : ℕ} (hj : j + 1 < k),
      StrictMonoOn (fun x => (-1 : ℝ) ^ (k - 1 - j) * F₀.eval x)
        (Icc (r ⟨j, Nat.lt_of_succ_lt hj⟩) (r ⟨j + 1, hj⟩)) := fun {j} hj => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((continuous_const.mul F₀.continuous).continuousOn) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun t => (-1 : ℝ) ^ (k - 1 - j) * F₀.eval t)
        ((-1 : ℝ) ^ (k - 1 - j) * (((k + 1 : ℕ) : ℝ) * P₀.eval x)) x := by
      have h1 := (F₀.hasDerivAt x).const_mul ((-1 : ℝ) ^ (k - 1 - j))
      rw [hF₀_deriv, Polynomial.eval_mul, Polynomial.eval_C] at h1; exact h1
    rw [hd.deriv, mul_left_comm]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) (hP_mid hj x hx)
  have hmono_right : StrictMonoOn (fun x => F₀.eval x) (Ici (r ⟨k - 1, Nat.sub_lt hk one_pos⟩)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) F₀.continuous.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    have hd := F₀.hasDerivAt x
    rw [hF₀_deriv, Polynomial.eval_mul, Polynomial.eval_C] at hd
    rw [hd.deriv]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) (hP_right x hx)
  have hno_adj : ∀ {j : ℕ} (hj : j + 1 < k),
      ¬ (⟨j, Nat.lt_of_succ_lt hj⟩ ∈ B ∧ ⟨j + 1, hj⟩ ∈ B) := by
    intro j hj ⟨hj1, hj2⟩
    have h1 : 0 < (-1 : ℝ) ^ (k - 1 - j) * F₀.eval (r ⟨j, Nat.lt_of_succ_lt hj⟩) :=
      (Finset.mem_filter.mp hj1).2
    have h2 : 0 < (-1 : ℝ) ^ (k - 1 - (j + 1)) * F₀.eval (r ⟨j + 1, hj⟩) :=
      (Finset.mem_filter.mp hj2).2
    have hpow : (-1 : ℝ) ^ (k - 1 - j) = -((-1 : ℝ) ^ (k - 1 - (j + 1))) := by
      have hsub : k - 1 - j = (k - 1 - (j + 1)) + 1 := by lia
      rw [hsub, pow_succ]; ring
    have hlt_val := (hmono_mid hj)
      (Set.left_mem_Icc.mpr (hr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))).le)
      (Set.right_mem_Icc.mpr (hr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))).le)
      (hr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)))
    rw [hpow] at h1 hlt_val
    linarith
  have hF₀_ne0 : F₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hF₀_deg; linarith
  have hF₀_nodup : F₀.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [Polynomial.count_roots]
    by_contra! hgt
    have hdvd : (Polynomial.X - Polynomial.C x) ^ 2 ∣ F₀ :=
      dvd_trans (pow_dvd_pow _ hgt) (Polynomial.pow_rootMultiplicity_dvd F₀ x)
    obtain ⟨Q, hQ⟩ := hdvd
    have hd0 : F₀.derivative.eval x = 0 := by
      have hder : F₀.derivative = Polynomial.C (2 : ℝ) * (Polynomial.X - Polynomial.C x) * Q +
          (Polynomial.X - Polynomial.C x) ^ 2 * Q.derivative := by
        rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
      rw [hder]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_pow]
    have hx_rootP : P₀.eval x = 0 := by
      rw [hF₀_deriv, Polynomial.eval_mul, Polynomial.eval_C] at hd0
      exact (mul_eq_zero.mp hd0).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hx_in : ∃ i, x = r i := by
      rw [hP₀_eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hx_rootP
      obtain ⟨i, _, hi⟩ := hx_rootP
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hx_in
    have hx_rootF : F₀.eval (r i) = 0 :=
      (Polynomial.mem_roots hF₀_ne0).mp
        (Multiset.count_pos.mp (by rw [Polynomial.count_roots]; exact lt_trans zero_lt_one hgt : 0 < F₀.roots.count (r i)))
    exact hF₀_ne_r i hx_rootF
  have hF₀_deg_pos : 0 < F₀.degree := by
    rw [Polynomial.degree_eq_natDegree hF₀_ne0, hF₀_deg]; exact_mod_cast Nat.succ_pos k
  have hF₀_lc : F₀.leadingCoeff = 1 := by
    rw [← Polynomial.coeff_natDegree, hF₀_deg]
    have hc := congrArg (fun T : ℝ[X] => T.coeff k) hF₀_deriv
    have hP₀_rhs : (Polynomial.C ((k + 1 : ℕ) : ℝ) * P₀).coeff k = ((k + 1 : ℕ) : ℝ) := by
      rw [Polynomial.coeff_C_mul, show P₀.coeff k = 1 by rw [← hP₀_deg]; exact hP₀_mon.leadingCoeff, mul_one]
    rw [Polynomial.coeff_derivative, hP₀_rhs] at hc
    have hkp1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    exact mul_left_cancel₀ hkp1 (by push_cast at hc ⊢; linarith)
  have hex_right : ∃ xR, r ⟨k - 1, Nat.sub_lt hk one_pos⟩ < xR ∧ 0 < F₀.eval xR := by
    obtain ⟨M, hM⟩ := Filter.Eventually.exists_forall_of_atTop
      ((F₀.tendsto_atTop_of_leadingCoeff_nonneg hF₀_deg_pos (by linarith : 0 ≤ F₀.leadingCoeff)).eventually_gt_atTop 0)
    refine ⟨max M (r ⟨k - 1, Nat.sub_lt hk one_pos⟩ + 1), lt_of_lt_of_le (lt_add_one _) (le_max_right _ _),
      hM _ (le_max_left _ _)⟩
  have hex_left : ∃ xL, xL < r ⟨0, hk⟩ ∧ (-1 : ℝ) ^ k * F₀.eval xL < 0 := by
    let G : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ (k + 1)) * F₀.comp (-Polynomial.X)
    have hF₀_comp_deg : (F₀.comp (-Polynomial.X)).natDegree = k + 1 := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hF₀_deg]
    have hG_lc : G.leadingCoeff = 1 := by
      dsimp only [G]
      have hcomp_lc : (F₀.comp (-Polynomial.X)).leadingCoeff = (-1 : ℝ) ^ (k + 1) := by
        rw [Polynomial.leadingCoeff_comp (by simp), Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X,
          hF₀_lc, one_mul, hF₀_deg]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hG_deg : 0 < G.degree := by
      have hG_nat : G.natDegree = k + 1 := by
        dsimp only [G]
        rw [Polynomial.natDegree_C_mul (pow_ne_zero _ (by norm_num)), hF₀_comp_deg]
      have hG0 : G ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hG_nat; linarith
      rw [Polynomial.degree_eq_natDegree hG0, hG_nat]; exact_mod_cast Nat.succ_pos k
    obtain ⟨M, hM⟩ := Filter.Eventually.exists_forall_of_atTop
      ((G.tendsto_atTop_of_leadingCoeff_nonneg hG_deg (by linarith : 0 ≤ G.leadingCoeff)).eventually_gt_atTop 0)
    let N := max M (1 - r ⟨0, hk⟩)
    refine ⟨-N, by dsimp only [N]; linarith [le_max_right M (1 - r ⟨0, hk⟩)], ?_⟩
    have hGN : 0 < G.eval N := hM N (le_max_left _ _)
    have hev : G.eval N = -((-1 : ℝ) ^ k * F₀.eval (-N)) := by
      dsimp only [G]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_neg,
        Polynomial.eval_X, pow_succ]; ring
    linarith
  let good : Fin (k + 1) → Prop := fun j =>
    if hj0 : j.1 = 0 then ⟨0, hk⟩ ∉ B
    else if hjk : j.1 = k then ⟨k - 1, Nat.sub_lt hk one_pos⟩ ∉ B
    else ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos)
        (Nat.le_of_lt_succ j.isLt)⟩ ∉ B ∧
      ⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjk⟩ ∉ B
  let ivl : Fin (k + 1) → Set ℝ := fun j =>
    if hj0 : j.1 = 0 then Iio (r ⟨0, hk⟩)
    else if hjk : j.1 = k then Ioi (r ⟨k - 1, Nat.sub_lt hk one_pos⟩)
    else Ioo (r ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos)
        (Nat.le_of_lt_succ j.isLt)⟩)
      (r ⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjk⟩)
  have hivl_hub : ∀ {j : Fin (k + 1)} {x : ℝ} (hjk : j.1 < k), x ∈ ivl j → x < r ⟨j.1, hjk⟩ := by
    intro j x hjk hx
    dsimp only [ivl] at hx
    split_ifs at hx with h0 hjk'
    · simpa [h0] using hx
    · exact absurd hjk' hjk.ne
    · exact hx.2
  have hivl_hlb : ∀ {j : Fin (k + 1)} {x : ℝ} (hj0 : 0 < j.1), x ∈ ivl j →
      r ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hj0 one_pos) (Nat.le_of_lt_succ j.isLt)⟩ < x := by
    intro j x hj0 hx
    dsimp only [ivl] at hx
    split_ifs at hx with h0 hjk'
    · exact absurd h0 hj0.ne'
    · simpa [hjk'] using hx
    · exact hx.1
  have hivl_disj : ∀ {j₁ j₂ : Fin (k + 1)} {x : ℝ}, x ∈ ivl j₁ → x ∈ ivl j₂ → j₁ = j₂ := by
    intro j₁ j₂ x hx₁ hx₂
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hj1_lt_k : j₁.1 < k := lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₂.isLt)
      have hj2_pos : 0 < j₂.1 := lt_of_le_of_lt (Nat.zero_le _) hlt
      have hx1_lt := hivl_hub hj1_lt_k hx₁
      have hx2_gt := hivl_hlb hj2_pos hx₂
      have hle : (⟨j₁.1, hj1_lt_k⟩ : Fin k) ≤
          ⟨j₂.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hj2_pos one_pos) (Nat.le_of_lt_succ j₂.isLt)⟩ :=
        Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt)
      linarith [hr.monotone hle]
    · have hj2_lt_k : j₂.1 < k := lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₁.isLt)
      have hj1_pos : 0 < j₁.1 := lt_of_le_of_lt (Nat.zero_le _) hlt
      have hx2_lt := hivl_hub hj2_lt_k hx₂
      have hx1_gt := hivl_hlb hj1_pos hx₁
      have hle : (⟨j₂.1, hj2_lt_k⟩ : Fin k) ≤
          ⟨j₁.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hj1_pos one_pos) (Nat.le_of_lt_succ j₁.isLt)⟩ :=
        Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt)
      linarith [hr.monotone hle]
  have huniq : ∀ j : Fin (k + 1), ∀ x ∈ ivl j, ∀ y ∈ ivl j, F₀.eval x = 0 → F₀.eval y = 0 → x = y := by
    intro j x hx y hy hfx hfy
    dsimp only [ivl] at hx hy
    split_ifs at hx hy with hj0 hjk
    · exact hmono_left.injOn (le_of_lt hx) (le_of_lt hy) (by simp [hfx, hfy])
    · exact hmono_right.injOn (le_of_lt hx) (le_of_lt hy) (by simp [hfx, hfy])
    · have hj_lt : (j.1 - 1) + 1 < k := by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
        exact lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjk
      have hx' : x ∈ Ioo (r ⟨j.1 - 1, Nat.lt_of_succ_lt hj_lt⟩) (r ⟨(j.1 - 1) + 1, hj_lt⟩) := by
        convert hx using 2; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
      have hy' : y ∈ Ioo (r ⟨j.1 - 1, Nat.lt_of_succ_lt hj_lt⟩) (r ⟨(j.1 - 1) + 1, hj_lt⟩) := by
        convert hy using 2; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
      exact (hmono_mid hj_lt).injOn (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hy') (by simp [hfx, hfy])
  have hex_iff : ∀ j : Fin (k + 1), good j ↔ ∃ x ∈ ivl j, F₀.eval x = 0 := by
    intro j
    dsimp only [good, ivl]
    split_ifs with hj0 hjk
    · have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1 - (⟨0, hk⟩ : Fin k).1)) := by
        dsimp only; rw [Nat.sub_zero]; conv_lhs => rw [← Nat.sub_add_cancel hk]
        rw [pow_succ]; ring
      constructor
      · intro hnot
        have hle0 : (-1 : ℝ) ^ (k - 1 - (⟨0, hk⟩ : Fin k).1) * F₀.eval (r ⟨0, hk⟩) ≤ 0 := by
          by_contra! hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        have hpos0 : 0 < (-1 : ℝ) ^ k * F₀.eval (r ⟨0, hk⟩) := by
          have hne0 : (-1 : ℝ) ^ k * F₀.eval (r ⟨0, hk⟩) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (by norm_num)) (hF₀_ne_r ⟨0, hk⟩)
          rw [hpow] at hne0 ⊢
          exact lt_of_le_of_ne (by linarith) hne0.symm
        obtain ⟨xL, hxL_lt, hxL_neg⟩ := hex_left
        have hmem : (0 : ℝ) ∈ Icc ((-1 : ℝ) ^ k * F₀.eval xL) ((-1 : ℝ) ^ k * F₀.eval (r ⟨0, hk⟩)) :=
          ⟨hxL_neg.le, hpos0.le⟩
        obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc hxL_lt.le
          (continuous_const.mul F₀.continuous).continuousOn hmem
        have hFx : F₀.eval x = 0 := (mul_eq_zero.mp hx_eq).resolve_left (pow_ne_zero _ (by norm_num))
        have hx_ne : x ≠ r ⟨0, hk⟩ := fun heq => hF₀_ne_r ⟨0, hk⟩ (heq ▸ hFx)
        exact ⟨x, lt_of_le_of_ne hx_icc.2 hx_ne, hFx⟩
      · rintro ⟨x, hx_lt, hFx⟩ hmem
        have hpos_r : 0 < (-1 : ℝ) ^ (k - 1 - (⟨0, hk⟩ : Fin k).1) * F₀.eval (r ⟨0, hk⟩) :=
          (Finset.mem_filter.mp hmem).2
        have hneg_r : (-1 : ℝ) ^ k * F₀.eval (r ⟨0, hk⟩) < 0 := by rw [hpow]; linarith
        have hlt_v := hmono_left (le_of_lt hx_lt) (le_refl _) hx_lt
        dsimp only at hlt_v
        rw [hFx, mul_zero] at hlt_v
        linarith
    · constructor
      · intro hnot
        have hle0 : (-1 : ℝ) ^ (k - 1 - (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k).1) *
            F₀.eval (r ⟨k - 1, Nat.sub_lt hk one_pos⟩) ≤ 0 := by
          by_contra! hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        have hsub0 : k - 1 - (k - 1) = 0 := Nat.sub_self _
        simp only [hsub0, pow_zero, one_mul] at hle0
        have hneg0 : F₀.eval (r ⟨k - 1, Nat.sub_lt hk one_pos⟩) < 0 :=
          lt_of_le_of_ne hle0 (hF₀_ne_r _)
        obtain ⟨xR, hxR_gt, hxR_pos⟩ := hex_right
        obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc hxR_gt.le F₀.continuous.continuousOn
          ⟨hneg0.le, hxR_pos.le⟩
        have hx_ne : x ≠ r ⟨k - 1, Nat.sub_lt hk one_pos⟩ := fun heq => hF₀_ne_r _ (heq ▸ hx_eq)
        exact ⟨x, lt_of_le_of_ne hx_icc.1 hx_ne.symm, hx_eq⟩
      · rintro ⟨x, hx_gt, hFx⟩ hmem
        have hpos_r := (Finset.mem_filter.mp hmem).2
        have hsub0 : k - 1 - (k - 1) = 0 := Nat.sub_self _
        simp only [hsub0, pow_zero, one_mul] at hpos_r
        have hlt_v := hmono_right (le_refl _) (le_of_lt hx_gt) hx_gt
        dsimp only at hlt_v
        rw [hFx] at hlt_v
        linarith
    · set m : ℕ := j.1 - 1
      have hm_lt : m + 1 < k := by
        dsimp only [m]
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
        exact lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjk
      have hm_idx : (⟨m, Nat.lt_of_succ_lt hm_lt⟩ : Fin k) =
          ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos)
            (Nat.le_of_lt_succ j.isLt)⟩ := rfl
      have hm1_idx : (⟨m + 1, hm_lt⟩ : Fin k) =
          ⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjk⟩ := by
        ext; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
      have hpow : (-1 : ℝ) ^ (k - 1 - m) = -((-1 : ℝ) ^ (k - 1 - (m + 1))) := by
        have hsub : k - 1 - m = (k - 1 - (m + 1)) + 1 := by lia
        rw [hsub, pow_succ]; ring
      rw [← hm_idx, ← hm1_idx]
      constructor
      · rintro ⟨hnot1, hnot2⟩
        have hle1 : (-1 : ℝ) ^ (k - 1 - m) * F₀.eval (r ⟨m, Nat.lt_of_succ_lt hm_lt⟩) ≤ 0 := by
          by_contra! hgt; exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        have hneg1 : (-1 : ℝ) ^ (k - 1 - m) * F₀.eval (r ⟨m, Nat.lt_of_succ_lt hm_lt⟩) < 0 :=
          lt_of_le_of_ne hle1 (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hF₀_ne_r _))
        have hle2 : (-1 : ℝ) ^ (k - 1 - (m + 1)) * F₀.eval (r ⟨m + 1, hm_lt⟩) ≤ 0 := by
          by_contra! hgt; exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        have hpos2 : 0 < (-1 : ℝ) ^ (k - 1 - m) * F₀.eval (r ⟨m + 1, hm_lt⟩) := by
          have hne2 : (-1 : ℝ) ^ (k - 1 - m) * F₀.eval (r ⟨m + 1, hm_lt⟩) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (by norm_num)) (hF₀_ne_r _)
          rw [hpow] at hne2 ⊢
          exact lt_of_le_of_ne (by linarith) hne2.symm
        have hlt_r : r ⟨m, Nat.lt_of_succ_lt hm_lt⟩ < r ⟨m + 1, hm_lt⟩ :=
          hr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc hlt_r.le
          (continuous_const.mul F₀.continuous).continuousOn ⟨hneg1.le, hpos2.le⟩
        have hFx : F₀.eval x = 0 := (mul_eq_zero.mp hx_eq).resolve_left (pow_ne_zero _ (by norm_num))
        have hne_l : x ≠ r ⟨m, Nat.lt_of_succ_lt hm_lt⟩ := fun heq => hF₀_ne_r _ (heq ▸ hFx)
        have hne_r : x ≠ r ⟨m + 1, hm_lt⟩ := fun heq => hF₀_ne_r _ (heq ▸ hFx)
        exact ⟨x, ⟨lt_of_le_of_ne hx_icc.1 hne_l.symm, lt_of_le_of_ne hx_icc.2 hne_r⟩, hFx⟩
      · rintro ⟨x, hx_ioo, hFx⟩
        have hlt_r : r ⟨m, Nat.lt_of_succ_lt hm_lt⟩ < r ⟨m + 1, hm_lt⟩ :=
          hr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        have hv1 := (hmono_mid hm_lt) (Set.left_mem_Icc.mpr hlt_r.le) (Ioo_subset_Icc_self hx_ioo) hx_ioo.1
        have hv2 := (hmono_mid hm_lt) (Ioo_subset_Icc_self hx_ioo) (Set.right_mem_Icc.mpr hlt_r.le) hx_ioo.2
        dsimp only at hv1 hv2
        rw [hFx, mul_zero] at hv1 hv2
        refine ⟨fun hmem => ?_, fun hmem => ?_⟩
        · have hpos := (Finset.mem_filter.mp hmem).2; linarith
        · have hpos := (Finset.mem_filter.mp hmem).2; rw [hpow] at hv2; linarith
  have hcover : ∀ x : ℝ, F₀.eval x = 0 → ∃ j : Fin (k + 1), x ∈ ivl j := by
    intro x hFx
    have hx_ne : ∀ i : Fin k, x ≠ r i := fun i heq => hF₀_ne_r i (heq ▸ hFx)
    obtain ⟨h1, h2⟩ := finset_card_lt_downward_closed hr x hx_ne
    let m := (Finset.univ.filter (fun i : Fin k => r i < x)).card
    have hm_le : m ≤ k := (Finset.card_filter_le _ _).trans (by simp)
    refine ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, ?_⟩
    dsimp only [ivl]
    split_ifs with hm0 hmk
    · exact h2 ⟨0, hk⟩ (by change m ≤ 0; rw [hm0])
    · exact h1 ⟨k - 1, Nat.sub_lt hk one_pos⟩ (by change k - 1 < m; rw [hmk]; exact Nat.sub_lt hk one_pos)
    · refine ⟨h1 _ (Nat.sub_lt (Nat.pos_of_ne_zero hm0) one_pos), h2 _ (le_refl _)⟩
  let G : Finset (Fin (k + 1)) := Finset.univ.filter good
  have hroots_eq_G : F₀.roots.card = G.card := by
    rw [← Multiset.toFinset_card_of_nodup hF₀_nodup]
    refine (Finset.card_bij (fun j hj => Classical.choose ((hex_iff j).mp (Finset.mem_filter.mp hj).2))
      ?_ ?_ ?_).symm
    · intro j hj
      have hspec := Classical.choose_spec ((hex_iff j).mp (Finset.mem_filter.mp hj).2)
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF₀_ne0).mpr hspec.2)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Classical.choose_spec ((hex_iff j₁).mp (Finset.mem_filter.mp hj₁).2)).1
      have h2 := (Classical.choose_spec ((hex_iff j₂).mp (Finset.mem_filter.mp hj₂).2)).1
      rw [heq] at h1
      exact hivl_disj h1 h2
    · intro x hx
      have hFx : F₀.eval x = 0 := (Polynomial.mem_roots hF₀_ne0).mp (Multiset.mem_toFinset.mp hx)
      obtain ⟨j, hj_mem⟩ := hcover x hFx
      have hj_good : good j := (hex_iff j).mpr ⟨x, hj_mem, hFx⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_good⟩, ?_⟩
      have hspec := Classical.choose_spec ((hex_iff j).mp hj_good)
      exact huniq j _ hspec.1 x hj_mem hspec.2 hFx
  have hsum_id := good_interval_sum_identity hk B hno_adj
  change G.card + 2 * B.card = k + 1 at hsum_id
  have hpart := nonrealRootCount_add_real_card hF₀_ne0
  rw [hF₀_deg, hroots_eq_G] at hpart
  linarith

end

#print axioms ExactFlickerTheorem.RiemannHypothesis.Research.HerglotzDeficitFormulaPrelims.herglotz_nonreal_deficit_eq

end ExactFlickerTheorem.RiemannHypothesis.Research.HerglotzDeficitFormulaPrelims
