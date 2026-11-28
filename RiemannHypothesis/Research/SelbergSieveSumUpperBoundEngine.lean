module

public import RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
public import RiemannHypothesis.Research.RieszPerronContourShiftEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SelbergSieveSumUpperBoundEngine

open Complex Filter Set
open scoped Classical BigOperators LSeries.notation
open ExactFlickerTheorem.RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine

@[expose] public section

/-!
# Selberg Sieve `fStar` Partial-Sum Majorization & `LSeries` Abscissae (`GRH57b`)

Proves `∑ n ∈ Finset.Icc 1 Z, fStar N₁ χ₁ n / n ≤ selbergS Z N₁ χ₁` for all `Z N₁ : ℕ`
and establishes abscissa bounds (`≤ 1`) and `LSeries` identities for `fStar`, `selbergH`,
and `χ₂ * selbergH`.
-/

noncomputable section

public theorem real_char_im_zero {N : ℕ} (χ : DirichletCharacter ℂ N)
    (hχ2 : χ ^ 2 = 1) (x : ZMod N) : (χ x).im = 0 := by
  by_cases hu : IsUnit x
  · have hsq : χ x ^ 2 = 1 := by
      calc χ x ^ 2 = (χ ^ 2) x := by rw [pow_two, pow_two, MulChar.mul_apply]
        _ = 1 := by rw [hχ2, MulChar.one_apply hu]
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  · rw [χ.map_nonunit hu]; simp

private lemma sum_divisors_mul_coprime_local {m n : ℕ} (hcop : Nat.Coprime m n) (g : ℕ → ℝ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  by_cases hm0 : m = 0; · subst hm0; simp
  by_cases hn0 : n = 0; · subst hn0; simp
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun x _ => x.1 * x.2)
    (fun x hx => by
      simp only [Finset.mem_product, Nat.mem_divisors] at hx ⊢
      exact ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hm0 hn0⟩)
    (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq => by
      dsimp only at heq
      simp only [Finset.mem_product, Nat.mem_divisors] at h₁ h₂
      have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
        ((Nat.Coprime.coprime_dvd_right h₂.2.1
          (Nat.Coprime.coprime_dvd_left h₁.1.1 hcop)).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
        ((Nat.Coprime.coprime_dvd_right h₁.2.1
          (Nat.Coprime.coprime_dvd_left h₂.1.1 hcop)).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
      exact Prod.ext ha_eq (Nat.mul_left_cancel
        (Nat.pos_of_ne_zero fun h0 => hm0 (zero_dvd_iff.mp (h0 ▸ h₁.1.1))) (ha_eq ▸ heq)))
    (fun d hd => by
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
      exact ⟨(a, b), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨ha, hm0⟩, Nat.mem_divisors.mpr ⟨hb, hn0⟩⟩, rfl⟩)
    (fun _ _ => rfl)).symm

private lemma real_divSum_mul_of_coprime_local {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) {m n : ℕ} (hcop : Nat.Coprime m n) :
    ∑ d ∈ (m * n).divisors, (χ₁ (d : ZMod N₁)).re =
      (∑ d ∈ m.divisors, (χ₁ (d : ZMod N₁)).re) * (∑ d ∈ n.divisors, (χ₁ (d : ZMod N₁)).re) := by
  have hmul : ∀ a b : ℕ, (χ₁ ((a * b : ℕ) : ZMod N₁)).re =
      (χ₁ (a : ZMod N₁)).re * (χ₁ (b : ZMod N₁)).re := fun a b => by
    rw [Nat.cast_mul, map_mul, Complex.mul_re, real_char_im_zero χ₁ hχ₁2,
      real_char_im_zero χ₁ hχ₁2, mul_zero, sub_zero]
  rw [sum_divisors_mul_coprime_local hcop,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hmul a b,
    Finset.sum_mul_sum]

private lemma fStar_mul_of_coprime {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1)
    {a b : ℕ} (hab : Nat.Coprime a b) :
    fStar N₁ χ₁ (a * b) = fStar N₁ χ₁ a * fStar N₁ χ₁ b := by
  by_cases ha0 : a = 0; · subst ha0; simp [fStar]
  by_cases hb0 : b = 0; · subst hb0; simp [fStar]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  by_cases haN : Nat.Coprime a N₁
  · by_cases hbN : Nat.Coprime b N₁
    · have hN : Nat.Coprime (a * b) N₁ := haN.mul_left hbN
      unfold fStar
      simp only [hab0, ha0, hb0, ↓reduceIte]
      split_ifs
      exact real_divSum_mul_of_coprime_local χ₁ hχ₁2 hab
    · have hN : ¬ Nat.Coprime (a * b) N₁ := fun h => hbN (Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) h)
      unfold fStar; simp [hab0, hb0, hN, hbN]
  · have hN : ¬ Nat.Coprime (a * b) N₁ := fun h => haN (Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) h)
    unfold fStar; simp [hab0, ha0, hN, haN]

private lemma prime_pow_series_id_case_one (x : ℝ) (K : ℕ) :
    (1 - x) ^ 2 * ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℝ) * x ^ k =
      2 * x - x ^ 2 - (((K + 2 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ) * x) * x ^ (K + 1) := by
  induction K with
  | zero => simp; ring
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)), mul_add, ih]
    push_cast; rw [pow_succ x (K + 1)]; ring

private lemma prime_pow_series_id_case_neg_one (x : ℝ) (K : ℕ) :
    (1 - x ^ 2) * ∑ k ∈ Finset.Icc 1 K, (if Even k then (1 : ℝ) else 0) * x ^ k =
      x ^ 2 - if Even K then x ^ (K + 2) else x ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)), mul_add, ih]
    by_cases hK : Even K
    · have hKs : ¬ Even (K + 1) := (Nat.even_add_one.mp).mt (not_not.mpr hK)
      simp only [hK, hKs, ↓reduceIte, zero_mul, mul_zero, add_zero]
    · have hKs : Even (K + 1) := Nat.even_add_one.mpr hK
      simp only [hK, hKs, ↓reduceIte, one_mul, show K + 1 + 2 = K + 3 by ring]
      rw [show x ^ (K + 3) = x ^ (K + 1) * x ^ 2 by rw [← pow_add]]
      ring

private lemma prime_pow_fStar_sum_le {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, fStar N₁ χ₁ (p ^ k) / (p : ℝ) ^ k ≤ selbergHStar N₁ χ₁ p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsel_eq : selbergHStar N₁ χ₁ p = selbergG N₁ χ₁ p / (1 - selbergG N₁ χ₁ p) := by
    simp [selbergHStar, hp.primeFactors]
  have hgp_eq : selbergG N₁ χ₁ p =
      (1 + (χ₁ (p : ZMod N₁)).re) / (p : ℝ) - (χ₁ (p : ZMod N₁)).re / ((p : ℝ) ^ 2) := by
    simp [selbergG, hp.primeFactors]
  by_cases hcop : Nat.Coprime p N₁
  · have hf_val : ∀ k : ℕ, 1 ≤ k →
        fStar N₁ χ₁ (p ^ k) = ∑ j ∈ Finset.range (k + 1), ((χ₁ (p : ZMod N₁)).re) ^ j := fun k _ => by
      have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
      have hcopk : Nat.Coprime (p ^ k) N₁ := hcop.pow_left k
      unfold fStar
      simp only [hpk0, ↓reduceIte]
      split_ifs
      rw [Nat.sum_divisors_prime_pow hp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_pow, map_pow]
      have hre_pow : ∀ m : ℕ, (χ₁ (p : ZMod N₁) ^ m).re = (χ₁ (p : ZMod N₁)).re ^ m := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Complex.mul_re, real_char_im_zero χ₁ hχ₁2,
            show (χ₁ (p : ZMod N₁) ^ m).im = 0 by
              rw [← map_pow, ← Nat.cast_pow]; exact real_char_im_zero χ₁ hχ₁2 _,
            mul_zero, sub_zero, ih, pow_succ]
      exact hre_pow j
    have htri : χ₁ (p : ZMod N₁) = 1 ∨ χ₁ (p : ZMod N₁) = -1 := by
      have hu := (ZMod.isUnit_iff_coprime p N₁).mpr hcop
      have hsq : χ₁ (p : ZMod N₁) ^ 2 = 1 := by
        calc χ₁ (p : ZMod N₁) ^ 2 = (χ₁ ^ 2) (p : ZMod N₁) := by rw [pow_two, pow_two, MulChar.mul_apply]
          _ = 1 := by rw [hχ₁2, MulChar.one_apply hu]
      exact sq_eq_one_iff.mp hsq
    set x : ℝ := (p : ℝ)⁻¹
    have hx_pos : 0 < x := inv_pos.mpr hp_pos
    have hx_le : x ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hp_pos).mpr (by linarith)
    rcases htri with h1 | hm1
    · have hsum_eq : ∑ k ∈ Finset.Icc 1 K, fStar N₁ χ₁ (p ^ k) / (p : ℝ) ^ k =
          ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℝ) * x ^ k := Finset.sum_congr rfl fun k hk => by
        rw [hf_val k (Finset.mem_Icc.mp hk).1, h1]; simp [div_eq_mul_inv, x, inv_pow]
      have hsel_val : selbergHStar N₁ χ₁ p = (2 * x - x ^ 2) / (1 - x) ^ 2 := by
        rw [hsel_eq, hgp_eq, h1]; simp only [Complex.one_re]
        dsimp only [x]; field_simp [hp_pos.ne']; ring
      rw [hsum_eq, hsel_val, le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - x)),
        mul_comm _ ((1 - x) ^ 2), prime_pow_series_id_case_one x K]
      have hrem_nn : 0 ≤ (((K + 2 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ) * x) * x ^ (K + 1) := by
        refine mul_nonneg ?_ (pow_nonneg hx_pos.le _)
        have hK1 : ((K + 1 : ℕ) : ℝ) * x ≤ ((K + 1 : ℕ) : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
        push_cast at hK1 ⊢; linarith
      linarith
    · have hf_neg : ∀ k : ℕ, 1 ≤ k → fStar N₁ χ₁ (p ^ k) = if Even k then 1 else 0 := fun k hk => by
        rw [hf_val k hk, hm1]; simp only [Complex.neg_re, Complex.one_re]
        clear hk; induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hk : Even k
          · simp [hk, (Nat.even_add_one.mp).mt (not_not.mpr hk)]
          · simp [hk, Nat.even_add_one.mpr hk]
      have hsum_eq : ∑ k ∈ Finset.Icc 1 K, fStar N₁ χ₁ (p ^ k) / (p : ℝ) ^ k =
          ∑ k ∈ Finset.Icc 1 K, (if Even k then (1 : ℝ) else 0) * x ^ k :=
        Finset.sum_congr rfl fun k hk => by rw [hf_neg k (Finset.mem_Icc.mp hk).1, div_eq_mul_inv, inv_pow]
      have hsel_val : selbergHStar N₁ χ₁ p = x ^ 2 / (1 - x ^ 2) := by
        rw [hsel_eq, hgp_eq, hm1]; simp only [Complex.neg_re, Complex.one_re]
        dsimp only [x]; field_simp [hp_pos.ne']; ring
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
      rw [hsum_eq, hsel_val, le_div_iff₀ h1x2, mul_comm _ (1 - x ^ 2),
        prime_pow_series_id_case_neg_one x K]
      have hrem_nn : 0 ≤ (if Even K then x ^ (K + 2) else x ^ (K + 1)) := by
        split_ifs <;> positivity
      linarith
  · have hzero : ∑ k ∈ Finset.Icc 1 K, fStar N₁ χ₁ (p ^ k) / (p : ℝ) ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnc : ¬ Nat.Coprime (p ^ k) N₁ := fun h => hcop (h.coprime_dvd_left (dvd_pow_self p (by lia)))
      unfold fStar; simp [hp.ne_zero, hnc]
    rw [hzero, hsel_eq, hgp_eq]
    have h0 : χ₁ (p : ZMod N₁) = 0 := χ₁.map_nonunit (fun hu => hcop ((ZMod.isUnit_iff_coprime p N₁).mp hu))
    rw [h0]; simp only [Complex.zero_re, add_zero, zero_div, sub_zero]
    exact div_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hp_pos).mpr (by linarith)))

private lemma sum_fStar_div_subset_primeFactors_le {N₁ K : ℕ} (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) (S : Finset ℕ) :
    (∀ p ∈ S, p.Prime) → ∀ T : Finset ℕ,
      (∀ n ∈ T, n ≠ 0 ∧ n.primeFactors = S ∧ ∀ p ∈ S, n.factorization p ≤ K) →
      ∑ n ∈ T, fStar N₁ χ₁ n / (n : ℝ) ≤
        ∏ p ∈ S, ∑ k ∈ Finset.Icc 1 K, fStar N₁ χ₁ (p ^ k) / (p : ℝ) ^ k := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ T hT
    have hsub : T ⊆ {1} := fun n hn => by
      obtain ⟨hn0, hpf, _⟩ := hT n hn
      have h1 : n = 1 := by
        rw [← Nat.prod_factorization_pow_eq_self hn0]
        unfold Finsupp.prod
        rw [Nat.support_factorization, hpf, Finset.prod_empty]
      simp [h1]
    calc ∑ n ∈ T, fStar N₁ χ₁ n / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), fStar N₁ χ₁ n / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
            div_nonneg (fStar_nonneg N₁ χ₁ hχ₁2 n) (Nat.cast_nonneg n)
      _ = 1 := by simp [fStar_one]
      _ = ∏ p ∈ (∅ : Finset ℕ), _ := by simp
  | @insert p S hpS ih =>
    intro hS T hT
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hmaps : ∀ n ∈ T, n.factorization p ∈ Finset.Icc 1 K := fun n hn =>
      Finset.mem_Icc.mpr ⟨hp.factorization_pos_of_dvd (hT n hn).1
        (Nat.dvd_of_mem_primeFactors (by rw [(hT n hn).2.1]; exact Finset.mem_insert_self p S)),
        (hT n hn).2.2 p (Finset.mem_insert_self p S)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.prod_insert hpS, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    set Tk := T.filter (fun n => n.factorization p = k)
    set Tm := Tk.image (fun n => n / p ^ k)
    have hpk_dvd : ∀ n ∈ Tk, p ^ k ∣ n := fun n hn => by
      have hmem := Finset.mem_filter.mp hn
      rw [← hmem.2]
      exact Nat.ordProj_dvd n p
    have hcop_pm : ∀ n ∈ Tk, Nat.Coprime (p ^ k) (n / p ^ k) := fun n hn => by
      have hmem := Finset.mem_filter.mp hn
      have hn0 := (hT n hmem.1).1
      have hndvd : ¬ p ∣ n / p ^ k := by
        rw [← hmem.2]
        exact Nat.not_dvd_ordCompl hp hn0
      exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
    have h_bij : ∑ n ∈ Tk, fStar N₁ χ₁ n / (n : ℝ) =
        (fStar N₁ χ₁ (p ^ k) / (p : ℝ) ^ k) * ∑ m ∈ Tm, fStar N₁ χ₁ m / (m : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hmul : p ^ k * (n / p ^ k) = n := Nat.mul_div_cancel' (hpk_dvd n hn)
        have hcop := hcop_pm n hn
        conv_lhs => rw [← hmul, fStar_mul_of_coprime χ₁ hχ₁2 hcop, Nat.cast_mul, Nat.cast_pow]
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      · intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        rw [← Nat.mul_div_cancel' (hpk_dvd n₁ hn₁), ← Nat.mul_div_cancel' (hpk_dvd n₂ hn₂), heq]
    have hTm_props : ∀ m ∈ Tm, m ≠ 0 ∧ m.primeFactors = S ∧ ∀ q ∈ S, m.factorization q ≤ K := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      have hmem := Finset.mem_filter.mp hn
      obtain ⟨hn0, hnpf, hnK⟩ := hT n hmem.1
      have hmul : p ^ k * (n / p ^ k) = n := Nat.mul_div_cancel' (hpk_dvd n hn)
      have hm0 : n / p ^ k ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
      have hcop := hcop_pm n hn
      have hmpf : (n / p ^ k).primeFactors = S := by
        have hpf_eq : n.primeFactors = (p ^ k).primeFactors ∪ (n / p ^ k).primeFactors := by
          conv_lhs => rw [← hmul, hcop.primeFactors_mul]
        have hk1 : k ≠ 0 := by linarith [(Finset.mem_Icc.mp hk).1]
        have hpk_pf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hk1 hp
        rw [hnpf, hpk_pf] at hpf_eq
        have hp_not_m : p ∉ (n / p ^ k).primeFactors := fun h =>
          hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_pow_self p hk1) (Nat.dvd_of_mem_primeFactors h))
        ext q
        have := congrArg (q ∈ ·) hpf_eq
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at this
        constructor
        · intro hq
          rcases this.mpr (Or.inr hq) with rfl | hqS
          · exact absurd hq hp_not_m
          · exact hqS
        · intro hqS
          rcases this.mp (Or.inr hqS) with hqp | hqm
          · exact absurd (hqp ▸ hqS) hpS
          · exact hqm
      refine ⟨hm0, hmpf, fun q hq => ?_⟩
      have hfac_le : (n / p ^ k).factorization q ≤ n.factorization q :=
        (Nat.factorization_le_iff_dvd hm0 hn0).mpr (Nat.div_dvd_of_dvd (hpk_dvd n hn)) q
      exact hfac_le.trans (hnK q (Finset.mem_insert_of_mem hq))
    rw [h_bij]
    exact mul_le_mul_of_nonneg_left (ih hS' Tm hTm_props)
      (div_nonneg (fStar_nonneg N₁ χ₁ hχ₁2 _) (by positivity))

public theorem sum_fStar_div_le_selbergS_all {Z N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) :
    ∑ n ∈ Finset.Icc 1 Z, fStar N₁ χ₁ n / (n : ℝ) ≤ selbergS Z N₁ χ₁ := by
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_mem : ∀ n ∈ (Finset.Icc 1 Z).filter (fun n => Nat.Coprime n N₁),
      rad n ∈ selbergSupport Z N₁ := fun n hn => by
    have hmem := Finset.mem_filter.mp hn
    have hn1 := (Finset.mem_Icc.mp hmem.1).1
    have hnZ := (Finset.mem_Icc.mp hmem.1).2
    have hndvd := Nat.prod_primeFactors_dvd n
    have hrad_pos : 0 < rad n := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    simp only [selbergSupport, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hrad_pos, (Nat.le_of_dvd (by linarith) hndvd).trans hnZ⟩,
      Nat.squarefree_prod_primeFactors n, hmem.2.coprime_dvd_left hndvd⟩
  have hsplit_cop : ∑ n ∈ Finset.Icc 1 Z, fStar N₁ χ₁ n / (n : ℝ) =
      ∑ n ∈ (Finset.Icc 1 Z).filter (fun n => Nat.Coprime n N₁), fStar N₁ χ₁ n / (n : ℝ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : Nat.Coprime n N₁
    · simp [hc]
    · simp [fStar, hc]
  rw [hsplit_cop, ← Finset.sum_fiberwise_of_maps_to hrad_mem]
  unfold selbergS
  refine Finset.sum_le_sum fun d hd => ?_
  have hTd_props : ∀ n ∈ ((Finset.Icc 1 Z).filter (fun n => Nat.Coprime n N₁)).filter
      (fun n => rad n = d), n ≠ 0 ∧ n.primeFactors = d.primeFactors ∧
      ∀ p ∈ d.primeFactors, n.factorization p ≤ Z := fun n hn => by
    have hmem := Finset.mem_filter.mp hn
    have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.1).1).1
    have hnZ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.1).1).2
    have hnpf : n.primeFactors = d.primeFactors := by
      rw [← hmem.2]; dsimp only [rad]
      exact (Nat.primeFactors_prod_primeFactors n).symm
    refine ⟨by lia, hnpf, fun p hp => ?_⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpow_le : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by lia) (Nat.ordProj_dvd n p)
    have hk_le : n.factorization p ≤ p ^ n.factorization p := by
      calc n.factorization p ≤ 2 ^ n.factorization p := (Nat.lt_pow_self (by norm_num)).le
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp_prime.two_le _
    exact hk_le.trans (hpow_le.trans hnZ)
  calc ∑ n ∈ _, fStar N₁ χ₁ n / (n : ℝ)
      ≤ ∏ p ∈ d.primeFactors, ∑ k ∈ Finset.Icc 1 Z, fStar N₁ χ₁ (p ^ k) / (p : ℝ) ^ k :=
        sum_fStar_div_subset_primeFactors_le χ₁ hχ₁2 d.primeFactors
          (fun p hp => Nat.prime_of_mem_primeFactors hp) _ hTd_props
    _ ≤ ∏ p ∈ d.primeFactors, selbergHStar N₁ χ₁ p := by
        refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun k _ =>
          div_nonneg (fStar_nonneg N₁ χ₁ hχ₁2 _) (pow_nonneg (Nat.cast_nonneg _) _))
          fun p hp => prime_pow_fStar_sum_le χ₁ hχ₁2 (Nat.prime_of_mem_primeFactors hp) Z
    _ = selbergHStar N₁ χ₁ d := by
        unfold selbergHStar
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [(Nat.prime_of_mem_primeFactors hp).primeFactors, Finset.prod_singleton]

public theorem LSeriesSummable_fStar {N₁ : ℕ} [NeZero N₁] (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (fStar N₁ χ₁ n : ℂ)) s := by
  let f₁ : ℕ → ℂ := fun m => if m = 0 then 0 else ((1 : DirichletCharacter ℂ N₁) (m : ZMod N₁))
  let f₂ : ℕ → ℂ := fun m => if m = 0 then 0 else χ₁ (m : ZMod N₁)
  have h1 : LSeriesSummable f₁ s :=
    (LSeriesSummable_congr s fun {n} hn => by simp [f₁, hn]).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ N₁) hs)
  have h2 : LSeriesSummable f₂ s :=
    (LSeriesSummable_congr s fun {n} hn => by simp [f₂, hn]).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ₁ hs)
  have hconv_eq : (fun n => (fStar N₁ χ₁ n : ℂ)) = LSeries.convolution f₁ f₂ :=
    funext (fStar_eq_convolution χ₁ hχ₁2)
  rw [hconv_eq]
  exact h1.convolution h2

public theorem abscissa_fStar_le_one {N₁ : ℕ} [NeZero N₁] (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) :
    LSeries.abscissaOfAbsConv (fun n => (fStar N₁ χ₁ n : ℂ)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx =>
    LSeriesSummable_fStar χ₁ hχ₁2 (by simpa using hx)

public theorem LSeries_fStar_eq {N₁ : ℕ} [NeZero N₁] (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (fStar N₁ χ₁ n : ℂ)) s =
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N₁) s * DirichletCharacter.LFunction χ₁ s := by
  let f₁ : ℕ → ℂ := fun m => if m = 0 then 0 else ((1 : DirichletCharacter ℂ N₁) (m : ZMod N₁))
  let f₂ : ℕ → ℂ := fun m => if m = 0 then 0 else χ₁ (m : ZMod N₁)
  have h1 : LSeriesSummable f₁ s :=
    (LSeriesSummable_congr s fun {n} hn => by simp [f₁, hn]).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ N₁) hs)
  have h2 : LSeriesSummable f₂ s :=
    (LSeriesSummable_congr s fun {n} hn => by simp [f₂, hn]).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ₁ hs)
  have hconv_eq : (fun n => (fStar N₁ χ₁ n : ℂ)) = LSeries.convolution f₁ f₂ :=
    funext (fStar_eq_convolution χ₁ hχ₁2)
  have hL1 : LSeries f₁ s = DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N₁) s := by
    rw [DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ N₁) hs]
    exact LSeries_congr (fun {n} hn => by simp [f₁, hn]) s
  have hL2 : LSeries f₂ s = DirichletCharacter.LFunction χ₁ s := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ₁ hs]
    exact LSeries_congr (fun {n} hn => by simp [f₂, hn]) s
  rw [hconv_eq, LSeries_convolution' h1 h2, hL1, hL2]

public theorem LSeriesSummable_selbergH {Z N₁ : ℕ} [NeZero N₁] (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (selbergH Z N₁ χ₁ n : ℂ)) s := by
  have hfs := LSeriesSummable_fStar χ₁ hχ₁2 hs
  have hle : ∀ n : ℕ, ‖(selbergH Z N₁ χ₁ n : ℂ)‖ ≤ (Z : ℝ) ^ 2 * ‖(fStar N₁ χ₁ n : ℂ)‖ := fun n => by
    have hcard : (selbergSupport Z N₁).card ≤ Z := by
      have h := Finset.card_filter_le (Finset.Icc 1 Z) (fun d => Squarefree d ∧ Nat.Coprime d N₁)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h; exact h
    have hsum : |∑ d ∈ selbergSupport Z N₁, if d ∣ n then selbergLambda Z N₁ χ₁ d else 0| ≤ (Z : ℝ) := by
      calc _ ≤ ∑ d ∈ selbergSupport Z N₁, |if d ∣ n then selbergLambda Z N₁ χ₁ d else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ selbergSupport Z N₁, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
            split_ifs
            · exact abs_selbergLambda_le_one χ₁ hχ₁2 d
            · norm_num
        _ = ((selbergSupport Z N₁).card : ℝ) := by simp
        _ ≤ (Z : ℝ) := by exact_mod_cast hcard
    have hsq : (∑ d ∈ selbergSupport Z N₁, if d ∣ n then selbergLambda Z N₁ χ₁ d else 0) ^ 2 ≤ (Z : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsum 2
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (selbergH_nonneg χ₁ hχ₁2 n),
      Real.norm_of_nonneg (fStar_nonneg N₁ χ₁ hχ₁2 n), selbergH, mul_comm ((Z : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left hsq (fStar_nonneg N₁ χ₁ hχ₁2 n)
  refine (hfs.norm.mul_left ((Z : ℝ) ^ 2)).of_norm_bounded fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hle n) (norm_nonneg _)

public theorem abscissa_selbergH_le_one {Z N₁ : ℕ} [NeZero N₁] (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) :
    LSeries.abscissaOfAbsConv (fun n => (selbergH Z N₁ χ₁ n : ℂ)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx =>
    LSeriesSummable_selbergH χ₁ hχ₁2 (by simpa using hx)

public theorem abscissa_selbergH_twist_le_one {Z N₁ N₂ : ℕ} [NeZero N₁]
    (χ₁ : DirichletCharacter ℂ N₁) (χ₂ : DirichletCharacter ℂ N₂) (hχ₁2 : χ₁ ^ 2 = 1) :
    LSeries.abscissaOfAbsConv (fun n => χ₂ (n : ZMod N₂) * (selbergH Z N₁ χ₁ n : ℂ)) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
  have hxC : 1 < (x : ℂ).re := by simpa using hx
  refine (LSeriesSummable_selbergH (Z := Z) χ₁ hχ₁2 hxC).norm.of_norm_bounded fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div, norm_mul]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (χ₂.norm_le_one _))
      (norm_nonneg _)

end

end

#print axioms real_char_im_zero
#print axioms sum_fStar_div_le_selbergS_all
#print axioms LSeriesSummable_fStar
#print axioms abscissa_fStar_le_one
#print axioms LSeries_fStar_eq
#print axioms LSeriesSummable_selbergH
#print axioms abscissa_selbergH_le_one
#print axioms abscissa_selbergH_twist_le_one

end ExactFlickerTheorem.RiemannHypothesis.Research.SelbergSieveSumUpperBoundEngine
