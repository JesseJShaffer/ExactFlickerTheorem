module

public import RiemannHypothesis.Research.CoupledDirichletIteratedDerivEngine
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine

open Complex Filter Set Topology
open scoped Classical BigOperators LSeries.notation
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere

@[expose] public section

/-!
# Selberg Quadratic Sieve Weights & Finite-Induction `LSeries` Engine (`GRH57b`)

Formalizes `fStar = 1 ⍟ χ₁` (`χ₁ ^ 2 = 1`), the pure finite-induction squarefree `LSeries`
Euler-factor lemma, optimal Selberg weights `selbergLambda`, quadratic form diagonalization
`selbergPolyG(1) = (selbergS)⁻¹`, `LSeries` factorizations of `selbergH` (untwisted and twisted),
and the critical-line bound `‖selbergPolyG (1/2 + t*I)‖ ≤ 4 * Z^2`.
-/

-- ============================================================================
-- SECTION 1: `fStar` ARITHMETIC WEIGHT AND BASIC PROPERTIES
-- ============================================================================

noncomputable def fStar (N₁ : ℕ) (χ₁ : DirichletCharacter ℂ N₁) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if Nat.Coprime n N₁ then ∑ d ∈ n.divisors, (χ₁ (d : ZMod N₁)).re else 0

private lemma quad_char_vals {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) (x : ZMod N₁) :
    (χ₁ x).im = 0 ∧ ((χ₁ x).re : ℂ) = χ₁ x ∧ (χ₁ x = 0 ∨ χ₁ x = 1 ∨ χ₁ x = -1) := by
  have hval : χ₁ x = 0 ∨ χ₁ x = 1 ∨ χ₁ x = -1 := by
    by_cases hu : IsUnit x
    · have hsq : χ₁ x ^ 2 = 1 := by calc χ₁ x ^ 2 = (χ₁ ^ 2) x := by rw [pow_two, pow_two, MulChar.mul_apply]
        _ = 1 := by rw [hχ₁2, MulChar.one_apply hu]
      exact (sq_eq_one_iff.mp hsq).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
    · exact Or.inl (χ₁.map_nonunit hu)
  rcases hval with h | h | h <;> simp [h]

private lemma sum_range_neg_one_pow_nonneg : ∀ k : ℕ, 0 ≤ ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j
  | 0 | 1 => by norm_num
  | m + 2 => by
    have ih := sum_range_neg_one_pow_nonneg m
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc,
      show (-1 : ℝ) ^ (m + 1) + (-1 : ℝ) ^ (m + 2) = 0 by rw [pow_succ]; ring, add_zero]
    exact ih

private lemma real_divSum_prime_pow {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 ≤ ∑ d ∈ (p ^ k).divisors, (χ₁ (d : ZMod N₁)).re := by
  rw [Nat.sum_divisors_prime_pow hp]; simp_rw [Nat.cast_pow, map_pow]
  rcases (quad_char_vals χ₁ hχ₁2 (p : ZMod N₁)).2.2 with h0 | h1 | hm1
  · rw [h0, Finset.sum_range_succ']; simp [zero_pow (Nat.succ_ne_zero _)]
  · simp_rw [h1, one_pow, Complex.one_re]; exact Finset.sum_nonneg fun _ _ => (by norm_num : (0 : ℝ) ≤ 1)
  · have hpow : ∀ j : ℕ, (((-1 : ℂ) ^ j).re : ℝ) = (-1 : ℝ) ^ j := fun j => by
      rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hm1, hpow]; exact sum_range_neg_one_pow_nonneg k

private lemma sum_divisors_mul_coprime {m n : ℕ} (hcop : Nat.Coprime m n) (g : ℕ → ℝ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  by_cases hm0 : m = 0; · subst hm0; simp
  by_cases hn0 : n = 0; · subst hn0; simp
  rw [← Finset.sum_product']; refine (Finset.sum_bij (fun x _ => x.1 * x.2)
    (fun x hx => by simp only [Finset.mem_product, Nat.mem_divisors] at hx ⊢; exact ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hm0 hn0⟩)
    (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq => by
      dsimp only at heq; simp only [Finset.mem_product, Nat.mem_divisors] at h₁ h₂
      have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
        ((Nat.Coprime.coprime_dvd_right h₂.2.1 (Nat.Coprime.coprime_dvd_left h₁.1.1 hcop)).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
        ((Nat.Coprime.coprime_dvd_right h₁.2.1 (Nat.Coprime.coprime_dvd_left h₂.1.1 hcop)).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
      exact Prod.ext ha_eq (Nat.mul_left_cancel (Nat.pos_of_ne_zero fun h0 => hm0 (zero_dvd_iff.mp (h0 ▸ h₁.1.1))) (ha_eq ▸ heq)))
    (fun d hd => by obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
                    exact ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hm0⟩, Nat.mem_divisors.mpr ⟨hb, hn0⟩⟩, rfl⟩)
    (fun _ _ => rfl)).symm

private lemma real_divSum_mul_of_coprime {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) {m n : ℕ} (hcop : Nat.Coprime m n) :
    ∑ d ∈ (m * n).divisors, (χ₁ (d : ZMod N₁)).re =
      (∑ d ∈ m.divisors, (χ₁ (d : ZMod N₁)).re) * (∑ d ∈ n.divisors, (χ₁ (d : ZMod N₁)).re) := by
  have hmul : ∀ a b : ℕ, (χ₁ ((a * b : ℕ) : ZMod N₁)).re = (χ₁ (a : ZMod N₁)).re * (χ₁ (b : ZMod N₁)).re := fun a b => by
    rw [Nat.cast_mul, map_mul, Complex.mul_re, (quad_char_vals χ₁ hχ₁2 _).1, (quad_char_vals χ₁ hχ₁2 _).1, mul_zero, sub_zero]
  rw [sum_divisors_mul_coprime hcop, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hmul a b, Finset.sum_mul_sum]

public theorem fStar_one (N₁ : ℕ) (χ₁ : DirichletCharacter ℂ N₁) : fStar N₁ χ₁ 1 = 1 := by
  unfold fStar; simp

public theorem fStar_nonneg (N₁ : ℕ) (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) (n : ℕ) :
    0 ≤ fStar N₁ χ₁ n := by
  have hdiv : ∀ m : ℕ, 0 ≤ ∑ d ∈ m.divisors, (χ₁ (d : ZMod N₁)).re := fun m => by
    induction m using Nat.recOnPrimePow with
    | zero | one => simp
    | prime_pow_mul a p k hp hpa _ ha =>
      rw [real_divSum_mul_of_coprime χ₁ hχ₁2 ((hp.coprime_iff_not_dvd.mpr hpa).pow_left k)]
      exact mul_nonneg (real_divSum_prime_pow χ₁ hχ₁2 hp k) ha
  unfold fStar; split_ifs; exacts [le_rfl, hdiv n, le_rfl]

public theorem fStar_mul_char_eq_self {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) (n : ℕ) : (fStar N₁ χ₁ n : ℂ) * χ₁ (n : ZMod N₁) = (fStar N₁ χ₁ n : ℂ) := by
  by_cases hn0 : n = 0; · subst hn0; simp [fStar]
  by_cases hcop : Nat.Coprime n N₁
  · have hfC : (fStar N₁ χ₁ n : ℂ) = ∑ d ∈ n.divisors, χ₁ (d : ZMod N₁) := by
      unfold fStar; split_ifs; push_cast; exact Finset.sum_congr rfl fun d _ => (quad_char_vals χ₁ hχ₁2 (d : ZMod N₁)).2.1
    rw [hfC, Finset.sum_mul]
    have hswap : ∑ d ∈ n.divisors, χ₁ (d : ZMod N₁) * χ₁ (n : ZMod N₁) = ∑ d ∈ n.divisors, χ₁ ((n / d : ℕ) : ZMod N₁) :=
      Finset.sum_congr rfl fun d hd => by
        have hsq_d : χ₁ (d : ZMod N₁) * χ₁ (d : ZMod N₁) = 1 := by
          rw [← MulChar.mul_apply, ← pow_two, hχ₁2, MulChar.one_apply ((ZMod.isUnit_iff_coprime d N₁).mpr (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)))]
        conv_lhs => rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), Nat.cast_mul, map_mul, ← mul_assoc, hsq_d, one_mul]
    rw [hswap]; exact (Nat.sum_divisorsAntidiagonal (fun _ y => χ₁ (y : ZMod N₁)) (n := n)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun _ y => χ₁ (y : ZMod N₁)) (n := n))
  · unfold fStar; split_ifs; simp

public theorem fStar_eq_convolution {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) (n : ℕ) :
    (fStar N₁ χ₁ n : ℂ) = LSeries.convolution (fun m => if m = 0 then 0 else ((1 : DirichletCharacter ℂ N₁) (m : ZMod N₁)))
      (fun m => if m = 0 then 0 else χ₁ (m : ZMod N₁)) n := by
  by_cases hn0 : n = 0; · subst hn0; simp [fStar]
  rw [LSeries.convolution_def]; by_cases hcop : Nat.Coprime n N₁
  · have hfC : (fStar N₁ χ₁ n : ℂ) = ∑ d ∈ n.divisors, χ₁ (d : ZMod N₁) := by
      unfold fStar; split_ifs; push_cast; exact Finset.sum_congr rfl fun d _ => (quad_char_vals χ₁ hχ₁2 (d : ZMod N₁)).2.1
    rw [hfC, eq_comm]; refine (Finset.sum_congr rfl (fun p hp => by
      have hpne := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
      have hu1 := (ZMod.isUnit_iff_coprime p.1 N₁).mpr (hcop.coprime_dvd_left ⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩)
      simp only [hpne.1, hpne.2, ↓reduceIte, MulChar.one_apply hu1, one_mul])).trans (Nat.sum_divisorsAntidiagonal' (fun _ y => χ₁ (y : ZMod N₁)) (n := n))
  · have hf0 : (fStar N₁ χ₁ n : ℂ) = 0 := by unfold fStar; split_ifs; simp
    rw [hf0, eq_comm]; refine Finset.sum_eq_zero fun p hp => ?_
    have hpne := Nat.ne_zero_of_mem_divisorsAntidiagonal hp; simp only [hpne.1, hpne.2, ↓reduceIte]
    by_cases h1 : Nat.Coprime p.1 N₁
    · rw [χ₁.map_nonunit (fun hu => hcop ((Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ h1.mul_left ((ZMod.isUnit_iff_coprime p.2 N₁).mp hu))), mul_zero]
    · rw [(1 : DirichletCharacter ℂ N₁).map_nonunit (fun hu => h1 ((ZMod.isUnit_iff_coprime p.1 N₁).mp hu)), zero_mul]

-- ============================================================================
-- SECTION 2: PURE FINITE-INDUCTION SQUAREFREE `LSeries` EULER-FACTOR LEMMA
-- ============================================================================

private def primeEulerKernel (a b : ℕ → ℂ) (p n : ℕ) : ℂ :=
  if n = p then a p + b p else if n = p ^ 2 then -(a p * b p) else 0

private lemma antidiag_sum_filter_dvd_fst {a b : ℕ → ℂ} (hamul : ∀ m n : ℕ, a (m * n) = a m * a n)
    {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn0 : n ≠ 0) :
    ∑ q ∈ n.divisorsAntidiagonal.filter (fun q => p ∣ q.1), a q.1 * b q.2 = a p * (a ⍟ b) (n / p) := by
  have hnp0 : n / p ≠ 0 := fun h0 => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn)
    ((Nat.div_eq_zero_iff.mp h0).resolve_left hp.ne_zero).not_ge
  have hnp_mul : p * (n / p) = n := Nat.mul_div_cancel' hpn
  rw [LSeries.convolution_def, Finset.mul_sum]
  refine (Finset.sum_bij (fun q _ => (p * q.1, q.2))
    (fun q hq => Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [mul_assoc, (Nat.mem_divisorsAntidiagonal.mp hq).1, hnp_mul], hn0⟩, dvd_mul_right p q.1⟩)
    (fun _ _ _ _ h => Prod.ext (Nat.mul_left_cancel hp.pos (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (fun q hq => by simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hq
                    exact ⟨(q.1 / p, q.2), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_left_cancel hp.pos (by rw [hnp_mul, ← mul_assoc, Nat.mul_div_cancel' hq.2, hq.1.1]), hnp0⟩, Prod.ext (Nat.mul_div_cancel' hq.2) rfl⟩)
    (fun q _ => by rw [hamul p q.1]; ring)).symm

private lemma convolution_prime_recurrence {a b : ℕ → ℂ}
    (hamul : ∀ m n : ℕ, a (m * n) = a m * a n) (hbmul : ∀ m n : ℕ, b (m * n) = b m * b n)
    {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn0 : n ≠ 0) :
    (a ⍟ b) n = (a p + b p) * (a ⍟ b) (n / p) - (if p ^ 2 ∣ n then (a p * b p) * (a ⍟ b) (n / p ^ 2) else 0) := by
  let F : ℕ × ℕ → ℂ := fun q => a q.1 * b q.2
  let S₁ := n.divisorsAntidiagonal.filter (fun q => p ∣ q.1); let S₂ := n.divisorsAntidiagonal.filter (fun q => p ∣ q.2)
  have hunion : S₁ ∪ S₂ = n.divisorsAntidiagonal := by
    ext q; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    exact ⟨fun h => h.elim And.left And.left, fun hq => (hp.dvd_mul.mp (hq.1.symm ▸ hpn)).elim (fun h => Or.inl ⟨hq, h⟩) (fun h => Or.inr ⟨hq, h⟩)⟩
  have hUI := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := F); rw [hunion] at hUI
  have hS1 : ∑ q ∈ S₁, F q = a p * (a ⍟ b) (n / p) := antidiag_sum_filter_dvd_fst hamul hp hpn hn0
  have hS2 : ∑ q ∈ S₂, F q = b p * (a ⍟ b) (n / p) := by
    have hswap : ∑ q ∈ S₂, F q = ∑ q ∈ n.divisorsAntidiagonal.filter (fun q => p ∣ q.1), b q.1 * a q.2 :=
      Finset.sum_bij (fun q _ => (q.2, q.1)) (fun q hq => by simp only [S₂, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hq ⊢; exact ⟨⟨by rw [mul_comm, hq.1.1], hn0⟩, hq.2⟩)
        (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun q hq => by simp only [S₂, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hq ⊢; exact ⟨(q.2, q.1), ⟨⟨by rw [mul_comm, hq.1.1], hn0⟩, hq.2⟩, rfl⟩)
        (fun _ _ => mul_comm _ _)
    rw [hswap, antidiag_sum_filter_dvd_fst hbmul hp hpn hn0]; simp only [LSeries.convolution, mul_comm]
  have hInter : ∑ q ∈ S₁ ∩ S₂, F q = if p ^ 2 ∣ n then (a p * b p) * (a ⍟ b) (n / p ^ 2) else 0 := by
    by_cases hp2 : p ^ 2 ∣ n
    · simp only [hp2, ↓reduceIte]; have hnp2_mul : p ^ 2 * (n / p ^ 2) = n := Nat.mul_div_cancel' hp2
      have hnp20 : n / p ^ 2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hnp2_mul; exact hn0 hnp2_mul.symm
      rw [LSeries.convolution_def, Finset.mul_sum]; refine (Finset.sum_bij (fun q _ => (p * q.1, p * q.2))
        (fun q hq => by have hprod : (p * q.1) * (p * q.2) = n := by rw [show (p * q.1) * (p * q.2) = p ^ 2 * (q.1 * q.2) by rw [pow_two]; ring, (Nat.mem_divisorsAntidiagonal.mp hq).1, hnp2_mul]
                        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hprod, hn0⟩, dvd_mul_right p q.1⟩, Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hprod, hn0⟩, dvd_mul_right p q.2⟩⟩)
        (fun _ _ _ _ h => Prod.ext (Nat.mul_left_cancel hp.pos (Prod.mk.inj h).1) (Nat.mul_left_cancel hp.pos (Prod.mk.inj h).2))
        (fun q hq => by simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hq
                        exact ⟨(q.1 / p, q.2 / p), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_left_cancel (pow_pos hp.pos 2) (by rw [hnp2_mul, show p ^ 2 * ((q.1 / p) * (q.2 / p)) = (p * (q.1 / p)) * (p * (q.2 / p)) by rw [pow_two]; ring, Nat.mul_div_cancel' hq.1.2, Nat.mul_div_cancel' hq.2.2, hq.1.1.1]), hnp20⟩, Prod.ext (Nat.mul_div_cancel' hq.1.2) (Nat.mul_div_cancel' hq.2.2)⟩)
        (fun q _ => by dsimp only [F]; rw [hamul p q.1, hbmul p q.2]; ring)).symm
    · have hempty : S₁ ∩ S₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
        simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hq
        exact hp2 (hq.1.1.1 ▸ pow_two p ▸ mul_dvd_mul hq.1.2 hq.2.2)
      simp only [hp2, ↓reduceIte, hempty, Finset.sum_empty]
  conv_lhs => rw [LSeries.convolution_def]; change ∑ q ∈ n.divisorsAntidiagonal, F q
  linear_combination hUI + hS1 + hS2 - hInter

private lemma convolution_primeEulerKernel_filter {a b : ℕ → ℂ}
    (hamul : ∀ m n : ℕ, a (m * n) = a m * a n) (hbmul : ∀ m n : ℕ, b (m * n) = b m * b n)
    {p d : ℕ} (hp : p.Prime) (hpd : Nat.Coprime p d) (n : ℕ) :
    LSeries.convolution (primeEulerKernel a b p) (fun m => if d ∣ m then (a ⍟ b) m else 0) n = if p * d ∣ n then (a ⍟ b) n else 0 := by
  by_cases hn0 : n = 0; · subst hn0; simp
  rw [LSeries.convolution_def]; dsimp only
  rw [Nat.sum_divisorsAntidiagonal (fun x y => primeEulerKernel a b p x * if d ∣ y then (a ⍟ b) y else 0) (n := n)]
  have hp_ne_p2 : p ≠ p ^ 2 := by nlinarith [hp.two_le]
  have hsplit : ∀ x : ℕ, primeEulerKernel a b p x * (if d ∣ n / x then (a ⍟ b) (n / x) else 0) =
      (if x = p then (a p + b p) * (if d ∣ n / p then (a ⍟ b) (n / p) else 0) else 0) + (if x = p ^ 2 then -(a p * b p) * (if d ∣ n / p ^ 2 then (a ⍟ b) (n / p ^ 2) else 0) else 0) := fun x => by
    unfold primeEulerKernel; by_cases hxp : x = p
    · subst hxp; simp [hp_ne_p2]
    · by_cases hxp2 : x = p ^ 2
      · subst hxp2; simp [hp_ne_p2.symm]
      · simp [hxp, hxp2]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Nat.mem_divisors]
  simp only [hn0, ne_eq, not_false_eq_true, and_true]
  by_cases hdn : d ∣ n
  · by_cases hpn : p ∣ n
    · have hpdn := hpd.mul_dvd_of_dvd_of_dvd hpn hdn; have hd_np := hpd.symm.dvd_of_dvd_mul_left (Nat.mul_div_cancel' hpn ▸ hdn)
      simp only [hpn, hd_np, hpdn, ↓reduceIte]; have hrec := convolution_prime_recurrence hamul hbmul hp hpn hn0
      by_cases hp2n : p ^ 2 ∣ n
      · have hd_np2 := (hpd.pow_left 2).symm.dvd_of_dvd_mul_left (Nat.mul_div_cancel' hp2n ▸ hdn)
        simp only [hp2n, hd_np2, ↓reduceIte] at hrec ⊢; linear_combination -hrec
      · simp only [hp2n, ↓reduceIte, sub_zero] at hrec ⊢; rw [add_zero]; exact hrec.symm
    · have hnp2n : ¬ p ^ 2 ∣ n := fun h => hpn ((dvd_pow_self p (by norm_num)).trans h)
      have hnpdn : ¬ p * d ∣ n := fun h => hpn (dvd_of_mul_right_dvd h)
      simp only [hpn, hnp2n, hnpdn, ↓reduceIte, add_zero]
  · have hnpd : ¬ p * d ∣ n := fun h => hdn (dvd_of_mul_left_dvd h)
    have hnd_np : p ∣ n → ¬ d ∣ n / p := fun hpn h => hdn (Nat.mul_div_cancel' hpn ▸ dvd_mul_of_dvd_right h p)
    have hnd_np2 : p ^ 2 ∣ n → ¬ d ∣ n / p ^ 2 := fun hp2n h => hdn (Nat.mul_div_cancel' hp2n ▸ dvd_mul_of_dvd_right h (p ^ 2))
    by_cases hpn : p ∣ n <;> by_cases hp2n : p ^ 2 ∣ n <;> simp [hpn, hp2n, hnpd, hnd_np, hnd_np2]

private lemma LSeriesSummable_primeEulerKernel (a b : ℕ → ℂ) (p : ℕ) (s : ℂ) :
    LSeriesSummable (primeEulerKernel a b p) s := by
  have hterm : LSeries.term (primeEulerKernel a b p) s =
      (fun n => if n = p then LSeries.term (primeEulerKernel a b p) s p else 0) +
      (fun n => if n = p ^ 2 ∧ p ^ 2 ≠ p then LSeries.term (primeEulerKernel a b p) s (p ^ 2) else 0) := by
    have hfalse : ¬(p = p ^ 2 ∧ p ^ 2 ≠ p) := fun ⟨h, h'⟩ => h' h.symm
    ext n; by_cases h1 : n = p
    · subst h1; simp [hfalse]
    · by_cases h2 : n = p ^ 2
      · have hp2 : p ^ 2 ≠ p := h2 ▸ h1; simp [h2, hp2]
      · simp [LSeries.term, primeEulerKernel, h1, h2]
  unfold LSeriesSummable; rw [hterm]; refine (hasSum_ite_eq p _).summable.add ?_
  by_cases hp2 : p ^ 2 = p
  · simp [hp2]
  · simpa [hp2] using (hasSum_ite_eq (p ^ 2) _).summable

private lemma LSeries_primeEulerKernel (a b : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    LSeries (primeEulerKernel a b p) s = (a p + b p) * (p : ℂ) ^ (-s) - a p * b p * (p : ℂ) ^ (-(2 * s)) := by
  have hp0 := hp.ne_zero; have hp20 := pow_ne_zero 2 hp0; have hp_ne_p2 : p ≠ p ^ 2 := by nlinarith [hp.two_le]
  have hterm : LSeries.term (primeEulerKernel a b p) s =
      (fun n => if n = p then (a p + b p) * (p : ℂ) ^ (-s) else 0) +
      (fun n => if n = p ^ 2 then -(a p * b p) * (p : ℂ) ^ (-(2 * s)) else 0) := by
    ext n
    have hp2_cpow : ((p ^ 2 : ℕ) : ℂ) ^ (-s) = (p : ℂ) ^ (-(2 * s)) := by
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      rw [show ((p ^ 2 : ℕ) : ℂ) = (((p : ℝ) : ℂ) * ((p : ℝ) : ℂ)) by rw [pow_two]; push_cast; rfl,
        Complex.ofReal_mul_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast, ← Complex.cpow_add _ _ hpC]
      congr 1; ring
    by_cases h1 : n = p
    · subst h1; simp [LSeries.term_of_ne_zero hp0, primeEulerKernel, hp_ne_p2, div_eq_mul_inv, Complex.cpow_neg]
    · by_cases h2 : n = p ^ 2
      · rw [h2, LSeries.term_of_ne_zero hp20, div_eq_mul_inv, ← Complex.cpow_neg, hp2_cpow]; simp [primeEulerKernel, hp_ne_p2.symm]
      · simp [LSeries.term, primeEulerKernel, h1, h2]
  simp only [LSeries, hterm, Pi.add_apply]; rw [((hasSum_ite_eq p _).add (hasSum_ite_eq (p ^ 2) _)).tsum_eq]; ring

private lemma LSeriesSummable_filter_dvd {a b : ℕ → ℂ} {s : ℂ}
    (ha_sum : LSeriesSummable a s) (hb_sum : LSeriesSummable b s) (d : ℕ) :
    LSeriesSummable (fun n => if d ∣ n then (a ⍟ b) n else 0) s :=
  (ha_sum.convolution hb_sum).norm.of_norm_bounded fun n => LSeries.norm_term_le s (by by_cases h : d ∣ n <;> simp [h])

private lemma LSeries_filter_prod_primes_eq {a b : ℕ → ℂ}
    (hamul : ∀ m n : ℕ, a (m * n) = a m * a n) (hbmul : ∀ m n : ℕ, b (m * n) = b m * b n)
    {s : ℂ} (ha_sum : LSeriesSummable a s) (hb_sum : LSeriesSummable b s)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    LSeries (fun n => if (∏ p ∈ S, p) ∣ n then (a ⍟ b) n else 0) s = LSeries a s * LSeries b s *
      ∏ p ∈ S, ((a p + b p) * (p : ℂ) ^ (-s) - a p * b p * (p : ℂ) ^ (-(2 * s))) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd, ↓reduceIte, mul_one]; exact LSeries_convolution' ha_sum hb_sum
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hpd := Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hS' q hq)).mpr (fun heq => hpS (heq ▸ hq))
    have hconv : (fun n => if (∏ q ∈ insert p S, q) ∣ n then (a ⍟ b) n else 0) =
        LSeries.convolution (primeEulerKernel a b p) (fun n => if (∏ q ∈ S, q) ∣ n then (a ⍟ b) n else 0) := by
      ext n; rw [Finset.prod_insert hpS]; exact (convolution_primeEulerKernel_filter hamul hbmul hp hpd n).symm
    rw [hconv, LSeries_convolution' (LSeriesSummable_primeEulerKernel a b p s)
      (LSeriesSummable_filter_dvd ha_sum hb_sum _), LSeries_primeEulerKernel a b hp s, ih hS', Finset.prod_insert hpS]; ring

public theorem LSeries_filter_dvd_convolution_eq {a b : ℕ → ℂ}
    (hamul : ∀ m n : ℕ, a (m * n) = a m * a n) (hbmul : ∀ m n : ℕ, b (m * n) = b m * b n)
    {s : ℂ} (ha_sum : LSeriesSummable a s) (hb_sum : LSeriesSummable b s) {d : ℕ} (hd_sq : Squarefree d) :
    LSeries (fun n => if d ∣ n then (a ⍟ b) n else 0) s = LSeries a s * LSeries b s *
      ∏ p ∈ d.primeFactors, ((a p + b p) * (p : ℂ) ^ (-s) - a p * b p * (p : ℂ) ^ (-(2 * s))) := by
  have hprod := LSeries_filter_prod_primes_eq hamul hbmul ha_sum hb_sum d.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rwa [Nat.prod_primeFactors_of_squarefree hd_sq] at hprod

-- ============================================================================
-- SECTION 3: SELBERG SIEVE WEIGHTS, DIAGONALIZATION, `LSeries` & NORM BOUND
-- ============================================================================

def selbergSupport (Z N₁ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Z).filter (fun d => Squarefree d ∧ Nat.Coprime d N₁)

noncomputable def selbergG (N₁ : ℕ) (χ₁ : DirichletCharacter ℂ N₁) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((1 + (χ₁ (p : ZMod N₁)).re) / (p : ℝ) - (χ₁ (p : ZMod N₁)).re / ((p : ℝ) ^ 2))

noncomputable def selbergHStar (N₁ : ℕ) (χ₁ : DirichletCharacter ℂ N₁) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, selbergG N₁ χ₁ p / (1 - selbergG N₁ χ₁ p)

noncomputable def selbergS (Z N₁ : ℕ) (χ₁ : DirichletCharacter ℂ N₁) : ℝ :=
  ∑ m ∈ selbergSupport Z N₁, selbergHStar N₁ χ₁ m

noncomputable def selbergLambda (Z N₁ : ℕ) (χ₁ : DirichletCharacter ℂ N₁) (d : ℕ) : ℝ :=
  if d ∈ selbergSupport Z N₁ then (ArithmeticFunction.moebius d : ℝ) / (selbergG N₁ χ₁ d * selbergS Z N₁ χ₁) *
    ∑ m ∈ (selbergSupport Z N₁).filter (fun m => d ∣ m), selbergHStar N₁ χ₁ m else 0

noncomputable def selbergH (Z N₁ : ℕ) (χ₁ : DirichletCharacter ℂ N₁) (n : ℕ) : ℝ :=
  fStar N₁ χ₁ n * (∑ d ∈ selbergSupport Z N₁, if d ∣ n then selbergLambda Z N₁ χ₁ d else 0) ^ 2

noncomputable def selbergPolyG (Z N₁ : ℕ) (χ₁ : DirichletCharacter ℂ N₁) (s : ℂ) : ℂ :=
  ∑ d₁ ∈ selbergSupport Z N₁, ∑ d₂ ∈ selbergSupport Z N₁,
    ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) *
      ∏ p ∈ (Nat.lcm d₁ d₂).primeFactors, ((1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-s) - χ₁ (p : ZMod N₁) * (p : ℂ) ^ (-(2 * s)))

noncomputable def selbergPolyGTwist (Z N₁ N₂ : ℕ) (χ₁ : DirichletCharacter ℂ N₁) (χ₂ : DirichletCharacter ℂ N₂) (s : ℂ) : ℂ :=
  ∑ d₁ ∈ selbergSupport Z N₁, ∑ d₂ ∈ selbergSupport Z N₁,
    ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) *
      ∏ p ∈ (Nat.lcm d₁ d₂).primeFactors,
        (χ₂ (p : ZMod N₂) * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-s) - (χ₂ (p : ZMod N₂) ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * s)))

private lemma mem_selbergSupport_dvd {Z N₁ d m : ℕ} (hd : d ∈ selbergSupport Z N₁) (hmd : m ∣ d) :
    m ∈ selbergSupport Z N₁ := by
  simp only [selbergSupport, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by subst h; rw [zero_dvd_iff] at hmd; linarith)
  exact ⟨⟨hm_pos, (Nat.le_of_dvd (by linarith) hmd).trans hd.1.2⟩, hd.2.1.squarefree_of_dvd hmd, hd.2.2.coprime_dvd_left hmd⟩

private lemma one_mem_selbergSupport {Z N₁ : ℕ} (hZ : 1 ≤ Z) : 1 ∈ selbergSupport Z N₁ := by
  simp [selbergSupport, hZ]

private lemma selbergG_prime_bounds {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) {p : ℕ} (hp : p.Prime) :
    0 < selbergG N₁ χ₁ p ∧ selbergG N₁ χ₁ p < 1 ∧ 0 < selbergHStar N₁ χ₁ p ∧
      (1 + (χ₁ (p : ZMod N₁)).re) / (p : ℝ) ≤ selbergHStar N₁ χ₁ p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
  have hg_def : selbergG N₁ χ₁ p = (1 + (χ₁ (p : ZMod N₁)).re) / (p : ℝ) - (χ₁ (p : ZMod N₁)).re / ((p : ℝ) ^ 2) := by
    simp [selbergG, hp.primeFactors]
  have hh_def : selbergHStar N₁ χ₁ p = selbergG N₁ χ₁ p / (1 - selbergG N₁ χ₁ p) := by simp [selbergHStar, hp.primeFactors]
  rcases (quad_char_vals χ₁ hχ₁2 (p : ZMod N₁)).2.2 with h0 | h1 | hm1
  · have hre : (χ₁ (p : ZMod N₁)).re = 0 := by simp [h0]
    have hg : selbergG N₁ χ₁ p = 1 / (p : ℝ) := by rw [hg_def, hre]; ring
    have hg0 : 0 < selbergG N₁ χ₁ p := by rw [hg]; positivity
    have hg1 : selbergG N₁ χ₁ p < 1 := by rw [hg, div_lt_one hp_pos]; linarith
    refine ⟨hg0, hg1, by rw [hh_def]; exact div_pos hg0 (sub_pos.mpr hg1), ?_⟩
    rw [hre, hh_def, hg, add_zero, div_le_div_iff₀ hp_pos (sub_pos.mpr (by rw [div_lt_one hp_pos]; linarith))]
    nlinarith [one_div_mul_cancel hp_pos.ne', div_pos one_pos hp_pos]
  · have hre : (χ₁ (p : ZMod N₁)).re = 1 := by simp [h1]
    have hg : selbergG N₁ χ₁ p = (2 * (p : ℝ) - 1) / (p : ℝ) ^ 2 := by rw [hg_def, hre]; field_simp; ring
    have hg0 : 0 < selbergG N₁ χ₁ p := by rw [hg]; exact div_pos (by linarith) hp2_pos
    have hg1 : selbergG N₁ χ₁ p < 1 := by rw [hg, div_lt_one hp2_pos]; nlinarith
    have hh_simp : selbergHStar N₁ χ₁ p = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
      rw [hh_def, hg, show 1 - (2 * (p : ℝ) - 1) / (p : ℝ) ^ 2 = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 by field_simp; ring]
      field_simp [hp_pos.ne', (sub_pos.mpr (by linarith : (1 : ℝ) < p)).ne']
    refine ⟨hg0, hg1, by rw [hh_def]; exact div_pos hg0 (sub_pos.mpr hg1), ?_⟩
    rw [hre, hh_simp, div_le_div_iff₀ hp_pos (sq_pos_of_pos (by linarith))]; nlinarith
  · have hre : (χ₁ (p : ZMod N₁)).re = -1 := by simp [hm1]
    have hg : selbergG N₁ χ₁ p = 1 / (p : ℝ) ^ 2 := by rw [hg_def, hre]; ring
    have hg0 : 0 < selbergG N₁ χ₁ p := by rw [hg]; positivity
    have hh0 : 0 < selbergHStar N₁ χ₁ p := by rw [hh_def]; exact div_pos hg0 (sub_pos.mpr (by rw [hg, div_lt_one hp2_pos]; nlinarith))
    exact ⟨hg0, by rw [hg, div_lt_one hp2_pos]; nlinarith, hh0, by rw [hre]; simp only [add_neg_cancel, zero_div]; exact hh0.le⟩

private lemma selbergG_pos {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) (d : ℕ) : 0 < selbergG N₁ χ₁ d := by
  unfold selbergG; refine Finset.prod_pos fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  simpa [selbergG, hp'.primeFactors] using (selbergG_prime_bounds χ₁ hχ₁2 hp').1

private lemma selbergHStar_pos {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) (d : ℕ) : 0 < selbergHStar N₁ χ₁ d := by
  unfold selbergHStar; refine Finset.prod_pos fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  simpa [selbergHStar, hp'.primeFactors] using (selbergG_prime_bounds χ₁ hχ₁2 hp').2.2.1

private lemma selbergHStar_mul_of_coprime {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) {a b : ℕ} (hab : Nat.Coprime a b) :
    selbergHStar N₁ χ₁ (a * b) = selbergHStar N₁ χ₁ a * selbergHStar N₁ χ₁ b := by
  unfold selbergHStar; rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]

private lemma primeFactors_lcm_eq_union {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p; simp only [Nat.mem_primeFactors, Finset.mem_union, Nat.lcm_ne_zero ha hb, ha, hb, ne_eq, not_false_eq_true, and_true]
  exact ⟨fun ⟨hp, hpl⟩ => (hp.dvd_mul.mp (hpl.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)))).elim
    (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩),
    fun h => h.elim (fun ⟨hp, h⟩ => ⟨hp, h.trans (Nat.dvd_lcm_left a b)⟩) (fun ⟨hp, h⟩ => ⟨hp, h.trans (Nat.dvd_lcm_right a b)⟩)⟩

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) : Squarefree (Nat.lcm a b) := by
  have hlcm_eq : a * (b / b.gcd a) = Nat.lcm a b :=
    Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha.ne_zero))
      (by calc a.gcd b * (a * (b / b.gcd a)) = a * (b.gcd a * (b / b.gcd a)) := by rw [Nat.gcd_comm]; ring
        _ = a * b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left b a)]
        _ = a.gcd b * a.lcm b := (Nat.gcd_mul_lcm a b).symm)
  rw [← hlcm_eq, Nat.squarefree_mul (Nat.coprime_div_gcd_of_squarefree hb).symm]
  exact ⟨ha, hb.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left b a))⟩

private lemma prod_one_add_eq_sum_divisors_prod (f : ℕ → ℝ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1 + f p) = ∑ t ∈ (∏ p ∈ S, p).divisors, ∏ p ∈ t.primeFactors, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hpd := Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hS q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hpS (heq ▸ hq))
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)),
      sum_divisors_mul_coprime hpd]
    have hmul : ∀ a ∈ p.divisors, ∀ b ∈ (∏ q ∈ S, q).divisors,
        (∏ q ∈ (a * b).primeFactors, f q) = (∏ q ∈ a.primeFactors, f q) * (∏ q ∈ b.primeFactors, f q) := fun a ha b hb => by
      have h12 := (hpd.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right (Nat.dvd_of_mem_divisors hb)
      rw [h12.primeFactors_mul, Finset.prod_union h12.disjoint_primeFactors]
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hmul a ha b hb, ← Finset.sum_mul_sum]
    congr 1; rw [← pow_one p, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one]; simp [hp.primeFactors]

private lemma selberg_prime_ratio_identities {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) :
    (selbergG N₁ χ₁ p / (1 - selbergG N₁ χ₁ p)) /
        ((1 + (χ₁ (p : ZMod N₁)).re) / (p : ℝ) - (χ₁ (p : ZMod N₁)).re / ((p : ℝ) ^ 2)) =
      1 + selbergHStar N₁ χ₁ p ∧
    ((1 + (χ₁ (p : ZMod N₁)).re) / (p : ℝ) - (χ₁ (p : ZMod N₁)).re / ((p : ℝ) ^ 2))⁻¹ =
      1 + (selbergHStar N₁ χ₁ p)⁻¹ := by
  obtain ⟨hg0, hg1, _, _⟩ := selbergG_prime_bounds χ₁ hχ₁2 hp
  have hgp : (1 + (χ₁ (p : ZMod N₁)).re) / (p : ℝ) - (χ₁ (p : ZMod N₁)).re / ((p : ℝ) ^ 2) = selbergG N₁ χ₁ p := by
    simp [selbergG, hp.primeFactors]
  have hhp : selbergHStar N₁ χ₁ p = selbergG N₁ χ₁ p / (1 - selbergG N₁ χ₁ p) := by simp [selbergHStar, hp.primeFactors]
  rw [hgp, hhp]; constructor <;> · field_simp [hg0.ne', (sub_pos.mpr hg1).ne']; ring

private lemma selbergHStar_div_selbergG_eq_sum {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1)
    {d : ℕ} (hd : Squarefree d) : selbergHStar N₁ χ₁ d / selbergG N₁ χ₁ d = ∑ t ∈ d.divisors, selbergHStar N₁ χ₁ t := by
  have h1 : selbergHStar N₁ χ₁ d / selbergG N₁ χ₁ d = ∏ p ∈ d.primeFactors, (1 + selbergHStar N₁ χ₁ p) := by
    unfold selbergHStar selbergG; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p hp => (selberg_prime_ratio_identities χ₁ hχ₁2 (Nat.prime_of_mem_primeFactors hp)).1
  rw [h1, prod_one_add_eq_sum_divisors_prod _ d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp),
    Nat.prod_primeFactors_of_squarefree hd]
  exact Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun p hp => by
    simp [selbergHStar, (Nat.prime_of_mem_primeFactors hp).primeFactors]

private lemma inv_selbergG_eq_sum_inv_selbergHStar {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1)
    {d : ℕ} (hd : Squarefree d) : (selbergG N₁ χ₁ d)⁻¹ = ∑ m ∈ d.divisors, (selbergHStar N₁ χ₁ m)⁻¹ := by
  have h1 : (selbergG N₁ χ₁ d)⁻¹ = ∏ p ∈ d.primeFactors, (1 + (selbergHStar N₁ χ₁ p)⁻¹) := by
    unfold selbergG; rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p hp => (selberg_prime_ratio_identities χ₁ hχ₁2 (Nat.prime_of_mem_primeFactors hp)).2
  rw [h1, prod_one_add_eq_sum_divisors_prod _ d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp),
    Nat.prod_primeFactors_of_squarefree hd]
  refine Finset.sum_congr rfl fun m _ => ?_; unfold selbergHStar; rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p hp => by simp [(Nat.prime_of_mem_primeFactors hp).primeFactors]

public theorem selbergS_ge_one {Z N₁ : ℕ} (hZ : 1 ≤ Z) (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) :
    1 ≤ selbergS Z N₁ χ₁ := by
  unfold selbergS; rw [← (by simp [selbergHStar] : selbergHStar N₁ χ₁ 1 = 1)]
  exact Finset.single_le_sum (fun m _ => (selbergHStar_pos χ₁ hχ₁2 m).le) (one_mem_selbergSupport hZ)

public theorem selbergLambda_one {Z N₁ : ℕ} (hZ : 1 ≤ Z) (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) :
    selbergLambda Z N₁ χ₁ 1 = 1 := by
  have hS_pos := lt_of_lt_of_le zero_lt_one (selbergS_ge_one hZ χ₁ hχ₁2)
  have hfilt : (selbergSupport Z N₁).filter (fun m => 1 ∣ m) = selbergSupport Z N₁ := by ext m; simp
  unfold selbergLambda; simp only [one_mem_selbergSupport hZ, ↓reduceIte, hfilt]
  rw [(by simp [selbergG] : selbergG N₁ χ₁ 1 = 1), (by simp : (ArithmeticFunction.moebius 1 : ℝ) = 1),
    one_mul, ← selbergS, one_div, inv_mul_cancel₀ hS_pos.ne']

public theorem abs_selbergLambda_le_one {Z N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) (d : ℕ) :
    |selbergLambda Z N₁ χ₁ d| ≤ 1 := by
  unfold selbergLambda; split_ifs with hd
  · have hd_info := Finset.mem_filter.mp hd; have hd_Icc := Finset.mem_Icc.mp hd_info.1
    have hS_pos := lt_of_lt_of_le zero_lt_one (selbergS_ge_one (hd_Icc.1.trans hd_Icc.2) χ₁ hχ₁2)
    let K := (selbergSupport (Z / d) N₁).filter (fun k => Nat.Coprime d k)
    have hsum_m : ∑ m ∈ (selbergSupport Z N₁).filter (fun m => d ∣ m), selbergHStar N₁ χ₁ m = selbergHStar N₁ χ₁ d * ∑ k ∈ K, selbergHStar N₁ χ₁ k := by
      rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => d * k)
        (fun k hk => by simp only [Finset.mem_filter, selbergSupport, Finset.mem_Icc] at hk ⊢
                        exact ⟨⟨⟨Nat.mul_pos hd_Icc.1 hk.1.1.1, (Nat.mul_le_mul_left d hk.1.1.2).trans (Nat.mul_div_le Z d)⟩, (Nat.squarefree_mul hk.2).mpr ⟨hd_info.2.1, hk.1.2.1⟩, hd_info.2.2.mul_left hk.1.2.2⟩, dvd_mul_right d k⟩)
        (fun _ _ _ _ heq => Nat.mul_left_cancel hd_Icc.1 heq)
        (fun m hm => by simp only [Finset.mem_filter, selbergSupport, Finset.mem_Icc] at hm; have hmk : d * (m / d) = m := Nat.mul_div_cancel' hm.2
                        exact ⟨m / d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmk; linarith [hm.1.1.1], Nat.div_le_div_right hm.1.1.2⟩, hm.1.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hm.2), hm.1.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hm.2)⟩,
                          Nat.coprime_of_squarefree_mul (hmk.symm ▸ hm.1.2.1)⟩, hmk⟩)
        (fun k hk => (selbergHStar_mul_of_coprime χ₁ (Finset.mem_filter.mp hk).2).symm)).symm
    have hratio_le : (selbergG N₁ χ₁ d)⁻¹ * ∑ m ∈ (selbergSupport Z N₁).filter (fun m => d ∣ m), selbergHStar N₁ χ₁ m ≤ selbergS Z N₁ χ₁ := by
      rw [hsum_m, show (selbergG N₁ χ₁ d)⁻¹ * (selbergHStar N₁ χ₁ d * ∑ k ∈ K, selbergHStar N₁ χ₁ k) = (selbergHStar N₁ χ₁ d / selbergG N₁ χ₁ d) * ∑ k ∈ K, selbergHStar N₁ χ₁ k by ring,
        selbergHStar_div_selbergG_eq_sum χ₁ hχ₁2 hd_info.2.1, Finset.sum_mul_sum, ← Finset.sum_product',
        Finset.sum_congr rfl (fun x hx => (selbergHStar_mul_of_coprime χ₁ ((Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1))).symm)]
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑(d.divisors ×ˢ K) := fun ⟨t₁, k₁⟩ h₁ ⟨t₂, k₂⟩ h₂ heq => by
        dsimp only at heq; simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, K, Finset.mem_filter] at h₁ h₂
        have ht_eq := Nat.dvd_antisymm ((h₂.2.2.coprime_dvd_left h₁.1.1).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right t₁ k₁)) ((h₁.2.2.coprime_dvd_left h₂.1.1).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right t₂ k₂))
        exact Prod.ext ht_eq (Nat.mul_left_cancel (Nat.pos_of_ne_zero fun h0 => h₁.1.2 (zero_dvd_iff.mp (h0 ▸ h₁.1.1))) (ht_eq ▸ heq))
      have hsub : (d.divisors ×ˢ K).image (fun x : ℕ × ℕ => x.1 * x.2) ⊆ selbergSupport Z N₁ := fun r hr => by
        obtain ⟨⟨t, k⟩, htk, rfl⟩ := Finset.mem_image.mp hr; simp only [Finset.mem_product, Nat.mem_divisors, K, Finset.mem_filter, selbergSupport, Finset.mem_Icc] at htk ⊢
        exact ⟨⟨Nat.mul_pos (Nat.pos_of_ne_zero fun h0 => htk.1.2 (zero_dvd_iff.mp (h0 ▸ htk.1.1))) htk.2.1.1.1, (Nat.mul_le_mul (Nat.le_of_dvd hd_Icc.1 htk.1.1) htk.2.1.1.2).trans (Nat.mul_div_le Z d)⟩, (Nat.squarefree_mul (htk.2.2.coprime_dvd_left htk.1.1)).mpr ⟨hd_info.2.1.squarefree_of_dvd htk.1.1, htk.2.1.2.1⟩, (hd_info.2.2.coprime_dvd_left htk.1.1).mul_left htk.2.1.2.2⟩
      rw [← Finset.sum_image (fun _ hx _ hy heq => hinj hx hy heq)]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => (selbergHStar_pos χ₁ hχ₁2 r).le
    have hratio_nn : 0 ≤ (selbergG N₁ χ₁ d)⁻¹ * ∑ m ∈ (selbergSupport Z N₁).filter (fun m => d ∣ m), selbergHStar N₁ χ₁ m :=
      mul_nonneg (inv_nonneg.mpr (selbergG_pos χ₁ hχ₁2 d).le) (Finset.sum_nonneg fun m _ => (selbergHStar_pos χ₁ hχ₁2 m).le)
    rw [show (ArithmeticFunction.moebius d : ℝ) / (selbergG N₁ χ₁ d * selbergS Z N₁ χ₁) * ∑ m ∈ (selbergSupport Z N₁).filter (fun m => d ∣ m), selbergHStar N₁ χ₁ m = (ArithmeticFunction.moebius d : ℝ) * (((selbergG N₁ χ₁ d)⁻¹ * ∑ m ∈ (selbergSupport Z N₁).filter (fun m => d ∣ m), selbergHStar N₁ χ₁ m) / selbergS Z N₁ χ₁) by ring, abs_mul, abs_of_nonneg (div_nonneg hratio_nn hS_pos.le)]
    exact (mul_le_mul (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1) ((div_le_one hS_pos).mpr hratio_le) (div_nonneg hratio_nn hS_pos.le) zero_le_one).trans_eq (one_mul 1)
  · simp

private lemma fStar_eq_prod_primeFactors_of_squarefree {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1)
    {d : ℕ} (hd : d ≠ 0) (hsq : Squarefree d) (hcop : Nat.Coprime d N₁) :
    fStar N₁ χ₁ d = ∏ p ∈ d.primeFactors, (1 + (χ₁ (p : ZMod N₁)).re) := by
  have hf : fStar N₁ χ₁ d = ∑ m ∈ d.divisors, (χ₁ (m : ZMod N₁)).re := by unfold fStar; simp [hd, hcop]
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ m ∈ (∏ p ∈ S, p).divisors, (χ₁ (m : ZMod N₁)).re = ∏ p ∈ S, (1 + (χ₁ (p : ZMod N₁)).re) := by
    intro S hS; induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hpS ih =>
      have hp := hS p (Finset.mem_insert_self p S)
      have hpd := Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hS q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hpS (heq ▸ hq))
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS, real_divSum_mul_of_coprime χ₁ hχ₁2 hpd, ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]
      congr 1; rw [← pow_one p, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hf, ← hgen d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp), Nat.prod_primeFactors_of_squarefree hsq]

public theorem sum_fStar_div_le_selbergS {Z N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) :
    ∑ d ∈ selbergSupport Z N₁, fStar N₁ χ₁ d / (d : ℝ) ≤ selbergS Z N₁ χ₁ := by
  unfold selbergS; refine Finset.sum_le_sum fun d hd => ?_
  have hd_info := Finset.mem_filter.mp hd; have hd0 : d ≠ 0 := by linarith [(Finset.mem_Icc.mp hd_info.1).1]
  have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd_info.2.1, Nat.cast_prod]
  rw [fStar_eq_prod_primeFactors_of_squarefree χ₁ hχ₁2 hd0 hd_info.2.1 hd_info.2.2, hprod_d, ← Finset.prod_div_distrib]
  unfold selbergHStar; refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun p hp => ?_)
  · rcases (quad_char_vals χ₁ hχ₁2 (p : ZMod N₁)).2.2 with h | h | h <;> simp [h, div_nonneg, Nat.cast_nonneg]
  · have hp_prime := Nat.prime_of_mem_primeFactors hp
    exact (by simp [selbergHStar, hp_prime.primeFactors] : selbergHStar N₁ χ₁ p = selbergG N₁ χ₁ p / (1 - selbergG N₁ χ₁ p)) ▸
      (selbergG_prime_bounds χ₁ hχ₁2 hp_prime).2.2.2

private lemma selberg_inner_sum_eq {Z N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1)
    (hS_pos : 0 < selbergS Z N₁ χ₁) {m : ℕ} (hm : m ∈ selbergSupport Z N₁) :
    ∑ d ∈ selbergSupport Z N₁, (if m ∣ d then selbergLambda Z N₁ χ₁ d * selbergG N₁ χ₁ d else 0) = (selbergS Z N₁ χ₁)⁻¹ * selbergHStar N₁ χ₁ m * (ArithmeticFunction.moebius m : ℝ) := by
  let S := selbergSupport Z N₁
  have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hterm_d : ∀ d ∈ S, (if m ∣ d then selbergLambda Z N₁ χ₁ d * selbergG N₁ χ₁ d else 0) =
      ∑ r ∈ S, if m ∣ d ∧ d ∣ r then (selbergS Z N₁ χ₁)⁻¹ * selbergHStar N₁ χ₁ r * (ArithmeticFunction.moebius d : ℝ) else 0 := fun d hd => by
    by_cases hmd : m ∣ d
    · have hdS : d ∈ selbergSupport Z N₁ := hd
      have hlam : selbergLambda Z N₁ χ₁ d * selbergG N₁ χ₁ d = (selbergS Z N₁ χ₁)⁻¹ * (ArithmeticFunction.moebius d : ℝ) * ∑ r ∈ S.filter (fun r => d ∣ r), selbergHStar N₁ χ₁ r := by
        unfold selbergLambda; dsimp only [S]; simp only [hdS, ↓reduceIte]; field_simp [(selbergG_pos χ₁ hχ₁2 d).ne', hS_pos.ne']
      simp only [hmd, ↓reduceIte, hlam, Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hdr : d ∣ r
      · simp [hdr]; ring
      · simp [hdr]
    · simp [hmd]
  rw [Finset.sum_congr rfl hterm_d, Finset.sum_comm]
  have hinner_r : ∀ r ∈ S, ∑ d ∈ S, (if m ∣ d ∧ d ∣ r then (selbergS Z N₁ χ₁)⁻¹ * selbergHStar N₁ χ₁ r * (ArithmeticFunction.moebius d : ℝ) else 0) =
      if r = m then (selbergS Z N₁ χ₁)⁻¹ * selbergHStar N₁ χ₁ m * (ArithmeticFunction.moebius m : ℝ) else 0 := fun r hr => by
    by_cases hmr : m ∣ r
    · have hr_info := Finset.mem_filter.mp hr; have hr0 : r ≠ 0 := by linarith [(Finset.mem_Icc.mp hr_info.1).1]
      have hfilt_eq : S.filter (fun d => m ∣ d ∧ d ∣ r) = r.divisors.filter (fun d => m ∣ d) := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors]; exact ⟨fun ⟨_, h1, h2⟩ => ⟨⟨h2, hr0⟩, h1⟩, fun ⟨⟨h2, _⟩, h1⟩ => ⟨mem_selbergSupport_dvd hr h2, h1, h2⟩⟩
      have hbij : ∑ d ∈ r.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) = (ArithmeticFunction.moebius m : ℝ) * ∑ k ∈ (r / m).divisors, (ArithmeticFunction.moebius k : ℝ) := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => m * k)
          (fun k hk => Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_div_cancel' hmr ▸ mul_dvd_mul_left m (Nat.mem_divisors.mp hk).1, hr0⟩, dvd_mul_right m k⟩)
          (fun _ _ _ _ heq => Nat.mul_left_cancel hm_pos heq)
          (fun d hd => by simp only [Finset.mem_filter, Nat.mem_divisors] at hd
                          exact ⟨d / m, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hm_pos (by rw [Nat.mul_div_cancel' hd.2, Nat.mul_div_cancel' hmr]; exact hd.1.1), fun h0 => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hmr) ((Nat.div_eq_zero_iff.mp h0).resolve_left hm_pos.ne').not_ge⟩, Nat.mul_div_cancel' hd.2⟩)
          (fun k hk => by exact_mod_cast (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hmr).symm ▸ hr_info.2.1)).coprime_dvd_right (Nat.mem_divisors.mp hk).1)).symm)).symm
      have hsum_mu : ∑ k ∈ (r / m).divisors, (ArithmeticFunction.moebius k : ℝ) = if r / m = 1 then 1 else 0 := by
        have h := congrArg (fun f : ArithmeticFunction ℤ => (f (r / m) : ℝ)) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h; simpa using h
      have hrm_iff : r / m = 1 ↔ r = m := ⟨fun h1 => by rw [← Nat.mul_div_cancel' hmr, h1, mul_one], fun h1 => by subst h1; exact Nat.div_self hm_pos⟩
      rw [← Finset.sum_filter, hfilt_eq, ← Finset.mul_sum, hbij, hsum_mu]; simp only [hrm_iff]; split_ifs with heq <;> simp [heq]
    · have hne : r ≠ m := fun h => hmr (h ▸ dvd_rfl)
      have hnot : ∀ d, ¬(m ∣ d ∧ d ∣ r) := fun d ⟨h1, h2⟩ => hmr (h1.trans h2)
      simp only [hne, ↓reduceIte]; exact Finset.sum_eq_zero fun d _ => by simp [hnot d]
  change m ∈ S at hm; rw [Finset.sum_congr rfl hinner_r, Finset.sum_ite_eq']; simp [hm]

public theorem selbergPolyG_at_one {Z N₁ : ℕ} (hZ : 1 ≤ Z) (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) :
    selbergPolyG Z N₁ χ₁ 1 = ((selbergS Z N₁ χ₁ : ℝ) : ℂ)⁻¹ := by
  let S := selbergSupport Z N₁; have hS_pos := lt_of_lt_of_le zero_lt_one (selbergS_ge_one hZ χ₁ hχ₁2)
  have hpoly_real : selbergPolyG Z N₁ χ₁ 1 = ((∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ * selbergG N₁ χ₁ (Nat.lcm d₁ d₂) : ℝ) : ℂ) := by
    unfold selbergPolyG selbergG; push_cast; refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_; congr 1
    refine Finset.prod_congr rfl fun p _ => ?_; have hq := (quad_char_vals χ₁ hχ₁2 (p : ZMod N₁)).2.1
    rw [Complex.cpow_neg, Complex.cpow_one, mul_one, Complex.cpow_neg, Complex.cpow_two]
    conv_rhs => simp only [hq]
    ring
  have hdiag : ∑ d₁ ∈ S, ∑ d₂ ∈ S, selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ * selbergG N₁ χ₁ (Nat.lcm d₁ d₂) =
      ∑ m ∈ S, (selbergHStar N₁ χ₁ m)⁻¹ * (∑ d ∈ S, if m ∣ d then selbergLambda Z N₁ χ₁ d * selbergG N₁ χ₁ d else 0) ^ 2 := by
    have hstep1 : ∀ d₁ ∈ S, ∀ d₂ ∈ S, selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ * selbergG N₁ χ₁ (Nat.lcm d₁ d₂) =
        ∑ m ∈ S, if m ∣ d₁ ∧ m ∣ d₂ then (selbergHStar N₁ χ₁ m)⁻¹ * (selbergLambda Z N₁ χ₁ d₁ * selbergG N₁ χ₁ d₁) * (selbergLambda Z N₁ χ₁ d₂ * selbergG N₁ χ₁ d₂) else 0 := fun d₁ hd₁ d₂ hd₂ => by
      have hd₁_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1; have hd₂_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
      have hlcm_gcd : selbergG N₁ χ₁ (Nat.lcm d₁ d₂) * selbergG N₁ χ₁ (Nat.gcd d₁ d₂) = selbergG N₁ χ₁ d₁ * selbergG N₁ χ₁ d₂ := by
        unfold selbergG; rw [primeFactors_lcm_eq_union (Nat.ne_of_gt hd₁_pos) (Nat.ne_of_gt hd₂_pos), Nat.primeFactors_gcd (Nat.ne_of_gt hd₁_pos) (Nat.ne_of_gt hd₂_pos), Finset.prod_union_inter]
      have hg_lcm : selbergG N₁ χ₁ (Nat.lcm d₁ d₂) = selbergG N₁ χ₁ d₁ * selbergG N₁ χ₁ d₂ * (selbergG N₁ χ₁ (Nat.gcd d₁ d₂))⁻¹ := by field_simp [(selbergG_pos χ₁ hχ₁2 (Nat.gcd d₁ d₂)).ne']; exact hlcm_gcd
      have hdiv_filt : ∑ m ∈ (Nat.gcd d₁ d₂).divisors, (selbergHStar N₁ χ₁ m)⁻¹ = ∑ m ∈ S, if m ∣ d₁ ∧ m ∣ d₂ then (selbergHStar N₁ χ₁ m)⁻¹ else 0 := by
        rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext m; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]; exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨mem_selbergSupport_dvd hd₁ h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left (Nat.ne_of_gt hd₁_pos)⟩⟩) (fun _ _ => rfl)
      rw [hg_lcm, inv_selbergG_eq_sum_inv_selbergHStar χ₁ hχ₁2 ((Finset.mem_filter.mp hd₁).2.1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)), hdiv_filt, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hstep1 d₁ hd₁ d₂ hd₂]
    conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_; rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun d₁ _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d₂ _ => by by_cases h1 : m ∣ d₁ <;> by_cases h2 : m ∣ d₂ <;> simp [h1, h2]; ring
  have hsum_final : ∑ m ∈ S, (selbergHStar N₁ χ₁ m)⁻¹ * (∑ d ∈ S, if m ∣ d then selbergLambda Z N₁ χ₁ d * selbergG N₁ χ₁ d else 0) ^ 2 = (selbergS Z N₁ χ₁)⁻¹ := by
    have hterm_m : ∀ m ∈ S, (selbergHStar N₁ χ₁ m)⁻¹ * (∑ d ∈ S, if m ∣ d then selbergLambda Z N₁ χ₁ d * selbergG N₁ χ₁ d else 0) ^ 2 = selbergHStar N₁ χ₁ m * ((selbergS Z N₁ χ₁)⁻¹) ^ 2 := fun m hm => by
      rw [selberg_inner_sum_eq χ₁ hχ₁2 hS_pos hm]
      have hmu_sq : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (Finset.mem_filter.mp hm).2.1
      rw [show (selbergHStar N₁ χ₁ m)⁻¹ * ((selbergS Z N₁ χ₁)⁻¹ * selbergHStar N₁ χ₁ m * (ArithmeticFunction.moebius m : ℝ)) ^ 2 = ((selbergHStar N₁ χ₁ m)⁻¹ * selbergHStar N₁ χ₁ m) * selbergHStar N₁ χ₁ m * (ArithmeticFunction.moebius m : ℝ) ^ 2 * ((selbergS Z N₁ χ₁)⁻¹) ^ 2 by ring, inv_mul_cancel₀ (selbergHStar_pos χ₁ hχ₁2 m).ne', hmu_sq]; ring
    rw [Finset.sum_congr rfl hterm_m, ← Finset.sum_mul]; change selbergS Z N₁ χ₁ * ((selbergS Z N₁ χ₁)⁻¹) ^ 2 = (selbergS Z N₁ χ₁)⁻¹; field_simp [hS_pos.ne']
  rw [hpoly_real, hdiag, hsum_final]; push_cast; rfl

public theorem selbergH_nonneg {Z N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) (n : ℕ) :
    0 ≤ selbergH Z N₁ χ₁ n := mul_nonneg (fStar_nonneg N₁ χ₁ hχ₁2 n) (sq_nonneg _)

public theorem selbergH_one {Z N₁ : ℕ} (hZ : 1 ≤ Z) (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) :
    selbergH Z N₁ χ₁ 1 = 1 := by
  unfold selbergH; rw [fStar_one, one_mul]
  have hsum : ∑ d ∈ selbergSupport Z N₁, (if d ∣ 1 then selbergLambda Z N₁ χ₁ d else 0) =
      ∑ d ∈ selbergSupport Z N₁, (if d = 1 then selbergLambda Z N₁ χ₁ d else 0) :=
    Finset.sum_congr rfl fun d _ => by simp only [Nat.dvd_one]
  rw [hsum, Finset.sum_ite_eq']; simp [one_mem_selbergSupport hZ, selbergLambda_one hZ χ₁ hχ₁2]

private noncomputable def charZeroSeq {N : ℕ} (ψ : DirichletCharacter ℂ N) (m : ℕ) : ℂ :=
  if m = 0 then 0 else ψ (m : ZMod N)

private lemma charZeroSeq_mul {N : ℕ} (ψ : DirichletCharacter ℂ N) (m n : ℕ) :
    charZeroSeq ψ (m * n) = charZeroSeq ψ m * charZeroSeq ψ n := by
  dsimp only [charZeroSeq]; by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn, Nat.cast_mul, map_mul]

private lemma LSeriesSummable_charZeroSeq {N : ℕ} (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (charZeroSeq ψ) s :=
  (LSeriesSummable_congr s fun {n} hn => by simp [charZeroSeq, hn]).mpr (DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hs)

private lemma LSeries_charZeroSeq {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (charZeroSeq ψ) s = DirichletCharacter.LFunction ψ s :=
  (LSeries_congr (fun {n} hn => by simp [charZeroSeq, hn]) s).trans (DirichletCharacter.LFunction_eq_LSeries _ hs).symm

private lemma lseries_term_sum {ι : Type*} (f : ι → ℕ → ℂ) (T : Finset ι) (s : ℂ) (n : ℕ) :
    LSeries.term (∑ i ∈ T, f i) s n = ∑ i ∈ T, LSeries.term (f i) s n := by
  rcases eq_or_ne n 0 with hn | hn <;> simp [LSeries.term, hn, Finset.sum_div]

private lemma lseriesSummable_sum {ι : Type*} {f : ι → ℕ → ℂ} {T : Finset ι} {s : ℂ}
    (hf : ∀ i ∈ T, LSeriesSummable (f i) s) : LSeriesSummable (∑ i ∈ T, f i) s := by
  simpa only [LSeriesSummable, show LSeries.term (∑ i ∈ T, f i) s = fun n => ∑ i ∈ T, LSeries.term (f i) s n from
    funext (lseries_term_sum f T s)] using summable_sum hf

private lemma lseries_sum {ι : Type*} {f : ι → ℕ → ℂ} {T : Finset ι} {s : ℂ}
    (hf : ∀ i ∈ T, LSeriesSummable (f i) s) : LSeries (∑ i ∈ T, f i) s = ∑ i ∈ T, LSeries (f i) s := by
  simpa only [LSeries, show LSeries.term (∑ i ∈ T, f i) s = fun n => ∑ i ∈ T, LSeries.term (f i) s n from
    funext (lseries_term_sum f T s)] using Summable.tsum_finsetSum hf

private lemma lseries_smul (c : ℂ) (f : ℕ → ℂ) (s : ℂ) : LSeries (c • f) s = c * LSeries f s := by
  have ht : LSeries.term (c • f) s = fun n => c * LSeries.term f s n := funext fun n => by
    rcases eq_or_ne n 0 with hn | hn <;> simp [LSeries.term, hn, mul_div_assoc]
  simp only [LSeries, ht, tsum_mul_left]

private lemma LSeries_weighted_selbergH_eq {Z N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁)
    {a b : ℕ → ℂ} (hamul : ∀ m n : ℕ, a (m * n) = a m * a n) (hbmul : ∀ m n : ℕ, b (m * n) = b m * b n)
    {s : ℂ} (ha_sum : LSeriesSummable a s) (hb_sum : LSeriesSummable b s) (w : ℕ → ℂ) (hw : ∀ n : ℕ, w n = (a ⍟ b) n) :
    LSeries (fun n => w n * (((∑ d ∈ selbergSupport Z N₁, if d ∣ n then selbergLambda Z N₁ χ₁ d else 0) ^ 2 : ℝ) : ℂ)) s =
      LSeries a s * LSeries b s * ∑ d₁ ∈ selbergSupport Z N₁, ∑ d₂ ∈ selbergSupport Z N₁,
        ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) *
          ∏ p ∈ (Nat.lcm d₁ d₂).primeFactors, ((a p + b p) * (p : ℂ) ^ (-s) - a p * b p * (p : ℂ) ^ (-(2 * s))) := by
  let S := selbergSupport Z N₁; let F : ℕ → ℕ → ℕ → ℂ := fun d₁ d₂ n =>
    ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) * (if Nat.lcm d₁ d₂ ∣ n then (a ⍟ b) n else 0)
  have hfun_eq : (fun n => w n * (((∑ d ∈ S, if d ∣ n then selbergLambda Z N₁ χ₁ d else 0) ^ 2 : ℝ) : ℂ)) = ∑ d₁ ∈ S, ∑ d₂ ∈ S, F d₁ d₂ := by
    ext n; simp only [Finset.sum_apply, F, hw n]; push_cast; rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_; rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases h1 : d₁ ∣ n <;> by_cases h2 : d₂ ∣ n
    · simp only [h1, h2, Nat.lcm_dvd h1 h2, ↓reduceIte]; ring
    · have hnl : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
      simp [h1, h2, hnl]
    · have hnl : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
      simp [h1, h2, hnl]
    · have hnl : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
      simp [h1, h2, hnl]
  have hF_sum : ∀ d₁ ∈ S, ∀ d₂ ∈ S, LSeriesSummable (F d₁ d₂) s := fun d₁ _ d₂ _ => by
    have hsm := (LSeriesSummable_filter_dvd ha_sum hb_sum (Nat.lcm d₁ d₂)).const_smul ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ)
    simpa only [LSeriesSummable, smul_eq_mul, show LSeries.term (F d₁ d₂) s = fun n =>
        ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) *
          LSeries.term (fun m => if Nat.lcm d₁ d₂ ∣ m then (a ⍟ b) m else 0) s n from funext fun n => by
      rcases eq_or_ne n 0 with hn | hn
      · simp [LSeries.term, hn]
      · simp only [LSeries.term_of_ne_zero hn, F]; split_ifs <;> ring] using hsm
  rw [hfun_eq, lseries_sum (fun d₁ hd₁ => lseriesSummable_sum (fun d₂ hd₂ => hF_sum d₁ hd₁ d₂ hd₂))]
  have hinner_sum : ∀ d₁ ∈ S, LSeries (∑ d₂ ∈ S, F d₁ d₂) s = LSeries a s * LSeries b s * ∑ d₂ ∈ S, ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) *
        ∏ p ∈ (Nat.lcm d₁ d₂).primeFactors, ((a p + b p) * (p : ℂ) ^ (-s) - a p * b p * (p : ℂ) ^ (-(2 * s))) := fun d₁ hd₁ => by
    rw [lseries_sum (fun d₂ hd₂ => hF_sum d₁ hd₁ d₂ hd₂), Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [show F d₁ d₂ = ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) • (fun n => if Nat.lcm d₁ d₂ ∣ n then (a ⍟ b) n else 0) from rfl,
      lseries_smul, LSeries_filter_dvd_convolution_eq hamul hbmul ha_sum hb_sum (squarefree_lcm (Finset.mem_filter.mp hd₁).2.1 (Finset.mem_filter.mp hd₂).2.1)]; ring
  rw [Finset.sum_congr rfl hinner_sum, ← Finset.mul_sum]

private lemma charZeroSeq_mul_twist_eq {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (χ : DirichletCharacter ℂ N₁) (χ₂ : DirichletCharacter ℂ N₂) :
    charZeroSeq (DirichletCharacter.mul χ χ₂) = (fun m : ℕ => χ₂ (m : ZMod N₂)) * charZeroSeq χ := by
  ext m; by_cases hm : m = 0; · simp [charZeroSeq, hm]
  · simp only [charZeroSeq, hm, ↓reduceIte, Pi.mul_apply]; by_cases hu : IsUnit (m : ZMod (Nat.lcm N₁ N₂))
    · rw [(mul_apply_natCast_split χ χ₂ m).1 hu]; ring
    · obtain ⟨h0, h12⟩ := (mul_apply_natCast_split χ χ₂ m).2 hu; rw [h0]
      rcases h12 with h1 | h2
      · simp [h1]
      · simp [h2]

private lemma selbergSupport_prime_one_apply {Z N₁ d₁ d₂ p : ℕ} (χ₁ : DirichletCharacter ℂ N₁)
    (hd₁ : d₁ ∈ selbergSupport Z N₁) (hd₂ : d₂ ∈ selbergSupport Z N₁) (hp : p ∈ (Nat.lcm d₁ d₂).primeFactors) :
    charZeroSeq (1 : DirichletCharacter ℂ N₁) p = 1 ∧ charZeroSeq χ₁ p = χ₁ (p : ZMod N₁) := by
  have hp0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hcop_p := (((Finset.mem_filter.mp hd₁).2.2.mul_left (Finset.mem_filter.mp hd₂).2.2).coprime_dvd_left
    (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))).coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  exact ⟨by simp [charZeroSeq, hp0, MulChar.one_apply ((ZMod.isUnit_iff_coprime p N₁).mpr hcop_p)], by simp [charZeroSeq, hp0]⟩

public theorem LSeries_selbergH_eq {Z N₁ : ℕ} [NeZero N₁] (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (selbergH Z N₁ χ₁ n : ℂ)) s =
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N₁) s * DirichletCharacter.LFunction χ₁ s * selbergPolyG Z N₁ χ₁ s := by
  have hmain := LSeries_weighted_selbergH_eq (Z := Z) χ₁ (charZeroSeq_mul 1) (charZeroSeq_mul χ₁)
    (LSeriesSummable_charZeroSeq 1 hs) (LSeriesSummable_charZeroSeq χ₁ hs) (fun n => (fStar N₁ χ₁ n : ℂ)) (fStar_eq_convolution χ₁ hχ₁2)
  rw [show (fun n : ℕ => (selbergH Z N₁ χ₁ n : ℂ)) = fun n : ℕ => (fStar N₁ χ₁ n : ℂ) *
      (((∑ d ∈ selbergSupport Z N₁, if d ∣ n then selbergLambda Z N₁ χ₁ d else 0) ^ 2 : ℝ) : ℂ) by ext n; simp [selbergH],
    hmain, LSeries_charZeroSeq 1 hs, LSeries_charZeroSeq χ₁ hs]; congr 1; unfold selbergPolyG
  refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_; congr 1; refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨hu, hv⟩ := selbergSupport_prime_one_apply χ₁ hd₁ hd₂ hp; rw [hu, hv, one_mul]

public theorem LSeries_selbergH_twist_eq {Z N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero (Nat.lcm N₁ N₂)]
    (χ₁ : DirichletCharacter ℂ N₁) (χ₂ : DirichletCharacter ℂ N₂) (hχ₁2 : χ₁ ^ 2 = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ₂ (n : ZMod N₂) * (selbergH Z N₁ χ₁ n : ℂ)) s =
      DirichletCharacter.LFunction (DirichletCharacter.mul (1 : DirichletCharacter ℂ N₁) χ₂) s *
        DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂) s * selbergPolyGTwist Z N₁ N₂ χ₁ χ₂ s := by
  let ψ₁ := DirichletCharacter.mul (1 : DirichletCharacter ℂ N₁) χ₂; let ψ₂ := DirichletCharacter.mul χ₁ χ₂
  have ha₂_split := charZeroSeq_mul_twist_eq (1 : DirichletCharacter ℂ N₁) χ₂; have hb₂_split := charZeroSeq_mul_twist_eq χ₁ χ₂
  have hmain := LSeries_weighted_selbergH_eq (Z := Z) χ₁ (charZeroSeq_mul ψ₁) (charZeroSeq_mul ψ₂) (LSeriesSummable_charZeroSeq ψ₁ hs) (LSeriesSummable_charZeroSeq ψ₂ hs)
    (fun n => χ₂ (n : ZMod N₂) * (fStar N₁ χ₁ n : ℂ)) (fun n => by
      rw [fStar_eq_convolution χ₁ hχ₁2 n, ha₂_split, hb₂_split, DirichletCharacter.mul_convolution_distrib χ₂ (charZeroSeq 1) (charZeroSeq χ₁), Pi.mul_apply]
      rfl)
  rw [show (fun n : ℕ => χ₂ (n : ZMod N₂) * (selbergH Z N₁ χ₁ n : ℂ)) = fun n : ℕ => (χ₂ (n : ZMod N₂) * (fStar N₁ χ₁ n : ℂ)) *
      (((∑ d ∈ selbergSupport Z N₁, if d ∣ n then selbergLambda Z N₁ χ₁ d else 0) ^ 2 : ℝ) : ℂ) by ext n; simp [selbergH, mul_assoc],
    hmain, LSeries_charZeroSeq ψ₁ hs, LSeries_charZeroSeq ψ₂ hs]; congr 1; unfold selbergPolyGTwist
  refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_; congr 1; refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨hu, hv⟩ := selbergSupport_prime_one_apply χ₁ hd₁ hd₂ hp
  rw [show charZeroSeq ψ₁ p = χ₂ (p : ZMod N₂) by rw [ha₂_split, Pi.mul_apply, hu, mul_one],
    show charZeroSeq ψ₂ p = χ₂ (p : ZMod N₂) * χ₁ (p : ZMod N₁) by rw [hb₂_split, Pi.mul_apply, hv]]; ring_nf

private noncomputable def primeFactorNormCap (p : ℕ) : ℝ :=
  if p = 2 then 2 else if p = 3 then 19 / 12 else if p = 5 then 61 / 55 else 1

private lemma primeFactorNormCap_ge_one (p : ℕ) : 1 ≤ primeFactorNormCap p := by
  unfold primeFactorNormCap; split_ifs <;> norm_num

private lemma euler_factor_crit_norm_le {N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (c₂ : ℂ) (hc₂ : ‖c₂‖ ≤ 1) (t : ℝ) :
    ‖c₂ * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
        (c₂ ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ primeFactorNormCap p := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I; let r : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ))
  have hn1 : ‖(p : ℂ) ^ (-s)‖ = r := by rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]; simp [s, r]
  have hn2 : ‖(p : ℂ) ^ (-(2 * s))‖ = (p : ℝ)⁻¹ := by rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, show (2 * s).re = 1 by simp [s], Real.rpow_neg_one]
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _
  have hr_sq : r ^ 2 = (p : ℝ)⁻¹ := by dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num; exact Real.rpow_neg_one (p : ℝ)
  have htri : ‖c₂ * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-s) - (c₂ ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * s))‖ ≤ ‖1 + χ₁ (p : ZMod N₁)‖ * r + ‖χ₁ (p : ZMod N₁)‖ * (p : ℝ)⁻¹ := by
    calc _ ≤ ‖c₂ * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-s)‖ + ‖(c₂ ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * s))‖ := norm_sub_le _ _
      _ = ‖c₂‖ * ‖1 + χ₁ (p : ZMod N₁)‖ * r + (‖c₂‖ ^ 2 * ‖χ₁ (p : ZMod N₁)‖) * (p : ℝ)⁻¹ := by rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hn1, hn2]
      _ ≤ 1 * ‖1 + χ₁ (p : ZMod N₁)‖ * r + (1 ^ 2 * ‖χ₁ (p : ZMod N₁)‖) * (p : ℝ)⁻¹ := by gcongr
      _ = _ := by ring
  refine htri.trans ?_; have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos; have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hr_le_1 : r ≤ 1 := by nlinarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (p : ℝ))]
  have hpinv_le_half : (p : ℝ)⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hp_pos).mpr (by linarith)
  have hcap_ge1 := primeFactorNormCap_ge_one p
  rcases (quad_char_vals χ₁ hχ₁2 (p : ZMod N₁)).2.2 with h0 | h1 | hm1
  · rw [h0, add_zero, norm_one, norm_zero, one_mul, zero_mul, add_zero]; exact hr_le_1.trans hcap_ge1
  · rw [h1, show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_one, one_mul]; unfold primeFactorNormCap
    by_cases hp2_eq : p = 2
    · have : r ^ 2 = 1 / 2 := by rw [hr_sq, hp2_eq]; norm_num
      simp only [hp2_eq, ↓reduceIte]; nlinarith
    · by_cases hp3_eq : p = 3
      · have : r ^ 2 = 1 / 3 := by rw [hr_sq, hp3_eq]; norm_num
        simp only [hp3_eq, show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte]; nlinarith
      · by_cases hp5_eq : p = 5
        · have : r ^ 2 = 1 / 5 := by rw [hr_sq, hp5_eq]; norm_num
          simp only [hp5_eq, show (5 : ℕ) ≠ 2 by norm_num, show (5 : ℕ) ≠ 3 by norm_num, ↓reduceIte]; nlinarith
        · simp only [hp2_eq, hp3_eq, hp5_eq, ↓reduceIte]
          have hp7 : 7 ≤ p := by
            by_contra hlt; have h46 : p = 4 ∨ p = 6 := by have := hp.two_le; lia
            rcases h46 with rfl | rfl <;> [exact absurd (hp.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩) (by norm_num); exact absurd (hp.eq_one_or_self_of_dvd 2 ⟨3, rfl⟩) (by norm_num)]
          have hp7R : (7 : ℝ) ≤ p := by exact_mod_cast hp7
          have hr_sq7 : r ^ 2 ≤ 1 / 7 := hr_sq.symm ▸ (inv_le_iff_one_le_mul₀ hp_pos).mpr (by linarith)
          nlinarith
  · rw [hm1, add_neg_cancel, norm_zero, zero_mul, zero_add, norm_neg, norm_one, one_mul]; exact (hpinv_le_half.trans (by norm_num)).trans hcap_ge1

private lemma prod_primeFactorNormCap_le_four (S : Finset ℕ) : ∏ p ∈ S, primeFactorNormCap p ≤ 4 := by
  let B3 : Finset ℕ := {2, 3, 5}
  have hS_split : ∏ p ∈ S, primeFactorNormCap p = ∏ p ∈ S ∩ B3, primeFactorNormCap p := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_left : S ∩ B3 ⊆ S)]
    have hrest : ∏ p ∈ S \ (S ∩ B3), primeFactorNormCap p = 1 := Finset.prod_eq_one fun p hp => by
      have hp_not : p ∉ B3 := fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩)
      simp only [B3, Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not; simp [primeFactorNormCap, hp_not.1, hp_not.2.1, hp_not.2.2]
    rw [hrest, one_mul]
  have hB3_le : ∏ p ∈ B3, primeFactorNormCap p ≤ 4 := by simp only [B3]; rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; simp only [primeFactorNormCap]; norm_num
  exact hS_split ▸ (Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right (fun p _ => zero_le_one.trans (primeFactorNormCap_ge_one p)) (fun p _ _ => primeFactorNormCap_ge_one p)).trans hB3_le

private lemma selbergPoly_general_norm_le_four_sq {Z N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁)
    (hχ₁2 : χ₁ ^ 2 = 1) (c₂ : ℕ → ℂ) (hc₂ : ∀ p, ‖c₂ p‖ ≤ 1) (t : ℝ) :
    ‖∑ d₁ ∈ selbergSupport Z N₁, ∑ d₂ ∈ selbergSupport Z N₁, ((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) *
        ∏ p ∈ (Nat.lcm d₁ d₂).primeFactors, (c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
          (c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))))‖ ≤ 4 * (Z : ℝ) ^ 2 := by
  let S := selbergSupport Z N₁
  have hcard : (S.card : ℝ) ≤ (Z : ℝ) := by have hle : S.card ≤ (Finset.Icc 1 Z).card := Finset.card_filter_le _ _; rw [Nat.card_Icc] at hle; exact_mod_cast hle.trans (by lia)
  have hterm_le : ∀ d₁ ∈ S, ∀ d₂ ∈ S, ‖((selbergLambda Z N₁ χ₁ d₁ * selbergLambda Z N₁ χ₁ d₂ : ℝ) : ℂ) *
      ∏ p ∈ (Nat.lcm d₁ d₂).primeFactors, (c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
        (c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))))‖ ≤ 4 := fun d₁ _ d₂ _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_prod]
    have hl1 := abs_selbergLambda_le_one χ₁ hχ₁2 d₁ (Z := Z); have hl2 := abs_selbergLambda_le_one χ₁ hχ₁2 d₂ (Z := Z)
    have hprod_le : (∏ p ∈ (Nat.lcm d₁ d₂).primeFactors,
        ‖c₂ p * (1 + χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
          (c₂ p ^ 2 * χ₁ (p : ZMod N₁)) * (p : ℂ) ^ (-(2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))‖) ≤ 4 :=
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp =>
        euler_factor_crit_norm_le χ₁ hχ₁2 (Nat.prime_of_mem_primeFactors hp) (c₂ p) (hc₂ p) t).trans (prod_primeFactorNormCap_le_four _)
    calc (|selbergLambda Z N₁ χ₁ d₁| * |selbergLambda Z N₁ χ₁ d₂|) * _ ≤ (1 * 1) * 4 := by gcongr
      _ = 4 := by norm_num
  calc ‖∑ d₁ ∈ S, ∑ d₂ ∈ S, _‖ ≤ ∑ d₁ ∈ S, ‖∑ d₂ ∈ S, _‖ := norm_sum_le _ _
    _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S, ‖_‖ := Finset.sum_le_sum fun d₁ _ => norm_sum_le _ _
    _ ≤ ∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (4 : ℝ) := Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hterm_le d₁ hd₁ d₂ hd₂
    _ = 4 * (S.card : ℝ) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 * (Z : ℝ) ^ 2 := by gcongr

public theorem selbergPolyG_norm_le_four_sq {Z N₁ : ℕ} (χ₁ : DirichletCharacter ℂ N₁) (hχ₁2 : χ₁ ^ 2 = 1) (t : ℝ) :
    ‖selbergPolyG Z N₁ χ₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * (Z : ℝ) ^ 2 := by
  simpa only [selbergPolyG, one_mul, one_pow] using
    selbergPoly_general_norm_le_four_sq (Z := Z) χ₁ hχ₁2 (fun _ => (1 : ℂ)) (fun _ => by simp) t

public theorem selbergPolyGTwist_norm_le_four_sq {Z N₁ N₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ N₁) (χ₂ : DirichletCharacter ℂ N₂) (hχ₁2 : χ₁ ^ 2 = 1) (t : ℝ) :
    ‖selbergPolyGTwist Z N₁ N₂ χ₁ χ₂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * (Z : ℝ) ^ 2 :=
  selbergPoly_general_norm_le_four_sq (Z := Z) χ₁ hχ₁2 (fun p => χ₂ (p : ZMod N₂)) (fun _ => χ₂.norm_le_one _) t

#print axioms fStar_nonneg
#print axioms fStar_mul_char_eq_self
#print axioms fStar_eq_convolution
#print axioms LSeries_filter_dvd_convolution_eq
#print axioms abs_selbergLambda_le_one
#print axioms sum_fStar_div_le_selbergS
#print axioms selbergPolyG_at_one
#print axioms LSeries_selbergH_eq
#print axioms LSeries_selbergH_twist_eq
#print axioms selbergPolyG_norm_le_four_sq
#print axioms selbergPolyGTwist_norm_le_four_sq

end
end ExactFlickerTheorem.RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
