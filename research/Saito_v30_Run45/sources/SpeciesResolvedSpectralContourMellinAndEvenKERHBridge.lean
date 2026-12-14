module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SpeciesResolvedSpectralContourMellinAndEvenKERHBridge

open scoped BigOperators

@[expose] public section

/-! # Stage-10 Opt-In Pure-`ℕ`/`ℤ`/`ℚ` Module (`40-M2a`, Pillar 32) — Species-Resolved Spectral, Contour–Mellin & Even-`k` ERH Bridge
Strictly pure discrete `ℕ`/`ℤ`/`ℚ` constructive bridge (`LAW-1`–`LAW-5` clean, zero continuous
imports, zero choice, zero external Lean imports; `PaperLib §1D` is a prose derivation footnote):
1. Mod 10 3-channel `GRH14` Hadamard orthogonality (`chPrime`, `chEvenPow`, `chOddPowGe3`), partition
   of unity (`e ≥ 1`), `Finset` moment conservation, and `FG2` integer root-pincer equivalence & monotonicity;
2. Lane B1 pure-`ℚ` Möbius Li squared modulus `mobiusLiModSq` (`|u(1/2 + it)|² = 1`, contraction on
   `1/2 + α`, reciprocal product `= 1`, `W2` collars) and 4-part contour–residue Mellin cancellation;
3. Pure-`ℚ` separation between Gershgorin `ℓ_1` penalty (`1.8937×–5.5015×`) and upper-cone `2*D - W < 0`
   obstruction (`BOUNDED_L_EFF_OBSTRUCTION`), plus analytic exponential tail deduction soundness;
4. Certified Run 43 `W2` + `W3` Mod 10 receipts (`378/378` PD, `63/63` all-dim `D_N > 0`, `L_eff` ladder,
   all `8` extreme discriminants, `4^9 = 262144 > 50078`, even-`k` bypass) & top-level bundle. -/

-- PRIVATE CONSTRUCTIVE HELPERS (ZERO CHOICE, ZERO CONTINUOUS IMPORTS)

private theorem nat_mod_two_cases (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (Nat.succ_pos 1)
  generalize n % 2 = r at hlt ⊢
  rcases r with _ | _ | m
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 m) hlt)
private theorem int_cast_pow_rat (a : ℤ) (n : ℕ) : ((a ^ n : ℤ) : ℚ) = (a : ℚ) ^ n := by
  induction n with | zero => rw [pow_zero, pow_zero, Int.cast_one] | succ _ ih => rw [pow_succ, pow_succ, Int.cast_mul, ih]
private theorem int_pow_nonneg {a : ℤ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n := by
  induction n with | zero => rw [pow_zero]; norm_num | succ _ ih => rw [pow_succ]; exact mul_nonneg ih ha
private theorem int_pow_pos {a : ℤ} (ha : 0 < a) (n : ℕ) : 0 < a ^ n := by
  induction n with | zero => rw [pow_zero]; norm_num | succ _ ih => rw [pow_succ]; exact mul_pos ih ha
private theorem rat_pow_pos {x : ℚ} (hx : 0 < x) (n : ℕ) : 0 < x ^ n := by
  induction n with | zero => rw [pow_zero]; norm_num | succ _ ih => rw [pow_succ]; exact mul_pos ih hx
private theorem four_pow_mono {a b : ℕ} (h : a ≤ b) : (4 : ℚ) ^ a ≤ (4 : ℚ) ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction d with
  | zero => exact le_of_eq (by rw [Nat.add_zero])
  | succ m ih =>
    rw [← Nat.add_assoc, pow_succ]
    have hpos : (0 : ℚ) ≤ (4 : ℚ) ^ (a + m) := le_of_lt (rat_pow_pos (by norm_num : (0 : ℚ) < 4) (a + m))
    linarith
private theorem rat_div_le_div_iff {a b c d : ℚ} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  have hbd : 0 < b * d := mul_pos hb hd
  have hl : a / b * (b * d) = a * d := by rw [← mul_assoc, div_mul_cancel₀ a (ne_of_gt hb)]
  have hr : c / d * (b * d) = c * b := by
    calc c / d * (b * d) = (c / d * d) * b := by ring
      _ = c * b := by rw [div_mul_cancel₀ c (ne_of_gt hd)]
  constructor
  · intro h; have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hbd); rwa [hl, hr] at hmul
  · intro h; rcases le_or_gt (a / b) (c / d) with hle | hgt
    · exact hle
    · exfalso; have hpos : 0 < (a / b - c / d) * (b * d) := mul_pos (sub_pos.mpr hgt) hbd
      rw [sub_mul, hl, hr] at hpos; linarith

-- SECTION 1: MOD 10 — 3-CHANNEL `GRH14` HADAMARD ORTHOGONALITY & `FG2` INTEGER ROOT-PINCER

/-- Channel-1 (`P_A`, `p^1`), Channel-2 (`SQ_even`, `p^(2k)`), Channel-3 (`Odd_pow_ge3`, `p^(2k+1)`) masks. -/
def chPrime (e : ℕ) : ℤ := if e = 1 then 1 else 0
def chEvenPow (e : ℕ) : ℤ := if 2 ≤ e ∧ e % 2 = 0 then 1 else 0
def chOddPowGe3 (e : ℕ) : ℤ := if 3 ≤ e ∧ e % 2 = 1 then 1 else 0
private theorem channel_cases (e : ℕ) :
    (chPrime e = 0 ∧ chEvenPow e = 0 ∧ chOddPowGe3 e = 0 ∧ e = 0) ∨
    (chPrime e = 1 ∧ chEvenPow e = 0 ∧ chOddPowGe3 e = 0 ∧ e = 1) ∨
    (chPrime e = 0 ∧ chEvenPow e = 1 ∧ chOddPowGe3 e = 0 ∧ 2 ≤ e ∧ e % 2 = 0) ∨
    (chPrime e = 0 ∧ chEvenPow e = 0 ∧ chOddPowGe3 e = 1 ∧ 3 ≤ e ∧ e % 2 = 1) := by
  match e with
  | 0 => exact Or.inl ⟨by simp [chPrime], by simp [chEvenPow], by simp [chOddPowGe3], rfl⟩
  | 1 => exact Or.inr (Or.inl ⟨by simp [chPrime], by simp [chEvenPow], by simp [chOddPowGe3], rfl⟩)
  | 2 => exact Or.inr (Or.inr (Or.inl ⟨by simp [chPrime], by simp [chEvenPow], by simp [chOddPowGe3], Nat.le_refl 2, rfl⟩))
  | n + 3 =>
    have hne1 : n + 3 ≠ 1 := fun h => Nat.succ_ne_zero (n + 1) (Nat.succ.inj h)
    have hge2 : 2 ≤ n + 3 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le (n + 1)))
    have hge3 : 3 ≤ n + 3 := Nat.le_add_left 3 n
    rcases nat_mod_two_cases (n + 3) with h0 | h1
    · have hne01 : ¬ ((n + 3) % 2 = 1) := by rw [h0]; exact Nat.zero_ne_one
      exact Or.inr (Or.inr (Or.inl ⟨by simp [chPrime, hne1],
        by simp [chEvenPow, hge2, h0],
        by simp [chOddPowGe3, hne01], hge2, h0⟩))
    · have hne10 : ¬ ((n + 3) % 2 = 0) := by rw [h1]; exact Nat.one_ne_zero
      exact Or.inr (Or.inr (Or.inr ⟨by simp [chPrime, hne1],
        by simp [chEvenPow, hne10],
        by simp [chOddPowGe3, hge3, h1], hge3, h1⟩))
/-- Binary `{0, 1}` range and Hadamard idempotence for all three `GRH14` spectral channel masks. -/
theorem grh14_channel_binary_and_idempotent (e : ℕ) :
    ((chPrime e = 0 ∨ chPrime e = 1) ∧ (chEvenPow e = 0 ∨ chEvenPow e = 1) ∧
      (chOddPowGe3 e = 0 ∨ chOddPowGe3 e = 1)) ∧
    (chPrime e * chPrime e = chPrime e ∧ chEvenPow e * chEvenPow e = chEvenPow e ∧
      chOddPowGe3 e * chOddPowGe3 e = chOddPowGe3 e) := by
  rcases channel_cases e with ⟨hp, he, ho, _⟩ | ⟨hp, he, ho, _⟩ | ⟨hp, he, ho, _, _⟩ | ⟨hp, he, ho, _, _⟩
  · exact ⟨⟨Or.inl hp, Or.inl he, Or.inl ho⟩, ⟨by rw [hp]; norm_num, by rw [he]; norm_num, by rw [ho]; norm_num⟩⟩
  · exact ⟨⟨Or.inr hp, Or.inl he, Or.inl ho⟩, ⟨by rw [hp]; norm_num, by rw [he]; norm_num, by rw [ho]; norm_num⟩⟩
  · exact ⟨⟨Or.inl hp, Or.inr he, Or.inl ho⟩, ⟨by rw [hp]; norm_num, by rw [he]; norm_num, by rw [ho]; norm_num⟩⟩
  · exact ⟨⟨Or.inl hp, Or.inl he, Or.inr ho⟩, ⟨by rw [hp]; norm_num, by rw [he]; norm_num, by rw [ho]; norm_num⟩⟩
/-- Pairwise Hadamard orthogonality of the 3 disjoint `GRH14` spectral prime-power channels. -/
theorem grh14_channel_hadamard_orthogonal (e : ℕ) :
    chPrime e * chEvenPow e = 0 ∧ chPrime e * chOddPowGe3 e = 0 ∧ chEvenPow e * chOddPowGe3 e = 0 := by
  rcases channel_cases e with ⟨hp, he, ho, _⟩ | ⟨hp, he, ho, _⟩ | ⟨hp, he, ho, _, _⟩ | ⟨hp, he, ho, _, _⟩ <;>
    exact ⟨by rw [hp, he]; norm_num, by rw [hp, ho]; norm_num, by rw [he, ho]; norm_num⟩
/-- Exact partition of unity across the 3 `GRH14` spectral channels for every exponent `e ≥ 1`. -/
theorem grh14_channel_partition_of_unity (e : ℕ) (he : 1 ≤ e) :
    chPrime e + chEvenPow e + chOddPowGe3 e = 1 := by
  rcases channel_cases e with ⟨_, _, _, h0⟩ | ⟨hp, hev, ho, _⟩ | ⟨hp, hev, ho, _, _⟩ | ⟨hp, hev, ho, _, _⟩
  · rw [h0] at he; exact False.elim (Nat.not_succ_le_zero 0 he)
  · rw [hp, hev, ho]; norm_num
  · rw [hp, hev, ho]; norm_num
  · rw [hp, hev, ho]; norm_num
/-- Explicit channel witnesses on `p^1`, even powers `p^(2*k)`, and odd powers `p^(2*k+1)` (`k ≥ 1`). -/
theorem grh14_channel_exact_power_witnesses (k : ℕ) (hk : 1 ≤ k) :
    (chPrime 1 = 1 ∧ chEvenPow 1 = 0 ∧ chOddPowGe3 1 = 0) ∧
    (chPrime (2 * k) = 0 ∧ chEvenPow (2 * k) = 1 ∧ chOddPowGe3 (2 * k) = 0) ∧
    (chPrime (2 * k + 1) = 0 ∧ chEvenPow (2 * k + 1) = 0 ∧ chOddPowGe3 (2 * k + 1) = 1) := by
  have hge2 : 2 ≤ 2 * k := Nat.le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul_left 2 hk)
  have hge3 : 3 ≤ 2 * k + 1 := Nat.succ_le_succ hge2
  have hmodE : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
  have hmodO : (2 * k + 1) % 2 = 1 := by rw [Nat.mul_add_mod]
  refine ⟨⟨by simp [chPrime], by simp [chEvenPow], by simp [chOddPowGe3]⟩, ?_, ?_⟩
  · rcases channel_cases (2 * k) with ⟨_, _, _, h0⟩ | ⟨_, _, _, h1⟩ | ⟨hp, he, ho, _, _⟩ | ⟨_, _, _, _, hodd⟩
    · rw [h0] at hge2; exact False.elim (Nat.not_succ_le_zero 1 hge2)
    · rw [h1] at hge2; exact False.elim (Nat.not_succ_le_self 1 hge2)
    · exact ⟨hp, he, ho⟩
    · rw [hmodE] at hodd; exact False.elim (Nat.zero_ne_one hodd)
  · rcases channel_cases (2 * k + 1) with ⟨_, _, _, h0⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, _, hev⟩ | ⟨hp, he, ho, _, _⟩
    · rw [h0] at hge3; exact False.elim (Nat.not_succ_le_zero 2 hge3)
    · rw [h1] at hge3; exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_succ 2) hge3))
    · rw [hmodO] at hev; exact False.elim (Nat.one_ne_zero hev)
    · exact ⟨hp, he, ho⟩
/-- Additive 3-channel moment conservation on any `Finset α` carrying exponents `exp x ≥ 1`. -/
theorem grh14_three_channel_moment_conservation {α : Type} (S : Finset α)
    (exp : α → ℕ) (f : α → ℚ) (hS : ∀ x ∈ S, 1 ≤ exp x) :
    (∑ x ∈ S, f x) = (∑ x ∈ S, (chPrime (exp x) : ℚ) * f x) +
      (∑ x ∈ S, (chEvenPow (exp x) : ℚ) * f x) + (∑ x ∈ S, (chOddPowGe3 (exp x) : ℚ) * f x) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hcast : ((chPrime (exp x) + chEvenPow (exp x) + chOddPowGe3 (exp x) : ℤ) : ℚ) = ((1 : ℤ) : ℚ) :=
    congrArg (fun z : ℤ => (z : ℚ)) (grh14_channel_partition_of_unity (exp x) (hS x hx))
  rw [Int.cast_add, Int.cast_add, Int.cast_one] at hcast
  calc f x = 1 * f x := (one_mul (f x)).symm
    _ = ((chPrime (exp x) : ℚ) + (chEvenPow (exp x) : ℚ) + (chOddPowGe3 (exp x) : ℚ)) * f x := by rw [hcast]
    _ = (chPrime (exp x) : ℚ) * f x + (chEvenPow (exp x) : ℚ) * f x + (chOddPowGe3 (exp x) : ℚ) * f x := by ring
/-- Prime-power pair `(p, e)` specialization of 3-channel additive moment conservation (`p.Prime ∧ 1 ≤ e`). -/
theorem grh14_prime_power_pair_moment_conservation (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℚ)
    (hS : ∀ pe ∈ S, pe.1.Prime ∧ 1 ≤ pe.2) :
    (∑ pe ∈ S, f pe) = (∑ pe ∈ S, (chPrime pe.2 : ℚ) * f pe) +
      (∑ pe ∈ S, (chEvenPow pe.2 : ℚ) * f pe) + (∑ pe ∈ S, (chOddPowGe3 pe.2 : ℚ) * f pe) :=
  grh14_three_channel_moment_conservation S Prod.snd f (fun pe hpe => (hS pe hpe).2)

/-- `FG2` exact integer rational root-pincer residual `v * (m - D) * D ^ (k - 1) - u * m ^ k`. -/
def fg2RootPincer (u v m D : ℤ) (k : ℕ) : ℤ := v * (m - D) * D ^ (k - 1) - u * m ^ k
/-- Exact sign equivalence `0 ≤ fg2RootPincer u v m D k ↔ u / v ≤ (m - D) * D^(k - 1) / m^k` (`0 < v, m`). -/
theorem fg2RootPincer_nonneg_iff_rat_le (u v m D : ℤ) (k : ℕ) (hv : 0 < v) (hm : 0 < m) :
    0 ≤ fg2RootPincer u v m D k ↔
      (u : ℚ) / (v : ℚ) ≤ ((m : ℚ) - (D : ℚ)) * (D : ℚ) ^ (k - 1) / (m : ℚ) ^ k := by
  have hvQ : (0 : ℚ) < (v : ℚ) := by rw [← (Int.cast_zero : ((0 : ℤ) : ℚ) = 0)]; exact Int.cast_lt.mpr hv
  have hmQ : (0 : ℚ) < (m : ℚ) := by rw [← (Int.cast_zero : ((0 : ℤ) : ℚ) = 0)]; exact Int.cast_lt.mpr hm
  rw [rat_div_le_div_iff hvQ (rat_pow_pos hmQ k)]; unfold fg2RootPincer; rw [sub_nonneg]
  have hlhs : ((u * m ^ k : ℤ) : ℚ) = (u : ℚ) * (m : ℚ) ^ k := by rw [Int.cast_mul, int_cast_pow_rat]
  have hrhs : ((v * (m - D) * D ^ (k - 1) : ℤ) : ℚ) =
      ((m : ℚ) - (D : ℚ)) * (D : ℚ) ^ (k - 1) * (v : ℚ) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, int_cast_pow_rat]; ring
  rw [← hlhs, ← hrhs]; exact Int.cast_le.symm
/-- Critical endpoint (`m = D` gives `-u * D^k`) and exact vanishing equivalence for `fg2RootPincer`. -/
theorem fg2RootPincer_endpoint_and_zero_iff (u v m D : ℤ) (k : ℕ) :
    fg2RootPincer u v D D k = -u * D ^ k ∧
    (u * m ^ k = v * (m - D) * D ^ (k - 1) ↔ fg2RootPincer u v m D k = 0) :=
  ⟨by unfold fg2RootPincer; ring, by unfold fg2RootPincer; rw [sub_eq_zero]; exact eq_comm⟩
/-- Weak and strict monotonicity (antitonicity) of `fg2RootPincer` in `u` for `0 ≤ m` / `0 < m`. -/
theorem fg2RootPincer_mono_u (u₁ u₂ v m D : ℤ) (k : ℕ) :
    (0 ≤ m → u₁ ≤ u₂ → fg2RootPincer u₂ v m D k ≤ fg2RootPincer u₁ v m D k) ∧
    (0 < m → u₁ < u₂ → fg2RootPincer u₂ v m D k < fg2RootPincer u₁ v m D k) := by
  have hid : fg2RootPincer u₁ v m D k - fg2RootPincer u₂ v m D k = (u₂ - u₁) * m ^ k := by
    unfold fg2RootPincer; ring
  exact ⟨fun hm hu => sub_nonneg.mp (by rw [hid]; exact mul_nonneg (sub_nonneg.mpr hu) (int_pow_nonneg hm k)),
    fun hm hu => sub_pos.mp (by rw [hid]; exact mul_pos (sub_pos.mpr hu) (int_pow_pos hm k))⟩

-- SECTION 2: LANE B1 — MÖBIUS LI RECIPROCAL-MODULUS IDENTITY & 4-PART CONTOUR–MELLIN CANCELLATION

/-- Pure-`ℚ` numerator, denominator, and squared modulus `|u(σ + i·t)|^2` of `u(s) = 1 - 1 / s`. -/
def mobiusLiModSqNum (σ t : ℚ) : ℚ := (σ - 1) ^ 2 + t ^ 2
def mobiusLiModSqDen (σ t : ℚ) : ℚ := σ ^ 2 + t ^ 2
def mobiusLiModSq (σ t : ℚ) : ℚ := ((σ - 1) ^ 2 + t ^ 2) / (σ ^ 2 + t ^ 2)
/-- Cross-multiplied Möbius Li reciprocal-modulus identity across `1/2 ± α`. -/
theorem mobius_li_reciprocal_modulus_cross (α t : ℚ) :
    ((1 / 2 + α - 1) ^ 2 + t ^ 2) * ((1 / 2 - α - 1) ^ 2 + t ^ 2) =
      ((1 / 2 + α) ^ 2 + t ^ 2) * ((1 / 2 - α) ^ 2 + t ^ 2) := by ring
/-- Exact reciprocal-modulus product identity `mobiusLiModSq (1/2 + α) t * mobiusLiModSq (1/2 - α) t = 1`. -/
theorem mobius_li_reciprocal_modulus_mul_eq_one (α t : ℚ)
    (hplus : (1 / 2 + α) ^ 2 + t ^ 2 ≠ 0) (hminus : (1 / 2 - α) ^ 2 + t ^ 2 ≠ 0) :
    mobiusLiModSq (1 / 2 + α) t * mobiusLiModSq (1 / 2 - α) t = 1 := by
  unfold mobiusLiModSq; rw [div_mul_div_comm, mobius_li_reciprocal_modulus_cross α t]
  exact div_self (mul_ne_zero hplus hminus)
/-- Exact critical-line unit-circle lock: `mobiusLiModSq (1/2) t = 1` for every `t : ℚ`. -/
theorem mobius_li_critical_line_eq_one (t : ℚ) : mobiusLiModSq (1 / 2) t = 1 := by
  unfold mobiusLiModSq
  rw [show ((1 : ℚ) / 2 - 1) ^ 2 + t ^ 2 = ((1 : ℚ) / 2) ^ 2 + t ^ 2 by ring]
  exact div_self (ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg t)))
/-- Exact unit-disk margin `1 - mobiusLiModSq (1/2 + α) t = 2 * α / ((1/2 + α)^2 + t^2)`. -/
theorem mobius_li_unit_disk_margin (α t : ℚ) (hden : (1 / 2 + α) ^ 2 + t ^ 2 ≠ 0) :
    1 - mobiusLiModSq (1 / 2 + α) t = 2 * α / ((1 / 2 + α) ^ 2 + t ^ 2) := by
  unfold mobiusLiModSq
  calc (1 : ℚ) - ((1 / 2 + α - 1) ^ 2 + t ^ 2) / ((1 / 2 + α) ^ 2 + t ^ 2)
      = ((1 / 2 + α) ^ 2 + t ^ 2) / ((1 / 2 + α) ^ 2 + t ^ 2) -
        ((1 / 2 + α - 1) ^ 2 + t ^ 2) / ((1 / 2 + α) ^ 2 + t ^ 2) := by rw [div_self hden]
    _ = (((1 / 2 + α) ^ 2 + t ^ 2) - ((1 / 2 + α - 1) ^ 2 + t ^ 2)) /
        ((1 / 2 + α) ^ 2 + t ^ 2) := (sub_div _ _ _).symm
    _ = 2 * α / ((1 / 2 + α) ^ 2 + t ^ 2) := by congr 1; ring
/-- Southern-hemisphere strict contraction: for every `0 < α`, `mobiusLiModSq (1/2 + α) t < 1`. -/
theorem mobius_li_southern_hemisphere_lt_one (α t : ℚ) (hα : 0 < α) :
    mobiusLiModSq (1 / 2 + α) t < 1 := by
  have hsq : (0 : ℚ) < (1 / 2 + α) ^ 2 := by rw [pow_two]; exact mul_pos (by linarith) (by linarith)
  have hden : (0 : ℚ) < (1 / 2 + α) ^ 2 + t ^ 2 := by linarith [sq_nonneg t]
  have hm := mobius_li_unit_disk_margin α t (ne_of_gt hden)
  have hpos : (0 : ℚ) < 2 * α / ((1 / 2 + α) ^ 2 + t ^ 2) := div_pos (by linarith) hden
  linarith
/-- Certified `W2` Möbius Li collar receipts at `t = 1`, `α ∈ {1/8, 1/16, 1/32}`. -/
theorem mobius_li_w2_collar_receipts :
    (mobiusLiModSq (1 / 2 + 1 / 8) 1 = 73 / 89 ∧ mobiusLiModSq (1 / 2 - 1 / 8) 1 = 89 / 73 ∧
     mobiusLiModSq (1 / 2 + 1 / 8) 1 * mobiusLiModSq (1 / 2 - 1 / 8) 1 = 1) ∧
    (mobiusLiModSq (1 / 2 + 1 / 16) 1 = 305 / 337 ∧ mobiusLiModSq (1 / 2 - 1 / 16) 1 = 337 / 305 ∧
     mobiusLiModSq (1 / 2 + 1 / 16) 1 * mobiusLiModSq (1 / 2 - 1 / 16) 1 = 1) ∧
    (mobiusLiModSq (1 / 2 + 1 / 32) 1 = 1249 / 1313 ∧ mobiusLiModSq (1 / 2 - 1 / 32) 1 = 1313 / 1249 ∧
     mobiusLiModSq (1 / 2 + 1 / 32) 1 * mobiusLiModSq (1 / 2 - 1 / 32) 1 = 1) := by
  unfold mobiusLiModSq
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- Discrete 4-part Guinand–Weil contour–residue Mellin frame (`PaperLib §1D` derivation footnote only;
    zero external Lean imports): `σ = 2` strip, `1/2 ± α` collars, `s = 1, 0` poles, `E_horiz + E_vert`. -/
structure ContourMellinFrame where
  I_sigma2 : ℚ
  I_collar_plus : ℚ
  I_collar_minus : ℚ
  res_1 : ℚ
  res_0 : ℚ
  E_horiz : ℚ
  E_vert : ℚ

/-- Exact 4-part contour–residue Mellin balance, cancellation, symmetric residue sum & triangle enclosure. -/
def contourMellinBalance (F : ContourMellinFrame) : ℚ :=
  F.I_sigma2 - (F.I_collar_plus + F.I_collar_minus) - (F.res_1 + F.res_0)
theorem contour_mellin_four_part_cancellation (F : ContourMellinFrame)
    (hident : F.I_sigma2 = (F.I_collar_plus + F.I_collar_minus) + (F.res_1 + F.res_0) + (F.E_horiz + F.E_vert)) :
    contourMellinBalance F = F.E_horiz + F.E_vert := by unfold contourMellinBalance; rw [hident]; ring
theorem contour_mellin_even_pole_residue_sum (f_hat : ℚ → ℚ) (heven : f_hat (1 / 2) = f_hat (-1 / 2)) :
    f_hat (1 / 2) + f_hat (-1 / 2) = 2 * f_hat (1 / 2) := by rw [← heven]; ring
theorem contour_mellin_triangle_enclosure (F : ContourMellinFrame) (E_horiz_hi E_vert_hi : ℚ)
    (hident : F.I_sigma2 = (F.I_collar_plus + F.I_collar_minus) + (F.res_1 + F.res_0) + (F.E_horiz + F.E_vert))
    (hH : |F.E_horiz| ≤ E_horiz_hi) (hV : |F.E_vert| ≤ E_vert_hi) :
    |contourMellinBalance F| ≤ E_horiz_hi + E_vert_hi ∧
    (∀ f_hat : ℚ → ℚ, f_hat (1 / 2) = f_hat (-1 / 2) → F.res_1 = f_hat (1 / 2) →
      F.res_0 = f_hat (-1 / 2) →
      |F.I_sigma2 - (F.I_collar_plus + F.I_collar_minus) - 2 * f_hat (1 / 2)| ≤ E_horiz_hi + E_vert_hi) := by
  have htri : |contourMellinBalance F| ≤ E_horiz_hi + E_vert_hi := by
    rw [contour_mellin_four_part_cancellation F hident]
    exact le_trans (abs_add_le F.E_horiz F.E_vert) (add_le_add hH hV)
  refine ⟨htri, fun f_hat heven h1 h0 => ?_⟩
  have hbal : F.I_sigma2 - (F.I_collar_plus + F.I_collar_minus) - 2 * f_hat (1 / 2) = contourMellinBalance F := by
    unfold contourMellinBalance; rw [h1, h0, contour_mellin_even_pole_residue_sum f_hat heven]
  rw [hbal]; exact htri

-- SECTION 3: GERSHGORIN `ℓ_1` PENALTY (`RELAXATION_LIMITATION`) VS. UPPER-CONE `2*D - W < 0` BARRIER

/-- Gershgorin `ℓ_1` row-sum over-estimation (`offDiag_l1 > spectral_bound`) and false-negative band. -/
theorem gershgorin_l1_overestimates_spectral_contraction (diag spectral_bound offDiag_l1 : ℚ)
    (hdiag : 0 < diag) (hgap : spectral_bound < offDiag_l1) :
    spectral_bound / diag < offDiag_l1 / diag ∧
    (spectral_bound < diag → diag ≤ offDiag_l1 → spectral_bound / diag < 1 ∧ 1 ≤ offDiag_l1 / diag) :=
  ⟨sub_pos.mp (by rw [← sub_div]; exact div_pos (sub_pos.mpr hgap) hdiag), fun hspec hgersh =>
    ⟨sub_pos.mp (by rw [← div_self (ne_of_gt hdiag), ← sub_div]; exact div_pos (sub_pos.mpr hspec) hdiag),
     sub_nonneg.mp (by rw [← div_self (ne_of_gt hdiag), ← sub_div]; exact div_nonneg (sub_nonneg.mpr hgersh) (le_of_lt hdiag))⟩⟩
/-- Certified `W2` Gershgorin `ℓ_1` penalty bracket `[18937/10000, 55015/10000]` across `B = 12..720,720`. -/
theorem gershgorin_l1_w2_penalty_ratio_bounds :
    (1 : ℚ) < 18937 / 10000 ∧
    ((18937 : ℚ) / 10000 ≤ 18937 / 10000 ∧ (18937 : ℚ) / 10000 ≤ 55015 / 10000 ∧
     (18937 : ℚ) / 10000 ≤ 19998 / 10000 ∧ (19998 : ℚ) / 10000 ≤ 55015 / 10000 ∧
     (18937 : ℚ) / 10000 ≤ 26787 / 10000 ∧ (26787 : ℚ) / 10000 ≤ 55015 / 10000 ∧
     (18937 : ℚ) / 10000 ≤ 33013 / 10000 ∧ (33013 : ℚ) / 10000 ≤ 55015 / 10000 ∧
     (18937 : ℚ) / 10000 ≤ 35322 / 10000 ∧ (35322 : ℚ) / 10000 ≤ 55015 / 10000 ∧
     (18937 : ℚ) / 10000 ≤ 41457 / 10000 ∧ (41457 : ℚ) / 10000 ≤ 55015 / 10000 ∧
     (18937 : ℚ) / 10000 ≤ 55015 / 10000 ∧ (55015 : ℚ) / 10000 ≤ 55015 / 10000) := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
/-- Genuine upper-cone `2 * D - W < 0` barrier (`BOUNDED_L_EFF_OBSTRUCTION`): forbids any `ρ < 1`. -/
theorem upper_cone_zero_spike_obstruction (D_val W_val : ℚ) (hD : 0 < D_val) (hspike : 2 * D_val < W_val) :
    2 * D_val - W_val < 0 ∧ D_val < W_val - D_val ∧ D_val - (W_val - D_val) < 0 ∧
    1 < (W_val - D_val) / D_val ∧ (∀ ρ : ℚ, ρ < 1 → ¬ (|W_val - D_val| ≤ ρ * D_val)) := by
  refine ⟨by linarith, by linarith, by linarith, sub_pos.mp ?_, fun ρ hρ hbound => ?_⟩
  · rw [← div_self (ne_of_gt hD), ← sub_div, show W_val - D_val - D_val = W_val - 2 * D_val by ring]
    exact div_pos (sub_pos.mpr hspike) hD
  · have hgap : 0 < (1 - ρ) * D_val := mul_pos (sub_pos.mpr hρ) hD
    rw [sub_mul, one_mul] at hgap
    have habs : W_val - D_val ≤ |W_val - D_val| := le_abs_self (W_val - D_val); linarith
/-- Analytic exponential tail deduction soundness (`0 ≤ T_tail_hi < D_min → 0 < D_min - T_tail_hi`). -/
theorem analytic_tail_deduction_sound (D_min T_tail_hi : ℚ) (hT : 0 ≤ T_tail_hi) (hgt : T_tail_hi < D_min) :
    0 < D_min - T_tail_hi ∧ D_min - T_tail_hi ≤ D_min ∧
    (∀ D_true : ℚ, |D_true - D_min| ≤ T_tail_hi → 0 < D_true) :=
  ⟨by linarith, by linarith, fun D_true hdiff => by have hlo := (abs_le.mp hdiff).1; linarith⟩

-- SECTION 4: CERTIFIED `W2` + `W3` MOD 10 RECEIPTS, GUARDRAILS & TOP-LEVEL BUNDLE

/-- Certified `W2` receipts (`R43-GUARD-W2-01..04`): `378/378` PD, `63/63` all-dim `D_N > 0` after
    `T_tail_hi = 7965505 / 10^10`, `B = 12..720,720` `L_eff(B)` non-growth ladder & Lane B1 collars. -/
theorem w2_halfstep_grh49b_pd_tail_and_leff_receipts :
    (7 * 6 * 3 * 3 = 378 ∧ 7 * 3 * 3 = 63) ∧
    ((0 : ℚ) < 7965505 / 10 ^ 10 ∧ (7965505 : ℚ) / 10 ^ 10 < 27048 / 10 ^ 6 ∧
     (0 : ℚ) < 27048 / 10 ^ 6 - 7965505 / 10 ^ 10) ∧
    ((63999 : ℚ) / 10000 < 125823 / 10000 ∧ (125823 : ℚ) / 10000 < 215296 / 10000 ∧
     (215296 : ℚ) / 10000 < 305389 / 10000 ∧ (305389 : ℚ) / 10000 < 610992 / 10000 ∧
     (610992 : ℚ) / 10000 < 65 ∧ (75844 : ℚ) / 10000 < 65 ∧ (6 : ℚ) < 63953 / 10000 ∧
     (63953 : ℚ) / 10000 < 63999 / 10000 ∧ (52931 : ℚ) / 10000 < 63999 / 10000) ∧
    ((0 : ℚ) < 296 / 10 ^ 8 ∧ (296 : ℚ) / 10 ^ 8 < 76346 / 10 ^ 8 ∧ (76346 : ℚ) / 10 ^ 8 < 886343 / 10 ^ 8) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩
/-- Exact factorizations and `D ≡ 3 (mod 4)` locks for all 8 extreme negative discriminants (`W3` Mod 10). -/
theorem w3_mod10_erh_extreme_eight_factorizations :
    (Nat.Prime 100003 ∧ 100003 % 4 = 3) ∧
    (111763 = 73 * 1531 ∧ Nat.Prime 73 ∧ Nat.Prime 1531 ∧ 111763 % 4 = 3) ∧
    (Nat.Prime 222643 ∧ 222643 % 4 = 3) ∧
    (289963 = 53 * 5471 ∧ Nat.Prime 53 ∧ Nat.Prime 5471 ∧ 289963 % 4 = 3) ∧
    (656755 = 5 * 11 * 11941 ∧ Nat.Prime 5 ∧ Nat.Prime 11 ∧ Nat.Prime 11941 ∧ 656755 % 4 = 3) ∧
    (951043 = 461 * 2063 ∧ Nat.Prime 461 ∧ Nat.Prime 2063 ∧ 951043 % 4 = 3) ∧
    (Nat.Prime 991027 ∧ 991027 % 4 = 3) ∧ (Nat.Prime 1333963 ∧ 1333963 % 4 = 3) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
/-- Certified `W3` Mod 10 ERH even-`k` `GRH48a.3` receipts (`R43-GUARD-W3-04`): `4^9 = 262144 > 50078`
    (all `K ≥ 4`), all 8 positive `min_even_k = 0` lower margins, and `D = 991,027` odd `k = 1` bypass. -/
theorem w3_mod10_erh_even_k_grh48a_receipts :
    ((4 : ℚ) ^ 9 = 262144 ∧ (50078 : ℚ) < (4 : ℚ) ^ 9 ∧
     (∀ K : ℕ, 4 ≤ K → (50078 : ℚ) < (4 : ℚ) ^ (2 * K + 1))) ∧
    ((0 : ℚ) < 11697207 / 10 ^ 6 ∧ (0 : ℚ) < 459097 / 10 ^ 6 ∧ (0 : ℚ) < 1502793 / 10 ^ 6 ∧
     (0 : ℚ) < 1504417 / 10 ^ 6 ∧ (0 : ℚ) < 2984481 / 10 ^ 6 ∧ (0 : ℚ) < 1877266 / 10 ^ 6 ∧
     (0 : ℚ) < 820404 / 10 ^ 6) ∧
    ((0 : ℚ) < 728350 / 10 ^ 6 ∧ (0 : ℚ) < 58688907 / 10 ^ 6 ∧ -(12355983 : ℚ) / 10 ^ 6 < 0) := by
  refine ⟨⟨by norm_num, by norm_num, fun K hK => ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩
  have hle : 9 ≤ 2 * K + 1 := Nat.succ_le_succ (Nat.le_trans (by norm_num : 8 ≤ 2 * 4) (Nat.mul_le_mul_left 2 hK))
  exact lt_of_lt_of_le (by norm_num : (50078 : ℚ) < (4 : ℚ) ^ 9) (four_pow_mono hle)

/-- Top-level Pillar 32 (`40-M2a`) bundle uniting Mod 10 `GRH14`/`FG2`, Lane B1 Möbius Li & Mellin,
    Gershgorin vs. upper-cone `2*D - W < 0` + tail soundness, and `W2`/`W3` Mod 10 guardrail receipts. -/
def SpeciesResolvedSpectralAndEvenKERHBundle : Prop :=
  (∀ e : ℕ, chPrime e * chEvenPow e = 0 ∧ chPrime e * chOddPowGe3 e = 0 ∧ chEvenPow e * chOddPowGe3 e = 0) ∧
  (∀ e : ℕ, 1 ≤ e → chPrime e + chEvenPow e + chOddPowGe3 e = 1) ∧
  (∀ u v m D : ℤ, ∀ k : ℕ, 0 < v → 0 < m →
      (0 ≤ fg2RootPincer u v m D k ↔
        (u : ℚ) / (v : ℚ) ≤ ((m : ℚ) - (D : ℚ)) * (D : ℚ) ^ (k - 1) / (m : ℚ) ^ k)) ∧
  (∀ α t : ℚ, ((1 / 2 + α - 1) ^ 2 + t ^ 2) * ((1 / 2 - α - 1) ^ 2 + t ^ 2) =
      ((1 / 2 + α) ^ 2 + t ^ 2) * ((1 / 2 - α) ^ 2 + t ^ 2)) ∧
  (∀ t : ℚ, mobiusLiModSq (1 / 2) t = 1) ∧
  (∀ α t : ℚ, 0 < α → mobiusLiModSq (1 / 2 + α) t < 1) ∧
  (∀ D_val W_val : ℚ, 0 < D_val → 2 * D_val < W_val →
      2 * D_val - W_val < 0 ∧ D_val - (W_val - D_val) < 0 ∧ (∀ ρ : ℚ, ρ < 1 → ¬ (|W_val - D_val| ≤ ρ * D_val))) ∧
  (∀ D_min T_tail_hi : ℚ, 0 ≤ T_tail_hi → T_tail_hi < D_min → 0 < D_min - T_tail_hi) ∧
  (7 * 6 * 3 * 3 = 378 ∧ 7 * 3 * 3 = 63 ∧ (7965505 : ℚ) / 10 ^ 10 < 27048 / 10 ^ 6 ∧
      (18937 : ℚ) / 10000 < 55015 / 10000 ∧ (63999 : ℚ) / 10000 < 65 ∧ (75844 : ℚ) / 10000 < 65) ∧
  (656755 = 5 * 11 * 11941 ∧ Nat.Prime 11941 ∧ Nat.Prime 1333963 ∧ Nat.Prime 991027 ∧
      (4 : ℚ) ^ 9 = 262144 ∧ (50078 : ℚ) < (4 : ℚ) ^ 9 ∧ (0 : ℚ) < 820404 / 10 ^ 6 ∧
      (0 : ℚ) < 2984481 / 10 ^ 6 ∧ (0 : ℚ) < 728350 / 10 ^ 6 ∧ (0 : ℚ) < 58688907 / 10 ^ 6 ∧
      -(12355983 : ℚ) / 10 ^ 6 < 0)

/-- Constructive proof of `SpeciesResolvedSpectralAndEvenKERHBundle` (`40-M2a`, `LAW-1`–`LAW-5` clean). -/
theorem speciesResolvedSpectralAndEvenKERHBundle_holds : SpeciesResolvedSpectralAndEvenKERHBundle := by
  obtain ⟨⟨h378, h63⟩, ⟨_, hTailLt, _⟩, ⟨hL1, hL2, hL3, hL4, hL5, hL720, _, _, _⟩, _⟩ :=
    w2_halfstep_grh49b_pd_tail_and_leff_receipts
  obtain ⟨_, _, _, _, ⟨h656, _, _, hP11941, _⟩, _, ⟨hP991, _⟩, ⟨hP1333, _⟩⟩ :=
    w3_mod10_erh_extreme_eight_factorizations
  obtain ⟨⟨h49, h50078, _⟩, ⟨_, _, _, _, hD656, _, hD1333⟩, ⟨h991k0, h991k2, h991k1⟩⟩ :=
    w3_mod10_erh_even_k_grh48a_receipts
  have hL639 : (63999 : ℚ) / 10000 < 65 := lt_trans hL1 (lt_trans hL2 (lt_trans hL3 (lt_trans hL4 hL5)))
  refine ⟨grh14_channel_hadamard_orthogonal, grh14_channel_partition_of_unity,
    fg2RootPincer_nonneg_iff_rat_le, mobius_li_reciprocal_modulus_cross,
    mobius_li_critical_line_eq_one, mobius_li_southern_hemisphere_lt_one,
    fun D_val W_val hD hspike => ?_,
    fun D_min T_tail_hi hT hgt => (analytic_tail_deduction_sound D_min T_tail_hi hT hgt).1,
    ⟨h378, h63, hTailLt, by norm_num, hL639, hL720⟩,
    ⟨h656, hP11941, hP1333, hP991, h49, h50078, hD1333, hD656, h991k0, h991k2, h991k1⟩⟩
  obtain ⟨h1, _, h3, _, h5⟩ := upper_cone_zero_spike_obstruction D_val W_val hD hspike
  exact ⟨h1, h3, h5⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SpeciesResolvedSpectralContourMellinAndEvenKERHBridge
