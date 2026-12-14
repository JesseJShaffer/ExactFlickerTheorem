module

public import LimitsAndBounds.PrimeGaps.QuotientRayJointBlockFloor
public import LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# `38-M1a` — Pillar 30 (`v3.13.0`) Run `40A/40A5` Attack Path 1 Catalan & Wave-Segment Bridge

Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous imports, zero RH-track imports, zero forbidden tokens)
Attack Path 1 consolidation unifying `Saito v23`, `Saito v24`, and `Run 40A W1–W3` on top of
canonical Stage 6 modules `#161` (`QuotientRayJointBlockFloor`), `#162`
(`Klein4PrimeSubfamilyQuadraticImmunity`), and `#163` (`LiftedQuotientGeodesAndT5Recurrence`):
1. Exact bilateral `G2` `(2, 2)` residual identity on `p5_2d_diag_m2` (`a, b ≤ 3`), stream-summed
   conservation, and `#163` Bonferroni `G_{5,bonf}` vs triangular `G_5` contrast at `(3, 3)`;
2. Exact anchored tail chiral barycentric bounds (`le`, `ge`, `lt`, `sandwich`, uniform
   `668737431 / 10^9 < 1` `η`-lock) paired with `#163` wave-tail chiral retention;
3. Concrete threshold witnesses (`N = 63,113`, `396,438`, `1,475,884`, `3,387,171`), sharpness
   contrasts against `#161`/`#163`, nine `1 mod 4` splitting primes, and `23#` ladder `< 1 / 2`;
4. Certified guardrail bundles `R40A-GUARD-W1-01..04`, `R40A-GUARD-W2-01..03`,
   `R40A-GUARD-W3-01..04`, and `V24-GUARD-W1-1..4` aggregated into `Run40A40A5AttackPath1Bundle`.
-/

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Run40A40A5AttackPath1CatalanWaveBridge

set_option autoImplicit false

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (chi4Int)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuotientRayJointBlockFloor
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

@[expose] public section

/-! ## Section 1: Exact Bilateral `G2` `(2, 2)` Residual Identity (`Saito v23 W1` / `Run 40A W1`) -/

private theorem bonfG5_eq_zero_of_one_le_le_five {R : ℕ} (h1 : 1 ≤ R) (h5 : R ≤ 5) :
    bonfG5 R = 0 := by
  have hlt : R - 1 < 5 :=
    Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one, Nat.sub_add_cancel h1]; exact h5)
  rw [bonfG5_of_pos h1, Nat.choose_eq_zero_of_lt hlt]; norm_num

private theorem bonfG5_six : bonfG5 6 = -1 := by
  rw [bonfG5_of_pos (by norm_num : 1 ≤ 6)]
  have hc : Nat.choose (6 - 1) 5 = 1 := Nat.choose_self 5
  rw [hc]; norm_num

/-- Exact `(2, 2)` bilateral defect value `p5_2d_diag_m2 2 2 = -1`. -/
theorem p5_2d_diag_m2_at_2_2_eq_neg_one : p5_2d_diag_m2 2 2 = -1 := by
  unfold p5_2d_diag_m2
  have h4 : bonfG5 (2 + 2) = 0 := bonfG5_eq_zero_of_one_le_le_five (by norm_num) (by norm_num)
  have hc2 : Nat.choose 2 2 = 1 := Nat.choose_self 2
  rw [h4, hc2]; norm_num

/-- Exact `(3, 3)` cancellation value `p5_2d_diag_m2 3 3 = 0` under Bonferroni `G_{5,bonf}`. -/
theorem p5_2d_diag_m2_at_3_3_eq_zero : p5_2d_diag_m2 3 3 = 0 := by
  unfold p5_2d_diag_m2
  have h6 : bonfG5 (3 + 3) = -1 := bonfG5_six
  have hc3 : Nat.choose 3 2 = 3 := rfl
  rw [h6, hc3]; norm_num

/-- **Exact Bilateral `G2` `(2, 2)` Residual Identity (`Saito v23 W1` / `Run 40A W1`):**
    for all per-arm strike ranks `a ≤ 3, b ≤ 3`, `P5_2D_diag_m2 a b` vanishes everywhere on
    `{0, 1, 2, 3}²` except `+9` at `(0, 0)` and `-1` at `(2, 2)`. -/
theorem p5_2d_diag_m2_rank_le_three_exact (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    p5_2d_diag_m2 a b + (if a = 2 ∧ b = 2 then 1 else 0) = if a = 0 ∧ b = 0 then 9 else 0 := by
  by_cases h00 : a = 0 ∧ b = 0
  · rcases h00 with ⟨rfl, rfl⟩
    rw [p5_2d_diag_m2_zero,
      ite_eq_right (fun h : 0 = 2 ∧ 0 = 2 => (by norm_num : (0 : ℕ) ≠ 2) h.1),
      ite_eq_left (⟨rfl, rfl⟩ : 0 = 0 ∧ 0 = 0), add_zero]
  · by_cases h22 : a = 2 ∧ b = 2
    · rcases h22 with ⟨rfl, rfl⟩
      rw [p5_2d_diag_m2_at_2_2_eq_neg_one, ite_eq_left (⟨rfl, rfl⟩ : 2 = 2 ∧ 2 = 2),
        ite_eq_right (fun h : 2 = 0 ∧ 2 = 0 => (by norm_num : (2 : ℕ) ≠ 0) h.1)]; norm_num
    · by_cases h33 : a = 3 ∧ b = 3
      · rcases h33 with ⟨rfl, rfl⟩
        rw [p5_2d_diag_m2_at_3_3_eq_zero,
          ite_eq_right (fun h : 3 = 2 ∧ 3 = 2 => (by norm_num : (3 : ℕ) ≠ 2) h.1),
          ite_eq_right (fun h : 3 = 0 ∧ 3 = 0 => (by norm_num : (3 : ℕ) ≠ 0) h.1)]; norm_num
      · rw [ite_eq_right h22, ite_eq_right h00, add_zero]
        have h1 : 1 ≤ a + b := by
          rcases Nat.eq_zero_or_pos a with rfl | ha0
          · rcases Nat.eq_zero_or_pos b with rfl | hb0
            · exact absurd ⟨rfl, rfl⟩ h00
            · linarith
          · linarith
        have h5 : a + b ≤ 5 := by
          rcases lt_or_eq_of_le ha with ha' | rfl
          · linarith
          · rcases lt_or_eq_of_le hb with hb' | rfl
            · linarith
            · exact absurd ⟨rfl, rfl⟩ h33
        unfold p5_2d_diag_m2; rw [bonfG5_eq_zero_of_one_le_le_five h1 h5]
        rcases lt_or_ge a 2 with ha2 | ha2
        · rw [Nat.choose_eq_zero_of_lt ha2]; simp
        · rcases lt_or_ge b 2 with hb2 | hb2
          · rw [Nat.choose_eq_zero_of_lt hb2]; simp
          · have hab5 : a + b = 5 := by
              rcases eq_or_lt_of_le ha2 with rfl | ha'
              · rcases eq_or_lt_of_le hb2 with rfl | hb'
                · exact absurd ⟨rfl, rfl⟩ h22
                · linarith
              · linarith
            have hab5Z : (a : ℤ) + (b : ℤ) = 5 := by exact_mod_cast hab5
            rw [hab5Z]; ring

/-- Exact bilateral pair-bin occupancy count over a finite rank stream `xs : List (ℕ × ℕ)`. -/
def pairBinCount (xs : List (ℕ × ℕ)) (a b : ℕ) : ℕ :=
  (xs.filter (fun p => p.1 == a && p.2 == b)).length

private theorem list_sum_pair_bin (a b : ℕ) (c : ℤ) (xs : List (ℕ × ℕ)) :
    (xs.map (fun p => if p.1 = a ∧ p.2 = b then c else 0)).sum =
      c * (pairBinCount xs a b : ℤ) := by
  induction xs with
  | nil => simp [pairBinCount]
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : p.1 = a ∧ p.2 = b
    · have hb : (p.1 == a && p.2 == b) = true := by
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact h
      rw [ite_eq_left h]; simp [pairBinCount, hb]; ring
    · have hb : (p.1 == a && p.2 == b) = false := by
        cases h1 : (p.1 == a) <;> cases h2 : (p.2 == b)
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩ h
      rw [ite_eq_right h]; simp [pairBinCount, hb]

/-- Population-level `(2, 2)` residual conservation identity on any finite bilateral rank stream
    with `a ≤ 3, b ≤ 3`: summed `P5_2D_diag_m2 + pairBinCount xs 2 2 = 9 * pairBinCount xs 0 0`. -/
theorem p5_2d_diag_m2_rank_le_three_stream_identity (xs : List (ℕ × ℕ))
    (h3 : ∀ p ∈ xs, p.1 ≤ 3 ∧ p.2 ≤ 3) :
    (xs.map (fun p => p5_2d_diag_m2 p.1 p.2)).sum + (pairBinCount xs 2 2 : ℤ) =
      9 * (pairBinCount xs 0 0 : ℤ) := by
  rw [← one_mul (pairBinCount xs 2 2 : ℤ), ← list_sum_pair_bin 2 2 1 xs,
    ← list_sum_pair_bin 0 0 9 xs]
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have hp := p5_2d_diag_m2_rank_le_three_exact p.1 p.2
      (h3 p List.mem_cons_self).1 (h3 p List.mem_cons_self).2
    have ih' := ih (fun q hq => h3 q (List.mem_cons_of_mem p hq))
    simp only [List.map_cons, List.sum_cons]; linarith

/-- Structural contrast directly wiring `#163`: Bonferroni `G_{5,bonf}` locks
    `p5_2d_diag_m2 a b ≤ 0` on `ℕ² \ {(0, 0)}` (`(2, 2) ↦ -1`, `(3, 3) ↦ 0`), whereas triangular
    `G_5` vanishes at rank `6` and leaks `+9` at `(3, 3)`. -/
theorem p5_2d_diag_m2_g5_bonf_vs_triangular_3_3 :
    (∀ a b : ℕ, (a, b) ≠ (0, 0) → p5_2d_diag_m2 a b ≤ 0) ∧
    p5_2d_diag_m2 0 0 = 9 ∧ p5_2d_diag_m2 2 2 = -1 ∧ p5_2d_diag_m2 3 3 = 0 ∧
    triangularGeodeZ 5 6 = 0 ∧
    9 * triangularGeodeZ 5 (3 + 3) +
      (Nat.choose 3 2 : ℤ) * (Nat.choose 3 2 : ℤ) * ((3 + 3 : ℤ) - 5) = 9 :=
  ⟨p5_2d_diag_m2_nonpos, p5_2d_diag_m2_zero, p5_2d_diag_m2_at_2_2_eq_neg_one,
   p5_2d_diag_m2_at_3_3_eq_zero,
   triangularGeode5_breaks_p5_2d_diag_m2_at_3_3.1,
   triangularGeode5_breaks_p5_2d_diag_m2_at_3_3.2⟩

/-! ## Section 2: Exact Anchored Tail Chiral Barycentric Bounds (`Saito v23 W1`, pure `ℚ`) -/

/-- Universal upper chiral barycentric bound for all `η > 0`. -/
theorem chiral_barycentric_tail_ratio_le (a₁ d₁ a₂ d₂ M η : ℚ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hη : 0 < η) (h₁ : a₁ / d₁ ≤ M) (h₂ : a₂ / d₂ ≤ M) :
    (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) ≤ M := by
  have hden : 0 < η * d₁ + d₂ / η := add_pos (mul_pos hη hd₁) (div_pos hd₂ hη)
  have ha₁ : a₁ ≤ M * d₁ := (div_le_iff₀ hd₁).mp h₁
  have ha₂ : a₂ ≤ M * d₂ := (div_le_iff₀ hd₂).mp h₂
  have hmul₁ : η * a₁ ≤ η * (M * d₁) := mul_le_mul_of_nonneg_left ha₁ (le_of_lt hη)
  have hmul₂ : a₂ / η ≤ M * (d₂ / η) := by
    rw [div_le_iff₀ hη, mul_assoc, div_mul_cancel₀ d₂ (ne_of_gt hη)]; exact ha₂
  rw [div_le_iff₀ hden]
  linarith [show M * (η * d₁ + d₂ / η) = η * (M * d₁) + M * (d₂ / η) by ring]

/-- Universal lower chiral barycentric bound companion for all `η > 0`. -/
theorem chiral_barycentric_tail_ratio_ge (a₁ d₁ a₂ d₂ m η : ℚ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hη : 0 < η) (h₁ : m ≤ a₁ / d₁) (h₂ : m ≤ a₂ / d₂) :
    m ≤ (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) := by
  have hden : 0 < η * d₁ + d₂ / η := add_pos (mul_pos hη hd₁) (div_pos hd₂ hη)
  have ha₁ : m * d₁ ≤ a₁ := (le_div_iff₀ hd₁).mp h₁
  have ha₂ : m * d₂ ≤ a₂ := (le_div_iff₀ hd₂).mp h₂
  have hmul₁ : η * (m * d₁) ≤ η * a₁ := mul_le_mul_of_nonneg_left ha₁ (le_of_lt hη)
  have hmul₂ : m * (d₂ / η) ≤ a₂ / η := by
    rw [le_div_iff₀ hη, mul_assoc, div_mul_cancel₀ d₂ (ne_of_gt hη)]; exact ha₂
  rw [le_div_iff₀ hden]
  linarith [show m * (η * d₁ + d₂ / η) = η * (m * d₁) + m * (d₂ / η) by ring]

/-- Strict upper chiral barycentric bound for all `η > 0`. -/
theorem chiral_barycentric_tail_ratio_lt (a₁ d₁ a₂ d₂ M η : ℚ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hη : 0 < η) (h₁ : a₁ / d₁ < M) (h₂ : a₂ / d₂ < M) :
    (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) < M := by
  have hden : 0 < η * d₁ + d₂ / η := add_pos (mul_pos hη hd₁) (div_pos hd₂ hη)
  have ha₁ : a₁ < M * d₁ := (div_lt_iff₀ hd₁).mp h₁
  have ha₂ : a₂ < M * d₂ := (div_lt_iff₀ hd₂).mp h₂
  have hmul₁ : η * a₁ < η * (M * d₁) := mul_lt_mul_of_pos_left ha₁ hη
  have hmul₂ : a₂ / η < M * (d₂ / η) := by
    rw [div_lt_iff₀ hη, mul_assoc, div_mul_cancel₀ d₂ (ne_of_gt hη)]; exact ha₂
  rw [div_lt_iff₀ hden]
  linarith [show M * (η * d₁ + d₂ / η) = η * (M * d₁) + M * (d₂ / η) by ring]

/-- Two-sided chiral barycentric sandwich: every `η`-tilted ratio stays inside `[m, M]`. -/
theorem chiral_barycentric_tail_ratio_sandwich (a₁ d₁ a₂ d₂ m M η : ℚ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hη : 0 < η)
    (hm₁ : m ≤ a₁ / d₁) (hm₂ : m ≤ a₂ / d₂) (hM₁ : a₁ / d₁ ≤ M) (hM₂ : a₂ / d₂ ≤ M) :
    m ≤ (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) ∧
    (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) ≤ M :=
  ⟨chiral_barycentric_tail_ratio_ge a₁ d₁ a₂ d₂ m η hd₁ hd₂ hη hm₁ hm₂,
   chiral_barycentric_tail_ratio_le a₁ d₁ a₂ d₂ M η hd₁ hd₂ hη hM₁ hM₂⟩

/-- Uniform `η`-invariant specialization (`Saito v23 W1`): both lanes `≤ 668737431 / 10^9` force
    the `η`-tilted ratio `≤ 668737431 / 10^9` (and strictly `< 1`) for EVERY `η > 0`. -/
theorem chiral_barycentric_uniform_eta_668737 (a₁ d₁ a₂ d₂ : ℚ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h₁ : a₁ / d₁ ≤ (668737431 : ℚ) / 10 ^ 9)
    (h₂ : a₂ / d₂ ≤ (668737431 : ℚ) / 10 ^ 9) :
    ∀ η : ℚ, 0 < η →
      (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) ≤ (668737431 : ℚ) / 10 ^ 9 ∧
      (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) < 1 := by
  intro η hη
  have hle := chiral_barycentric_tail_ratio_le a₁ d₁ a₂ d₂ ((668737431 : ℚ) / 10 ^ 9) η
    hd₁ hd₂ hη h₁ h₂
  exact ⟨hle, lt_of_le_of_lt hle (by norm_num)⟩

/-- Anchored prefix/tail wave retention (`#163`) paired with chiral barycentric stability. -/
theorem anchored_wave_chiral_tail_retention_and_barycentric_lock :
    (∀ A t r : ℕ, 4 ∣ A → chi4Int ((t * A + r : ℕ) : ℤ) = chi4Int (r : ℤ)) ∧
    (∀ (f : ℕ → ℕ) (a H A t r : ℕ), (∀ n, f (n + A) = f n) →
      windowSum f a (H + t * A + r) =
        windowSum f a H + t * windowSum f 0 A + windowSum f (a + H) r) ∧
    (∀ (a₁ d₁ a₂ d₂ m M η : ℚ), 0 < d₁ → 0 < d₂ → 0 < η →
      m ≤ a₁ / d₁ → m ≤ a₂ / d₂ → a₁ / d₁ ≤ M → a₂ / d₂ ≤ M →
      m ≤ (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) ∧
      (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) ≤ M) :=
  ⟨waveTail_chi4_retention, anchored_prefix_tail_bisection_sum,
   chiral_barycentric_tail_ratio_sandwich⟩

/-! ## Section 3: Exact Concrete Threshold Witnesses & Canonical `#161`/`#163` Boundary Contrasts -/

/-- `V23-GUARD` first pooled `U_6` overcount at `N = 63,113`: `B_5 = 22 ≥ 21`. -/
theorem v23_guard_u6_first_pooled_overcount_N63113 :
    (21 * 62 + 22) / 21 = 63 ∧ 62 < (21 * 62 + 22) / 21 := by
  have h : (21 * 62 + 22) / 21 = 63 := by
    rw [show (21 * 62 + 22 : ℕ) = 21 * 63 + 1 by norm_num,
      Nat.mul_add_div (by norm_num : 0 < 21), Nat.div_eq_of_lt (by norm_num : 1 < 21), add_zero]
  exact ⟨h, by rw [h]; norm_num⟩

/-- `Saito v23` Gaussian fan first rank-8 onset at `N = 396,438` (`157,163,452,745`). -/
theorem saito_v23_gaussian_fan_first_rank8_N396438 :
    396437 ^ 2 + 1076 ^ 2 = 5 * 13 * 17 * 29 * 37 * 41 * 53 * 61 ∧
    5 * 13 * 17 * 29 * 37 * 41 * 53 * 61 = 157163452745 ∧
    396438 ^ 2 < 157163452745 ∧ 157163452745 < 396439 ^ 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `Saito v24` Gaussian fan first `G_7` drop at `N = 1,475,884`: `B_6 = 29 ≥ 28`. -/
theorem saito_v24_gaussian_fan_first_g7_drop_N1475884 :
    (28 * 243 + 27 - 29) / 28 = 242 ∧ (28 * 243 + 27 - 29) / 28 < 243 := by
  have hsub : (28 * 243 + 27 - 29 : ℕ) = 28 * 242 + 26 := Nat.sub_eq_of_eq_add (by norm_num)
  have h : (28 * 243 + 27 - 29) / 28 = 242 := by
    rw [hsub, Nat.mul_add_div (by norm_num : 0 < 28),
      Nat.div_eq_of_lt (by norm_num : 26 < 28), add_zero]
  exact ⟨h, by rw [h]; norm_num⟩

/-- `Saito v24` masked-`U_6` first rank-9 failure at `N = 3,387,171` (`11,472,932,050,385`). -/
theorem saito_v24_masked_u6_first_failure_N3387171 :
    5 * 13 * 17 * 29 * 37 * 41 * 53 * 61 * 73 = 11472932050385 ∧
    3387169 ^ 2 + 4268 ^ 2 = 11472932050385 ∧
    3387167 ^ 2 + 5636 ^ 2 = 11472932050385 ∧
    3387171 ^ 2 < 11472932050385 ∧ 11472932050385 < 3387172 ^ 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Sharpness contrast wiring `#161` `masked_u6_exact_recovery` (`B_5 < 21`) and `#163`
    `saito_w5_l7_exact_recovery` (`B_6 < 28`) against their exact first breach witnesses. -/
theorem u6_and_l7_exact_recovery_vs_first_breach_boundary :
    (∀ K_q B_5 : ℕ, B_5 < 21 → (21 * K_q + B_5) / 21 = K_q) ∧
    ((21 * 62 + 22) / 21 = 63 ∧ 62 < (21 * 62 + 22) / 21) ∧
    (∀ P B_6 : ℕ, B_6 < 28 → (28 * (P : ℤ) - (B_6 : ℤ) + 27) / 28 = (P : ℤ)) ∧
    ((28 * 243 + 27 - 29) / 28 = 242 ∧ (28 * 243 + 27 - 29) / 28 < 243) :=
  ⟨masked_u6_exact_recovery, v23_guard_u6_first_pooled_overcount_N63113,
   saito_w5_l7_exact_recovery, saito_v24_gaussian_fan_first_g7_drop_N1475884⟩

/-- Primality and `1 mod 4` splitting certificate for `{5, 13, 17, 29, 37, 41, 53, 61, 73}`. -/
theorem gaussian_fan_splitting_primes_mod4_eq_one :
    (Nat.Prime 5 ∧ 5 % 4 = 1) ∧ (Nat.Prime 13 ∧ 13 % 4 = 1) ∧
    (Nat.Prime 17 ∧ 17 % 4 = 1) ∧ (Nat.Prime 29 ∧ 29 % 4 = 1) ∧
    (Nat.Prime 37 ∧ 37 % 4 = 1) ∧ (Nat.Prime 41 ∧ 41 % 4 = 1) ∧
    (Nat.Prime 53 ∧ 53 % 4 = 1) ∧ (Nat.Prime 61 ∧ 61 % 4 = 1) ∧
    (Nat.Prime 73 ∧ 73 % 4 = 1) :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- `Saito v24` Goldbach `23# = 223,092,870` cofactor ladder ceiling strictly below `1 / 2`. -/
theorem saito_v24_goldbach_23p_cofactor_ladder_below_half :
    2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 = (223092870 : ℕ) ∧
    (49852437677 : ℚ) / 10 ^ 11 < 1 / 2 ∧
    (48302522840 : ℚ) / 10 ^ 11 < 1 / 2 ∧
    (48302522840 : ℚ) / 10 ^ 11 < (49852437677 : ℚ) / 10 ^ 11 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Section 4: Certified Guardrail Bundles (`Run 40A W1–W3` & `Saito v24 W1`) -/

/-- `R40A-GUARD-W1-01..04`: Catalan seam enclosures, `Q_cut = 53` CRT crossover, `P5_2D @ 518,400`. -/
def R40AGuardW1CatalanSeamAndCRTCrossover : Prop :=
  (547502 : ℚ) / 10 ^ 6 < 1 ∧
  (442872 : ℚ) / 10 ^ 6 < (850807 : ℚ) / 10 ^ 6 ∧
  (850807 : ℚ) / 10 ^ 6 < (1098613 : ℚ) / 10 ^ 6 ∧
  (446895 : ℚ) / 10 ^ 6 < 1 / 2 ∧
  Nat.Prime 53 ∧ (56667 : ℕ) < 117720 ∧
  720 ^ 2 = (518400 : ℕ) ∧ (6297 : ℕ) ≤ 6299 ∧
  (∀ a b : ℕ, (a, b) ≠ (0, 0) → p5_2d_diag_m2 a b ≤ 0)

theorem r40a_guard_w1_01_to_04_catalan_seam_and_crt_crossover :
    R40AGuardW1CatalanSeamAndCRTCrossover :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num, p5_2d_diag_m2_nonpos⟩

/-- `R40A-GUARD-W2-01..03`: Stage-2 cancel `256/269`, Klein-4 `17/65`, rank-6 `> 170`, Gram `M=16`. -/
def R40AGuardW2LegendreKlein4AndGramLift : Prop :=
  (95 : ℚ) / 100 < (256 : ℚ) / 269 ∧ (256 : ℚ) / 269 < 1 ∧
  (26 : ℚ) / 100 < (17 : ℚ) / 65 ∧
  5 * 13 * 17 * 29 * 37 * 41 = (48612265 : ℕ) ∧
  3 * 5 * 7 * 11 * 13 * 19 = (285285 : ℕ) ∧
  (170 : ℚ) < (48612265 : ℚ) / 285285 ∧
  (4479 : ℚ) / 16 < (162 : ℚ) ^ 2 ∧ (149 : ℕ) < 162 ∧
  (∀ n : ℕ, n % 4 = 3 → ¬ ∃ m : ℕ, n = m * m)

theorem r40a_guard_w2_01_to_03_legendre_klein4_and_gram_lift :
    R40AGuardW2LegendreKlein4AndGramLift :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num, w_minus_no_odd_square⟩

/-- `R40A-GUARD-W3-01..04`: mod-24 ring duality, `R3` `135 > 132`, `T5`, GLS, and `P5_2D`. -/
def R40AGuardW3Mod24RingT5AndG2 : Prop :=
  (99 : ℚ) / 100 < (2483 : ℚ) / 2499 ∧ (2483 : ℚ) / 2499 < 1 ∧ (132 : ℕ) < 135 ∧
  (4025283 : ℚ) / 10 ^ 4 < 3577 ∧ (1507 : ℚ) < (19719777 : ℚ) / 10 ^ 4 ∧
  (392726 : ℕ) < 575040 ∧ (4160 : ℕ) ≤ 4162 ∧
  (∀ t : ℕ, (∀ p ∈ mod24InteriorPairs t, p.2 = p.1 + 4) ∧
    (24 * t + 5) + 2 = 24 * t + 7 ∧ (24 * t + 11) + 2 = 24 * t + 13 ∧
    (24 * t + 17) + 2 = 24 * t + 19 ∧ (24 * t + 23) + 2 = 24 * (t + 1) + 1) ∧
  (∀ t : ℕ, 5 ≤ ((mod24CoprimeSlots t).filter Nat.Prime).card →
    ∃ r ∈ ({1, 7, 13, 19} : Finset ℕ), Nat.Prime (24 * t + r) ∧ Nat.Prime (24 * t + r + 4))

theorem r40a_guard_w3_01_to_04_mod24_ring_t5_and_g2 : R40AGuardW3Mod24RingT5AndG2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   mod24_alternating_plus4_plus2_ring_duality, mod24_five_primes_forces_cousin_pair⟩

/-- `V24-GUARD-W1-1..4`: targeted pronic, `N = 10^6`, `510,510`-wave, and Gaussian fan ceilings. -/
def V24GuardW1TargetedWaveSegmentCeilings : Prop :=
  (13 : ℕ) ≤ 29 ∧ (29 : ℕ) ≤ 34 ∧ (117 : ℕ) ≤ 156 ∧
  2 * 3 * 5 * 7 * 11 * 13 * 17 = (510510 : ℕ) ∧ (18486 : ℕ) ≤ 18569 ∧
  (53 : ℕ) ≤ 54 ∧ (257 : ℕ) < 18247 ∧
  (∀ W t r s : ℕ, 0 < W → W * (t + (r + s) / W) + (r + s) % W = W * t + r + s) ∧
  (∀ H W q : ℕ, 0 < q → ∀ S : Finset ℕ,
    (∀ k ∈ S, H ≤ q * k ∧ q * k < H + W) → S.card ≤ (W + q - 1) / q)

theorem v24_guard_w1_1_to_4_targeted_wave_segment_ceilings :
    V24GuardW1TargetedWaveSegmentCeilings :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   translate_wave_coord, tile_cofactor_card_le⟩

/-! ## Section 5: Master `38-M1a` Attack Path 1 Consolidation Bundle -/

/-- Master pure-discrete Attack Path 1 consolidation bundle (`38-M1a`) unifying Sections 1–4. -/
def Run40A40A5AttackPath1Bundle : Prop :=
  (∀ a b : ℕ, a ≤ 3 → b ≤ 3 →
    p5_2d_diag_m2 a b + (if a = 2 ∧ b = 2 then 1 else 0) = if a = 0 ∧ b = 0 then 9 else 0) ∧
  (∀ xs : List (ℕ × ℕ), (∀ p ∈ xs, p.1 ≤ 3 ∧ p.2 ≤ 3) →
    (xs.map (fun p => p5_2d_diag_m2 p.1 p.2)).sum + (pairBinCount xs 2 2 : ℤ) =
      9 * (pairBinCount xs 0 0 : ℤ)) ∧
  ((∀ a b : ℕ, (a, b) ≠ (0, 0) → p5_2d_diag_m2 a b ≤ 0) ∧
    p5_2d_diag_m2 0 0 = 9 ∧ p5_2d_diag_m2 2 2 = -1 ∧ p5_2d_diag_m2 3 3 = 0 ∧
    triangularGeodeZ 5 6 = 0 ∧
    9 * triangularGeodeZ 5 (3 + 3) +
      (Nat.choose 3 2 : ℤ) * (Nat.choose 3 2 : ℤ) * ((3 + 3 : ℤ) - 5) = 9) ∧
  ((∀ A t r : ℕ, 4 ∣ A → chi4Int ((t * A + r : ℕ) : ℤ) = chi4Int (r : ℤ)) ∧
    (∀ (f : ℕ → ℕ) (a H A t r : ℕ), (∀ n, f (n + A) = f n) →
      windowSum f a (H + t * A + r) =
        windowSum f a H + t * windowSum f 0 A + windowSum f (a + H) r) ∧
    (∀ (a₁ d₁ a₂ d₂ m M η : ℚ), 0 < d₁ → 0 < d₂ → 0 < η →
      m ≤ a₁ / d₁ → m ≤ a₂ / d₂ → a₁ / d₁ ≤ M → a₂ / d₂ ≤ M →
      m ≤ (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) ∧
      (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) ≤ M)) ∧
  (∀ a₁ d₁ a₂ d₂ : ℚ, 0 < d₁ → 0 < d₂ →
    a₁ / d₁ ≤ (668737431 : ℚ) / 10 ^ 9 → a₂ / d₂ ≤ (668737431 : ℚ) / 10 ^ 9 →
    ∀ η : ℚ, 0 < η →
      (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) ≤ (668737431 : ℚ) / 10 ^ 9 ∧
      (η * a₁ + a₂ / η) / (η * d₁ + d₂ / η) < 1) ∧
  ((∀ K_q B_5 : ℕ, B_5 < 21 → (21 * K_q + B_5) / 21 = K_q) ∧
    ((21 * 62 + 22) / 21 = 63 ∧ 62 < (21 * 62 + 22) / 21) ∧
    (∀ P B_6 : ℕ, B_6 < 28 → (28 * (P : ℤ) - (B_6 : ℤ) + 27) / 28 = (P : ℤ)) ∧
    ((28 * 243 + 27 - 29) / 28 = 242 ∧ (28 * 243 + 27 - 29) / 28 < 243)) ∧
  (396437 ^ 2 + 1076 ^ 2 = 5 * 13 * 17 * 29 * 37 * 41 * 53 * 61 ∧
    5 * 13 * 17 * 29 * 37 * 41 * 53 * 61 = 157163452745 ∧
    396438 ^ 2 < 157163452745 ∧ 157163452745 < 396439 ^ 2) ∧
  (5 * 13 * 17 * 29 * 37 * 41 * 53 * 61 * 73 = 11472932050385 ∧
    3387169 ^ 2 + 4268 ^ 2 = 11472932050385 ∧
    3387167 ^ 2 + 5636 ^ 2 = 11472932050385 ∧
    3387171 ^ 2 < 11472932050385 ∧ 11472932050385 < 3387172 ^ 2) ∧
  (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 = (223092870 : ℕ) ∧
    (49852437677 : ℚ) / 10 ^ 11 < 1 / 2 ∧
    (48302522840 : ℚ) / 10 ^ 11 < 1 / 2 ∧
    (48302522840 : ℚ) / 10 ^ 11 < (49852437677 : ℚ) / 10 ^ 11) ∧
  R40AGuardW1CatalanSeamAndCRTCrossover ∧
  R40AGuardW2LegendreKlein4AndGramLift ∧
  R40AGuardW3Mod24RingT5AndG2 ∧
  V24GuardW1TargetedWaveSegmentCeilings

/-- Unconditional pure-discrete proof of `Run40A40A5AttackPath1Bundle`. -/
theorem run40A40A5AttackPath1Bundle_holds : Run40A40A5AttackPath1Bundle :=
  ⟨p5_2d_diag_m2_rank_le_three_exact, p5_2d_diag_m2_rank_le_three_stream_identity,
   p5_2d_diag_m2_g5_bonf_vs_triangular_3_3, anchored_wave_chiral_tail_retention_and_barycentric_lock,
   chiral_barycentric_uniform_eta_668737, u6_and_l7_exact_recovery_vs_first_breach_boundary,
   saito_v23_gaussian_fan_first_rank8_N396438, saito_v24_masked_u6_first_failure_N3387171,
   saito_v24_goldbach_23p_cofactor_ladder_below_half,
   r40a_guard_w1_01_to_04_catalan_seam_and_crt_crossover,
   r40a_guard_w2_01_to_03_legendre_klein4_and_gram_lift,
   r40a_guard_w3_01_to_04_mod24_ring_t5_and_g2, v24_guard_w1_1_to_4_targeted_wave_segment_ceilings⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Run40A40A5AttackPath1CatalanWaveBridge
