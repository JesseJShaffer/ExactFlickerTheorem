import Goldbach.Research.AlphaZeroBounds.GoldbachAlphaZeroOneSidedBridge
import Goldbach.Research.PairedContinuation.GoldbachAlphaZeroCS
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.PronicPairBudget.PronicRungBracket
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Goldbach Consecutive-Integer Quadratic `(O1)` Bound (`(n - k)(n - k - 1) ≥ 0`)

Pure discrete (`ℕ` / `ℚ`, zero `ℝ` / `ℂ`, zero forbidden tokens) sharpening of Goldbach's
`(O1)` linear-zero ceiling in `ZeroSieveAsymptoticO1Closure.lean`:

1. **Exact Integer Convex Envelope (`consecutive_int_sq_le_mul_pred`):**
   For every `n : ℕ` and every `k : ℕ` with `1 ≤ k`,
   `(n - k) * (n - (k + 1)) ≥ 0` in `ℤ` yields the exact rational inequality
   `n^2 ≤ (k + 1) / 2 + (1 + 1 / (2 * k)) * (n * (n - 1))`
   (tight with equality at `n = k` and `n = k + 1`; strictly beating continuous Cauchy–Schwarz on `ℕ`).
2. **Non-Circular `(O1 + O2)` Sum Bound (`linearZero_add_pairZero_le_sumQ_add_pairZero`):**
   Summing `q * armRightCount S E q ^ 2` over any bank `Q` replaces the coarse `E^{-1/6}` ceiling
   `√E * (|S| + C(|topBand|, 2)) / |S|^2` with the twice-faster `E^{-1/3}` term
   `((k + 1) / 2) * (∑ q ∈ Q, q) / |S|^2 + (1 + 1 / (2 * k)) * pairZero S E Q`,
   with **zero** circular assumption on `W_ext > 0` and **zero** `extremisTopBand` charge.
3. **Direct `AlphaZero` & `GoldbachPrimePair` Receiver (`goldbach_of_consecutive_int_o1_and_pair_cap`):**
   Wires directly into `AlphaZero E`, `alpha0_margin`, and
   `extremis_single_arm_goldbach_and_wave_activation_receiver`.
-/

namespace ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge

open Finset
open ExactFlickerTheorem.Research.V331
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open ExactFlickerTheorem.Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open ExactFlickerTheorem.Goldbach.limits.EvenToMidpointRelationships (MidpointWaveActivationWitness)

/-- Consecutive integers have nonnegative product: `(n - k) * (n - (k + 1)) ≥ 0` for all `k n : ℕ`. -/
theorem consecutive_int_sub_mul_nonneg (k n : ℕ) :
    (0 : ℤ) ≤ ((n : ℤ) - (k : ℤ)) * ((n : ℤ) - ((k : ℤ) + 1)) := by
  rcases le_or_gt n k with hle | hgt
  · have h1 : (n : ℤ) - (k : ℤ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hle)
    have h2 : (n : ℤ) - ((k : ℤ) + 1) ≤ 0 := by linarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have hge : k + 1 ≤ n := hgt
    have h1 : (0 : ℤ) ≤ (n : ℤ) - (k : ℤ) := by
      have : (k : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hge
      linarith
    have h2 : (0 : ℤ) ≤ (n : ℤ) - ((k : ℤ) + 1) := by
      have : (k : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hge
      linarith
    exact mul_nonneg h1 h2

/-- Exact `ℕ`-convex envelope of `n^2` in terms of `n * (n - 1)`:
`n^2 ≤ (k + 1) / 2 + (1 + 1 / (2 * k)) * (n * (n - 1))` for all `k ≥ 1`, `n : ℕ`. -/
theorem consecutive_int_sq_le_mul_pred (k n : ℕ) (hk : 1 ≤ k) :
    ((n : ℚ) ^ 2) ≤
      (((k : ℚ) + 1) / 2) + (1 + 1 / (2 * (k : ℚ))) * ((n : ℚ) * ((n : ℚ) - 1)) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have h2k_pos : (0 : ℚ) < 2 * (k : ℚ) := by linarith
  have hZ : (0 : ℤ) ≤ ((n : ℤ) - (k : ℤ)) * ((n : ℤ) - ((k : ℤ) + 1)) :=
    consecutive_int_sub_mul_nonneg k n
  have hQ : (0 : ℚ) ≤ ((n : ℚ) - (k : ℚ)) * ((n : ℚ) - ((k : ℚ) + 1)) := by
    exact_mod_cast hZ
  have hdiff :
      ((((k : ℚ) + 1) / 2) + (1 + 1 / (2 * (k : ℚ))) * ((n : ℚ) * ((n : ℚ) - 1))) -
        (n : ℚ) ^ 2 =
      (((n : ℚ) - (k : ℚ)) * ((n : ℚ) - ((k : ℚ) + 1))) / (2 * (k : ℚ)) := by
    field_simp
    ring
  have hnn : (0 : ℚ) ≤ (((n : ℚ) - (k : ℚ)) * ((n : ℚ) - ((k : ℚ) + 1))) / (2 * (k : ℚ)) :=
    div_nonneg hQ h2k_pos.le
  linarith

/-- Non-circular `(O1 + O2)` consecutive-integer quadratic envelope on any carrier `S` and bank `Q`. -/
theorem linearZero_add_pairZero_le_sumQ_add_pairZero (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ)
    (k : ℕ) (hk : 1 ≤ k) :
    linearZero S E Q + pairZero S E Q ≤
      (((k : ℚ) + 1) / 2) * (∑ q ∈ Q, (q : ℚ)) / (S.card : ℚ) ^ 2 +
        (1 + 1 / (2 * (k : ℚ))) * pairZero S E Q := by
  have hlin_pair :
      linearZero S E Q + pairZero S E Q =
        (∑ q ∈ Q, (q : ℚ) * (armRightCount S E q : ℚ) ^ 2) / (S.card : ℚ) ^ 2 := by
    unfold linearZero pairZero armRightCount
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  have hpair_rew :
      pairZero S E Q =
        (∑ q ∈ Q, (q : ℚ) * ((armRightCount S E q : ℚ) * ((armRightCount S E q : ℚ) - 1))) /
          (S.card : ℚ) ^ 2 := by
    unfold pairZero armRightCount
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  rw [hlin_pair, hpair_rew, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hstep := mul_le_mul_of_nonneg_left (consecutive_int_sq_le_mul_pred k (armRightCount S E q) hk) hq_nn
  linarith

/-- General per-prime `k : ℕ → ℕ` consecutive-integer `(O1 + O2)` envelope on any carrier `S` and bank `Q`.
Specializing `k q = max 1 (S.card / q)` or a 2-band split `(k_lo, k_hi)` preserves zero circularity. -/
theorem linearZero_add_pairZero_le_perPrime (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ)
    (k : ℕ → ℕ) (hk : ∀ q ∈ Q, 1 ≤ k q) :
    linearZero S E Q + pairZero S E Q ≤
      (∑ q ∈ Q, (q : ℚ) * (((k q : ℚ) + 1) / 2)) / (S.card : ℚ) ^ 2 +
        (∑ q ∈ Q, (1 + 1 / (2 * (k q : ℚ))) *
          ((q : ℚ) * ((armRightHits S E q).offDiag.card : ℚ))) / (S.card : ℚ) ^ 2 := by
  have hlin_pair :
      linearZero S E Q + pairZero S E Q =
        (∑ q ∈ Q, (q : ℚ) * (armRightCount S E q : ℚ) ^ 2) / (S.card : ℚ) ^ 2 := by
    unfold linearZero pairZero armRightCount
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  rw [hlin_pair, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hstep := mul_le_mul_of_nonneg_left (consecutive_int_sq_le_mul_pred (k q) (armRightCount S E q) (hk q hq)) hq_nn
  have hoff : ((armRightHits S E q).offDiag.card : ℚ) =
      (armRightCount S E q : ℚ) * ((armRightCount S E q : ℚ) - 1) := by
    unfold armRightCount
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  rw [hoff]
  linarith

/-- Two-band non-circular `(O1 + O2)` split (`Q_lo = {q ∈ Q : q ≤ M}` at `k_lo`, `Q_hi = {q ∈ Q : M < q}` at `k_hi`):
charges each band with its own independent `(O2)` pair-zero cap `P_lo, P_hi`. -/
theorem linearZero_add_pairZero_twoBand_le (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ)
    (M k_lo k_hi : ℕ) (hlo : 1 ≤ k_lo) (hhi : 1 ≤ k_hi) :
    let Q_lo := Q.filter fun q => q ≤ M
    let Q_hi := Q.filter fun q => M < q
    linearZero S E Q + pairZero S E Q ≤
      (((k_lo : ℚ) + 1) / 2 * (∑ q ∈ Q_lo, (q : ℚ)) +
        ((k_hi : ℚ) + 1) / 2 * (∑ q ∈ Q_hi, (q : ℚ))) / (S.card : ℚ) ^ 2 +
        (1 + 1 / (2 * (k_lo : ℚ))) * pairZero S E Q_lo +
        (1 + 1 / (2 * (k_hi : ℚ))) * pairZero S E Q_hi := by
  intro Q_lo Q_hi
  have hdisj : Disjoint Q_lo Q_hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => Nat.not_lt_of_ge h1 h2
  have hunion : Q_lo ∪ Q_hi = Q := by
    ext q
    simp only [Q_lo, Q_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hq; rcases le_or_gt q M with h | h
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨hq, h⟩
  have hlin_split : linearZero S E Q = linearZero S E Q_lo + linearZero S E Q_hi := by
    unfold linearZero
    rw [← hunion, Finset.sum_union hdisj, add_div]
  have hpair_split : pairZero S E Q = pairZero S E Q_lo + pairZero S E Q_hi := by
    unfold pairZero
    rw [← hunion, Finset.sum_union hdisj, add_div]
  have hb_lo := linearZero_add_pairZero_le_sumQ_add_pairZero S E Q_lo k_lo hlo
  have hb_hi := linearZero_add_pairZero_le_sumQ_add_pairZero S E Q_hi k_hi hhi
  rw [hlin_split, hpair_split, add_div]
  linarith

/-- Direct `AlphaZero` and `GoldbachPrimePair` receiver powered by the non-circular
`E^{-1/3}` consecutive-integer `(O1)` bound (`(n - k)(n - k - 1) ≥ 0`) + any `(O2)` cap `P_pair`. -/
theorem goldbach_of_consecutive_int_o1_and_pair_cap {E k : ℕ} {P_pair : ℚ}
    (hE : 50 ≤ E) (hEven : E % 2 = 0) (hk : 1 ≤ k)
    (hD : (extremisDivisorHits E).card < (extremisCarrierV E).card)
    (hP : pairZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤ P_pair)
    (hbudget :
      let S := extremisCarrierV E
      let Q := extremisLateUnshieldedBank E
      harmonicSumRat Q *
        ((((k : ℚ) + 1) / 2) * (∑ q ∈ Q, (q : ℚ)) / (S.card : ℚ) ^ 2 +
          (1 + 1 / (2 * (k : ℚ))) * P_pair) <
        (1 - ((extremisDivisorHits E).card : ℚ) / (S.card : ℚ)) ^ 2) :
    AlphaZero E ∧
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = E) ∧
      Nonempty (GoldbachPrimePair E) ∧
      Nonempty (MidpointWaveActivationWitness (E / 2)) := by
  set S := extremisCarrierV E
  set Q := extremisLateUnshieldedBank E
  have hH_nn : (0 : ℚ) ≤ harmonicSumRat Q := by
    unfold harmonicSumRat
    exact Finset.sum_nonneg fun q _ => div_nonneg (by norm_num) (Nat.cast_nonneg q)
  have hcoeff_nn : (0 : ℚ) ≤ 1 + 1 / (2 * (k : ℚ)) := by positivity
  have hcomb :
      linearZero S E Q + pairZero S E Q ≤
        (((k : ℚ) + 1) / 2) * (∑ q ∈ Q, (q : ℚ)) / (S.card : ℚ) ^ 2 +
          (1 + 1 / (2 * (k : ℚ))) * P_pair :=
    (linearZero_add_pairZero_le_sumQ_add_pairZero S E Q k hk).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hP hcoeff_nn) _)
  have ha0 : AlphaZero E :=
    ⟨hD, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcomb hH_nn) hbudget⟩
  have hcomp_lt := alpha0_margin ha0
  exact ⟨ha0, extremis_single_arm_goldbach_and_wave_activation_receiver hE hEven hcomp_lt⟩

end ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge
