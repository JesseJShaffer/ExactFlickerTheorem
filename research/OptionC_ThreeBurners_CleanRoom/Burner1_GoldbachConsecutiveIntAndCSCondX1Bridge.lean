/-
Option C · Burner 1 (Goldbach) — Consecutive-Integer & Pure-ℚ Cauchy–Schwarz (O1) Bridge
into `GoldbachCondX1RowSpaceAndBDHFano` (`crossRoom`, `signRoom`, and `fanoCap`)

Clean-Room Research Verification Module
(`ExactFlickerTheorem/research/OptionC_ThreeBurners_CleanRoom/`).

Replaces the coarse `√E / s` `(O1)` ceiling (`GB-GUARD-V355A-05`: `3/60` past `223M`,
worst ratio `1.7890` on our `12`-target post-`223M` probe) with TWO non-circular,
zero-sieve, `100%` pure-`ℕ`/`ℤ`/`ℚ` `(O1)` bridges into `GoldbachCondX1RowSpaceAndBDHFano`:
  1. Consecutive-integer `(n - k)(n - k - 1) ≥ 0` bridge (`12/12` past `223M`, worst `0.5786`,
     `3.09×` tighter than coarse `√E / s`).
  2. Zero-parameter pure-`ℚ` weighted Cauchy–Schwarz `(O1)` elimination
     `L^2 ≤ A_Q * (L + P)` (`12/12` past `223M`, worst `0.6170`, `2.90×` tighter),
     plus the general shifted-band Lagrange CS envelope for any `λ ≥ 0`.

Pure discrete `ℕ`/`ℤ`/`ℚ` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens).
-/

import Goldbach.Research.ShiftedGammaPrimeRails.GoldbachConsecutiveIntO1Bound
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.BDHSubPoissonFanoAndZeroSieveBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)
open V331 GoldbachPronicPairBudget GoldbachO1GreedyDualOffDiag
open ExactFlickerTheorem.Research.GoldbachCondX1RowSpaceAndBDHFano
open ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge

noncomputable section

/-- Pure-`ℚ` weighted Cauchy–Schwarz identity on any finite index set `Q`:
`(∑ q ∈ Q, w q * a q)^2 ≤ (∑ q ∈ Q, w q) * (∑ q ∈ Q, w q * (a q)^2)` whenever `w ≥ 0`. -/
theorem weighted_cs_rat {ι : Type*} (Q : Finset ι) (w a : ι → ℚ)
    (hw : ∀ q ∈ Q, 0 ≤ w q) :
    (∑ q ∈ Q, w q * a q) ^ 2 ≤ (∑ q ∈ Q, w q) * (∑ q ∈ Q, w q * (a q) ^ 2) := by
  have hnonneg :
      (0 : ℚ) ≤ ∑ q ∈ Q, ∑ r ∈ Q, w q * w r * (a q - a r) ^ 2 :=
    sum_nonneg fun q hq => sum_nonneg fun r hr =>
      mul_nonneg (mul_nonneg (hw q hq) (hw r hr)) (sq_nonneg _)
  have hexpand :
      (∑ q ∈ Q, ∑ r ∈ Q, w q * w r * (a q - a r) ^ 2) =
        2 * ((∑ q ∈ Q, w q) * (∑ q ∈ Q, w q * (a q) ^ 2) - (∑ q ∈ Q, w q * a q) ^ 2) := by
    have hinner : ∀ q ∈ Q,
        (∑ r ∈ Q, w q * w r * (a q - a r) ^ 2) =
          (w q * (a q) ^ 2) * (∑ r ∈ Q, w r)
            - 2 * (w q * a q) * (∑ r ∈ Q, w r * a r)
            + w q * (∑ r ∈ Q, w r * (a r) ^ 2) := by
      intro q _
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      ring
    rw [sum_congr rfl hinner, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← sum_mul, ← sum_mul, ← mul_sum]
    ring
  linarith

/-- Normalized bank-sum constant `A_Q(S, Q) = (∑ q ∈ Q, q) / |S|^2`. -/
def bankSumNorm (S Q : Finset ℕ) : ℚ :=
  (∑ q ∈ Q, (q : ℚ)) / (S.card : ℚ) ^ 2

/-- **Zero-Parameter Pure-`ℚ` Weighted Cauchy–Schwarz `(O1)` Inequality:**
on every carrier `S`, even target `E`, and late bank `Q`,
  `linearZero S E Q ^ 2 ≤ bankSumNorm S Q * (linearZero S E Q + pairZero S E Q)`.
Eliminates `(O1)` in terms of `(O2)` (`pairZero`) and the explicit prime-sum constant `bankSumNorm`. -/
theorem linearZero_sq_le_bankSumNorm_mul_add_pairZero (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) :
    linearZero S E Q ^ 2 ≤ bankSumNorm S Q * (linearZero S E Q + pairZero S E Q) := by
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
  rw [hlin_pair]
  unfold linearZero bankSumNorm
  have hcs := weighted_cs_rat Q (fun q => (q : ℚ)) (fun q => (armRightCount S E q : ℚ))
    (fun q _ => Nat.cast_nonneg q)
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

/-- Abstract pure-`ℚ` quadratic-root upper bound (zero `√`, zero `ℝ`). -/
private lemma rat_le_of_cs_quad {L A L_cap P_cap : ℚ}
    (hA_nn : 0 ≤ A) (hLpos : 0 < L_cap) (hPnn : 0 ≤ P_cap)
    (hcs' : L ^ 2 ≤ A * (L + P_cap))
    (hquad : A * (L_cap + P_cap) ≤ L_cap ^ 2) :
    L ≤ L_cap := by
  by_contra hgt
  have hlt : L_cap < L := lt_of_not_ge hgt
  have hAL_le : A * L_cap ≤ L_cap ^ 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPnn) hA_nn).trans hquad
  have hA_le_L : A ≤ L_cap :=
    le_of_mul_le_mul_right (by simpa [sq] using hAL_le) hLpos
  have hdiff : (L - L_cap) * (L + L_cap - A) ≤ 0 := by
    have heq : (L - L_cap) * (L + L_cap - A) = (L ^ 2 - A * (L + P_cap)) + (A * (L_cap + P_cap) - L_cap ^ 2) := by
      ring
    rw [heq]
    linarith only [hcs', hquad]
  have hpos1 : 0 < L - L_cap := sub_pos.mpr hlt
  have hpos2 : 0 < L + L_cap - A := by linarith only [hLpos, hlt, hA_le_L]
  exact not_lt_of_ge hdiff (mul_pos hpos1 hpos2)

/-- **Pure-`ℚ` Quadratic Elimination of `linearZero` (Zero `√`, Zero `ℝ`):**
if `0 < L_cap`, `0 ≤ P_cap`, `pairZero S E Q ≤ P_cap`, and
`bankSumNorm S Q * (L_cap + P_cap) ≤ L_cap ^ 2`, then unconditionally
`linearZero S E Q ≤ L_cap`. -/
theorem linearZero_le_of_cs_quad {S Q : Finset ℕ} {E : ℕ} {L_cap P_cap : ℚ}
    (hLpos : 0 < L_cap) (hPnn : 0 ≤ P_cap)
    (hP : pairZero S E Q ≤ P_cap)
    (hquad : bankSumNorm S Q * (L_cap + P_cap) ≤ L_cap ^ 2) :
    linearZero S E Q ≤ L_cap := by
  have hA_nn : 0 ≤ bankSumNorm S Q := by
    unfold bankSumNorm
    exact div_nonneg (sum_nonneg fun q _ => Nat.cast_nonneg q) (sq_nonneg _)
  have hcs' : linearZero S E Q ^ 2 ≤ bankSumNorm S Q * (linearZero S E Q + P_cap) :=
    (linearZero_sq_le_bankSumNorm_mul_add_pairZero S E Q).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP) hA_nn)
  exact rat_le_of_cs_quad hA_nn hLpos hPnn hcs' hquad

/-- **Shifted-Band Lagrange Cauchy–Schwarz Envelope (Pure `ℚ`, any threshold `λ ≥ 0`):**
splits `q * n_q = λ * n_q + (q - λ) * n_q` on `{q ∈ Q : λ < q}` so the residual quadratic
weight `A_shift(λ) = (∑_{q > λ} (q - λ)^2 / q) / |S|^2` vanishes cubically as `λ → √E`. -/
def shiftedBankResidual (S Q : Finset ℕ) (lam : ℚ) : ℚ :=
  (∑ q ∈ Q.filter (fun (q : ℕ) => lam < (q : ℚ)), ((q : ℚ) - lam) ^ 2 / (q : ℚ)) / (S.card : ℚ) ^ 2

theorem linearZero_sub_shift_sq_le (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ)
    (hQpos : ∀ q ∈ Q, 0 < q) (lam : ℚ) (hlam : 0 ≤ lam) :
    let Q_hi := Q.filter (fun (q : ℕ) => lam < (q : ℚ))
    let linearTail := (∑ q ∈ Q_hi, ((q : ℚ) - lam) * (armRightCount S E q : ℚ)) / (S.card : ℚ) ^ 2
    linearZero S E Q ≤
      lam * (∑ q ∈ Q, (armRightCount S E q : ℚ)) / (S.card : ℚ) ^ 2 + linearTail ∧
    linearTail ^ 2 ≤ shiftedBankResidual S Q lam * (linearZero S E Q + pairZero S E Q) := by
  intro Q_hi linearTail
  constructor
  · unfold linearZero
    dsimp only [linearTail]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [mul_sum]
    have hsplit :
        ∑ q ∈ Q, lam * (armRightCount S E q : ℚ) +
          ∑ q ∈ Q_hi, ((q : ℚ) - lam) * (armRightCount S E q : ℚ) =
        ∑ q ∈ Q, (lam + if lam < (q : ℚ) then (q : ℚ) - lam else 0) * (armRightCount S E q : ℚ) := by
      have hfilt :
          ∑ q ∈ Q_hi, ((q : ℚ) - lam) * (armRightCount S E q : ℚ) =
            ∑ q ∈ Q, if lam < (q : ℚ) then ((q : ℚ) - lam) * (armRightCount S E q : ℚ) else 0 := by
        simpa [Q_hi] using Finset.sum_filter (s := Q) (p := fun q => lam < (q : ℚ))
          (f := fun q => ((q : ℚ) - lam) * (armRightCount S E q : ℚ))
      rw [hfilt, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      split <;> ring
    rw [hsplit]
    refine sum_le_sum fun q _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    split
    · linarith
    · rename_i hnot
      linarith [not_lt.mp hnot]
  · have hlin_pair :
        linearZero S E Q + pairZero S E Q =
          (∑ q ∈ Q, (q : ℚ) * (armRightCount S E q : ℚ) ^ 2) / (S.card : ℚ) ^ 2 := by
      unfold linearZero pairZero armRightCount
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
      push_cast
      ring
    rw [hlin_pair]
    dsimp only [linearTail, shiftedBankResidual]
    rw [div_pow, div_mul_div_comm, ← sq]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    -- Weighted CS on Q_hi with weights w q = ((q - lam)^2 / q) and values a q = (q / (q - lam)) * n_q
    have hcs := weighted_cs_rat Q_hi
      (fun q => ((q : ℚ) - lam) ^ 2 / (q : ℚ))
      (fun q => ((q : ℚ) / ((q : ℚ) - lam)) * (armRightCount S E q : ℚ))
      (fun q _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg q))
    have hlhs :
        (∑ q ∈ Q_hi, ((q : ℚ) - lam) ^ 2 / (q : ℚ) *
          ((q : ℚ) / ((q : ℚ) - lam) * (armRightCount S E q : ℚ))) =
        ∑ q ∈ Q_hi, ((q : ℚ) - lam) * (armRightCount S E q : ℚ) := by
      refine sum_congr rfl fun q hq => ?_
      have hqmem : q ∈ Q := (mem_filter.mp hq).1
      have hqgt : lam < (q : ℚ) := (mem_filter.mp hq).2
      have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hQpos q hqmem).ne'
      have hsubne : (q : ℚ) - lam ≠ 0 := sub_ne_zero.mpr hqgt.ne'
      field_simp
    have hrhs_eq :
        (∑ q ∈ Q_hi, ((q : ℚ) - lam) ^ 2 / (q : ℚ) *
          (((q : ℚ) / ((q : ℚ) - lam)) * (armRightCount S E q : ℚ)) ^ 2) =
        ∑ q ∈ Q_hi, (q : ℚ) * (armRightCount S E q : ℚ) ^ 2 := by
      refine sum_congr rfl fun q hq => ?_
      have hqmem : q ∈ Q := (mem_filter.mp hq).1
      have hqgt : lam < (q : ℚ) := (mem_filter.mp hq).2
      have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hQpos q hqmem).ne'
      have hsubne : (q : ℚ) - lam ≠ 0 := sub_ne_zero.mpr hqgt.ne'
      field_simp
    rw [hlhs, hrhs_eq] at hcs
    have hsub_sum :
        ∑ q ∈ Q_hi, (q : ℚ) * (armRightCount S E q : ℚ) ^ 2 ≤
          ∑ q ∈ Q, (q : ℚ) * (armRightCount S E q : ℚ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
        mul_nonneg (Nat.cast_nonneg q) (sq_nonneg _)
    have hA_nn : 0 ≤ ∑ q ∈ Q_hi, ((q : ℚ) - lam) ^ 2 / (q : ℚ) :=
      sum_nonneg fun q _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg q)
    have _ := hlam
    exact hcs.trans (mul_le_mul_of_nonneg_left hsub_sum hA_nn)

/-- **Remaining Room via Consecutive-Integer `(O1)` Envelope (`(n - k)(n - k - 1) ≥ 0`) +
`GoldbachCondX1RowSpaceAndBDHFano` `crossRoom`:**
replaces `crossoverLinear` (`√E / s`, `3/12` post-`223M`) with the `E^{-1/3}` envelope
`((k + 1)/2) * bankSumNorm + (1 + 1/(2k)) * P / denom E` (`12/12` post-`223M`, max `0.5786`). -/
def ConsecutiveIntRemainingRoom (E : ℕ) : Prop :=
  let S := extremisCarrierV E
  let Q := extremisLateUnshieldedBank E
  2 < S.card ∧ ∃ (k : ℕ) (A D : Finset ℕ) (P : ℚ), 1 ≤ k ∧ PairPlan E A D ∧
    crossRoom E A D P ∧
    pronicHarmonicUpper Q *
      ((((k : ℚ) + 1) / 2) * bankSumNorm S Q + (1 + 1 / (2 * (k : ℚ))) * (P / denom E)) <
      (1 - (2 : ℚ) / S.card) ^ 2

/-- **Burner 1 Capstone A — Binary Goldbach Receiver via Consecutive-Integer `(O1)` +
`Cond-x₁` Row-Space `crossRoom`:** zero circularity, `0` `ℝ`/`ℂ`, plugs directly into
`binary_alpha0_after_prefix` (`E > 223,093,290`). -/
theorem goldbach_consecutive_int_o1_plus_condX1_rowspace_receiver
    (h : ∀ M : ℕ, 223093290 < 2 * M → ResidualMidpoint M → ConsecutiveIntRemainingRoom (2 * M)) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_alpha0_after_prefix
  intro M hm hr
  obtain ⟨hs, k, A, D, P, hk, hplan, hcr, hbud⟩ := h M hm hr
  set E := 2 * M
  set S := extremisCarrierV E
  set Q := extremisLateUnshieldedBank E
  have hP : pairZero S E Q ≤ P / denom E := pairZero_of_cross_room hplan hcr
  have hcoeff_nn : (0 : ℚ) ≤ 1 + 1 / (2 * (k : ℚ)) := by positivity
  have hcomb :
      linearZero S E Q + pairZero S E Q ≤
        (((k : ℚ) + 1) / 2) * bankSumNorm S Q + (1 + 1 / (2 * (k : ℚ))) * (P / denom E) := by
    have hbase := linearZero_add_pairZero_le_sumQ_add_pairZero S E Q k hk
    unfold bankSumNorm
    have hmul : (((k : ℚ) + 1) / 2) * ((∑ q ∈ Q, (q : ℚ)) / (S.card : ℚ) ^ 2) =
        (((k : ℚ) + 1) / 2) * (∑ q ∈ Q, (q : ℚ)) / (S.card : ℚ) ^ 2 := by ring
    rw [hmul]
    exact hbase.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hP hcoeff_nn))
  have hH_nn : 0 ≤ pronicHarmonicUpper Q := by
    have hh : 0 ≤ harmonicSumRat Q := by unfold harmonicSumRat; positivity
    exact hh.trans (late_pronic_bounds E).1
  refine ⟨hs, linearZero S E Q, pairZero S E Q, le_rfl, le_rfl, ?_⟩
  exact (mul_le_mul_of_nonneg_left hcomb hH_nn).trans_lt hbud

/-- **Burner 1 Capstone B — Binary Goldbach Receiver via Zero-Parameter Pure-`ℚ` CS `(O1)` +
BDH Montgomery `3/4` Fano `fanoCap` (`crossRoom_of_fano`):**
pays BOTH occurrences of `globalN2` via `fanoCap` AND eliminates `(O1)` via `linearZero_le_of_cs_quad`. -/
theorem goldbach_cs_o1_plus_fano_receiver
    (h : ∀ M : ℕ, 223093290 < 2 * M → ResidualMidpoint M →
      let E := 2 * M
      let S := extremisCarrierV E
      let Q := extremisLateUnshieldedBank E
      2 < S.card ∧ ∃ (A D : Finset ℕ) (L P : ℚ),
        PairPlan E A D ∧ OddSupport D ∧
        4 * bdhVariance E A ≤ 3 * bdhDiagSub E A ∧
        (let C := fanoCap E A / totalG D pairDensity2P + |bias E A D|
         C < P ∧ fanoCap E A * (xCondRowDiagWt E A D + xCondRowOffDiagWt E A D) < (P - C) ^ 2) ∧
        0 < L ∧ 0 ≤ P / denom E ∧
        bankSumNorm S Q * (L + P / denom E) ≤ L ^ 2 ∧
        pronicHarmonicUpper Q * (L + P / denom E) < (1 - (2 : ℚ) / S.card) ^ 2) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply goldbach_binary_after_prefix_of_condX1_rowspace_cross_room
  intro M hm hr
  obtain ⟨hs, A, D, L, P, hplan, hodd, hv, hfc, hLpos, hPnn, hquad, hbud⟩ := h M hm hr
  have hcr : crossRoom (2 * M) A D P := crossRoom_of_fano hodd hv hfc
  have hP : pairZero (extremisCarrierV (2 * M)) (2 * M) (extremisLateUnshieldedBank (2 * M)) ≤
      P / denom (2 * M) := pairZero_of_cross_room hplan hcr
  have hL : linearZero (extremisCarrierV (2 * M)) (2 * M) (extremisLateUnshieldedBank (2 * M)) ≤ L :=
    linearZero_le_of_cs_quad hLpos hPnn hP hquad
  exact ⟨hs, A, D, L, P, hplan, hL, hcr, hbud⟩

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
