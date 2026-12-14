module

public import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
public import Goldbach.Research.PairedContinuation.ThreeLayerDiscrepancyAndGrowingSelbergBridge
public import LegendreClosure.LegendreWaveSumAndPvenFreeWindow
public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ThreePairWitnessCoverAndReachableQuotientBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ThreeLayerDiscrepancyAndGrowingSelbergBridge
open ExactFlickerTheorem.LegendreClosure.LegendreWaveSumAndPvenFreeWindow
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

@[expose] public section

/-!
# `24-M2` — Three-Pair Witness Cover, First-Reachable-Quotient Recentering & Perfect-Frame LPF Strata Bridge
Pure discrete `ℕ / ℤ / ℚ` constructive bridge (`LAW-4` & `LAW-5` clean): (1) Run 33 three-middle-pair cover
(`3 |Q| = ∑ pairFiber`), general rational & `189/400` 6-weight singleton/pair cover (`2·LL + LH + 2·H = 6 |Q|`),
factorial-rung thinning `D_b ≤ y` + floor-error sum bound, and high-pair cofactor `Ω(v) ≤ 2` (`P-1`/`P-2`);
(2) first-reachable-quotient recentering `M_star + R_star = M + R`, square-boundary telescope, and `5005` vs `5006`
(`385 = 5·7·11`) translate-cancellation refutation; (3) `#143` + `PnPlusOne` two-`N` zero-square partition, frozen
owner alphabet, consecutive-shell parity freeze, `#026` high/mid LPF strata; (4) Pillar-16 bundle.
-/

-- PRIVATE CONSTRUCTIVE HELPERS

private theorem card_triple_of_strict_lt {a b c : ℕ} (hab : a < b) (hbc : b < c) : ({a, b, c} : Finset ℕ).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [Nat.ne_of_lt hab, Nat.ne_of_lt (lt_trans hab hbc)]),
    Finset.card_insert_of_notMem (by simp [Nat.ne_of_lt hbc]), Finset.card_singleton]
private theorem triple_pair_strict_lt {p₁ p₂ p₃ : ℕ} (hp1 : 0 < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) :
    p₁ * p₂ < p₁ * p₃ ∧ p₁ * p₃ < p₂ * p₃ :=
  ⟨Nat.mul_lt_mul_of_pos_left h23 hp1, Nat.mul_lt_mul_of_pos_right h12 (lt_trans hp1 (lt_trans h12 h23))⟩
private theorem sum_fiberCard_eq {Q : Finset (ℕ × ℕ × ℕ × ℕ)} {S : Finset ℕ} (f : ℕ × ℕ × ℕ × ℕ → Finset ℕ) :
    ∑ x ∈ S, (Q.filter (fun w => x ∈ f w)).card = ∑ w ∈ Q, (S.filter (fun x => x ∈ f w)).card := by
  simp_rw [Finset.card_filter]; exact Finset.sum_comm
private theorem three_distinct_ite_sum_le_card {a b c : ℕ} {S : Finset ℕ} {pa pb pc : Prop}
    [Decidable pa] [Decidable pb] [Decidable pc] (hab : a < b) (hbc : b < c)
    (ha : pa → a ∈ S) (hb : pb → b ∈ S) (hc : pc → c ∈ S) :
    (if pa then 1 else 0) + (if pb then 1 else 0) + (if pc then 1 else 0) ≤
      (S.filter (fun x => x ∈ ({a, b, c} : Finset ℕ))).card := by
  have hfilt : (S.filter (fun x => x ∈ ({a, b, c} : Finset ℕ))).card = ∑ x ∈ ({a, b, c} : Finset ℕ), if x ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext x; simp only [Finset.mem_filter]; exact and_comm
  rw [hfilt, Finset.sum_insert (by simp [Nat.ne_of_lt hab, Nat.ne_of_lt (lt_trans hab hbc)]),
    Finset.sum_insert (by simp [Nat.ne_of_lt hbc]), Finset.sum_singleton]
  have hle : ∀ {p : Prop} [Decidable p] {x : ℕ}, (p → x ∈ S) → (if p then 1 else 0) ≤ (if x ∈ S then 1 else 0) :=
    fun h => by split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | exact absurd (h ‹_›) ‹_›
  linarith [hle ha, hle hb, hle hc]
private theorem nat_pow_le_cancel {a b k : ℕ} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b :=
  Nat.le_of_not_lt fun hgt => not_lt_of_ge h (Nat.pow_lt_pow_left hgt (Nat.ne_of_gt hk))
private theorem nat_pow_lt_cancel {a b k : ℕ} (h : a ^ k < b ^ k) : a < b :=
  Nat.lt_of_not_ge fun hge => not_lt_of_ge (Nat.pow_le_pow_left hge k) h
private theorem lpf_cofactor_bounds {N x d u : ℕ}
    (hlo : N ^ 2 < x) (hhi : x < (N + 1) ^ 2) (hcomp : ¬ Nat.Prime x) (hd : d = x.minFac) (hfac : x = d * u) :
    Nat.Prime d ∧ d ≤ N ∧ d < u ∧ (∀ q : ℕ, Nat.Prime q → q ∣ u → d ≤ q) := by
  have hown := legendre_composite_owned_by_pven_le_n (by simpa [sq] using hlo) (by simpa [sq] using hhi) hcomp
  have hd_pr : Nat.Prime d := hd ▸ hown.1
  have hu_eq : u = x / x.minFac := by rw [← hd, hfac, Nat.mul_div_cancel_left u hd_pr.pos]
  refine ⟨hd_pr, hd ▸ hown.2.1, by rw [hd, hu_eq]; exact hown.2.2.1, fun q hq hqu => ?_⟩
  rw [hd]; exact Nat.minFac_le_of_dvd hq.two_le (dvd_trans hqu ⟨d, by rw [hfac, mul_comm]⟩)

-- SECTION 1: RUN 33 THREE-MIDDLE-PAIR + 1-PRIME WITNESS COVER & FACTORIAL-RUNG THINNING

/-- Set of the three middle prime sources `{p₁, p₂, p₃}`. -/
def triplePrimeSet (p₁ p₂ p₃ : ℕ) : Finset ℕ := {p₁, p₂, p₃}
/-- Set of the three unordered middle-pair products `{p₁ * p₂, p₁ * p₃, p₂ * p₃}`. -/
def triplePairSet (p₁ p₂ p₃ : ℕ) : Finset ℕ := {p₁ * p₂, p₁ * p₃, p₂ * p₃}
/-- Count of witnesses in `Q` containing prime source `p` among `{p₁, p₂, p₃}`. -/
def singleFiberCard (Q : Finset (ℕ × ℕ × ℕ × ℕ)) (p : ℕ) : ℕ := (Q.filter (fun w => p ∈ triplePrimeSet w.1 w.2.1 w.2.2.1)).card
/-- Count of witnesses in `Q` containing pair product `b` among `{p₁ p₂, p₁ p₃, p₂ p₃}`. -/
def pairFiberCard (Q : Finset (ℕ × ℕ × ℕ × ℕ)) (b : ℕ) : ℕ := (Q.filter (fun w => b ∈ triplePairSet w.1 w.2.1 w.2.2.1)).card
/-- Run 33 native integer `189 / 400` high-band predicate: `p ^ 400 > (N + 1) ^ 189`. -/
def isHigh189 (N p : ℕ) : Bool := if (N + 1) ^ 189 < p ^ 400 then true else false
/-- Total low/low pair incidences across `Q` for classifier `isHigh`. -/
def llPairIncidence (isHigh : ℕ → Bool) (Q : Finset (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  ∑ w ∈ Q, ((if isHigh w.1 = false ∧ isHigh w.2.1 = false then 1 else 0) +
    (if isHigh w.1 = false ∧ isHigh w.2.2.1 = false then 1 else 0) + (if isHigh w.2.1 = false ∧ isHigh w.2.2.1 = false then 1 else 0))
/-- Total low/high pair incidences across `Q` for classifier `isHigh`. -/
def lhPairIncidence (isHigh : ℕ → Bool) (Q : Finset (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  ∑ w ∈ Q, ((if isHigh w.1 ≠ isHigh w.2.1 then 1 else 0) + (if isHigh w.1 ≠ isHigh w.2.2.1 then 1 else 0) + (if isHigh w.2.1 ≠ isHigh w.2.2.1 then 1 else 0))
/-- Total high-singleton incidences across `Q` for classifier `isHigh`. -/
def highSingleIncidence (isHigh : ℕ → Bool) (Q : Finset (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  ∑ w ∈ Q, ((if isHigh w.1 = true then 1 else 0) + (if isHigh w.2.1 = true then 1 else 0) + (if isHigh w.2.2.1 = true then 1 else 0))
/-- Factorial-rung thinned Selberg cutoff `D_b = max 1 (⌊√(N / b) / ℓ²⌋)` (`Run 33 WP4`). -/
def factorialRungThinLevel (N b ℓ : ℕ) : ℕ := max 1 (Nat.sqrt (N / b) / ℓ ^ 2)

/-- **Three-Pair Witness Multiplicity (`Run 33 WP4`):** `0 < p₁ < p₂ < p₃` yields `3` distinct pair products and `3 |Q| = ∑ pairFiber`. -/
theorem three_pair_witness_multiplicity_eq_three (Q : Finset (ℕ × ℕ × ℕ × ℕ)) (B : Finset ℕ)
    (hQ : ∀ w ∈ Q, 0 < w.1 ∧ w.1 < w.2.1 ∧ w.2.1 < w.2.2.1 ∧ triplePairSet w.1 w.2.1 w.2.2.1 ⊆ B) :
    (∀ w ∈ Q, w.1 * w.2.1 < w.1 * w.2.2.1 ∧ w.1 * w.2.2.1 < w.2.1 * w.2.2.1 ∧ (triplePairSet w.1 w.2.1 w.2.2.1).card = 3) ∧
    ∑ b ∈ B, pairFiberCard Q b = 3 * Q.card ∧ 3 * Q.card ≤ ∑ b ∈ B, pairFiberCard Q b := by
  have h3 : ∀ w ∈ Q, w.1 * w.2.1 < w.1 * w.2.2.1 ∧ w.1 * w.2.2.1 < w.2.1 * w.2.2.1 ∧ (triplePairSet w.1 w.2.1 w.2.2.1).card = 3 := fun w hw => by
    obtain ⟨h0, h12, h23, _⟩ := hQ w hw; obtain ⟨hlt1, hlt2⟩ := triple_pair_strict_lt h0 h12 h23
    exact ⟨hlt1, hlt2, card_triple_of_strict_lt hlt1 hlt2⟩
  have hsum : ∑ b ∈ B, pairFiberCard Q b = 3 * Q.card := by
    unfold pairFiberCard; rw [sum_fiberCard_eq (fun w => triplePairSet w.1 w.2.1 w.2.2.1)]
    have hcongr : ∑ w ∈ Q, (B.filter (fun b => b ∈ triplePairSet w.1 w.2.1 w.2.2.1)).card = ∑ _w ∈ Q, 3 :=
      Finset.sum_congr rfl fun w hw => by
        rw [show B.filter (fun b => b ∈ triplePairSet w.1 w.2.1 w.2.2.1) = triplePairSet w.1 w.2.1 w.2.2.1 by
          ext b; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hb => ⟨(hQ w hw).2.2.2 hb, hb⟩⟩, (h3 w hw).2.2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨h3, hsum, le_of_eq hsum.symm⟩

/-- **Six-Weight Singleton + Pair Witness Cover (`Run 33`, `0.500088` & `189 / 400` Cut):** general `3 w_s + 3 w_p ≥ 6` + `2·LL + LH + 2·H = 6 |Q|`. -/
theorem six_weight_singleton_pair_cover_ineq (N : ℕ) (Q : Finset (ℕ × ℕ × ℕ × ℕ))
    (hQ : ∀ w ∈ Q, 0 < w.1 ∧ w.1 < w.2.1 ∧ w.2.1 < w.2.2.1) :
    (∀ (P B : Finset ℕ) (w_s w_p : ℚ), 6 ≤ 3 * w_s + 3 * w_p →
      (∀ w ∈ Q, triplePrimeSet w.1 w.2.1 w.2.2.1 ⊆ P ∧ triplePairSet w.1 w.2.1 w.2.2.1 ⊆ B) →
      6 * (Q.card : ℚ) ≤ w_s * ∑ p ∈ P, (singleFiberCard Q p : ℚ) + w_p * ∑ b ∈ B, (pairFiberCard Q b : ℚ)) ∧
    ((3 : ℚ) / 8 < 189 / 400 ∧ (189 : ℚ) / 400 < 1 / 2 ∧ (∀ p : ℕ, isHigh189 N p = true ↔ (N + 1) ^ 189 < p ^ 400) ∧
      2 * llPairIncidence (isHigh189 N) Q + lhPairIncidence (isHigh189 N) Q + 2 * highSingleIncidence (isHigh189 N) Q = 6 * Q.card) ∧
    (∀ (P_H B_LL B_LH : Finset ℕ),
      (∀ w ∈ Q, (∀ p ∈ triplePrimeSet w.1 w.2.1 w.2.2.1, isHigh189 N p = true → p ∈ P_H) ∧
        (isHigh189 N w.1 = false → isHigh189 N w.2.1 = false → w.1 * w.2.1 ∈ B_LL) ∧
        (isHigh189 N w.1 = false → isHigh189 N w.2.2.1 = false → w.1 * w.2.2.1 ∈ B_LL) ∧
        (isHigh189 N w.2.1 = false → isHigh189 N w.2.2.1 = false → w.2.1 * w.2.2.1 ∈ B_LL) ∧
        (isHigh189 N w.1 ≠ isHigh189 N w.2.1 → w.1 * w.2.1 ∈ B_LH) ∧
        (isHigh189 N w.1 ≠ isHigh189 N w.2.2.1 → w.1 * w.2.2.1 ∈ B_LH) ∧
        (isHigh189 N w.2.1 ≠ isHigh189 N w.2.2.1 → w.2.1 * w.2.2.1 ∈ B_LH)) →
      6 * (Q.card : ℚ) ≤ 2 * ∑ p ∈ P_H, (singleFiberCard Q p : ℚ) + 2 * ∑ b ∈ B_LL, (pairFiberCard Q b : ℚ) + ∑ b ∈ B_LH, (pairFiberCard Q b : ℚ)) := by
  have h189_id : 2 * llPairIncidence (isHigh189 N) Q + lhPairIncidence (isHigh189 N) Q + 2 * highSingleIncidence (isHigh189 N) Q = 6 * Q.card := by
    unfold llPairIncidence lhPairIncidence highSingleIncidence
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ w ∈ Q, 2 * ((if isHigh189 N w.1 = false ∧ isHigh189 N w.2.1 = false then 1 else 0) +
          (if isHigh189 N w.1 = false ∧ isHigh189 N w.2.2.1 = false then 1 else 0) + (if isHigh189 N w.2.1 = false ∧ isHigh189 N w.2.2.1 = false then 1 else 0)) +
        ((if isHigh189 N w.1 ≠ isHigh189 N w.2.1 then 1 else 0) + (if isHigh189 N w.1 ≠ isHigh189 N w.2.2.1 then 1 else 0) +
          (if isHigh189 N w.2.1 ≠ isHigh189 N w.2.2.1 then 1 else 0)) +
        2 * ((if isHigh189 N w.1 = true then 1 else 0) + (if isHigh189 N w.2.1 = true then 1 else 0) + (if isHigh189 N w.2.2.1 = true then 1 else 0)) = 6 :=
      fun w _ => by cases isHigh189 N w.1 <;> cases isHigh189 N w.2.1 <;> cases isHigh189 N w.2.2.1 <;> rfl
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨fun P B w_s w_p hw hPB => ?_, ⟨by norm_num, by norm_num, fun p => by unfold isHigh189; split_ifs with h <;> simp [h], h189_id⟩,
    fun P_H B_LL B_LH hbanks => ?_⟩
  · have hPsum : ∑ p ∈ P, singleFiberCard Q p = 3 * Q.card := by
      unfold singleFiberCard; rw [sum_fiberCard_eq (fun w => triplePrimeSet w.1 w.2.1 w.2.2.1)]
      have hcongr : ∑ w ∈ Q, (P.filter (fun p => p ∈ triplePrimeSet w.1 w.2.1 w.2.2.1)).card = ∑ _w ∈ Q, 3 :=
        Finset.sum_congr rfl fun w hw => by
          rw [show P.filter (fun p => p ∈ triplePrimeSet w.1 w.2.1 w.2.2.1) = triplePrimeSet w.1 w.2.1 w.2.2.1 by
            ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hp => ⟨(hPB w hw).1 hp, hp⟩⟩]
          obtain ⟨_, h12, h23⟩ := hQ w hw; exact card_triple_of_strict_lt h12 h23
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    have hBsum : ∑ b ∈ B, pairFiberCard Q b = 3 * Q.card :=
      (three_pair_witness_multiplicity_eq_three Q B fun w hw => ⟨(hQ w hw).1, (hQ w hw).2.1, (hQ w hw).2.2, (hPB w hw).2⟩).2.1
    rw [show ∑ p ∈ P, (singleFiberCard Q p : ℚ) = 3 * (Q.card : ℚ) by exact_mod_cast hPsum,
      show ∑ b ∈ B, (pairFiberCard Q b : ℚ) = 3 * (Q.card : ℚ) by exact_mod_cast hBsum]
    nlinarith [show (0 : ℚ) ≤ (Q.card : ℚ) from Nat.cast_nonneg _]
  · have hH_le : highSingleIncidence (isHigh189 N) Q ≤ ∑ p ∈ P_H, singleFiberCard Q p := by
      unfold highSingleIncidence singleFiberCard; rw [sum_fiberCard_eq (fun w => triplePrimeSet w.1 w.2.1 w.2.2.1)]
      refine Finset.sum_le_sum fun w hw => three_distinct_ite_sum_le_card (hQ w hw).2.1 (hQ w hw).2.2
        (fun h => (hbanks w hw).1 w.1 (by simp [triplePrimeSet]) h) (fun h => (hbanks w hw).1 w.2.1 (by simp [triplePrimeSet]) h)
        (fun h => (hbanks w hw).1 w.2.2.1 (by simp [triplePrimeSet]) h)
    have hLL_le : llPairIncidence (isHigh189 N) Q ≤ ∑ b ∈ B_LL, pairFiberCard Q b := by
      unfold llPairIncidence pairFiberCard; rw [sum_fiberCard_eq (fun w => triplePairSet w.1 w.2.1 w.2.2.1)]
      refine Finset.sum_le_sum fun w hw => let hp := triple_pair_strict_lt (hQ w hw).1 (hQ w hw).2.1 (hQ w hw).2.2; let hb := hbanks w hw
        three_distinct_ite_sum_le_card hp.1 hp.2 (fun h => hb.2.1 h.1 h.2) (fun h => hb.2.2.1 h.1 h.2) (fun h => hb.2.2.2.1 h.1 h.2)
    have hLH_le : lhPairIncidence (isHigh189 N) Q ≤ ∑ b ∈ B_LH, pairFiberCard Q b := by
      unfold lhPairIncidence pairFiberCard; rw [sum_fiberCard_eq (fun w => triplePairSet w.1 w.2.1 w.2.2.1)]
      refine Finset.sum_le_sum fun w hw => let hp := triple_pair_strict_lt (hQ w hw).1 (hQ w hw).2.1 (hQ w hw).2.2; let hb := hbanks w hw
        three_distinct_ite_sum_le_card hp.1 hp.2 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2
    exact_mod_cast (show 6 * Q.card ≤ 2 * ∑ p ∈ P_H, singleFiberCard Q p + 2 * ∑ b ∈ B_LL, pairFiberCard Q b +
      ∑ b ∈ B_LH, pairFiberCard Q b by linarith [h189_id, hH_le, hLL_le, hLH_le])

/-- **Factorial-Rung Thinning Cutoff (`Run 33 WP4`):** `k! ≤ N + 1 < (k + 1)!`, `N^3 < b^4`, `(N + 1)^3 ≤ y^8` force `D_b ≤ y`. -/
theorem factorial_rung_thinning_level_le_y {N k b y : ℕ}
    (hlo : Nat.factorial k ≤ N + 1) (hhi : N + 1 < Nat.factorial (k + 1))
    (hb : N ^ 3 < b ^ 4) (hy : (N + 1) ^ 3 ≤ y ^ 8) : factorialRungThinLevel N b (k + 1) ≤ y := by
  have _ := hlo; have _ := hhi
  have hy1 : 1 ≤ y := nat_pow_le_cancel (by norm_num : 0 < 8) (by simpa using le_trans (Nat.one_le_pow 3 (N + 1) (Nat.succ_pos N)) hy)
  have hNy : N ≤ y ^ 8 := le_trans (Nat.le_succ N) (le_trans (by
    calc N + 1 = (N + 1) * 1 * 1 := by ring
      _ ≤ (N + 1) * (N + 1) * (N + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_pos N)) (Nat.succ_pos N)
      _ = (N + 1) ^ 3 := by ring) hy)
  have hdiv_le : N / b ≤ y ^ 2 := by
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have h4 : N ^ 3 * (N / b) ^ 4 ≤ N ^ 3 * N :=
        calc N ^ 3 * (N / b) ^ 4 ≤ b ^ 4 * (N / b) ^ 4 := Nat.mul_le_mul_right _ (le_of_lt hb)
          _ = (b * (N / b)) ^ 4 := by ring
          _ ≤ N ^ 4 := Nat.pow_le_pow_left (Nat.mul_div_le N b) 4
          _ = N ^ 3 * N := by ring
      exact nat_pow_le_cancel (by norm_num : 0 < 4)
        (le_trans (Nat.le_of_mul_le_mul_left h4 (pow_pos (Nat.pos_of_ne_zero hN0) 3)) (by simpa [show y ^ 8 = (y ^ 2) ^ 4 by ring] using hNy))
  exact max_le hy1 (le_trans (Nat.div_le_self _ _) (le_trans (Nat.sqrt_le_sqrt (by simpa [sq] using hdiv_le)) (by rw [Nat.sqrt_eq])))

/-- **Factorial-Rung Floor-Error Sum Bound (`Run 33 WP4`, Pure `ℚ`):** `∑ D_b^2 ≤ |B| + (N / ℓ^4) ∑ 1 / b`. -/
theorem factorial_rung_floor_error_sum_le (N ℓ : ℕ) (B : Finset ℕ) (hℓ : 0 < ℓ) (hB : ∀ b ∈ B, 0 < b) :
    ∑ b ∈ B, ((factorialRungThinLevel N b ℓ : ℕ) : ℚ) ^ 2 ≤
      (B.card : ℚ) + ((N : ℚ) / (ℓ : ℚ) ^ 4) * ∑ b ∈ B, (1 : ℚ) / (b : ℚ) := by
  have hℓq : (0 : ℚ) < (ℓ : ℚ) ^ 4 := pow_pos (Nat.cast_pos.mpr hℓ) 4
  calc ∑ b ∈ B, ((factorialRungThinLevel N b ℓ : ℕ) : ℚ) ^ 2
      ≤ ∑ b ∈ B, ((1 : ℚ) + ((N : ℚ) / (ℓ : ℚ) ^ 4) * ((1 : ℚ) / (b : ℚ))) := by
        refine Finset.sum_le_sum fun b hb => ?_; unfold factorialRungThinLevel; set m := Nat.sqrt (N / b) / ℓ ^ 2
        by_cases hm : m ≤ 1
        · rw [Nat.max_eq_left hm]; simp only [Nat.cast_one, one_pow]
          linarith [show (0 : ℚ) ≤ ((N : ℚ) / (ℓ : ℚ) ^ 4) * ((1 : ℚ) / (b : ℚ)) by positivity]
        · rw [Nat.max_eq_right (le_of_lt (lt_of_not_ge hm))]
          have hnat : b * ℓ ^ 4 * m ^ 2 ≤ N :=
            calc b * ℓ ^ 4 * m ^ 2 = b * (m * ℓ ^ 2) ^ 2 := by ring
              _ ≤ b * (Nat.sqrt (N / b)) ^ 2 := Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) 2)
              _ ≤ b * (N / b) := Nat.mul_le_mul_left b (by simpa [sq] using Nat.sqrt_le (N / b))
              _ ≤ N := Nat.mul_div_le N b
          have hq : ((b : ℚ) * (ℓ : ℚ) ^ 4) * (m : ℚ) ^ 2 ≤ (N : ℚ) := by exact_mod_cast hnat
          have hm2 : (m : ℚ) ^ 2 ≤ ((N : ℚ) / (ℓ : ℚ) ^ 4) * ((1 : ℚ) / (b : ℚ)) := by
            rw [show ((N : ℚ) / (ℓ : ℚ) ^ 4) * ((1 : ℚ) / (b : ℚ)) = (N : ℚ) / ((b : ℚ) * (ℓ : ℚ) ^ 4) by ring]
            exact (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (hB b hb)) hℓq)).mpr (by linarith)
          linarith
    _ = (B.card : ℚ) + ((N : ℚ) / (ℓ : ℚ) ^ 4) * ∑ b ∈ B, (1 : ℚ) / (b : ℚ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]

/-- **High-Pair Cofactor `Ω(v) ≤ 2` Cutoff (`Run 33 WP4` + `R33-GUARD-RAW-Y-CUBE`):** `v < (y + 1)^3`, `Ω(v) ≤ 2`, and `(N + 1)^7 ≤ b^8 → v < y^3`. -/
theorem high_pair_cofactor_omega_le_two {N b v y : ℕ}
    (hhi : b * v ≤ (N + 1) ^ 2 - 1) (hb : N ^ 7 < b ^ 8) (hy : (N + 1) ^ 3 ≤ y ^ 8)
    (hy2 : 2 ≤ y) (hrough : ∀ q : ℕ, Nat.Prime q → q ∣ v → y < q) :
    v < (y + 1) ^ 3 ∧ v.primeFactorsList.length ≤ 2 ∧ ((N + 1) ^ 7 ≤ b ^ 8 → v < y ^ 3) := by
  have hbpos : 0 < b := nat_pow_lt_cancel (lt_of_le_of_lt (Nat.zero_le _) (by simpa [zero_pow (by norm_num : 8 ≠ 0)] using hb))
  have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hy2
  by_cases hv0 : v = 0
  · subst hv0; exact ⟨pow_pos (Nat.succ_pos y) 3, by simp, fun _ => pow_pos hypos 3⟩
  · have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
    have hbv_lt : b * v < (N + 1) ^ 2 := lt_of_le_of_lt hhi (Nat.sub_lt (pow_pos (Nat.succ_pos N) 2) Nat.zero_lt_one)
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun hN0 => by
      subst hN0; simp only [zero_add, one_pow, Nat.sub_self] at hhi; exact Nat.not_lt_zero _ (lt_of_lt_of_le (Nat.mul_pos hbpos hvpos) hhi)
    have hv_lt_succ : v < (y + 1) ^ 3 := by
      by_cases hNy : N < y
      · have h1 : (N + 1) ^ 2 < (y + 1) ^ 3 :=
          calc (N + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hNy) 2
            _ < y ^ 3 := by rw [show y ^ 3 = y ^ 2 * y by ring]; exact lt_mul_of_one_lt_right (pow_pos hypos 2) (lt_of_lt_of_le Nat.one_lt_two hy2)
            _ < (y + 1) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_succ_self y) (by norm_num)
        exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (lt_trans hbv_lt h1) (Nat.le_mul_of_pos_left _ hbpos))
      · have hcross : y * (N + 1) ≤ (y + 1) * N := by nlinarith [le_of_not_gt hNy]
        have h8 : (b * v) ^ 8 * N ^ 24 < (b * (y + 1) ^ 3) ^ 8 * N ^ 24 :=
          calc (b * v) ^ 8 * N ^ 24 < ((N + 1) ^ 2) ^ 8 * N ^ 24 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hbv_lt (by norm_num)) (pow_pos hNpos 24)
            _ = (N + 1) ^ 16 * N ^ 7 * N ^ 17 := by ring
            _ < (N + 1) ^ 16 * N ^ 7 * (N + 1) ^ 17 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.lt_succ_self N) (by norm_num))
                (Nat.mul_pos (pow_pos (Nat.succ_pos N) 16) (pow_pos hNpos 7))
            _ = N ^ 7 * ((N + 1) ^ 3) ^ 3 * (N + 1) ^ 24 := by ring
            _ ≤ b ^ 8 * (y ^ 8) ^ 3 * (N + 1) ^ 24 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_of_lt hb) (Nat.pow_le_pow_left hy 3))
            _ = b ^ 8 * (y * (N + 1)) ^ 24 := by ring
            _ ≤ b ^ 8 * ((y + 1) * N) ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcross 24)
            _ = (b * (y + 1) ^ 3) ^ 8 * N ^ 24 := by ring
        exact Nat.lt_of_mul_lt_mul_left (nat_pow_lt_cancel (Nat.lt_of_mul_lt_mul_right h8))
    refine ⟨hv_lt_succ, primeFactorsList_length_le_of_lt_pow hvpos (fun q hq hqv => Nat.succ_le_of_lt (hrough q hq hqv)) hv_lt_succ, fun hb' => ?_⟩
    exact Nat.lt_of_mul_lt_mul_left (nat_pow_lt_cancel (by
      calc (b * v) ^ 8 < ((N + 1) ^ 2) ^ 8 := Nat.pow_lt_pow_left hbv_lt (by norm_num)
        _ = (N + 1) ^ 7 * ((N + 1) ^ 3) ^ 3 := by ring
        _ ≤ b ^ 8 * (y ^ 8) ^ 3 := Nat.mul_le_mul hb' (Nat.pow_le_pow_left hy 3)
        _ = (b * y ^ 3) ^ 8 := by ring))

-- SECTION 2: RUN 33 FIRST-REACHABLE-QUOTIENT EXACT RECENTERING & SIGNED DISPERSION

/-- Reachable reciprocal mass `e_h(U) = ∑_{a ∈ A, a * h ≤ U} 1 / a` (`Run 33 WP3`). -/
def reachableRecipSum (U : ℕ) (A : Finset ℕ) (h : ℕ) : ℚ := tripleRecipSum (A.filter (fun a => a * h ≤ U))
/-- Dead-product reciprocal mass `∑_{a ∈ A, U < a * h} 1 / a` (`Run 33 WP3`). -/
def deadRecipSum (U : ℕ) (A : Finset ℕ) (h : ℕ) : ℚ := tripleRecipSum (A.filter (fun a => U < a * h))
/-- One-address Selberg-weighted clip count on `(U - 1, U]` at triple `a` (`Run 33 WP3`). -/
def singleAddressSelbergClip (U a : ℕ) (F : Finset (Finset ℕ)) : ℚ :=
  ∑ s₁ ∈ F, ∑ s₂ ∈ F, selbergOptWeight F s₁ * selbergOptWeight F s₂ *
    ((((U / (a * ∏ p ∈ s₁ ∪ s₂, p) : ℕ) : ℚ) - (((U - 1) / (a * ∏ p ∈ s₁ ∪ s₂, p) : ℕ) : ℚ)))

/-- **First-Reachable-Quotient Exact Recentering Conservation (`Run 33 WP3`):** `M_star + R_star = M + R` identically. -/
theorem first_reachable_quotient_recentering_eq (U : ℕ) (H : ℚ) (A D : Finset ℕ) (c F : ℕ → ℚ) :
    let M : ℚ := H * ∑ h ∈ D, c h * tripleRecipSum A / (h : ℚ)
    let R : ℚ := ∑ h ∈ D, c h * (F h - H * tripleRecipSum A / (h : ℚ))
    let M_star : ℚ := H * ∑ h ∈ D, c h * reachableRecipSum U A h / (h : ℚ)
    let R_star : ℚ := ∑ h ∈ D, c h * (F h - H * reachableRecipSum U A h / (h : ℚ))
    (∀ h : ℕ, reachableRecipSum U A h + deadRecipSum U A h = tripleRecipSum A) ∧ M_star + R_star = M + R ∧
    M_star + R_star = ∑ h ∈ D, c h * F h ∧ R_star - R = H * ∑ h ∈ D, c h * deadRecipSum U A h / (h : ℚ) ∧
    (∀ a h : ℕ, U < a * h → U / (a * h) = 0) := by
  dsimp only
  have hsplit : ∀ h : ℕ, reachableRecipSum U A h + deadRecipSum U A h = tripleRecipSum A := fun h => by
    unfold reachableRecipSum deadRecipSum tripleRecipSum
    rw [show A.filter (fun a => U < a * h) = A.filter (fun a => ¬ a * h ≤ U) from Finset.filter_congr fun _ _ => not_le.symm,
      Finset.sum_filter_add_sum_filter_not]
  have hMR : ∀ g : ℕ → ℚ, H * (∑ h ∈ D, c h * g h / (h : ℚ)) + ∑ h ∈ D, c h * (F h - H * g h / (h : ℚ)) =
      ∑ h ∈ D, c h * F h := fun g => by rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨hsplit, by rw [hMR, hMR], hMR _, ?_, fun a h hlt => Nat.div_eq_of_lt hlt⟩
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by rw [← hsplit h]; ring

/-- **Consecutive-Shell Square-Boundary Telescope (`Run 33 WP3`):** exact `Finset.Ico A B` floor telescope. -/
theorem consecutive_shell_square_boundary_telescope {A B : ℕ} (hAB : A ≤ B) (d : ℕ) :
    (∑ N ∈ Finset.Ico A B, ((((N + 1) ^ 2 / d : ℕ) : ℤ) - ((N ^ 2 / d : ℕ) : ℤ))) = ((B ^ 2 / d : ℕ) : ℤ) - ((A ^ 2 / d : ℕ) : ℤ) ∧
    (∑ N ∈ Finset.Ico A B, (((N + 1 : ℤ) ^ 2 / (d : ℤ)) - ((N : ℤ) ^ 2 / (d : ℤ)))) = ((B : ℤ) ^ 2 / (d : ℤ)) - ((A : ℤ) ^ 2 / (d : ℤ)) := by
  have htele : ∀ f : ℕ → ℤ, ∑ N ∈ Finset.Ico A B, (f (N + 1) - f N) = f B - f A := fun f => by
    induction B, hAB using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
  exact ⟨htele (fun k => ((k ^ 2 / d : ℕ) : ℤ)), by simpa only [Nat.cast_add, Nat.cast_one] using htele (fun k => ((k : ℤ) ^ 2 / (d : ℤ)))⟩

/-- **Concrete `5005` vs `5006` Translate-Cancellation Refutation (`R33-GUARD-MOBIUS` / `#329`):** `a = 5·7·11 = 385`, `1923/1925` vs `-2/1925`. -/
theorem mobius_translate_cancellation_counterexample_5005 :
    let F : Finset (Finset ℕ) := {∅, {2}, {3}};
    5 * 7 * 11 = 385 ∧ 5005 = 385 * 13 ∧ 5005 / Nat.factorial 6 = 6 ∧ 5006 / Nat.factorial 6 = 6 ∧
    singleAddressSelbergClip 5005 385 F - ((1 : ℚ) / 385) / selbergG F = 1923 / 1925 ∧
    singleAddressSelbergClip 5006 385 F - ((1 : ℚ) / 385) / selbergG F = -(2 / 1925) ∧
    singleAddressSelbergClip 5005 385 F - ((1 : ℚ) / 385) / selbergG F ≠
      singleAddressSelbergClip 5006 385 F - ((1 : ℚ) / 385) / selbergG F := by
  dsimp only; set F : Finset (Finset ℕ) := {∅, {2}, {3}}
  have hG : selbergG F = 5 / 2 := selberg_support_le_y_required_witness.1
  have h23 : ({2} : Finset ℕ) ≠ {3} := fun h => absurd (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self 2)) (by norm_num)
  have h0_notin : (∅ : Finset ℕ) ∉ ({{2}, {3}} : Finset (Finset ℕ)) := by simp [(Finset.singleton_ne_empty 2).symm, (Finset.singleton_ne_empty 3).symm]
  have h2_notin : ({2} : Finset ℕ) ∉ ({{3}} : Finset (Finset ℕ)) := by simp [h23]
  have hlam0 : selbergOptWeight F ∅ = 1 := by
    unfold selbergOptWeight
    rw [Finset.filter_true_of_mem (fun r _ => Finset.empty_subset r),
      show ∑ r ∈ F, (1 : ℚ) / phiProd (r \ ∅) = selbergG F from Finset.sum_congr rfl fun r _ => by rw [Finset.sdiff_empty], hG]; simp [phiProd]
  have h23_prod : ∏ p ∈ ({2, 3} : Finset ℕ), p = 6 := by rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]; rfl
  have hpair : ({2} : Finset ℕ) ∪ {3} = {2, 3} := rfl
  have hpair' : ({3} : Finset ℕ) ∪ {2} = {2, 3} := by rw [Finset.union_comm]; rfl
  have hFdef : F = {∅, {2}, {3}} := rfl
  have hexp : ∀ U : ℕ, singleAddressSelbergClip U 385 F =
      ((((U / 385 : ℕ) : ℚ) - (((U - 1) / 385 : ℕ) : ℚ))) +
      (2 * selbergOptWeight F {2} + selbergOptWeight F {2} ^ 2) * ((((U / (385 * 2) : ℕ) : ℚ) - (((U - 1) / (385 * 2) : ℕ) : ℚ))) +
      (2 * selbergOptWeight F {3} + selbergOptWeight F {3} ^ 2) * ((((U / (385 * 3) : ℕ) : ℚ) - (((U - 1) / (385 * 3) : ℕ) : ℚ))) +
      (2 * selbergOptWeight F {2} * selbergOptWeight F {3}) * ((((U / (385 * 6) : ℕ) : ℚ) - (((U - 1) / (385 * 6) : ℕ) : ℚ))) := fun U => by
    unfold singleAddressSelbergClip
    simp_rw [hFdef, Finset.sum_insert h0_notin, Finset.sum_insert h2_notin, Finset.sum_singleton]
    simp only [Finset.empty_union, Finset.union_empty, Finset.union_self, hpair, hpair',
      Finset.prod_empty, Finset.prod_singleton, h23_prod, mul_one, ← hFdef, hlam0]; ring
  have hclip5 : singleAddressSelbergClip 5005 385 F = 1 := by rw [hexp]; norm_num
  have hclip6 : singleAddressSelbergClip 5006 385 F = 0 := by rw [hexp]; norm_num
  exact ⟨rfl, rfl, rfl, rfl, by rw [hclip5, hG]; norm_num, by rw [hclip6, hG]; norm_num, by rw [hclip5, hclip6, hG]; norm_num⟩

-- SECTION 3: PERFECT-FRAME SQUARE HORIZON (`PnPlusOne` + `#143`) & EXACT SPECIES `#026` LPF STRATA

/-- **Two-`N` Zero-Square Legendre Open-Shell Tile Partition (`#143` Weld):** two disjoint `N`-tiles, zero squares. -/
theorem legendre_open_shell_two_N_tiles_partition (N : ℕ) :
    Finset.Icc (N ^ 2 + 1) (N ^ 2 + 2 * N) = Finset.Icc (N ^ 2 + 1) (N ^ 2 + N) ∪ Finset.Icc (N ^ 2 + N + 1) (N ^ 2 + 2 * N) ∧
    Disjoint (Finset.Icc (N ^ 2 + 1) (N ^ 2 + N)) (Finset.Icc (N ^ 2 + N + 1) (N ^ 2 + 2 * N)) ∧
    (Finset.Icc (N ^ 2 + 1) (N ^ 2 + N)).card = N ∧ (Finset.Icc (N ^ 2 + N + 1) (N ^ 2 + 2 * N)).card = N ∧
    (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 ∧ (∀ x ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + 2 * N), ∀ T : ℕ, x ≠ T ^ 2) := by
  have hstep : (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 := by simpa [sq, add_assoc] using legendre_bracket_sq_step_eq_two_n_add_one N
  refine ⟨?_, Finset.disjoint_left.mpr fun x h1 h2 => by linarith [(Finset.mem_Icc.mp h1).2, (Finset.mem_Icc.mp h2).1],
    by rw [Nat.card_Icc]; exact Nat.sub_eq_of_eq_add (by ring), by rw [Nat.card_Icc]; exact Nat.sub_eq_of_eq_add (by ring),
    hstep, fun x hx T hT => ?_⟩
  · ext x; simp only [Finset.mem_union, Finset.mem_Icc]
    exact ⟨fun ⟨hlo, hhi⟩ => (le_or_gt x (N ^ 2 + N)).elim (fun h => Or.inl ⟨hlo, h⟩) (fun h => Or.inr ⟨Nat.succ_le_of_lt h, hhi⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩) (fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩)⟩
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx
    exact legendre_open_window_zero_squares N T ⟨by rw [← sq, ← sq]; linarith [hT], by rw [← sq, ← sq, hstep]; linarith [hT]⟩

/-- **Perfect-Frame Frozen Active Owner Alphabet:** no prime in `(p_k, N]` freezes `{p ≤ N | Prime p} = {p ≤ p_k | Prime p}`. -/
theorem perfect_frame_frozen_owner_alphabet {p_k N : ℕ}
    (hlo : p_k ≤ N) (hno : ∀ q : ℕ, p_k < q → q ≤ N → ¬ Nat.Prime q) :
    (Finset.Icc 2 N).filter Nat.Prime = (Finset.Icc 2 p_k).filter Nat.Prime := by
  ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h2, hpN⟩, hpr⟩ => ⟨⟨h2, Nat.le_of_not_lt fun hgt => hno p hgt hpN hpr⟩, hpr⟩,
    fun ⟨⟨h2, hppk⟩, hpr⟩ => ⟨⟨h2, le_trans hppk hlo⟩, hpr⟩⟩

/-- Direct `PnPlusOneEvolutionStep` perfect-frame weld: frozen owner alphabet across `E.p_next ≤ N < E.p_after`. -/
theorem pnPlusOne_perfect_frame_frozen_owner_alphabet (E : PnPlusOneEvolutionStep) {N : ℕ}
    (hlo : E.p_next ≤ N) (hhi : N < E.p_after) :
    (Finset.Icc 2 N).filter Nat.Prime = (Finset.Icc 2 E.p_next).filter Nat.Prime ∧ (N + 1) ^ 2 ≤ E.p_after ^ 2 :=
  ⟨perfect_frame_frozen_owner_alphabet hlo (fun q hq1 hq2 => E.h_adj q hq1 (lt_of_le_of_lt hq2 hhi)), Nat.pow_le_pow_left (Nat.succ_le_of_lt hhi) 2⟩

/-- **Consecutive-Shell Parity Freeze:** for `N ≥ 3`, `¬(Prime (N + 1) ∧ Prime (N + 2))`, so at most one adds a new owner. -/
theorem consecutive_shells_at_most_one_new_prime_owner {N : ℕ} (hN : 3 ≤ N) :
    ¬ (Nat.Prime (N + 1) ∧ Nat.Prime (N + 2)) ∧
    ((Finset.Icc 2 (N + 1)).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime ∨
     (Finset.Icc 2 (N + 2)).filter Nat.Prime = (Finset.Icc 2 (N + 1)).filter Nat.Prime) := by
  have heven_np : ∀ m : ℕ, 4 ≤ m → m % 2 = 0 → ¬ Nat.Prime m := fun m hm hmod hpr => by
    linarith [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (Nat.dvd_of_mod_eq_zero hmod)]
  rcases Nat.mod_two_eq_zero_or_one (N + 1) with h0 | h1
  · have hnp1 : ¬ Nat.Prime (N + 1) := heven_np (N + 1) (by linarith) h0
    exact ⟨fun h => hnp1 h.1, Or.inl (perfect_frame_frozen_owner_alphabet (Nat.le_succ N) fun q hq1 hq2 => (le_antisymm hq2 (Nat.succ_le_of_lt hq1)) ▸ hnp1)⟩
  · have hnp2 : ¬ Nat.Prime (N + 2) := heven_np (N + 2) (by linarith) (by rw [show N + 2 = (N + 1) + 1 by ring, Nat.add_mod, h1])
    exact ⟨fun h => hnp2 h.2, Or.inr (perfect_frame_frozen_owner_alphabet (Nat.le_succ (N + 1)) fun q hq1 hq2 => (le_antisymm hq2 (Nat.succ_le_of_lt hq1)) ▸ hnp2)⟩

/-- **High-Owner Pure Semiprime Stratum (`#026` + `#143`):** `(N + 1)^2 < d^3` forces `u < d^2` and `Nat.Prime u` (strict `P-2`). -/
theorem legendre_lpf_high_owner_pure_semiprime {N x d u : ℕ}
    (hlo : N ^ 2 < x) (hhi : x < (N + 1) ^ 2) (hcomp : ¬ Nat.Prime x) (hd : d = x.minFac)
    (hfac : x = d * u) (hcut : (N + 1) ^ 2 < d ^ 3) : Nat.Prime d ∧ d ≤ N ∧ d < u ∧ u < d ^ 2 ∧ Nat.Prime u := by
  obtain ⟨hd_pr, hd_le, hd_lt_u, hrough⟩ := lpf_cofactor_bounds hlo hhi hcomp hd hfac
  have hu_lt : u < d ^ 2 := Nat.lt_of_mul_lt_mul_left (lt_trans (hfac ▸ hhi) (by simpa [show d ^ 3 = d * d ^ 2 by ring] using hcut))
  have hu2 : 2 ≤ u := le_trans hd_pr.two_le (le_of_lt hd_lt_u)
  refine ⟨hd_pr, hd_le, hd_lt_u, hu_lt, ?_⟩; by_contra hnp
  exact not_lt_of_ge (le_trans (Nat.pow_le_pow_left (hrough u.minFac (Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le Nat.one_lt_two hu2)))
    (Nat.minFac_dvd u)) 2) (Nat.minFac_sq_le_self (lt_of_lt_of_le (by norm_num) hu2) hnp)) hu_lt

/-- **Mid-Owner Quadruple Exclusion (`#026` + `#143`):** `N + 1 < d^2` forces `u < d^3` and `Ω(u) ≤ 2` (`P-2`/`P-3`, zero `P-4`). -/
theorem legendre_lpf_mid_owner_no_quadruples {N x d u : ℕ}
    (hlo : N ^ 2 < x) (hhi : x < (N + 1) ^ 2) (hcomp : ¬ Nat.Prime x) (hd : d = x.minFac)
    (hfac : x = d * u) (hcut : N + 1 < d ^ 2) :
    Nat.Prime d ∧ d ≤ N ∧ d < u ∧ u < d ^ 3 ∧ u.primeFactorsList.length ≤ 2 ∧ x.primeFactorsList.length ≤ 3 := by
  obtain ⟨hd_pr, hd_le, hd_lt_u, hrough⟩ := lpf_cofactor_bounds hlo hhi hcomp hd hfac
  have hu_pos : 0 < u := lt_trans hd_pr.pos hd_lt_u
  have hu_lt : u < d ^ 3 := Nat.lt_of_mul_lt_mul_left (lt_trans (hfac ▸ hhi) (by
    calc (N + 1) ^ 2 < (d ^ 2) ^ 2 := Nat.pow_lt_pow_left hcut (by norm_num)
      _ = d * d ^ 3 := by ring))
  have hu_len : u.primeFactorsList.length ≤ 2 := primeFactorsList_length_le_of_lt_pow hu_pos hrough hu_lt
  have hx_len : x.primeFactorsList.length = 1 + u.primeFactorsList.length := by
    rw [hfac, (Nat.perm_primeFactorsList_mul hd_pr.ne_zero (Nat.ne_of_gt hu_pos)).length_eq, List.length_append, Nat.primeFactorsList_prime hd_pr]; simp
  exact ⟨hd_pr, hd_le, hd_lt_u, hu_lt, hu_len, by linarith⟩

-- SECTION 4: COMPACT PILLAR-16 EXPORT BUNDLE (`def`, NOT `abbrev`)

/-- Compact Pillar-16 export bundle (`def`, not `abbrev`, for Capstone `.olean` budget). -/
def Pillar16ThreePairPerfectFrameBundle : Prop :=
  (∀ (Q : Finset (ℕ × ℕ × ℕ × ℕ)) (B : Finset ℕ), (∀ w ∈ Q, 0 < w.1 ∧ w.1 < w.2.1 ∧ w.2.1 < w.2.2.1 ∧ triplePairSet w.1 w.2.1 w.2.2.1 ⊆ B) →
      ∑ b ∈ B, pairFiberCard Q b = 3 * Q.card ∧ 3 * Q.card ≤ ∑ b ∈ B, pairFiberCard Q b) ∧
  (∀ (N : ℕ) (Q : Finset (ℕ × ℕ × ℕ × ℕ)), (∀ w ∈ Q, 0 < w.1 ∧ w.1 < w.2.1 ∧ w.2.1 < w.2.2.1) →
      2 * llPairIncidence (isHigh189 N) Q + lhPairIncidence (isHigh189 N) Q + 2 * highSingleIncidence (isHigh189 N) Q = 6 * Q.card) ∧
  (∀ {N k b y : ℕ}, Nat.factorial k ≤ N + 1 → N + 1 < Nat.factorial (k + 1) → N ^ 3 < b ^ 4 → (N + 1) ^ 3 ≤ y ^ 8 → factorialRungThinLevel N b (k + 1) ≤ y) ∧
  (∀ (N ℓ : ℕ) (B : Finset ℕ), 0 < ℓ → (∀ b ∈ B, 0 < b) →
      ∑ b ∈ B, ((factorialRungThinLevel N b ℓ : ℕ) : ℚ) ^ 2 ≤ (B.card : ℚ) + ((N : ℚ) / (ℓ : ℚ) ^ 4) * ∑ b ∈ B, (1 : ℚ) / (b : ℚ)) ∧
  (∀ {N b v y : ℕ}, b * v ≤ (N + 1) ^ 2 - 1 → N ^ 7 < b ^ 8 → (N + 1) ^ 3 ≤ y ^ 8 → 2 ≤ y → (∀ q : ℕ, Nat.Prime q → q ∣ v → y < q) →
      v < (y + 1) ^ 3 ∧ v.primeFactorsList.length ≤ 2 ∧ ((N + 1) ^ 7 ≤ b ^ 8 → v < y ^ 3)) ∧
  (∀ (U : ℕ) (H : ℚ) (A D : Finset ℕ) (c F : ℕ → ℚ),
      H * (∑ h ∈ D, c h * reachableRecipSum U A h / (h : ℚ)) + ∑ h ∈ D, c h * (F h - H * reachableRecipSum U A h / (h : ℚ)) =
      H * (∑ h ∈ D, c h * tripleRecipSum A / (h : ℚ)) + ∑ h ∈ D, c h * (F h - H * tripleRecipSum A / (h : ℚ))) ∧
  (∀ {A B : ℕ}, A ≤ B → ∀ d : ℕ, (∑ N ∈ Finset.Ico A B, ((((N + 1) ^ 2 / d : ℕ) : ℤ) - ((N ^ 2 / d : ℕ) : ℤ))) = ((B ^ 2 / d : ℕ) : ℤ) - ((A ^ 2 / d : ℕ) : ℤ)) ∧
  (let F : Finset (Finset ℕ) := {∅, {2}, {3}};
      singleAddressSelbergClip 5005 385 F - ((1 : ℚ) / 385) / selbergG F = 1923 / 1925 ∧
      singleAddressSelbergClip 5006 385 F - ((1 : ℚ) / 385) / selbergG F = -(2 / 1925)) ∧
  (∀ N : ℕ, Finset.Icc (N ^ 2 + 1) (N ^ 2 + 2 * N) = Finset.Icc (N ^ 2 + 1) (N ^ 2 + N) ∪ Finset.Icc (N ^ 2 + N + 1) (N ^ 2 + 2 * N) ∧
      (∀ x ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + 2 * N), ∀ T : ℕ, x ≠ T ^ 2)) ∧
  (∀ (E : PnPlusOneEvolutionStep) {N : ℕ}, E.p_next ≤ N → N < E.p_after →
      (Finset.Icc 2 N).filter Nat.Prime = (Finset.Icc 2 E.p_next).filter Nat.Prime ∧ (N + 1) ^ 2 ≤ E.p_after ^ 2) ∧
  (∀ {N : ℕ}, 3 ≤ N → ¬ (Nat.Prime (N + 1) ∧ Nat.Prime (N + 2))) ∧
  (∀ {N x d u : ℕ}, N ^ 2 < x → x < (N + 1) ^ 2 → ¬ Nat.Prime x → d = x.minFac → x = d * u → (N + 1) ^ 2 < d ^ 3 → u < d ^ 2 ∧ Nat.Prime u) ∧
  (∀ {N x d u : ℕ}, N ^ 2 < x → x < (N + 1) ^ 2 → ¬ Nat.Prime x → d = x.minFac → x = d * u → N + 1 < d ^ 2 → u < d ^ 3 ∧ u.primeFactorsList.length ≤ 2 ∧ x.primeFactorsList.length ≤ 3)

/-- Unconditional proof of `Pillar16ThreePairPerfectFrameBundle`. -/
theorem pillar16ThreePairPerfectFrameBundle_holds : Pillar16ThreePairPerfectFrameBundle :=
  ⟨fun Q B hQ => (three_pair_witness_multiplicity_eq_three Q B hQ).2,
   fun N Q hQ => (six_weight_singleton_pair_cover_ineq N Q hQ).2.1.2.2.2,
   factorial_rung_thinning_level_le_y, factorial_rung_floor_error_sum_le, high_pair_cofactor_omega_le_two,
   fun U H A D c F => (first_reachable_quotient_recentering_eq U H A D c F).2.1,
   fun hAB d => (consecutive_shell_square_boundary_telescope hAB d).1,
   ⟨mobius_translate_cancellation_counterexample_5005.2.2.2.2.1, mobius_translate_cancellation_counterexample_5005.2.2.2.2.2.1⟩,
   fun N => let h := legendre_open_shell_two_N_tiles_partition N; ⟨h.1, h.2.2.2.2.2⟩,
   pnPlusOne_perfect_frame_frozen_owner_alphabet, fun hN => (consecutive_shells_at_most_one_new_prime_owner hN).1,
   fun hlo hhi hcomp hd hfac hcut => let h := legendre_lpf_high_owner_pure_semiprime hlo hhi hcomp hd hfac hcut; ⟨h.2.2.2.1, h.2.2.2.2⟩,
   fun hlo hhi hcomp hd hfac hcut => let h := legendre_lpf_mid_owner_no_quadruples hlo hhi hcomp hd hfac hcut; ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ThreePairWitnessCoverAndReachableQuotientBridge
