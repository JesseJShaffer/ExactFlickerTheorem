module

public import Goldbach.Research.PairedContinuation.NativeOSPFtdmParsevalTypeIBridge
public import Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OppermannTwoShellM4AndBilinearCovarianceBridge

open scoped BigOperators
open ExactFlickerTheorem.LegendreClosure.KorialFTDMFilterBank (channelHitCount parsevalE2Q)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3
  (fourthRootCarrier)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeOSPFtdmParsevalTypeIBridge
  (osp_m4_consecutive_shell_turnover_pq_gt_4S_add_4 qLoBand)

@[expose] public section

/-!
# Oppermann 2-Shell `#097 M4` Turnover, Sub-Additive `Q_lo` `parsevalE2Q` (`denom = q`) & Negative-Covariance Barrier (`R11-POS-L1`, `R11-GUARD-L1`)

Pure discrete `ℕ / ℚ` module (`LAW-4` & `LAW-5` clean: `module`, `public import` only, zero continuous
real or complex imports, zero choice, zero forbidden tokens):
1. Consecutive-shell `T_2(S) = T_{z4}(S) ∪ T_{z4}(S + 1)` disjointness, exact cardinality
   `|T_2(S)| = |T_{z4}(S)| + |T_{z4}(S + 1)|`, and `#097 M4` turnover (`pq > 4S + 4` pairs
   cannot recur across consecutive shells `T_{z4}(S)` and `T_{z4}(S + 1)`).
2. Exact cross-shell covariance `crossParsevalQ` (`denom = q` strictly) and exact `parsevalE2Q`
   decomposition on disjoint unions `T_0 ∪ T_1` (`Q` general and `qLoBand S`), yielding
   `crossParsevalQ < 0 ↔ parsevalE2Q (T_0 ∪ T_1) Q < parsevalE2Q T_0 Q + parsevalE2Q T_1 Q`.
3. Pure-`ℚ` algebraic negative-covariance triangle-inflation identity (`R11-GUARD-L1`) on
   `weightedEnergyQ` / `weightedCrossQ`, proving strict inflation `s < s₁ + s₂` in exact
   nonnegative rational square form together with a concrete rational witness on `{11, 13, 17}`.
-/

-- ============================================================================
-- SECTION 1: CONSECUTIVE-SHELL `T_2` DISJOINTNESS & `#097 M4` TURNOVER (`R11-POS-L1`)
-- ============================================================================

/-- Combined Oppermann 2-shell carrier `T_2(S) = T_{z4}(S) ∪ T_{z4}(S + 1)` on `(S^2, (S + 2)^2)`. -/
def twoShellCarrier (S : ℕ) : Finset ℕ :=
  fourthRootCarrier S ∪ fourthRootCarrier (S + 1)

/-- Consecutive fourth-root rough carriers `T_{z4}(S)` and `T_{z4}(S + 1)` are disjoint for all `S`. -/
theorem fourthRootCarrier_consecutive_disjoint (S : ℕ) :
    Disjoint (fourthRootCarrier S) (fourthRootCarrier (S + 1)) := by
  refine Finset.disjoint_left.mpr fun n h0 h1 => ?_
  have h0_hi : n ≤ (S + 1) * (S + 1) - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1).2
  have h1_lo : (S + 1) * (S + 1) + 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
  have hsub_le : (S + 1) * (S + 1) - 1 ≤ (S + 1) * (S + 1) := Nat.sub_le _ 1
  linarith

/-- Any subsets `T₀ ⊆ T_{z4}(S)` and `T₁ ⊆ T_{z4}(S + 1)` are disjoint. -/
theorem consecutive_shell_subsets_disjoint {S : ℕ} {T₀ T₁ : Finset ℕ}
    (h₀ : T₀ ⊆ fourthRootCarrier S) (h₁ : T₁ ⊆ fourthRootCarrier (S + 1)) :
    Disjoint T₀ T₁ :=
  Finset.disjoint_left.mpr fun _ hn0 hn1 =>
    Finset.disjoint_left.mp (fourthRootCarrier_consecutive_disjoint S) (h₀ hn0) (h₁ hn1)

/-- Exact 2-shell cardinality additivity: `|T_2(S)| = |T_{z4}(S)| + |T_{z4}(S + 1)|`. -/
theorem twoShellCarrier_card (S : ℕ) :
    (twoShellCarrier S).card = (fourthRootCarrier S).card + (fourthRootCarrier (S + 1)).card :=
  Finset.card_union_of_disjoint (fourthRootCarrier_consecutive_disjoint S)

/-- Every element of `twoShellCarrier S` lies strictly inside `(S^2, (S + 2)^2)`. -/
theorem twoShellCarrier_mem_bounds {S n : ℕ} (hn : n ∈ twoShellCarrier S) :
    S ^ 2 < n ∧ n < (S + 2) ^ 2 := by
  rcases Finset.mem_union.mp hn with h0 | h1
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1
    have hsub_le : (S + 1) * (S + 1) - 1 ≤ (S + 1) * (S + 1) := Nat.sub_le _ 1
    have hsq0 : S ^ 2 = S * S := by ring
    have hsq2 : (S + 2) ^ 2 = (S + 2) * (S + 2) := by ring
    have hlt12 : (S + 1) * (S + 1) < (S + 2) * (S + 2) := by nlinarith
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
    have hsub_lt : (S + 2) * (S + 2) - 1 < (S + 2) * (S + 2) :=
      Nat.sub_lt (by nlinarith) Nat.one_pos
    have hsq0 : S ^ 2 = S * S := by ring
    have hsq2 : (S + 2) ^ 2 = (S + 2) * (S + 2) := by ring
    have hlt01 : S * S < (S + 1) * (S + 1) := by nlinarith
    exact ⟨by linarith, by linarith⟩

/-- **`#097 M4` Consecutive-Shell Turnover (`R11-POS-L1`):**
    No prime pair `(p, q)` with `p ≠ q` and `p * q > 4 * S + 4` can divide both an element
    `a ∈ fourthRootCarrier S` and an element `b ∈ fourthRootCarrier (S + 1)`. -/
theorem twoShellCarrier_m4_no_shared_pq_gt_4S_add_4 {S p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (hgt : 4 * S + 4 < p * q)
    (ha : a ∈ fourthRootCarrier S) (hb : b ∈ fourthRootCarrier (S + 1))
    (hpa : p ∣ a) (hqa : q ∣ a) (hpb : p ∣ b) (hqb : q ∣ b) : False := by
  have ha_b := twoShellCarrier_mem_bounds (Finset.mem_union_left (fourthRootCarrier (S + 1)) ha)
  have hb_b := twoShellCarrier_mem_bounds (Finset.mem_union_right (fourthRootCarrier S) hb)
  have hab : a = b := osp_m4_consecutive_shell_turnover_pq_gt_4S_add_4
    hp hq hne hgt ha_b.1 ha_b.2 hb_b.1 hb_b.2 hpa hqa hpb hqb
  have ha_hi : a ≤ (S + 1) * (S + 1) - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have hb_lo : (S + 1) * (S + 1) + 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
  have hsub_le : (S + 1) * (S + 1) - 1 ≤ (S + 1) * (S + 1) := Nat.sub_le _ 1
  linarith

/-- Any pair `p ≠ q` with `p * q > 4 * S + 4` hits at most `1` element across any `T ⊆ twoShellCarrier S`. -/
theorem twoShellCarrier_pq_gt_4S_add_4_card_le_one {S p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (hgt : 4 * S + 4 < p * q)
    {T : Finset ℕ} (hT : T ⊆ twoShellCarrier S) :
    (T.filter (fun n => p ∣ n ∧ q ∣ n)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨haT, hpa, hqa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbT, hpb, hqb⟩ := Finset.mem_filter.mp hb
  have ha_b := twoShellCarrier_mem_bounds (hT haT)
  have hb_b := twoShellCarrier_mem_bounds (hT hbT)
  exact osp_m4_consecutive_shell_turnover_pq_gt_4S_add_4
    hp hq hne hgt ha_b.1 ha_b.2 hb_b.1 hb_b.2 hpa hqa hpb hqb

-- ============================================================================
-- SECTION 2: EXACT SUB-ADDITIVE `Q_lo` `parsevalE2Q` (`denom = q`) DECOMPOSITION
-- ============================================================================

/-- Cross-carrier bilinear `ℚ`-Parseval covariance (`denom = q` strictly) over prime bank `Q`. -/
def crossParsevalQ (T₀ T₁ Q : Finset ℕ) : ℚ :=
  ∑ q ∈ Q,
    ((channelHitCount T₀ q : ℚ) - (T₀.card : ℚ) / (q : ℚ)) *
    ((channelHitCount T₁ q : ℚ) - (T₁.card : ℚ) / (q : ℚ))

/-- Symmetry of `crossParsevalQ` in its two carrier arguments. -/
theorem crossParsevalQ_comm (T₀ T₁ Q : Finset ℕ) :
    crossParsevalQ T₀ T₁ Q = crossParsevalQ T₁ T₀ Q := by
  unfold crossParsevalQ
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- Disjoint carrier union additivity for `channelHitCount`. -/
theorem channelHitCount_union_of_disjoint {T₀ T₁ : Finset ℕ} (hdisj : Disjoint T₀ T₁) (q : ℕ) :
    channelHitCount (T₀ ∪ T₁) q = channelHitCount T₀ q + channelHitCount T₁ q := by
  unfold channelHitCount
  have hfilt : (T₀ ∪ T₁).filter (fun n => q ∣ n) =
      T₀.filter (fun n => q ∣ n) ∪ T₁.filter (fun n => q ∣ n) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hn, hd⟩ => hn.elim (fun h0 => Or.inl ⟨h0, hd⟩) (fun h1 => Or.inr ⟨h1, hd⟩),
      fun hn => hn.elim (fun ⟨h0, hd⟩ => ⟨Or.inl h0, hd⟩) (fun ⟨h1, hd⟩ => ⟨Or.inr h1, hd⟩)⟩
  have hdisj_f : Disjoint (T₀.filter (fun n => q ∣ n)) (T₁.filter (fun n => q ∣ n)) :=
    Finset.disjoint_left.mpr fun _ h0 h1 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h0).1 (Finset.mem_filter.mp h1).1
  rw [hfilt, Finset.card_union_of_disjoint hdisj_f]

/-- **Exact `parsevalE2Q` (`denom = q`) Disjoint-Union Decomposition:**
    `parsevalE2Q (T₀ ∪ T₁) Q = parsevalE2Q T₀ Q + parsevalE2Q T₁ Q + 2 * crossParsevalQ T₀ T₁ Q`. -/
theorem parsevalE2Q_union_of_disjoint_carriers {T₀ T₁ : Finset ℕ} (hdisj : Disjoint T₀ T₁)
    (Q : Finset ℕ) :
    parsevalE2Q (T₀ ∪ T₁) Q =
      parsevalE2Q T₀ Q + parsevalE2Q T₁ Q + 2 * crossParsevalQ T₀ T₁ Q := by
  unfold parsevalE2Q crossParsevalQ
  have hcard : (T₀ ∪ T₁).card = T₀.card + T₁.card := Finset.card_union_of_disjoint hdisj
  have hterm : ∀ q : ℕ,
      ((channelHitCount (T₀ ∪ T₁) q : ℚ) - ((T₀ ∪ T₁).card : ℚ) / (q : ℚ)) ^ 2 =
        ((channelHitCount T₀ q : ℚ) - (T₀.card : ℚ) / (q : ℚ)) ^ 2 +
        ((channelHitCount T₁ q : ℚ) - (T₁.card : ℚ) / (q : ℚ)) ^ 2 +
        2 * (((channelHitCount T₀ q : ℚ) - (T₀.card : ℚ) / (q : ℚ)) *
             ((channelHitCount T₁ q : ℚ) - (T₁.card : ℚ) / (q : ℚ))) := by
    intro q
    rw [channelHitCount_union_of_disjoint hdisj q, hcard, Nat.cast_add, Nat.cast_add]
    simp only [div_eq_mul_inv]
    ring
  rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- Exact equivalence between negative cross-covariance and strict sub-additivity of `parsevalE2Q`. -/
theorem crossParsevalQ_lt_zero_iff_parsevalE2Q_subadditive {T₀ T₁ : Finset ℕ}
    (hdisj : Disjoint T₀ T₁) (Q : Finset ℕ) :
    crossParsevalQ T₀ T₁ Q < 0 ↔
      parsevalE2Q (T₀ ∪ T₁) Q < parsevalE2Q T₀ Q + parsevalE2Q T₁ Q := by
  rw [parsevalE2Q_union_of_disjoint_carriers hdisj Q]
  constructor <;> intro h <;> linarith

/-- Specialization of `parsevalE2Q` decomposition to `twoShellCarrier S = T_{z4}(S) ∪ T_{z4}(S + 1)`. -/
theorem twoShellCarrier_parsevalE2Q_decomp (S : ℕ) (Q : Finset ℕ) :
    parsevalE2Q (twoShellCarrier S) Q =
      parsevalE2Q (fourthRootCarrier S) Q + parsevalE2Q (fourthRootCarrier (S + 1)) Q +
        2 * crossParsevalQ (fourthRootCarrier S) (fourthRootCarrier (S + 1)) Q :=
  parsevalE2Q_union_of_disjoint_carriers (fourthRootCarrier_consecutive_disjoint S) Q

/-- Specialization of strict sub-additivity equivalence to `twoShellCarrier S` on general `Q`. -/
theorem twoShellCarrier_parsevalE2Q_subadditive_iff (S : ℕ) (Q : Finset ℕ) :
    crossParsevalQ (fourthRootCarrier S) (fourthRootCarrier (S + 1)) Q < 0 ↔
      parsevalE2Q (twoShellCarrier S) Q <
        parsevalE2Q (fourthRootCarrier S) Q + parsevalE2Q (fourthRootCarrier (S + 1)) Q :=
  crossParsevalQ_lt_zero_iff_parsevalE2Q_subadditive (fourthRootCarrier_consecutive_disjoint S) Q

/-- Exact `Q_lo` (`qLoBand S`, `denom = q`) 2-shell `parsevalE2Q` decomposition. -/
theorem twoShellCarrier_qLoBand_parsevalE2Q_decomp (S : ℕ) :
    parsevalE2Q (twoShellCarrier S) (qLoBand S) =
      parsevalE2Q (fourthRootCarrier S) (qLoBand S) +
      parsevalE2Q (fourthRootCarrier (S + 1)) (qLoBand S) +
      2 * crossParsevalQ (fourthRootCarrier S) (fourthRootCarrier (S + 1)) (qLoBand S) :=
  twoShellCarrier_parsevalE2Q_decomp S (qLoBand S)

/-- Exact `Q_lo` (`qLoBand S`, `denom = q`) negative cross-covariance ↔ strict sub-additivity equivalence. -/
theorem twoShellCarrier_qLoBand_parsevalE2Q_subadditive_iff (S : ℕ) :
    crossParsevalQ (fourthRootCarrier S) (fourthRootCarrier (S + 1)) (qLoBand S) < 0 ↔
      parsevalE2Q (twoShellCarrier S) (qLoBand S) <
        parsevalE2Q (fourthRootCarrier S) (qLoBand S) +
        parsevalE2Q (fourthRootCarrier (S + 1)) (qLoBand S) :=
  twoShellCarrier_parsevalE2Q_subadditive_iff S (qLoBand S)

/-- Exact `Q_lo` `parsevalE2Q` decomposition for any consecutive-shell subsets `T₀ ⊆ T_{z4}(S)`, `T₁ ⊆ T_{z4}(S + 1)`. -/
theorem consecutive_shell_subsets_qLoBand_parsevalE2Q_decomp {S : ℕ} {T₀ T₁ : Finset ℕ}
    (h₀ : T₀ ⊆ fourthRootCarrier S) (h₁ : T₁ ⊆ fourthRootCarrier (S + 1)) :
    parsevalE2Q (T₀ ∪ T₁) (qLoBand S) =
      parsevalE2Q T₀ (qLoBand S) + parsevalE2Q T₁ (qLoBand S) +
        2 * crossParsevalQ T₀ T₁ (qLoBand S) :=
  parsevalE2Q_union_of_disjoint_carriers (consecutive_shell_subsets_disjoint h₀ h₁) (qLoBand S)

-- ============================================================================
-- SECTION 3: ALGEBRAIC NEGATIVE-COVARIANCE TRIANGLE-INFLATION (`R11-GUARD-L1`)
-- ============================================================================

/-- `1/q`-weighted `ℚ` residual energy `∑_{q ∈ Q} (h q)^2 / q`. -/
def weightedEnergyQ (Q : Finset ℕ) (h : ℕ → ℚ) : ℚ :=
  ∑ q ∈ Q, (h q) ^ 2 / (q : ℚ)

/-- `1/q`-weighted `ℚ` cross-covariance `∑_{q ∈ Q} (h₁ q * h₂ q) / q`. -/
def weightedCrossQ (Q : Finset ℕ) (h₁ h₂ : ℕ → ℚ) : ℚ :=
  ∑ q ∈ Q, (h₁ q * h₂ q) / (q : ℚ)

/-- Unconditional non-negativity of `weightedEnergyQ` for any `Q : Finset ℕ` and `h : ℕ → ℚ`. -/
theorem weightedEnergyQ_nonneg (Q : Finset ℕ) (h : ℕ → ℚ) : 0 ≤ weightedEnergyQ Q h :=
  Finset.sum_nonneg fun q _ => div_nonneg (sq_nonneg (h q)) (Nat.cast_nonneg q)

/-- Symmetry of `weightedCrossQ`. -/
theorem weightedCrossQ_comm (Q : Finset ℕ) (h₁ h₂ : ℕ → ℚ) :
    weightedCrossQ Q h₁ h₂ = weightedCrossQ Q h₂ h₁ := by
  unfold weightedCrossQ
  exact Finset.sum_congr rfl fun q _ => by rw [mul_comm]

/-- **Exact Bilinear Weighted-Energy Identity (`R11-GUARD-L1`):**
    `∑ (h₁ q + h₂ q)^2 / q = ∑ (h₁ q)^2 / q + ∑ (h₂ q)^2 / q + 2 * ∑ (h₁ q * h₂ q) / q`. -/
theorem weightedEnergyQ_add (Q : Finset ℕ) (h₁ h₂ : ℕ → ℚ) :
    weightedEnergyQ Q (fun q => h₁ q + h₂ q) =
      weightedEnergyQ Q h₁ + weightedEnergyQ Q h₂ + 2 * weightedCrossQ Q h₁ h₂ := by
  unfold weightedEnergyQ weightedCrossQ
  have hterm : ∀ q : ℕ, (h₁ q + h₂ q) ^ 2 / (q : ℚ) =
      (h₁ q) ^ 2 / (q : ℚ) + (h₂ q) ^ 2 / (q : ℚ) + 2 * ((h₁ q * h₂ q) / (q : ℚ)) := by
    intro q; simp only [div_eq_mul_inv]; ring
  rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- Whenever `weightedCrossQ Q h₁ h₂ < 0`, the sum-vector energy is strictly less than `E(h₁) + E(h₂)`. -/
theorem weightedEnergyQ_lt_of_neg_cross {Q : Finset ℕ} {h₁ h₂ : ℕ → ℚ}
    (hneg : weightedCrossQ Q h₁ h₂ < 0) :
    weightedEnergyQ Q (fun q => h₁ q + h₂ q) < weightedEnergyQ Q h₁ + weightedEnergyQ Q h₂ := by
  rw [weightedEnergyQ_add]
  linarith

/-- **`R11-GUARD-L1` Pure-`ℚ` Negative-Covariance Triangle-Inflation Theorem:**
    For any decomposition `h = h₁ + h₂` with `weightedCrossQ Q h₁ h₂ < 0` and any nonnegative
    rational bounds `s, s₁, s₂ ≥ 0` satisfying `s^2 = E(h₁ + h₂)`, `E(h₁) ≤ s₁^2`, `E(h₂) ≤ s₂^2`,
    splitting via the triangle inequality strictly inflates the bound: `s < s₁ + s₂` (and
    `s^2 < s₁^2 + s₂^2 ≤ (s₁ + s₂)^2`). -/
theorem weightedEnergyQ_triangle_inflation_of_neg_cross {Q : Finset ℕ} {h₁ h₂ : ℕ → ℚ}
    (hneg : weightedCrossQ Q h₁ h₂ < 0)
    {s s₁ s₂ : ℚ} (hs : 0 ≤ s) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hsq : s ^ 2 = weightedEnergyQ Q (fun q => h₁ q + h₂ q))
    (hsq₁ : weightedEnergyQ Q h₁ ≤ s₁ ^ 2)
    (hsq₂ : weightedEnergyQ Q h₂ ≤ s₂ ^ 2) :
    weightedEnergyQ Q (fun q => h₁ q + h₂ q) < weightedEnergyQ Q h₁ + weightedEnergyQ Q h₂ ∧
    s ^ 2 < s₁ ^ 2 + s₂ ^ 2 ∧
    s₁ ^ 2 + s₂ ^ 2 ≤ (s₁ + s₂) ^ 2 ∧
    s < s₁ + s₂ := by
  have hdrop := weightedEnergyQ_lt_of_neg_cross hneg
  have hssq : s ^ 2 < s₁ ^ 2 + s₂ ^ 2 := by linarith
  have hsq_le : s₁ ^ 2 + s₂ ^ 2 ≤ (s₁ + s₂) ^ 2 := by nlinarith
  have hlt_sq : s ^ 2 < (s₁ + s₂) ^ 2 := lt_of_lt_of_le hssq hsq_le
  have hlt : s < s₁ + s₂ := by
    by_contra hge
    have hle : s₁ + s₂ ≤ s := not_lt.mp hge
    have hsum_nn : 0 ≤ s₁ + s₂ := add_nonneg hs₁ hs₂
    have hsq_contra : (s₁ + s₂) ^ 2 ≤ s ^ 2 := by nlinarith
    linarith
  exact ⟨hdrop, hssq, hsq_le, hlt⟩

/-- Concrete prime bank `{11, 13, 17}` (the first three primes of `Q_lo(100)`) for the `R11-GUARD-L1` witness. -/
def r11GuardL1WitnessQ : Finset ℕ := {11, 13, 17}

/-- First residual component `h₁` (`k = 1` analogue) for the `R11-GUARD-L1` negative-covariance witness. -/
def r11GuardL1WitnessH1 : ℕ → ℚ
  | 11 => (-11 / 20 : ℚ)
  | 13 => (-13 / 100 : ℚ)
  | 17 => (51 / 100 : ℚ)
  | _  => 0

/-- Second residual component `h₂` (`k ≥ 2` analogue) for the `R11-GUARD-L1` negative-covariance witness. -/
def r11GuardL1WitnessH2 : ℕ → ℚ
  | 11 => (11 / 50 : ℚ)
  | 13 => (39 / 50 : ℚ)
  | 17 => (-17 / 25 : ℚ)
  | _  => 0

private theorem sum_r11GuardL1WitnessQ (f : ℕ → ℚ) :
    ∑ q ∈ r11GuardL1WitnessQ, f q = f 11 + f 13 + f 17 := by
  have h11 : (11 : ℕ) ∉ ({13, 17} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
  have h13 : (13 : ℕ) ∉ ({17} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; norm_num
  unfold r11GuardL1WitnessQ
  rw [Finset.sum_insert h11, Finset.sum_insert h13, Finset.sum_singleton, ← add_assoc]

/-- **Explicit Concrete `ℚ` Witness for `R11-GUARD-L1` (Matching `W2` Sec. A Negative Covariance):**
    On `Q = {11, 13, 17}` (`3` primes in `Q_lo(100)`), `h₁` and `h₂` are non-collinear rational
    vectors with `weightedCrossQ = -49/1250 < 0`, `E(h₁) = (21/100)^2`, `E(h₂) = (28/100)^2`, and
    `E(h₁ + h₂) = (21/100)^2`, yielding `21/100 < 21/100 + 28/100 = 49/100` (`2.33×` inflation). -/
theorem r11_guard_l1_negative_covariance_triangle_inflation_witness :
    (∀ q ∈ r11GuardL1WitnessQ, Nat.Prime q ∧ 11 ≤ q ∧ q ≤ 17) ∧
    weightedCrossQ r11GuardL1WitnessQ r11GuardL1WitnessH1 r11GuardL1WitnessH2 = (-49 / 1250 : ℚ) ∧
    weightedCrossQ r11GuardL1WitnessQ r11GuardL1WitnessH1 r11GuardL1WitnessH2 < 0 ∧
    weightedEnergyQ r11GuardL1WitnessQ r11GuardL1WitnessH1 = (21 / 100 : ℚ) ^ 2 ∧
    weightedEnergyQ r11GuardL1WitnessQ r11GuardL1WitnessH2 = (28 / 100 : ℚ) ^ 2 ∧
    weightedEnergyQ r11GuardL1WitnessQ (fun q => r11GuardL1WitnessH1 q + r11GuardL1WitnessH2 q) =
      (21 / 100 : ℚ) ^ 2 ∧
    weightedEnergyQ r11GuardL1WitnessQ (fun q => r11GuardL1WitnessH1 q + r11GuardL1WitnessH2 q) <
      weightedEnergyQ r11GuardL1WitnessQ r11GuardL1WitnessH1 +
      weightedEnergyQ r11GuardL1WitnessQ r11GuardL1WitnessH2 ∧
    (21 / 100 : ℚ) < (21 / 100 : ℚ) + (28 / 100 : ℚ) := by
  have hQ_pr : ∀ q ∈ r11GuardL1WitnessQ, Nat.Prime q ∧ 11 ≤ q ∧ q ≤ 17 := by
    intro q hq
    simp only [r11GuardL1WitnessQ, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  have h1_11 : r11GuardL1WitnessH1 11 = -11 / 20 := rfl
  have h1_13 : r11GuardL1WitnessH1 13 = -13 / 100 := rfl
  have h1_17 : r11GuardL1WitnessH1 17 = 51 / 100 := rfl
  have h2_11 : r11GuardL1WitnessH2 11 = 11 / 50 := rfl
  have h2_13 : r11GuardL1WitnessH2 13 = 39 / 50 := rfl
  have h2_17 : r11GuardL1WitnessH2 17 = -17 / 25 := rfl
  have hcross_eq : weightedCrossQ r11GuardL1WitnessQ r11GuardL1WitnessH1 r11GuardL1WitnessH2 =
      (-49 / 1250 : ℚ) := by
    unfold weightedCrossQ
    rw [sum_r11GuardL1WitnessQ, h1_11, h1_13, h1_17, h2_11, h2_13, h2_17]
    norm_num
  have hE1 : weightedEnergyQ r11GuardL1WitnessQ r11GuardL1WitnessH1 = (21 / 100 : ℚ) ^ 2 := by
    unfold weightedEnergyQ
    rw [sum_r11GuardL1WitnessQ, h1_11, h1_13, h1_17]
    norm_num
  have hE2 : weightedEnergyQ r11GuardL1WitnessQ r11GuardL1WitnessH2 = (28 / 100 : ℚ) ^ 2 := by
    unfold weightedEnergyQ
    rw [sum_r11GuardL1WitnessQ, h2_11, h2_13, h2_17]
    norm_num
  have hEsum : weightedEnergyQ r11GuardL1WitnessQ
      (fun q => r11GuardL1WitnessH1 q + r11GuardL1WitnessH2 q) = (21 / 100 : ℚ) ^ 2 := by
    unfold weightedEnergyQ
    rw [sum_r11GuardL1WitnessQ]
    dsimp only
    rw [h1_11, h1_13, h1_17, h2_11, h2_13, h2_17]
    norm_num
  have hneg : weightedCrossQ r11GuardL1WitnessQ r11GuardL1WitnessH1 r11GuardL1WitnessH2 < 0 := by
    rw [hcross_eq]; norm_num
  have htri := weightedEnergyQ_triangle_inflation_of_neg_cross hneg
    (s := 21 / 100) (s₁ := 21 / 100) (s₂ := 28 / 100)
    (by norm_num) (by norm_num) (by norm_num) hEsum.symm (le_of_eq hE1) (le_of_eq hE2)
  exact ⟨hQ_pr, hcross_eq, hneg, hE1, hE2, hEsum, htri.1, htri.2.2.2⟩

-- ============================================================================
-- SECTION 4: BUNDLED `L3` CAPSTONE SUMMARY
-- ============================================================================

/-- **Master `L3` Summary (`R11-POS-L1` + `R11-GUARD-L1`):**
    Bundles consecutive-shell `T_2` disjointness & `#097 M4` turnover (`pq > 4S + 4`),
    exact sub-additive `Q_lo` `parsevalE2Q` (`denom = q`) decomposition, and pure-`ℚ`
    negative-covariance triangle inflation with explicit witness. -/
theorem oppermann_twoShell_m4_parseval_and_neg_cov_summary :
    (∀ S : ℕ, Disjoint (fourthRootCarrier S) (fourthRootCarrier (S + 1)) ∧
      (twoShellCarrier S).card = (fourthRootCarrier S).card + (fourthRootCarrier (S + 1)).card) ∧
    (∀ S p q a b : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q → 4 * S + 4 < p * q →
      a ∈ fourthRootCarrier S → b ∈ fourthRootCarrier (S + 1) →
      p ∣ a → q ∣ a → p ∣ b → q ∣ b → False) ∧
    (∀ S : ℕ, parsevalE2Q (twoShellCarrier S) (qLoBand S) =
        parsevalE2Q (fourthRootCarrier S) (qLoBand S) +
        parsevalE2Q (fourthRootCarrier (S + 1)) (qLoBand S) +
        2 * crossParsevalQ (fourthRootCarrier S) (fourthRootCarrier (S + 1)) (qLoBand S) ∧
      (crossParsevalQ (fourthRootCarrier S) (fourthRootCarrier (S + 1)) (qLoBand S) < 0 ↔
        parsevalE2Q (twoShellCarrier S) (qLoBand S) <
          parsevalE2Q (fourthRootCarrier S) (qLoBand S) +
          parsevalE2Q (fourthRootCarrier (S + 1)) (qLoBand S))) ∧
    (∀ (Q : Finset ℕ) (h₁ h₂ : ℕ → ℚ),
      weightedEnergyQ Q (fun q => h₁ q + h₂ q) =
        weightedEnergyQ Q h₁ + weightedEnergyQ Q h₂ + 2 * weightedCrossQ Q h₁ h₂) ∧
    (weightedCrossQ r11GuardL1WitnessQ r11GuardL1WitnessH1 r11GuardL1WitnessH2 < 0 ∧
      weightedEnergyQ r11GuardL1WitnessQ
        (fun q => r11GuardL1WitnessH1 q + r11GuardL1WitnessH2 q) <
      weightedEnergyQ r11GuardL1WitnessQ r11GuardL1WitnessH1 +
      weightedEnergyQ r11GuardL1WitnessQ r11GuardL1WitnessH2) := by
  refine ⟨fun S => ⟨fourthRootCarrier_consecutive_disjoint S, twoShellCarrier_card S⟩,
    fun S p q a b hp hq hne hgt ha hb hpa hqa hpb hqb =>
      twoShellCarrier_m4_no_shared_pq_gt_4S_add_4 hp hq hne hgt ha hb hpa hqa hpb hqb,
    fun S => ⟨twoShellCarrier_qLoBand_parsevalE2Q_decomp S,
      twoShellCarrier_qLoBand_parsevalE2Q_subadditive_iff S⟩,
    weightedEnergyQ_add,
    r11_guard_l1_negative_covariance_triangle_inflation_witness.2.2.1,
    r11_guard_l1_negative_covariance_triangle_inflation_witness.2.2.2.2.2.2.1⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OppermannTwoShellM4AndBilinearCovarianceBridge
