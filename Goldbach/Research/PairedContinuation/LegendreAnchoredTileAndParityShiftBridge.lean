module

public import Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3
public import Operations.OvercomingSelbergParity
public import PrimePulseGenerator.FTDMPrimeSourceGenerator
public import FlickerWaveform.EuclideanAnchorBridge
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreAnchoredTileAndParityShiftBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3
  (fourthRootCarrier sqCutoffPrimeBand shadowS1 shadowEPairs divCount_sqCutoffPrimeBand_le_three
   shadowS1_eq_sum_divCount shadowEPairs_eq_sum_choose2 quadratic_shadow_floor_le_three_mul_primes
   exists_prime_of_pos_quadratic_shadow_floor)
open ExactFlickerTheorem.Operations.OvercomingSelbergParity
  (binaryDivisibilityShadow Symmetric1DSieveTrap GroundedParityBypassCertificate
   osp01_selberg_symmetric_bound_cancels_to_zero osp06_winners_pos_of_parity_bypass)
open ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator
  (UnifiedPrimeCarrier FTDMPrimeSource tdmSquareOnsetFactor tdmEndpointPulse ftdmPrimeSource_r_slot_coprime_of_wave_ge_one)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime primorialUpTo prime_dvd_primorialUpTo_iff)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (primorialAnchor sc_ef07_anchor_prod_eq_stage_and_lighthouses)
open ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection (stageMaxPrime)
open ExactFlickerTheorem.Topologies.CoordinateGridTopology (toGridCoord ofGridCoord ofGridCoord_toGridCoord)

@[expose] public section

/-!
# Anchored `P_n#` Tile Decomposition, Rational Parity-Tolerance Shift & `OSP-01` vs. `OSP-06` Separation
Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean, zero forbidden tokens, `0`-choice proofs):
1. Anchored `P_n#` tile partition of `(S^2, (S+1)^2)` and `isRoughAnchor` / `fourthRootCarrier` conservation.
2. Exact rational `m = -2` parity-tolerance shift above the `1`-barrier and shell prime witness.
3. Constructive `#020` `tdmEndpointPulse` & `OSP-01` vs. `OSP-06` separation with `FTDMPrimeSource`.
-/

-- === SECTION 1: ANCHORED WAVE-0 / WAVE-TAIL `P_n#` TILE DECOMPOSITION ===

/-- Anchor coprimality roughness predicate `Nat.Coprime W x`. -/
def isRoughAnchor (W x : ℕ) : Prop := Nat.Coprime W x

instance instDecidableIsRoughAnchor (W x : ℕ) : Decidable (isRoughAnchor W x) :=
  inferInstanceAs (Decidable (Nat.Coprime W x))

/-- `W`-rough survivor carrier inside the Legendre shell `(S^2, (S+1)^2)`. -/
def anchorRoughShell (S W : ℕ) : Finset ℕ :=
  (Finset.Icc (S * S + 1) (S * S + 2 * S)).filter (isRoughAnchor W)

/-- Full `W`-width tile `j` inside `(S^2, (S+1)^2)`: `[S^2 + 1 + j * W, S^2 + (j + 1) * W]`. -/
def shellFullTile (S W j : ℕ) : Finset ℕ :=
  Finset.Icc (S * S + 1 + j * W) (S * S + (j + 1) * W)

/-- Anchored prefix/tail remainder tile inside `(S^2, (S+1)^2)` after `t = (2 * S) / W` full tiles. -/
def shellRemTile (S W : ℕ) : Finset ℕ :=
  Finset.Icc (S * S + 1 + ((2 * S) / W) * W) (S * S + 2 * S)

/-- Exact shell upper endpoint identity `(S + 1) * (S + 1) - 1 = S * S + 2 * S`. -/
theorem shell_hi_eq (S : ℕ) : (S + 1) * (S + 1) - 1 = S * S + 2 * S := by
  have hsq : (S + 1) * (S + 1) = (S * S + 2 * S) + 1 := by ring
  rw [hsq, Nat.add_sub_cancel]

private theorem fourthRoot_mem_bounds {S n : ℕ} (hS : 1 ≤ S) (hn : n ∈ fourthRootCarrier S) :
    2 ≤ n ∧ S * S < n ∧ n < (S + 1) * (S + 1) := by
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hsub : (S + 1) * (S + 1) - 1 + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  exact ⟨by nlinarith, by linarith, by linarith⟩

/-- Constructive equivalence between `isRoughAnchor W x` and prime-divisor avoidance. -/
theorem isRoughAnchor_iff_forall_prime_not_dvd {W x : ℕ} :
    isRoughAnchor W x ↔ ∀ p : ℕ, Nat.Prime p → p ∣ W → ¬ (p ∣ x) := by
  unfold isRoughAnchor
  refine ⟨fun hcop p hp hpW hpx => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpW hpx), fun hno => ?_⟩
  by_contra hncop
  set g := Nat.gcd W x; have hmf := Nat.minFac_dvd g
  exact hno g.minFac (Nat.minFac_prime hncop)
    (dvd_trans hmf (Nat.gcd_dvd_left W x)) (dvd_trans hmf (Nat.gcd_dvd_right W x))

/-- Exact GridCoord `r_slot` coprimality invariance for `isRoughAnchor W x`. -/
theorem isRoughAnchor_iff_r_slot_coprime {W x : ℕ} (hW : 1 ≤ W) :
    isRoughAnchor W x ↔ Nat.Coprime W (toGridCoord W hW x).r_slot := by
  change isRoughAnchor W x ↔ isRoughAnchor W (x % W)
  simp only [isRoughAnchor_iff_forall_prime_not_dvd]
  have hdm : W * (x / W) + x % W = x := Nat.div_add_mod x W
  exact ⟨fun h p hp hpW hpr => h p hp hpW (by rw [← hdm]; exact dvd_add (dvd_mul_of_dvd_left hpW _) hpr),
    fun h p hp hpW hpx => h p hp hpW ((Nat.dvd_add_right (dvd_mul_of_dvd_left hpW _)).mp (hdm.symm ▸ hpx))⟩

/-- **Constructive `W`-Tile Partition & Cardinality Conservation on `(S^2, (S+1)^2)`:** -/
theorem shell_Icc_tile_partition_and_card {S W : ℕ} (hW : 1 ≤ W) :
    let t := (2 * S) / W; let r := (2 * S) % W
    Finset.Icc (S * S + 1) (S * S + 2 * S) =
      (Finset.range t).biUnion (shellFullTile S W) ∪ shellRemTile S W ∧
    Set.PairwiseDisjoint (Finset.range t : Set ℕ) (shellFullTile S W) ∧
    Disjoint ((Finset.range t).biUnion (shellFullTile S W)) (shellRemTile S W) ∧
    (Finset.Icc (S * S + 1) (S * S + 2 * S)).card = 2 * S ∧
    (∀ j : ℕ, (shellFullTile S W j).card = W) ∧
    (shellRemTile S W).card = r ∧ 2 * S = t * W + r ∧ r < W := by
  dsimp only; set t := (2 * S) / W; set r := (2 * S) % W
  have hdm : W * t + r = 2 * S := Nat.div_add_mod (2 * S) W
  have hpart : Finset.Icc (S * S + 1) (S * S + 2 * S) =
      (Finset.range t).biUnion (shellFullTile S W) ∪ shellRemTile S W := by
    ext x; simp only [shellFullTile, shellRemTile, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hx_lo, hx_hi⟩
      by_cases htail : S * S + 1 + t * W ≤ x
      · exact Or.inr ⟨htail, hx_hi⟩
      · have hx_lt_tail : x < S * S + 1 + t * W := Nat.lt_of_not_ge htail
        set k := x - (S * S + 1); have hxk : S * S + 1 + k = x := Nat.add_sub_of_le hx_lo
        have hk_lt_tW : k < t * W := by linarith
        set j := k / W; have hj_mul : j * W ≤ k := Nat.div_mul_le_self k W
        have hj_lt : j < t := by by_contra hge; have := Nat.mul_le_mul_right W (Nat.le_of_not_gt hge); linarith
        have hk_div : j * W + k % W = k := by rw [mul_comm]; exact Nat.div_add_mod k W
        have hk_mod := Nat.mod_lt k hW
        have hj_next : (j + 1) * W = j * W + W := by ring
        exact Or.inl ⟨j, hj_lt, by linarith, by linarith⟩
    · rintro (⟨j, hj, hx1, hx2⟩ | ⟨hx1, hx2⟩)
      · have hjt : j + 1 ≤ t := hj; have hjw := Nat.mul_le_mul_right W hjt
        have htW : t * W ≤ 2 * S := Nat.le.intro (by rw [mul_comm]; exact hdm)
        exact ⟨by linarith [Nat.zero_le (j * W)], by linarith⟩
      · exact ⟨by linarith [Nat.zero_le (2 * S / W * W)], hx2⟩
  have hdisj_full : Set.PairwiseDisjoint (Finset.range t : Set ℕ) (shellFullTile S W) := fun j₁ _ j₂ _ hne => by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hx1; obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hx2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (j₁ + 1) * W ≤ j₂ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hlt); linarith
    · have hle : (j₂ + 1) * W ≤ j₁ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hlt); linarith
  have hdisj_rem : Disjoint ((Finset.range t).biUnion (shellFullTile S W)) (shellRemTile S W) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨j, hj, hx_tile⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨_, h1b⟩ := Finset.mem_Icc.mp hx_tile; obtain ⟨h2a, _⟩ := Finset.mem_Icc.mp hx2
    have hle : (j + 1) * W ≤ t * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    change S * S + 1 + t * W ≤ x at h2a; linarith
  refine ⟨hpart, hdisj_full, hdisj_rem, ?_, fun j => ?_, ?_, by linarith, Nat.mod_lt (2 * S) hW⟩
  · rw [Nat.card_Icc, show S * S + 2 * S + 1 = (S * S + 1) + 2 * S by ring, Nat.add_sub_cancel_left]
  · rw [shellFullTile, Nat.card_Icc, show S * S + (j + 1) * W + 1 = (S * S + 1 + j * W) + W by ring, Nat.add_sub_cancel_left]
  · rw [shellRemTile, Nat.card_Icc, show S * S + 2 * S + 1 = (S * S + 1 + t * W) + r by linarith, Nat.add_sub_cancel_left]

/-- **Exact Subset Tile Partition & Survivor Count Conservation:** -/
theorem shell_subset_tile_partition_and_count {S W : ℕ} (hW : 1 ≤ W)
    {T : Finset ℕ} (hT : T ⊆ Finset.Icc (S * S + 1) (S * S + 2 * S)) :
    let t := (2 * S) / W
    T = (Finset.range t).biUnion (fun j => T ∩ shellFullTile S W j) ∪ (T ∩ shellRemTile S W) ∧
    Set.PairwiseDisjoint (Finset.range t : Set ℕ) (fun j => T ∩ shellFullTile S W j) ∧
    Disjoint ((Finset.range t).biUnion (fun j => T ∩ shellFullTile S W j)) (T ∩ shellRemTile S W) ∧
    T.card = (∑ j ∈ Finset.range t, (T ∩ shellFullTile S W j).card) + (T ∩ shellRemTile S W).card := by
  dsimp only; set t := (2 * S) / W
  obtain ⟨hpart, hdisj_full, hdisj_rem, _⟩ := shell_Icc_tile_partition_and_card (S := S) hW
  have hT_eq : T = (Finset.range t).biUnion (fun j => T ∩ shellFullTile S W j) ∪ (T ∩ shellRemTile S W) := by
    ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_range]
    refine ⟨fun hxT => ?_, fun h => h.elim (fun ⟨_, _, hxT, _⟩ => hxT) (fun ⟨hxT, _⟩ => hxT)⟩
    rcases Finset.mem_union.mp (hpart ▸ hT hxT) with hx_bi | hx_rem
    · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx_bi; exact Or.inl ⟨j, Finset.mem_range.mp hj, hxT, hxj⟩
    · exact Or.inr ⟨hxT, hx_rem⟩
  have hdisj_Tf : Set.PairwiseDisjoint (Finset.range t : Set ℕ) (fun j => T ∩ shellFullTile S W j) :=
    fun j₁ hj₁ j₂ hj₂ hne => (hdisj_full hj₁ hj₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hdisj_Tr : Disjoint ((Finset.range t).biUnion (fun j => T ∩ shellFullTile S W j)) (T ∩ shellRemTile S W) :=
    hdisj_rem.mono (fun _ hx => let ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
      Finset.mem_biUnion.mpr ⟨j, hj, (Finset.mem_inter.mp hxj).2⟩) Finset.inter_subset_right
  exact ⟨hT_eq, hdisj_Tf, hdisj_Tr, by conv_lhs => rw [hT_eq]; rw [Finset.card_union_of_disjoint hdisj_Tr, Finset.card_biUnion hdisj_Tf]⟩

/-- **Anchored `P_n#` Tile Survivor Conservation & Fourth-Root Roughness Transfer:** -/
theorem primorial_anchored_tile_survivor_conservation (S n : ℕ) :
    let W := primorialAnchor.prod n; let t := (2 * S) / W
    1 ≤ W ∧
    (anchorRoughShell S W).card =
      (∑ j ∈ Finset.range t, (anchorRoughShell S W ∩ shellFullTile S W j).card) +
        (anchorRoughShell S W ∩ shellRemTile S W).card ∧
    (fourthRootCarrier S).card =
      (∑ j ∈ Finset.range t, (fourthRootCarrier S ∩ shellFullTile S W j).card) +
        (fourthRootCarrier S ∩ shellRemTile S W).card ∧
    ((∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ Nat.sqrt S) → fourthRootCarrier S ⊆ anchorRoughShell S W) ∧
    ((n = 0 ∨ (1 ≤ n ∧ stageMaxPrime n ≤ Nat.sqrt S)) → fourthRootCarrier S ⊆ anchorRoughShell S W) ∧
    (((∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ Nat.sqrt S) ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ Nat.sqrt S → p ∣ W)) → fourthRootCarrier S = anchorRoughShell S W) := by
  dsimp only; set W := primorialAnchor.prod n; have hW := primorialAnchor.prod_pos n
  have h4_sub : fourthRootCarrier S ⊆ Finset.Icc (S * S + 1) (S * S + 2 * S) := fun x hx => by
    have hx_icc := (Finset.mem_filter.mp hx).1; rwa [shell_hi_eq S] at hx_icc
  have h_sub : (∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ Nat.sqrt S) → fourthRootCarrier S ⊆ anchorRoughShell S W := by
    intro hcov x hx; obtain ⟨hx_icc, hx_rough⟩ := Finset.mem_filter.mp hx; rw [shell_hi_eq S] at hx_icc
    exact Finset.mem_filter.mpr ⟨hx_icc, isRoughAnchor_iff_forall_prime_not_dvd.mpr fun p hp hpW => hx_rough p hp (hcov p hp hpW)⟩
  have h_prim : (n = 0 ∨ (1 ≤ n ∧ stageMaxPrime n ≤ Nat.sqrt S)) →
      fourthRootCarrier S ⊆ anchorRoughShell S W := fun hcase => h_sub fun p hp hpW => by
    rcases hcase with hn0 | ⟨hn1, hle⟩
    · have hW1 : W = 1 := by dsimp only [W]; rw [hn0]; rfl
      rw [hW1] at hpW; exact False.elim (hp.not_dvd_one hpW)
    · have hW_eq : W = primorialUpTo (stageMaxPrime n) := ((sc_ef07_anchor_prod_eq_stage_and_lighthouses n).2.2.2 hn1).1
      rw [hW_eq, prime_dvd_primorialUpTo_iff hp] at hpW; exact hpW.trans hle
  have h_eq : ((∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ Nat.sqrt S) ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ Nat.sqrt S → p ∣ W)) → fourthRootCarrier S = anchorRoughShell S W := by
    rintro ⟨hcov1, hcov2⟩; refine Finset.Subset.antisymm (h_sub hcov1) fun x hx => ?_
    obtain ⟨hx_icc, hx_anc⟩ := Finset.mem_filter.mp hx; rw [← shell_hi_eq S] at hx_icc
    exact Finset.mem_filter.mpr ⟨hx_icc, fun p hp hps => isRoughAnchor_iff_forall_prime_not_dvd.mp hx_anc p hp (hcov2 p hp hps)⟩
  exact ⟨hW, (shell_subset_tile_partition_and_count hW (Finset.filter_subset _ _)).2.2.2,
    (shell_subset_tile_partition_and_count hW h4_sub).2.2.2, h_sub, h_prim, h_eq⟩

-- === SECTION 2: EXACT RATIONAL PARITY-TOLERANCE SHIFT (`m = -2`) ===

/-- **Exact Rational Parity-Tolerance Shift (`m = -2`):** -/
theorem rational_parity_tolerance_shift_iff
    {T_card S₁ E_pairs : ℕ} (hT : 0 < T_card) (hE : 0 < E_pairs) :
    ((S₁ : ℚ) / (T_card : ℚ) < 1 + (2 / 3 : ℚ) * ((E_pairs : ℚ) / (T_card : ℚ)) ↔
      0 < 3 * (T_card : ℤ) - 3 * (S₁ : ℤ) + 2 * (E_pairs : ℤ)) ∧
    (1 : ℚ) < 1 + (2 / 3 : ℚ) * ((E_pairs : ℚ) / (T_card : ℚ)) := by
  have hTq : (0 : ℚ) < (T_card : ℚ) := Nat.cast_pos.mpr hT
  have hEq : (0 : ℚ) < (E_pairs : ℚ) := Nat.cast_pos.mpr hE
  have h3T : (0 : ℚ) < 3 * (T_card : ℚ) := by linarith
  have hscale : (1 + (2 / 3 : ℚ) * ((E_pairs : ℚ) / (T_card : ℚ)) - (S₁ : ℚ) / (T_card : ℚ)) *
      (3 * (T_card : ℚ)) = ((3 * (T_card : ℤ) - 3 * (S₁ : ℤ) + 2 * (E_pairs : ℤ) : ℤ) : ℚ) := by
    have hcast : ((3 * (T_card : ℤ) - 3 * (S₁ : ℤ) + 2 * (E_pairs : ℤ) : ℤ) : ℚ) =
        3 * (T_card : ℚ) - 3 * (S₁ : ℚ) + 2 * (E_pairs : ℚ) := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]; norm_num
    rw [hcast]
    calc (1 + (2 / 3 : ℚ) * ((E_pairs : ℚ) / (T_card : ℚ)) - (S₁ : ℚ) / (T_card : ℚ)) * (3 * (T_card : ℚ))
        = 3 * (T_card : ℚ) - 3 * (((S₁ : ℚ) / (T_card : ℚ)) * (T_card : ℚ)) +
          ((2 / 3 : ℚ) * 3) * (((E_pairs : ℚ) / (T_card : ℚ)) * (T_card : ℚ)) := by ring
      _ = 3 * (T_card : ℚ) - 3 * (S₁ : ℚ) + 2 * (E_pairs : ℚ) := by
          rw [div_mul_cancel₀ _ hTq.ne', div_mul_cancel₀ _ hTq.ne']; norm_num
  refine ⟨⟨fun hlt => by
      have hposQ : (0 : ℚ) < (((3 * (T_card : ℤ) - 3 * (S₁ : ℤ) + 2 * (E_pairs : ℤ) : ℤ) : ℚ)) := by
        rw [← hscale]; exact mul_pos (sub_pos.mpr hlt) h3T
      exact Int.cast_pos.mp hposQ,
    fun hposZ => ?_⟩, by have := mul_pos (by norm_num : (0 : ℚ) < 2 / 3) (div_pos hEq hTq); linarith⟩
  have hposQ : (0 : ℚ) < (1 + (2 / 3 : ℚ) * ((E_pairs : ℚ) / (T_card : ℚ)) -
      (S₁ : ℚ) / (T_card : ℚ)) * (3 * (T_card : ℚ)) := by rw [hscale]; exact_mod_cast hposZ
  by_contra hle; have hnp := mul_nonpos_of_nonpos_of_nonneg (show 1 + (2 / 3 : ℚ) * ((E_pairs : ℚ) / (T_card : ℚ)) -
    (S₁ : ℚ) / (T_card : ℚ) ≤ 0 by linarith) h3T.le; linarith

/-- **Prime Existence From `m = -2` Rational Parity-Tolerance Shift:** -/
theorem prime_in_shell_of_rational_parity_shift {S : ℕ} (hS : 1 ≤ S)
    {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) (hTpos : 0 < T.card)
    (hEpos : 0 < shadowEPairs T (sqCutoffPrimeBand S))
    (hTol : (shadowS1 T (sqCutoffPrimeBand S) : ℚ) / (T.card : ℚ) <
      1 + (2 / 3 : ℚ) * ((shadowEPairs T (sqCutoffPrimeBand S) : ℚ) / (T.card : ℚ))) :
    (1 : ℚ) < 1 + (2 / 3 : ℚ) * ((shadowEPairs T (sqCutoffPrimeBand S) : ℚ) / (T.card : ℚ)) ∧
    0 < (T.filter Nat.Prime).card ∧ ∃ p ∈ T, Nat.Prime p ∧ S * S < p ∧ p < (S + 1) * (S + 1) := by
  have hshift := rational_parity_tolerance_shift_iff (S₁ := shadowS1 T (sqCutoffPrimeBand S)) hTpos hEpos
  have hZ := hshift.1.mp hTol
  have hFloor : 0 < 3 * ((T.card : ℤ) - (shadowS1 T (sqCutoffPrimeBand S) : ℤ)) +
      2 * (shadowEPairs T (sqCutoffPrimeBand S) : ℤ) := by linarith
  have hle := quadratic_shadow_floor_le_three_mul_primes hS hT
  have hcard_pos : 0 < (T.filter Nat.Prime).card := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, mul_zero] at hle; linarith
  obtain ⟨p, hpT, hp_pr⟩ := exists_prime_of_pos_quadratic_shadow_floor hS hT hFloor
  obtain ⟨_, hlo, hhi⟩ := fourthRoot_mem_bounds hS (hT hpT)
  exact ⟨hshift.2, hcard_pos, p, hpT, hp_pr, hlo, hhi⟩

-- === SECTION 3: CONSTRUCTIVE `tdmEndpointPulse` & `OSP-01` vs. `OSP-06` SEPARATION ===

/-- **Constructive `#020` `tdmEndpointPulse` Indicator Equivalence (`0` choice):** -/
theorem tdmEndpointPulse_eq_primeIndicator_constructive {cut n : ℕ}
    (hn2 : 2 ≤ n) (h_sq : n < (cut + 1) * (cut + 1)) :
    tdmEndpointPulse cut n = (if Nat.Prime n then 1 else 0) := by
  unfold tdmEndpointPulse
  by_cases hn_prime : Nat.Prime n
  · simp only [hn_prime, ↓reduceIte]; refine Finset.prod_eq_one fun q hq => ?_
    obtain ⟨_, hq_prime⟩ := mem_derivedGeneratorFinset_iff_prime.mp hq; unfold tdmSquareOnsetFactor
    have hnot : ¬ (q * q ≤ n ∧ n % q = 0) := by
      rintro ⟨hq_sq, hmod0⟩
      rcases hn_prime.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod0) with rfl | rfl
      · exact hq_prime.ne_one rfl
      · have h2q : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq_prime.two_le; have hq1 := hq_prime.pos; linarith
    simp only [hnot, ↓reduceIte]
  · simp only [hn_prime, ↓reduceIte]
    have hsq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hn_prime
    have hr_lt : n.minFac < cut + 1 := by
      by_contra hge; have hsq_ge := Nat.mul_le_mul (Nat.le_of_not_gt hge) (Nat.le_of_not_gt hge); linarith
    refine Finset.prod_eq_zero
      (mem_derivedGeneratorFinset_iff_prime.mpr ⟨Nat.lt_succ_iff.mp hr_lt, Nat.minFac_prime (by linarith)⟩) ?_
    have hdiv : n.minFac * n.minFac ≤ n ∧ n % n.minFac = 0 := ⟨hsq, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)⟩
    unfold tdmSquareOnsetFactor; rw [ite_eq_left_iff.mpr fun h => absurd hdiv h]

/-- Constructive `UnifiedPrimeCarrier` membership equivalence for `tdmEndpointPulse cut n = 1`. -/
theorem tdmEndpointPulse_eq_one_iff_unifiedPrime {cut n : ℕ}
    (hn2 : 2 ≤ n) (h_sq : n < (cut + 1) * (cut + 1)) :
    tdmEndpointPulse cut n = 1 ↔ n ∈ UnifiedPrimeCarrier := by
  rw [tdmEndpointPulse_eq_primeIndicator_constructive hn2 h_sq]
  by_cases hp : Nat.Prime n <;> simp [UnifiedPrimeCarrier, hp]

/-- Constructive `#020` `FTDMPrimeSource` record builder at any anchor `A ≥ 1`. -/
def mkFTDMPrimeSource (A : ℕ) (hA : 1 ≤ A) (p : ℕ) (hp : Nat.Prime p) : FTDMPrimeSource A :=
  { p := p, coord := toGridCoord A hA p, h_grid := ofGridCoord_toGridCoord hA p, h_prime := hp }

private theorem filter_tdmEndpointPulse_eq_filter_prime {S : ℕ} (hS : 1 ≤ S)
    {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) :
    T.filter (fun n => tdmEndpointPulse S n = 1) = T.filter Nat.Prime := by
  ext n; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hnT, h1⟩ => let ⟨hn2, _, hsq⟩ := fourthRoot_mem_bounds hS (hT hnT)
      ⟨hnT, (tdmEndpointPulse_eq_one_iff_unifiedPrime hn2 hsq).mp h1⟩,
    fun ⟨hnT, hp⟩ => let ⟨hn2, _, hsq⟩ := fourthRoot_mem_bounds hS (hT hnT)
      ⟨hnT, (tdmEndpointPulse_eq_one_iff_unifiedPrime hn2 hsq).mpr hp⟩⟩

theorem filter_tdmEndpointPulse_disj_union (S : ℕ) (T : Finset ℕ) :
    Disjoint (T.filter (fun n => tdmEndpointPulse S n = 1))
      (T.filter (fun n => tdmEndpointPulse S n ≠ 1)) ∧
    T.filter (fun n => tdmEndpointPulse S n = 1) ∪
      T.filter (fun n => tdmEndpointPulse S n ≠ 1) = T := by
  refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1, ?_⟩
  ext n; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h => h.elim (fun ⟨hn, _⟩ => hn) (fun ⟨hn, _⟩ => hn),
    fun hn => by by_cases h1 : tdmEndpointPulse S n = 1 <;> [exact Or.inl ⟨hn, h1⟩; exact Or.inr ⟨hn, h1⟩]⟩

private theorem pointwise_two_choose2_le_three {k : ℕ} (hk : k ≤ 3) :
    2 * ((k * (k - 1)) / 2) ≤ 3 * k := by
  rcases k with _ | _ | _ | _ | k' <;> [norm_num; norm_num; norm_num; norm_num; (exfalso; linarith)]

/-- For any `T ⊆ fourthRootCarrier S` (`1 ≤ S`), `2 * E_pairs(T) ≤ 3 * S₁(T)` unconditionally. -/
theorem two_mul_shadowEPairs_le_three_mul_shadowS1 {S : ℕ} (hS : 1 ≤ S)
    {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) :
    2 * shadowEPairs T (sqCutoffPrimeBand S) ≤ 3 * shadowS1 T (sqCutoffPrimeBand S) := by
  rw [shadowEPairs_eq_sum_choose2, shadowS1_eq_sum_divCount, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn => pointwise_two_choose2_le_three (divCount_sqCutoffPrimeBand_le_three hS (hT hn))

/-- Constructive `OSP-06` `GroundedParityBypassCertificate` on `T ⊆ fourthRootCarrier S`
    partitioned by `#020` `tdmEndpointPulse S`. -/
def buildGroundedParityBypassCert_on_fourthRootCarrier
    {S : ℕ} (_hS : 1 ≤ S) {T : Finset ℕ} (_hT : T ⊆ fourthRootCarrier S) (C_asym : ℕ)
    (h_dom : (T.filter (fun n => tdmEndpointPulse S n ≠ 1)).card ≤ C_asym)
    (h_margin : C_asym < T.card + 0) : GroundedParityBypassCertificate :=
  let du := filter_tdmEndpointPulse_disj_union S T
  { mechanism := .M3_FTDMPrimeEXPolarityDeconstruct, A_supply := T.card, C_credit := 0
    O_actual := (T.filter (fun n => tdmEndpointPulse S n ≠ 1)).card, C_asym := C_asym
    N_winners := (T.filter (fun n => tdmEndpointPulse S n = 1)).card
    h_conservation := by rw [add_zero, ← Finset.card_union_of_disjoint du.1, du.2]
    h_asym_dom := h_dom, h_strict_margin := h_margin, supplySet := T
    winnerSet := T.filter (fun n => tdmEndpointPulse S n = 1)
    obstructedSet := T.filter (fun n => tdmEndpointPulse S n ≠ 1)
    h_disj_wo := du.1, h_sub_w := Finset.filter_subset _ T
    h_card_sup := rfl, h_card_win := rfl, h_card_obs := rfl }

/-- Constructive winner witness & `FTDMPrimeSource` extraction from `buildGroundedParityBypassCert_on_fourthRootCarrier`. -/
theorem groundedParityBypassCert_witness_and_ftdmSource
    {S W : ℕ} (hS : 1 ≤ S) (hW : 1 ≤ W)
    {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) (C_asym : ℕ)
    (h_dom : (T.filter (fun n => tdmEndpointPulse S n ≠ 1)).card ≤ C_asym)
    (h_margin : C_asym < T.card + 0) :
    let cert := buildGroundedParityBypassCert_on_fourthRootCarrier hS hT C_asym h_dom h_margin
    cert.winnerSet = T.filter Nat.Prime ∧ 1 ≤ cert.N_winners ∧ cert.winnerSet.Nonempty ∧
    ∃ src : FTDMPrimeSource W, src.p ∈ cert.winnerSet ∧ src.p ∈ UnifiedPrimeCarrier ∧
      S * S < src.p ∧ src.p < (S + 1) * (S + 1) ∧
      ofGridCoord src.coord = src.p ∧ (W < src.p → Nat.Coprime src.coord.r_slot W) := by
  dsimp only; set cert := buildGroundedParityBypassCert_on_fourthRootCarrier hS hT C_asym h_dom h_margin
  have hwin_eq := filter_tdmEndpointPulse_eq_filter_prime hS hT
  have hcw : cert.winnerSet = T.filter (fun n => tdmEndpointPulse S n = 1) := rfl
  have hpos := osp06_winners_pos_of_parity_bypass cert.toParityBypassCertificate
  have hne : cert.winnerSet.Nonempty := Finset.card_pos.mp (by simpa [← cert.h_card_win] using hpos)
  set p := cert.winnerSet.min' hne; have hp_mem := Finset.min'_mem cert.winnerSet hne
  have hp_mem' : p ∈ T.filter (fun n => tdmEndpointPulse S n = 1) := hcw ▸ hp_mem
  have hp_filt : p ∈ T.filter Nat.Prime := hwin_eq ▸ hp_mem'
  have hp_pr := (Finset.mem_filter.mp hp_filt).2
  obtain ⟨_, hp_lo, hp_hi⟩ := fourthRoot_mem_bounds hS (hT (Finset.mem_filter.mp hp_filt).1)
  let src := mkFTDMPrimeSource W hW p hp_pr
  refine ⟨hcw.trans hwin_eq, hpos, hne, src, hp_mem, hp_pr, hp_lo, hp_hi, src.h_grid, fun hWp => ?_⟩
  exact ftdmPrimeSource_r_slot_coprime_of_wave_ge_one src (Nat.div_pos (le_of_lt hWp) hW) (ne_of_gt hWp)

/-- Constructive `OSP-06` `C_asym` upper bound from `quadratic_shadow_floor_le_three_mul_primes`
    and `m = -2` rational parity-tolerance shift. -/
theorem quadratic_floor_asym_dom_and_margin {S : ℕ} (hS : 1 ≤ S)
    {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) (hTpos : 0 < T.card)
    (hEpos : 0 < shadowEPairs T (sqCutoffPrimeBand S))
    (hTol : (shadowS1 T (sqCutoffPrimeBand S) : ℚ) / (T.card : ℚ) <
      1 + (2 / 3 : ℚ) * ((shadowEPairs T (sqCutoffPrimeBand S) : ℚ) / (T.card : ℚ))) :
    let S₁ := shadowS1 T (sqCutoffPrimeBand S); let E_pairs := shadowEPairs T (sqCutoffPrimeBand S)
    let C_asym := (3 * S₁ - 2 * E_pairs) / 3
    (T.filter (fun n => tdmEndpointPulse S n ≠ 1)).card ≤ C_asym ∧ C_asym < T.card + 0 := by
  dsimp only; set S₁ := shadowS1 T (sqCutoffPrimeBand S); set E_pairs := shadowEPairs T (sqCutoffPrimeBand S)
  have h2E : 2 * E_pairs ≤ 3 * S₁ := two_mul_shadowEPairs_le_three_mul_shadowS1 hS hT
  have hcast : ((3 * S₁ - 2 * E_pairs : ℕ) : ℤ) = 3 * (S₁ : ℤ) - 2 * (E_pairs : ℤ) := by
    rw [Int.ofNat_sub h2E, Nat.cast_mul, Nat.cast_mul]; norm_num
  have hdu := filter_tdmEndpointPulse_disj_union S T
  have hpart : (T.filter Nat.Prime).card + (T.filter (fun n => tdmEndpointPulse S n ≠ 1)).card = T.card := by
    rw [← filter_tdmEndpointPulse_eq_filter_prime hS hT, ← Finset.card_union_of_disjoint hdu.1, hdu.2]
  have hfloor := quadratic_shadow_floor_le_three_mul_primes hS hT
  have hpartZ : ((T.filter Nat.Prime).card : ℤ) +
      ((T.filter (fun n => tdmEndpointPulse S n ≠ 1)).card : ℤ) = (T.card : ℤ) := by exact_mod_cast hpart
  have h3O : 3 * (T.filter (fun n => tdmEndpointPulse S n ≠ 1)).card ≤ 3 * S₁ - 2 * E_pairs :=
    Int.ofNat_le.mp (by rw [Nat.cast_mul, show ((3 : ℕ) : ℤ) = 3 by norm_num, hcast]; linarith)
  have hdm := Nat.div_add_mod (3 * S₁ - 2 * E_pairs) 3
  have hmod := Nat.mod_lt (3 * S₁ - 2 * E_pairs) (by norm_num : 0 < 3)
  have hZpos := (rational_parity_tolerance_shift_iff hTpos hEpos).1.mp hTol
  have hlt3T : 3 * S₁ - 2 * E_pairs < 3 * T.card := Int.ofNat_lt.mp (by
    rw [hcast, Nat.cast_mul, show ((3 : ℕ) : ℤ) = 3 by norm_num]; linarith)
  refine ⟨by by_contra hgt; have := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); linarith, ?_⟩
  by_contra hge
  have hleT : T.card ≤ (3 * S₁ - 2 * E_pairs) / 3 := Nat.le_of_not_lt (by simpa using hge)
  have h3T : 3 * T.card ≤ 3 * ((3 * S₁ - 2 * E_pairs) / 3) := Nat.mul_le_mul_left 3 hleT
  linarith [Nat.zero_le ((3 * S₁ - 2 * E_pairs) % 3)]

/-- **Formal Separation of `#097` `OSP-01` vs. `#097` `OSP-06` on `#020` `FTDMPrimeSource` / `tdmEndpointPulse`:** -/
theorem osp01_vs_osp06_separation_on_fourthRootCarrier
    (T_trap : Symmetric1DSieveTrap) {z p₁ q₁ q₂ n : ℕ}
    (hp₁ : Nat.Prime p₁) (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (hzp : z < p₁) (hzq : z < q₁) (hq_le : q₁ ≤ q₂)
    {S W : ℕ} (hS : 1 ≤ S) (hW : 1 ≤ W) {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) (C_asym : ℕ)
    (h_dom : (T.filter (fun x => tdmEndpointPulse S x ≠ 1)).card ≤ C_asym) (h_margin : C_asym < T.card + 0) :
    (T_trap.A_supply - T_trap.T_sym_cap = 0 ∧
      binaryDivisibilityShadow z p₁ = ∅ ∧ binaryDivisibilityShadow z (q₁ * q₂) = ∅) ∧
    (∃ cert : GroundedParityBypassCertificate, cert.supplySet = T ∧ cert.winnerSet = T.filter Nat.Prime ∧
      1 ≤ cert.N_winners ∧ ∃ src : FTDMPrimeSource W, src.p ∈ cert.winnerSet ∧
      src.p ∈ UnifiedPrimeCarrier ∧ ofGridCoord src.coord = src.p) := by
  have hosp1 := osp01_selberg_symmetric_bound_cancels_to_zero (n := n) T_trap hp₁ hq₁ hq₂ hzp hzq hq_le
  have hwit := groundedParityBypassCert_witness_and_ftdmSource hS hW hT C_asym h_dom h_margin
  obtain ⟨src, hpm, hpu, _, _, hgrid, _⟩ := hwit.2.2.2
  exact ⟨⟨hosp1.1, hosp1.2.1, hosp1.2.2.1⟩,
    ⟨buildGroundedParityBypassCert_on_fourthRootCarrier hS hT C_asym h_dom h_margin,
     rfl, hwit.1, hwit.2.1, src, hpm, hpu, hgrid⟩⟩

-- === SECTION 4: MASTER SUMMARY ===

/-- **Master Summary (`LegendreAnchoredTileAndParityShiftBridge`):** -/
theorem legendre_anchored_tile_and_parity_shift_summary :
    (∀ S n : ℕ, let W := primorialAnchor.prod n
      1 ≤ W ∧
      (anchorRoughShell S W).card =
        (∑ j ∈ Finset.range ((2 * S) / W), (anchorRoughShell S W ∩ shellFullTile S W j).card) +
          (anchorRoughShell S W ∩ shellRemTile S W).card ∧
      (fourthRootCarrier S).card =
        (∑ j ∈ Finset.range ((2 * S) / W), (fourthRootCarrier S ∩ shellFullTile S W j).card) +
          (fourthRootCarrier S ∩ shellRemTile S W).card) ∧
    (∀ {T_card S₁ E_pairs : ℕ}, 0 < T_card → 0 < E_pairs →
      ((S₁ : ℚ) / (T_card : ℚ) < 1 + (2 / 3 : ℚ) * ((E_pairs : ℚ) / (T_card : ℚ)) ↔
        0 < 3 * (T_card : ℤ) - 3 * (S₁ : ℤ) + 2 * (E_pairs : ℤ)) ∧
      (1 : ℚ) < 1 + (2 / 3 : ℚ) * ((E_pairs : ℚ) / (T_card : ℚ))) ∧
    (∀ {S : ℕ}, 1 ≤ S → ∀ {T : Finset ℕ}, T ⊆ fourthRootCarrier S →
      0 < T.card → 0 < shadowEPairs T (sqCutoffPrimeBand S) →
      (shadowS1 T (sqCutoffPrimeBand S) : ℚ) / (T.card : ℚ) <
        1 + (2 / 3 : ℚ) * ((shadowEPairs T (sqCutoffPrimeBand S) : ℚ) / (T.card : ℚ)) →
      ∃ p ∈ T, Nat.Prime p ∧ S * S < p ∧ p < (S + 1) * (S + 1)) ∧
    (∀ (T_trap : Symmetric1DSieveTrap) {z p₁ q₁ q₂ : ℕ},
      Nat.Prime p₁ → Nat.Prime q₁ → Nat.Prime q₂ → z < p₁ → z < q₁ → q₁ ≤ q₂ →
      ∀ {S W : ℕ}, 1 ≤ S → 1 ≤ W → ∀ {T : Finset ℕ}, T ⊆ fourthRootCarrier S → ∀ C_asym : ℕ,
      (T.filter (fun x => tdmEndpointPulse S x ≠ 1)).card ≤ C_asym → C_asym < T.card + 0 →
      (T_trap.A_supply - T_trap.T_sym_cap = 0 ∧
        binaryDivisibilityShadow z p₁ = ∅ ∧ binaryDivisibilityShadow z (q₁ * q₂) = ∅) ∧
      (∃ cert : GroundedParityBypassCertificate,
        cert.winnerSet = T.filter Nat.Prime ∧ 1 ≤ cert.N_winners ∧
        ∃ src : FTDMPrimeSource W, src.p ∈ cert.winnerSet ∧ src.p ∈ UnifiedPrimeCarrier)) := by
  refine ⟨fun S n => let h := primorial_anchored_tile_survivor_conservation S n; ⟨h.1, h.2.1, h.2.2.1⟩,
    fun hT hE => rational_parity_tolerance_shift_iff hT hE,
    fun hS _ hT hTpos hEpos hTol => (prime_in_shell_of_rational_parity_shift hS hT hTpos hEpos hTol).2.2,
    fun T_trap {_ _ _ _} hp₁ hq₁ hq₂ hzp hzq hq_le {_ _} hS hW {_} hT C_asym hdom hmar => ?_⟩
  obtain ⟨hosp1, cert, _, hwin, hpos, src, hpm, hpu, _⟩ :=
    osp01_vs_osp06_separation_on_fourthRootCarrier (n := 0) T_trap hp₁ hq₁ hq₂ hzp hzq hq_le
      hS hW hT C_asym hdom hmar
  exact ⟨hosp1, cert, hwin, hpos, src, hpm, hpu⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreAnchoredTileAndParityShiftBridge
