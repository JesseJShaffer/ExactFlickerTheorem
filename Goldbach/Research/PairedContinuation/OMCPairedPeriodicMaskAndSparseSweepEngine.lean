module

public import Topologies.ModularTopologies
public import Operations.OMC.OMC5iBER_Definition
public import Operations.OMC.OMCsubgroupDefinitions
public import Operations.OMC.QuotientWaveShearCRT
public import Operations.OMC.OMCPairwiseOperations

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPairedPeriodicMaskAndSparseSweepEngine

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.ModularTopologies ExactFlickerTheorem.Operations.OMC.OMC5iBER_Definition
open ExactFlickerTheorem.Operations.OMC.OMCsubgroupDefinitions ExactFlickerTheorem.Operations.OMC.QuotientWaveShearCRT
open ExactFlickerTheorem.Operations.OMC.OMCPairwiseOperations

/-! # Stage H3 — Periodic Paired-Ray Mask, Zero-Coded Sparse Sweep & Segment-Summary Monoid Engine
Clean-room discrete (`ℕ`, `Bool`, `Array`, `Finset`) engine welded to `#009`, `#067`, `#069`, `#070`, `#072`. -/

-- COORDINATE WELD: ROW INDICES <-> `midpointOddRadiusFinset` & `#070`
def firstOffset (M : ℕ) : ℕ := 1 - M % 2
def rowCount (M : ℕ) : ℕ := (M - 1) / 2
def offsetAt (M j : ℕ) : ℕ := firstOffset M + 2 * j
def rowOfOffset (M R : ℕ) : ℕ := (R - firstOffset M) / 2
theorem firstOffset_le_one (M : ℕ) : firstOffset M ≤ 1 := Nat.sub_le 1 (M % 2)
theorem offsetAt_injective (M : ℕ) : Function.Injective (offsetAt M) := fun _ _ h => by unfold offsetAt at h; linarith

private theorem firstOffset_add_two_mul_rowCount {M : ℕ} (hM : 3 ≤ M) :
    firstOffset M + 2 * rowCount M + 1 = M := by
  have hM_dm := Nat.div_add_mod M 2; unfold firstOffset rowCount
  rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
  · rw [hm0, Nat.sub_zero]
    have hdiv_pos : 1 ≤ M / 2 := by by_contra h0; have := Nat.eq_zero_of_not_pos h0; linarith
    have hM1 : M - 1 = 1 + (M / 2 - 1) * 2 := by have := Nat.sub_add_cancel hdiv_pos; linarith [Nat.sub_add_cancel (by linarith : 1 ≤ M)]
    rw [hM1, Nat.add_mul_div_right 1 _ (by norm_num), Nat.div_eq_of_lt (by norm_num : 1 < 2), zero_add]
    have := Nat.sub_add_cancel hdiv_pos; linarith
  · rw [hm1, Nat.sub_self, zero_add]
    rw [hm1] at hM_dm
    have hM1 : M - 1 = (M / 2) * 2 := Nat.sub_eq_of_eq_add (by linarith)
    have hdiv : (M / 2) * 2 / 2 = M / 2 := Nat.mul_div_left (M / 2) (by norm_num)
    rw [hM1, hdiv]; exact hM_dm

theorem offsetAt_bounds {M j : ℕ} (hM : 3 ≤ M) (hj : j < rowCount M) :
    offsetAt M j + 3 ≤ M ∧ (M - offsetAt M j) % 2 = 1 ∧
    offsetAt M j ∈ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M := by
  have htot := firstOffset_add_two_mul_rowCount hM; have hj1 : j + 1 ≤ rowCount M := hj
  have hle_sum : offsetAt M j + 3 ≤ M := by unfold offsetAt; linarith
  have hodd : (M - offsetAt M j) % 2 = 1 := by
    have hcon := congrArg (· % 2) (Nat.sub_add_cancel (by linarith : offsetAt M j ≤ M))
    unfold offsetAt firstOffset at hcon ⊢
    rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
    · rw [hm0, Nat.sub_zero] at hcon ⊢
      rw [Nat.add_mod (M - (1 + 2 * j)) (1 + 2 * j) 2, Nat.add_mod 1 (2 * j) 2, Nat.mul_mod 2 j 2] at hcon
      rcases Nat.mod_two_eq_zero_or_one (M - (1 + 2 * j)) with h0 | h1
      · rw [h0] at hcon; norm_num at hcon
      · exact h1
    · rw [hm1, Nat.sub_self, zero_add] at hcon ⊢
      rw [Nat.add_mod (M - 2 * j) (2 * j) 2, Nat.mul_mod 2 j 2] at hcon
      rcases Nat.mod_two_eq_zero_or_one (M - 2 * j) with h0 | h1
      · rw [h0] at hcon; norm_num at hcon
      · exact h1
  have hlt : offsetAt M j < M - 2 := by have := Nat.sub_add_cancel (by linarith : 2 ≤ M); linarith
  exact ⟨hle_sum, hodd, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hodd⟩⟩

theorem offsetAt_rowOfOffset_of_mem {M R : ℕ}
    (hR : R ∈ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M) :
    rowOfOffset M R < rowCount M ∧ offsetAt M (rowOfOffset M R) = R := by
  obtain ⟨hM3, hR3, _, _, _, hMR_eq, _, hMR_odd, _⟩ :=
    LimitsAndBounds.LPFownershipRules.mem_midpointOddRadiusFinset_bounds hR
  have hcon := congrArg (· % 2) hMR_eq; rw [Nat.add_mod, hMR_odd] at hcon
  have hR_par : firstOffset M ≤ R ∧ (R - firstOffset M) % 2 = 0 := by
    unfold firstOffset
    rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
    · rw [hm0] at hcon; rw [hm0, Nat.sub_zero]
      have hR_odd : R % 2 = 1 := (Nat.mod_two_eq_zero_or_one R).elim (fun h0 => by rw [h0] at hcon; norm_num at hcon) id
      have hR1 : 1 ≤ R := by by_contra hlt; have hz := Nat.lt_one_iff.mp (Nat.not_le.mp hlt); rw [hz] at hR_odd; norm_num at hR_odd
      refine ⟨hR1, (Nat.mod_two_eq_zero_or_one (R - 1)).elim id fun h1 => ?_⟩
      have hsub := congrArg (· % 2) (Nat.sub_add_cancel hR1); rw [Nat.add_mod, h1, hR_odd] at hsub; norm_num at hsub
    · rw [hm1] at hcon; rw [hm1, Nat.sub_self, Nat.sub_zero]
      exact ⟨Nat.zero_le R, (Nat.mod_two_eq_zero_or_one R).elim id fun h1 => by rw [h1] at hcon; norm_num at hcon⟩
  have hoff : offsetAt M (rowOfOffset M R) = R := by
    unfold offsetAt rowOfOffset; have hdm := Nat.div_add_mod (R - firstOffset M) 2
    rw [hR_par.2, add_zero] at hdm; rw [hdm, Nat.add_sub_of_le hR_par.1]
  have htot := firstOffset_add_two_mul_rowCount hM3
  refine ⟨?_, hoff⟩; by_contra hge
  have hle : rowCount M ≤ rowOfOffset M R := Nat.le_of_not_gt hge
  have hstep : offsetAt M (rowCount M) ≤ R := by rw [← hoff]; unfold offsetAt; linarith
  unfold offsetAt at hstep; linarith

theorem pairedWaveShearAddress_at_offset (A W M j : ℕ) :
    let addr := mkPairedWaveShearAddress A W M (offsetAt M j)
    qrDecode W addr.lowerQR = M - offsetAt M j ∧ qrDecode W addr.upperQR = M + offsetAt M j := ⟨qrDecode_qrEncode _ _, qrDecode_qrEncode _ _⟩

-- SECTION 1: PERIODIC PAIRED-RAY MASK, 2-TO-1 COLLAPSE & SPARSE RESCUE LAYER
def halfInverse (p : ℕ) : ℕ := (p + 1) / 2
def lowerPairRay (M p : ℕ) : ℕ := ((M - firstOffset M) * halfInverse p) % p
def upperPairRay (M p : ℕ) : ℕ := ((p - (M + firstOffset M) % p) * halfInverse p) % p
def rawPairRayHit (M p j : ℕ) : Bool := (j % p == lowerPairRay M p) || (j % p == upperPairRay M p)
def properPairRayHit (M p j : ℕ) : Bool := if omcProperPairedAt M p (offsetAt M j) then true else false

private theorem two_mul_halfInverse_mod {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) : (2 * halfInverse p) % p = 1 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by linarith); have hdm := Nat.div_add_mod p 2
  have hdiv : (p / 2 + 1) * 2 / 2 = p / 2 + 1 := Nat.mul_div_left (p / 2 + 1) (by norm_num)
  have hinv : halfInverse p = p / 2 + 1 := by unfold halfInverse; rw [show p + 1 = (p / 2 + 1) * 2 by linarith, hdiv]
  rw [show 2 * halfInverse p = 1 + 1 * p by linarith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by linarith)]

private theorem mul_halfInverse_iff_two_mul {p x y : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (2 * x) % p = y % p ↔ x % p = (y * halfInverse p) % p := by
  have h2c := two_mul_halfInverse_mod hp hp3
  refine ⟨fun h => ?_, fun h => ?_⟩
  · calc x % p = (x % p * 1) % p := by rw [mul_one, Nat.mod_mod]
      _ = (x % p * ((2 * halfInverse p) % p)) % p := by rw [h2c]
      _ = (x * (2 * halfInverse p)) % p := (Nat.mul_mod x (2 * halfInverse p) p).symm
      _ = ((2 * x) * halfInverse p) % p := by rw [← mul_assoc, mul_comm x 2]
      _ = ((2 * x) % p * (halfInverse p % p)) % p := Nat.mul_mod (2 * x) (halfInverse p) p
      _ = (y % p * (halfInverse p % p)) % p := by rw [h]
      _ = (y * halfInverse p) % p := (Nat.mul_mod y (halfInverse p) p).symm
  · calc (2 * x) % p = (2 % p * (x % p)) % p := Nat.mul_mod 2 x p
      _ = (2 % p * ((y * halfInverse p) % p)) % p := by rw [h]
      _ = (2 * (y * halfInverse p)) % p := (Nat.mul_mod 2 (y * halfInverse p) p).symm
      _ = (y * (2 * halfInverse p)) % p := by rw [← mul_assoc, mul_comm 2 y, mul_assoc]
      _ = (y % p * ((2 * halfInverse p) % p)) % p := Nat.mul_mod y (2 * halfInverse p) p
      _ = (y % p * 1) % p := by rw [h2c]
      _ = y % p := by rw [mul_one, Nat.mod_mod]

private theorem add_mod_eq_zero_iff {p a b : ℕ} (hp : 0 < p) (ha : a < p) (hb : b < p) :
    (a + b) % p = 0 ↔ b = (p - a) % p := by
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add, Nat.mod_eq_of_lt hb, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt hp (Nat.pos_of_ne_zero ha0))]
    refine ⟨fun h => ?_, fun h => by rw [h, Nat.add_sub_of_le ha.le, Nat.mod_self]⟩
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h; have ha_pos := Nat.pos_of_ne_zero ha0
    exact Nat.eq_sub_of_add_eq' (by rcases k with _ | _ | k2 <;> nlinarith)

theorem rawPairRayHit_iff_qrEncode_zero {M p j : ℕ}
    (hM : 3 ≤ M) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hj : j < rowCount M) :
    rawPairRayHit M p j = true ↔
      (qrEncode (M - offsetAt M j) p).2 = 0 ∨ (qrEncode (M + offsetAt M j) p).2 = 0 := by
  obtain ⟨hle, _, _⟩ := offsetAt_bounds hM hj; have hf1 := firstOffset_le_one M
  have hsub_add : (M - offsetAt M j) + 2 * j = M - firstOffset M := by
    unfold offsetAt at hle ⊢
    have := Nat.sub_add_cancel (by linarith : firstOffset M + 2 * j ≤ M)
    have := Nat.sub_add_cancel (by linarith : firstOffset M ≤ M); linarith
  have hlo_iff : j % p = lowerPairRay M p ↔ (qrEncode (M - offsetAt M j) p).2 = 0 := by
    unfold lowerPairRay qrEncode; dsimp only; rw [← mul_halfInverse_iff_two_mul hp hp3, eq_comm]
    refine ⟨fun h => ?_, fun hz => by have h1 := congrArg (· % p) hsub_add; rw [Nat.add_mod, hz, zero_add, Nat.mod_mod] at h1; exact h1.symm⟩
    have h1 : ((M - offsetAt M j) % p + (2 * j) % p) % p = (2 * j) % p := by rw [← Nat.add_mod, hsub_add, h]
    have ha := Nat.mod_lt (M - offsetAt M j) hp.pos; have hb := Nat.mod_lt (2 * j) hp.pos
    rcases lt_or_ge ((M - offsetAt M j) % p + (2 * j) % p) p with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h1; linarith
    · have hsub_eq := Nat.sub_add_cancel hge
      have hsub : (M - offsetAt M j) % p + (2 * j) % p = ((M - offsetAt M j) % p + (2 * j) % p - p) + 1 * p := by linarith
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by linarith)] at h1; linarith
  have hhi_iff : j % p = upperPairRay M p ↔ (qrEncode (M + offsetAt M j) p).2 = 0 := by
    unfold upperPairRay qrEncode; dsimp only
    rw [← mul_halfInverse_iff_two_mul hp hp3,
      show M + offsetAt M j = (M + firstOffset M) + 2 * j by unfold offsetAt; ring, Nat.add_mod (M + firstOffset M)]
    exact (add_mod_eq_zero_iff hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)).symm
  unfold rawPairRayHit; rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, hlo_iff, hhi_iff]

theorem rawPairRayHit_period (M p w j : ℕ) (hd : p ∣ w) : rawPairRayHit M p (j + w) = rawPairRayHit M p j := by
  unfold rawPairRayHit; rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

/-- **2-to-1 Ray Collapse Law (`#069`):** `lowerPairRay = upperPairRay` iff `pairedRayClassCount p (2 * M) = 1`. -/
theorem rawPairRayHit_collapsed_iff_pairedRayClassCount_one
    {M p : ℕ} (hM : 3 ≤ M) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (lowerPairRay M p = upperPairRay M p ↔ pairedRayClassCount p (2 * M) = 1) ∧
    (pairedRayClassCount p (2 * M) = 1 → ∀ j : ℕ, rawPairRayHit M p j = (j % p == lowerPairRay M p)) := by
  have hf1 := firstOffset_le_one M; have h2c := two_mul_halfInverse_mod hp hp3
  have hsum2M : (M - firstOffset M) + (M + firstOffset M) = 2 * M := by
    have := Nat.sub_add_cancel (by linarith : firstOffset M ≤ M); linarith
  have hcount_iff : pairedRayClassCount p (2 * M) = 1 ↔ p ∣ 2 * M := by
    unfold pairedRayClassCount; by_cases hd : p ∣ 2 * M <;> simp [hd]
  have hmul2 : ∀ a : ℕ, (2 * ((a * halfInverse p) % p)) % p = a % p := fun a => by
    rw [Nat.mul_mod 2 ((a * halfInverse p) % p) p, Nat.mod_mod, ← Nat.mul_mod 2 (a * halfInverse p) p]
    rw [← mul_assoc, mul_comm 2 a, mul_assoc, Nat.mul_mod a (2 * halfInverse p) p, h2c, mul_one, Nat.mod_mod]
  have hray_iff : lowerPairRay M p = upperPairRay M p ↔ p ∣ 2 * M := by
    refine ⟨fun heq => ?_, fun hd => ?_⟩
    · have h2eq := congrArg (fun x => (2 * x) % p) heq
      unfold lowerPairRay upperPairRay at h2eq; rw [hmul2, hmul2] at h2eq
      have hadd0 := (add_mod_eq_zero_iff hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)).mpr h2eq
      rw [← Nat.add_mod, add_comm, hsum2M] at hadd0; exact Nat.dvd_of_mod_eq_zero hadd0
    · have h2m0 : (2 * M) % p = 0 := Nat.mod_eq_zero_of_dvd hd
      rw [← hsum2M, add_comm, Nat.add_mod] at h2m0
      have hmod_eq := (add_mod_eq_zero_iff hp.pos (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)).mp h2m0
      unfold lowerPairRay upperPairRay
      rw [Nat.mul_mod (M - firstOffset M), hmod_eq, ← Nat.mul_mod]
  refine ⟨hray_iff.trans hcount_iff.symm, fun hc j => ?_⟩
  unfold rawPairRayHit; rw [← (hray_iff.trans hcount_iff.symm).mpr hc, Bool.or_self]

theorem properPairRayHit_iff_omcProperPairedAt (M p j : ℕ) :
    properPairRayHit M p j = true ↔ omcProperPairedAt M p (offsetAt M j) := by
  unfold properPairRayHit; by_cases h : omcProperPairedAt M p (offsetAt M j) <;> simp [h]
theorem properPairRayHit_implies_raw {M p j : ℕ} (hM : 3 ≤ M) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hj : j < rowCount M) (h : properPairRayHit M p j = true) : rawPairRayHit M p j = true := by
  rw [rawPairRayHit_iff_qrEncode_zero hM hp hp3 hj]
  exact ((properPairRayHit_iff_omcProperPairedAt M p j).mp h).elim (fun x => Or.inl x.1) (fun x => Or.inr x.1)
theorem properPairRayHit_eq_raw_of_no_source {M p j : ℕ}
    (hM : 3 ≤ M) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hj : j < rowCount M)
    (hl : M - offsetAt M j ≠ p) (hu : M + offsetAt M j ≠ p) : properPairRayHit M p j = rawPairRayHit M p j := by
  obtain ⟨hle, _, _⟩ := offsetAt_bounds hM hj; have hsub := Nat.sub_add_cancel (by linarith : offsetAt M j ≤ M)
  apply Bool.eq_iff_iff.mpr; rw [properPairRayHit_iff_omcProperPairedAt, rawPairRayHit_iff_qrEncode_zero hM hp hp3 hj]
  unfold omcProperPairedAt qrEncode; dsimp only
  refine ⟨fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1), fun h => h.elim
    (fun h1 => Or.inl ⟨h1, lt_of_le_of_ne (Nat.le_of_dvd (by linarith) (Nat.dvd_of_mod_eq_zero h1)) hl.symm⟩)
    (fun h2 => Or.inr ⟨h2, lt_of_le_of_ne (Nat.le_of_dvd (by linarith) (Nat.dvd_of_mod_eq_zero h2)) hu.symm⟩)⟩
/-- Weld `rawPairRayHit`, `properPairRayHit`, and endpoint rescue directly to `#072`. -/
theorem mask_hit_and_correction_weld_to_omcPairwise {M p j : ℕ}
    (hM : 3 ≤ M) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hj : j < rowCount M) :
    (rawPairRayHit M p j = true ↔ offsetAt M j ∈ modularRawHitsOdd M p) ∧
    (properPairRayHit M p j = true ↔ offsetAt M j ∈ modularStrictHitsOdd M p) ∧
    (rawPairRayHit M p j = true ∧ properPairRayHit M p j = false ↔ offsetAt M j ∈ modularEndpointCorrectionOdd M p) := by
  have hmem := (offsetAt_bounds hM hj).2.2
  have hraw : rawPairRayHit M p j = true ↔ offsetAt M j ∈ modularRawHitsOdd M p := by
    unfold modularRawHitsOdd; rw [Finset.mem_filter, rawPairRayHit_iff_qrEncode_zero hM hp hp3 hj]; exact ⟨fun h => ⟨hmem, h⟩, And.right⟩
  have hstrict : properPairRayHit M p j = true ↔ offsetAt M j ∈ modularStrictHitsOdd M p := by
    unfold modularStrictHitsOdd; rw [Finset.mem_filter, properPairRayHit_iff_omcProperPairedAt]; exact ⟨fun h => ⟨hmem, h⟩, And.right⟩
  refine ⟨hraw, hstrict, ?_⟩
  unfold modularEndpointCorrectionOdd; rw [Finset.mem_sdiff, ← hraw, ← hstrict]; cases properPairRayHit M p j <;> simp
def rawPairAllowed (M : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true | p :: ps, j => if rawPairRayHit M p j then false else rawPairAllowed M ps j
def properPairAllowed (M : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true | p :: ps, j => if properPairRayHit M p j then false else properPairAllowed M ps j
def rescuePairRay (M : ℕ) (ps : List ℕ) (j : ℕ) : Bool := if rawPairAllowed M ps j then false else properPairAllowed M ps j
def rawPairWeight (M : ℕ) (ps : List ℕ) (j : ℕ) : ℕ := if rawPairAllowed M ps j then 1 else 0
def properPairWeight (M : ℕ) (ps : List ℕ) (j : ℕ) : ℕ := if properPairAllowed M ps j then 1 else 0
def rescuePairWeight (M : ℕ) (ps : List ℕ) (j : ℕ) : ℕ := if rescuePairRay M ps j then 1 else 0

theorem rawPairAllowed_iff (M : ℕ) (ps : List ℕ) (j : ℕ) :
    rawPairAllowed M ps j = true ↔ ∀ p ∈ ps, rawPairRayHit M p j = false := by
  induction ps with | nil => simp [rawPairAllowed] | cons p ps ih => cases hh : rawPairRayHit M p j <;> simp [rawPairAllowed, hh, ih]

theorem properPairAllowed_iff (M : ℕ) (ps : List ℕ) (j : ℕ) :
    properPairAllowed M ps j = true ↔ ∀ p ∈ ps, properPairRayHit M p j = false := by
  induction ps with | nil => simp [properPairAllowed] | cons p ps ih => cases hh : properPairRayHit M p j <;> simp [properPairAllowed, hh, ih]

theorem properWeight_eq_raw_add_rescue {M : ℕ} {ps : List ℕ} {j : ℕ}
    (hM : 3 ≤ M) (hpr : ∀ p ∈ ps, Nat.Prime p ∧ 3 ≤ p) (hj : j < rowCount M) :
    properPairWeight M ps j = rawPairWeight M ps j + rescuePairWeight M ps j := by
  have himp : rawPairAllowed M ps j = true → properPairAllowed M ps j = true := fun h => by
    rw [properPairAllowed_iff]; intro p hp; have hr := (rawPairAllowed_iff M ps j).mp h p hp
    cases hh : properPairRayHit M p j with
    | false => rfl
    | true => obtain ⟨hp_pr, hp3⟩ := hpr p hp; rw [properPairRayHit_implies_raw hM hp_pr hp3 hj hh] at hr; cases hr
  unfold properPairWeight rawPairWeight rescuePairWeight rescuePairRay
  cases hr : rawPairAllowed M ps j <;> cases hp : properPairAllowed M ps j <;> simp_all

theorem rawPairAllowed_period (M : ℕ) (ps : List ℕ) (w j : ℕ) (hd : ∀ p ∈ ps, p ∣ w) :
    rawPairAllowed M ps (j + w) = rawPairAllowed M ps j := by
  induction ps with | nil => rfl | cons p ps ih =>
    simp only [rawPairAllowed, rawPairRayHit_period M p w j (hd p List.mem_cons_self), ih fun q hq => hd q (List.mem_cons_of_mem p hq)]

def rescueLowerGuess (M p : ℕ) : ℕ := (M - firstOffset M - p) / 2
def rescueUpperGuess (M p : ℕ) : ℕ := (p - (M + firstOffset M)) / 2
def rescueStageCandidates (M p : ℕ) : Finset ℕ :=
  ({rescueLowerGuess M p, rescueUpperGuess M p} : Finset ℕ).filter (fun j => j < rowCount M ∧ (M - offsetAt M j = p ∨ M + offsetAt M j = p))
def rescueCandidates (M : ℕ) : List ℕ → Finset ℕ | [] => ∅ | p :: ps => rescueStageCandidates M p ∪ rescueCandidates M ps
def rescueRows (M : ℕ) (ps : List ℕ) : Finset ℕ :=
  (rescueCandidates M ps).filter (fun j => j < rowCount M ∧ rescuePairRay M ps j = true)

theorem rescueRows_card_le_two_mul_length {M : ℕ} (ps : List ℕ) : (rescueRows M ps).card ≤ 2 * ps.length := by
  have hc : (rescueCandidates M ps).card ≤ 2 * ps.length := by
    induction ps with | nil => simp [rescueCandidates] | cons p ps ih =>
      have hs : (rescueStageCandidates M p).card ≤ 2 := (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (by by_cases h : rescueLowerGuess M p = rescueUpperGuess M p <;> simp [h])
      have hu := Finset.card_union_le (rescueStageCandidates M p) (rescueCandidates M ps)
      change (rescueStageCandidates M p ∪ rescueCandidates M ps).card ≤ 2 * (ps.length + 1); linarith
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hc

private theorem mem_rescueCandidates_iff {M j : ℕ} (hM : 3 ≤ M) :
    ∀ qs : List ℕ, j ∈ rescueCandidates M qs ↔ j < rowCount M ∧ ∃ p ∈ qs, M - offsetAt M j = p ∨ M + offsetAt M j = p
  | [] => by simp [rescueCandidates]
  | p :: qs => by
    have hst : j ∈ rescueStageCandidates M p ↔ j < rowCount M ∧ (M - offsetAt M j = p ∨ M + offsetAt M j = p) := by
      unfold rescueStageCandidates; rw [Finset.mem_filter]; refine ⟨And.right, fun ⟨hj, he⟩ => ⟨?_, hj, he⟩⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases he with hl | hu
      · obtain ⟨hle, _, _⟩ := offsetAt_bounds hM hj; have hfM : firstOffset M ≤ M := (firstOffset_le_one M).trans (by linarith)
        have h2 : 2 * j ≤ M - firstOffset M := by have := Nat.sub_add_cancel hfM; unfold offsetAt at hle; linarith
        have h1 : M - offsetAt M j = (M - firstOffset M) - 2 * j := by
          unfold offsetAt; have := Nat.sub_add_cancel hfM; have := Nat.sub_add_cancel h2
          exact Nat.sub_eq_of_eq_add (by linarith)
        exact Or.inl (by unfold rescueLowerGuess; rw [← hl, h1, Nat.sub_sub_self h2, Nat.mul_comm 2 j, Nat.mul_div_left j (by norm_num)])
      · exact Or.inr (by unfold rescueUpperGuess; rw [show p - (M + firstOffset M) = 2 * j by unfold offsetAt at hu; exact Nat.sub_eq_of_eq_add (by linarith), Nat.mul_comm 2 j, Nat.mul_div_left j (by norm_num)])
    rw [rescueCandidates, Finset.mem_union, hst, mem_rescueCandidates_iff hM qs]
    exact ⟨fun h => h.elim (fun ⟨hj, he⟩ => ⟨hj, p, List.mem_cons_self, he⟩) (fun ⟨hj, q, hq, he⟩ => ⟨hj, q, List.mem_cons_of_mem p hq, he⟩),
      fun ⟨hj, q, hq, he⟩ => (List.mem_cons.mp hq).elim (fun e => Or.inl ⟨hj, e ▸ he⟩) (fun hq' => Or.inr ⟨hj, q, hq', he⟩)⟩

theorem rescueRows_mem_and_weld_modularEndpointCorrectionOdd {M : ℕ} {ps : List ℕ} {j : ℕ}
    (hM : 3 ≤ M) (hpr : ∀ p ∈ ps, Nat.Prime p ∧ 3 ≤ p) :
    (j ∈ rescueRows M ps ↔ j < rowCount M ∧ rescuePairRay M ps j = true) ∧
    (j ∈ rescueRows M ps → ∃ p ∈ ps, offsetAt M j ∈ modularEndpointCorrectionOdd M p) := by
  have heq_fn : ∀ (qs : List ℕ), (∀ p ∈ qs, Nat.Prime p ∧ 3 ≤ p) → j < rowCount M →
      (∀ p ∈ qs, M - offsetAt M j ≠ p ∧ M + offsetAt M j ≠ p) → properPairAllowed M qs j = rawPairAllowed M qs j := fun qs => by
    induction qs with | nil => intro _ _ _; rfl | cons p qs ih =>
      intro hq hj hs; obtain ⟨hp_pr, hp3⟩ := hq p List.mem_cons_self; obtain ⟨hl, hu⟩ := hs p List.mem_cons_self
      simp only [properPairAllowed, rawPairAllowed, properPairRayHit_eq_raw_of_no_source hM hp_pr hp3 hj hl hu,
        ih (fun q hqq => hq q (List.mem_cons_of_mem p hqq)) hj (fun q hqq => hs q (List.mem_cons_of_mem p hqq))]
  have hhas : j < rowCount M → rescuePairRay M ps j = true → ∃ p ∈ ps, M - offsetAt M j = p ∨ M + offsetAt M j = p := fun hj hr => by
    by_contra hn; dsimp only [rescuePairRay] at hr
    rw [heq_fn ps hpr hj fun p hp => ⟨fun e => hn ⟨p, hp, Or.inl e⟩, fun e => hn ⟨p, hp, Or.inr e⟩⟩] at hr
    by_cases hraw : rawPairAllowed M ps j = true <;> simp [hraw] at hr
  have hcand := mem_rescueCandidates_iff hM ps (j := j)
  have hmem : j ∈ rescueRows M ps ↔ j < rowCount M ∧ rescuePairRay M ps j = true := by
    unfold rescueRows; rw [Finset.mem_filter, hcand]
    exact ⟨fun ⟨_, h⟩ => h, fun ⟨hj, hr⟩ => ⟨⟨hj, hhas hj hr⟩, hj, hr⟩⟩
  refine ⟨hmem, fun h => ?_⟩
  obtain ⟨hj, hr⟩ := hmem.mp h; dsimp only [rescuePairRay] at hr
  by_cases hraw : rawPairAllowed M ps j = true
  · simp [hraw] at hr
  · have hraw_f : rawPairAllowed M ps j = false := Bool.eq_false_iff.mpr hraw
    simp only [hraw_f, Bool.false_eq_true, ↓reduceIte] at hr
    have hex : ∃ p ∈ ps, rawPairRayHit M p j = true := by
      by_contra hno; exact hraw ((rawPairAllowed_iff M ps j).mpr fun p hp => Bool.eq_false_iff.mpr fun ht => hno ⟨p, hp, ht⟩)
    obtain ⟨p, hp, hp_raw⟩ := hex; obtain ⟨hp_pr, hp3⟩ := hpr p hp
    exact ⟨p, hp, (mask_hit_and_correction_weld_to_omcPairwise hM hp_pr hp3 hj).2.2.mp ⟨hp_raw, (properPairAllowed_iff M ps j).mp hr p hp⟩⟩

def windowSum (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ | 0 => 0 | n + 1 => windowSum f start n + f (start + n)
def HasNatPeriod (f : ℕ → ℕ) (w : ℕ) : Prop := ∀ x : ℕ, f (x + w) = f x
theorem windowSum_add (f : ℕ → ℕ) (s n m : ℕ) : windowSum f s (n + m) = windowSum f s n + windowSum f (s + n) m := by
  induction m with | zero => simp [windowSum] | succ m ih => simp [windowSum, ih, Nat.add_assoc]

/-- **`O(1)` Quotient/Remainder Window Decomposition:** full `w`-periods plus phase-normalized tail. -/
theorem windowCount_div_mod (f : ℕ → ℕ) {w : ℕ} (h : HasNatPeriod f w) (s n : ℕ) :
    windowSum f s n = (n / w) * windowSum f 0 w + windowSum f (s % w) (n % w) := by
  have hshift : ∀ a q m : ℕ, windowSum f (a + q * w) m = windowSum f a m := fun a q m => by
    have hc : ∀ x y : ℕ, (∀ i, f (x + i) = f (y + i)) → windowSum f x m = windowSum f y m := fun x y hxy => by
      induction m with | zero => rfl | succ k ih => simp only [windowSum, ih, hxy k]
    induction q with | zero => simp | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]; exact (hc _ _ fun i => by rw [Nat.add_right_comm]; exact h _).trans ih
  have hnorm : ∀ a m : ℕ, windowSum f a m = windowSum f (a % w) m := fun a m => by
    have hs := hshift (a % w) (a / w) m; rwa [show a % w + (a / w) * w = a by simpa only [Nat.mul_comm] using Nat.mod_add_div a w] at hs
  have hfull : ∀ a : ℕ, windowSum f a w = windowSum f 0 w := fun a => by
    have h1 : windowSum f 0 (a + w) = windowSum f 0 a + windowSum f a w := by simpa only [Nat.zero_add] using windowSum_add f 0 a w
    have h2 : windowSum f 0 (w + a) = windowSum f 0 w + windowSum f w a := by simpa only [Nat.zero_add] using windowSum_add f 0 w a
    have hs : windowSum f w a = windowSum f 0 a := by simpa only [Nat.zero_add, Nat.one_mul] using hshift 0 1 a
    rw [Nat.add_comm a w] at h1; rw [hs] at h2; linarith
  have hper : ∀ a q : ℕ, windowSum f a (q * w) = q * windowSum f 0 w := fun a q => by
    induction q with | zero => simp [windowSum] | succ q ih => rw [Nat.succ_mul, windowSum_add, ih, hfull (a + q * w), Nat.succ_mul]
  have he : (n / w) * w + n % w = n := by simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n w
  calc windowSum f s n = windowSum f s ((n / w) * w + n % w) := congrArg (windowSum f s) he.symm
    _ = windowSum f s ((n / w) * w) + windowSum f (s + (n / w) * w) (n % w) := windowSum_add f s _ _
    _ = (n / w) * windowSum f 0 w + windowSum f (s % w) (n % w) := by
        rw [hper s (n / w), hshift s (n / w) (n % w), hnorm s (n % w)]

def periodicRank (w mass : ℕ) (prefixCount : ℕ → ℕ) (n : ℕ) : ℕ := (n / w) * mass + prefixCount (n % w)
def periodicRange (w mass : ℕ) (prefixCount : ℕ → ℕ) (s n : ℕ) : ℕ :=
  periodicRank w mass prefixCount (s + n) - periodicRank w mass prefixCount s
theorem periodicRange_eq_windowSum {f : ℕ → ℕ} {w mass : ℕ} (hw : 0 < w) (h : HasNatPeriod f w)
    (hm : mass = windowSum f 0 w) (prefixCount : ℕ → ℕ) (hp : ∀ r < w, prefixCount r = windowSum f 0 r) (s n : ℕ) :
    periodicRange w mass prefixCount s n = windowSum f s n := by
  have hrank : ∀ m : ℕ, periodicRank w mass prefixCount m = windowSum f 0 m := fun m => by
    unfold periodicRank; rw [hm, hp (m % w) (Nat.mod_lt m hw), windowCount_div_mod f h 0 m, Nat.zero_mod]
  unfold periodicRange; rw [hrank (s + n), hrank s, show windowSum f 0 (s + n) = windowSum f 0 s + windowSum f s n by
    simpa only [Nat.zero_add] using windowSum_add f 0 s n, Nat.add_sub_cancel_left]
theorem rawPairWeight_hasPeriod (M : ℕ) (ps : List ℕ) (w : ℕ) (hd : ∀ p ∈ ps, p ∣ w) :
    HasNatPeriod (rawPairWeight M ps) w := fun j => by unfold rawPairWeight; rw [rawPairAllowed_period M ps w j hd]
theorem windowSum_residue_eq_progSlotCount {W lo hi r_s : ℕ} (hW : 1 ≤ W) (hlo_hi : lo ≤ hi) (hrs : r_s < W) :
    windowSum (fun x => if x % W = r_s then 1 else 0) lo (hi + 1 - lo) = progSlotCount W lo hi r_s := by
  have hind : ∀ n : ℕ, windowSum (fun x => if x % W = r_s then 1 else 0) lo n =
      ((Finset.Ico lo (lo + n)).filter (fun x => x % W = r_s)).card := fun n => by
    induction n with | zero => simp [windowSum] | succ n ih =>
      have hsplit : Finset.Ico lo (lo + (n + 1)) = insert (lo + n) (Finset.Ico lo (lo + n)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le (Nat.le_of_lt_succ h2)).elim Or.inl (fun hlt => Or.inr ⟨h1, hlt⟩),
          fun h => h.elim (fun e => ⟨e ▸ Nat.le_add_right lo n, e ▸ Nat.lt_succ_self _⟩) (fun ⟨h1, h2⟩ => ⟨h1, Nat.lt_succ_of_lt h2⟩)⟩
      have hnot : lo + n ∉ Finset.Ico lo (lo + n) := fun hm => (Finset.mem_Ico.mp hm).2.false
      rw [windowSum, ih, hsplit, Finset.filter_insert]
      by_cases hP : (lo + n) % W = r_s
      · simp [hP, Finset.card_insert_of_notMem (fun hm => hnot (Finset.mem_filter.mp hm).1)]
      · simp [hP]
  have hprog := (pairedWaveShear_placed_prefix_and_transduction (s := 1) (A := W) (W := W)
    (M := 2) (R := 0) (lo := lo) (hi := hi) (r_s := r_s) (a := 2) (len := 0) (m := 1) (c := 0) (k := 0)
    le_rfl hW (dvd_refl W) le_rfl (Nat.zero_le 2) le_rfl (by norm_num) le_rfl (one_dvd W)).2.2.2.2.1 hlo_hi hrs
  rw [hprog, hind, Nat.add_sub_of_le (Nat.le_succ_of_le hlo_hi)]
  exact congrArg Finset.card (Finset.ext fun x => by
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, Nat.le_of_lt_succ h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, Nat.lt_succ_of_le h2⟩, h3⟩⟩)

-- SECTION 2: ZERO-CODED IDEMPOTENT MINIMUM-OWNER ARRAY SWEEP
def ownerCodeMerge (a b : ℕ) : ℕ := if a = 0 then b else if b = 0 then a else min a b
@[simp] theorem ownerCodeMerge_zero_left (a : ℕ) : ownerCodeMerge 0 a = a := by simp [ownerCodeMerge]
@[simp] theorem ownerCodeMerge_zero_right (a : ℕ) : ownerCodeMerge a 0 = a := by by_cases ha : a = 0 <;> simp [ownerCodeMerge, ha]
theorem ownerCodeMerge_comm (a b : ℕ) : ownerCodeMerge a b = ownerCodeMerge b a := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ownerCodeMerge, ha, hb, min_comm]
theorem ownerCodeMerge_assoc (a b c : ℕ) : ownerCodeMerge (ownerCodeMerge a b) c = ownerCodeMerge a (ownerCodeMerge b c) := by
  by_cases ha : a = 0
  · subst ha; simp only [ownerCodeMerge_zero_left]
  by_cases hb : b = 0
  · subst hb; simp only [ownerCodeMerge_zero_left, ownerCodeMerge_zero_right]
  by_cases hc : c = 0
  · subst hc; simp only [ownerCodeMerge_zero_right]
  have hab : min a b ≠ 0 := Nat.ne_of_gt (lt_min (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb))
  have hbc : min b c ≠ 0 := Nat.ne_of_gt (lt_min (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc))
  simp only [ownerCodeMerge, ha, hb, hc, hab, hbc, ↓reduceIte, min_assoc]
@[simp] theorem ownerCodeMerge_self (a : ℕ) : ownerCodeMerge a a = a := by by_cases ha : a = 0 <;> simp [ownerCodeMerge, ha]
theorem ownerCodeMerge_repeat (p c : ℕ) : ownerCodeMerge (ownerCodeMerge c p) p = ownerCodeMerge c p := by
  rw [ownerCodeMerge_assoc, ownerCodeMerge_self]

def arrayRead (a : Array ℕ) (j : ℕ) : ℕ := a[j]?.getD 0
def arrayWrite (f : ℕ → ℕ → ℕ) (j : ℕ) (a : Array ℕ) : Array ℕ := a.setIfInBounds j (f j (arrayRead a j))
def arrayVisits (f : ℕ → ℕ → ℕ) : List ℕ → Array ℕ → Array ℕ
  | [], a => a | j :: js, a => arrayVisits f js (arrayWrite f j a)

@[simp] theorem arrayVisits_size (f : ℕ → ℕ → ℕ) (js : List ℕ) (a : Array ℕ) : (arrayVisits f js a).size = a.size := by
  induction js generalizing a with | nil => rfl | cons j js ih =>
    simpa only [arrayVisits, arrayWrite, Array.size_setIfInBounds] using ih (arrayWrite f j a)

private theorem arrayRead_arrayVisits (f : ℕ → ℕ → ℕ) (hf : ∀ j c, f j (f j c) = f j c)
    (js : List ℕ) (a : Array ℕ) (j : ℕ) (hj : j < a.size) :
    arrayRead (arrayVisits f js a) j = if j ∈ js then f j (arrayRead a j) else arrayRead a j := by
  have hrw : ∀ (i : ℕ) (b : Array ℕ), j < b.size →
      arrayRead (arrayWrite f i b) j = if i = j then f j (arrayRead b j) else arrayRead b j := fun i b hjb => by
    by_cases h : i = j
    · subst i; simp [arrayWrite, arrayRead, hjb]
    · simp [arrayWrite, arrayRead, h]
  induction js generalizing a with | nil => simp [arrayVisits] | cons i js ih =>
    rw [arrayVisits, ih (arrayWrite f i a) (by unfold arrayWrite; rw [Array.size_setIfInBounds]; exact hj), hrw i a hj]
    by_cases hi : i = j
    · subst i; by_cases hm : j ∈ js <;> simp [hm, hf]
    · by_cases hm : j ∈ js <;> simp [hi, Ne.symm hi, hm]

private def readListCode : List ℕ → ℕ → ℕ | [], _ => 0 | c :: _, 0 => c | _ :: cs, j + 1 => readListCode cs j

private theorem arrays_eq_of_reads (a b : Array ℕ) (hlen : a.size = b.size)
    (hread : ∀ j, j < a.size → arrayRead a j = arrayRead b j) : a = b := by
  have hget : ∀ (cs : List ℕ) (j : ℕ), readListCode cs j = cs[j]?.getD 0 := fun cs => by
    induction cs with | nil => intro _; rfl | cons c cs ih => intro j; cases j <;> simp [readListCode, ih]
  have hlist : ∀ xs ys : List ℕ, xs.length = ys.length →
      (∀ j, j < xs.length → readListCode xs j = readListCode ys j) → xs = ys := fun xs => by
    induction xs with | nil => intro ys hl _; cases ys <;> simp_all | cons x xs ih =>
      intro ys hl hr; cases ys with | nil => simp at hl | cons y ys =>
        rw [show x = y from hr 0 (by simp), ih ys (by simpa using hl) (fun j hj => hr (j + 1) (by simpa using hj))]
  apply Array.toList_inj.mp; apply hlist a.toList b.toList (by simpa [Array.length_toList] using hlen)
  intro j hj; rw [show readListCode a.toList j = arrayRead a j by simp [hget, arrayRead],
    show readListCode b.toList j = arrayRead b j by simp [hget, arrayRead]]
  exact hread j (by simpa [Array.length_toList] using hj)

def sparseStageVisit (p : ℕ) (indices : List ℕ) (a : Array ℕ) : Array ℕ := arrayVisits (fun _ c => ownerCodeMerge c p) indices a
def denseStageVisit (p : ℕ) (hit : ℕ → ℕ → Bool) (lo : ℕ) (a : Array ℕ) : Array ℕ :=
  arrayVisits (fun j c => if hit p (lo + j) then ownerCodeMerge c p else c) (List.range a.size) a
@[simp] theorem sparseStageVisit_size (p : ℕ) (indices : List ℕ) (a : Array ℕ) : (sparseStageVisit p indices a).size = a.size := by simp [sparseStageVisit]
theorem sparseStageVisit_read (p : ℕ) (indices : List ℕ) (a : Array ℕ) (j : ℕ) (hj : j < a.size) :
    arrayRead (sparseStageVisit p indices a) j = if j ∈ indices then ownerCodeMerge (arrayRead a j) p else arrayRead a j :=
  arrayRead_arrayVisits _ (fun _ c => ownerCodeMerge_repeat p c) indices a j hj
theorem sparseStageVisit_duplicate (p : ℕ) (xs : List ℕ) (a : Array ℕ) :
    sparseStageVisit p (xs ++ xs) a = sparseStageVisit p xs a := by
  apply arrays_eq_of_reads _ _ (by simp); intro j hj; have ha : j < a.size := by simpa using hj
  rw [sparseStageVisit_read p (xs ++ xs) a j ha, sparseStageVisit_read p xs a j ha]; simp
theorem sparseStageVisit_eq_dense (p : ℕ) (indices : List ℕ) (a : Array ℕ) (hit : ℕ → ℕ → Bool) (lo : ℕ)
    (hc : ∀ j, j < a.size → (j ∈ indices ↔ hit p (lo + j) = true)) :
    sparseStageVisit p indices a = denseStageVisit p hit lo a := by
  apply arrays_eq_of_reads _ _ (by simp [denseStageVisit]); intro j hj; have ha : j < a.size := by simpa using hj
  rw [sparseStageVisit_read p indices a j ha]; unfold denseStageVisit
  rw [arrayRead_arrayVisits _ (fun k c => by cases hit p (lo + k) <;> simp [ownerCodeMerge_repeat]) _ a j ha]; simp [ha, hc j ha]

def sparseSweep (ps : List ℕ) (indices : ℕ → List ℕ) (a : Array ℕ) : Array ℕ := ps.foldl (fun b p => sparseStageVisit p (indices p) b) a
def denseSweep (ps : List ℕ) (hit : ℕ → ℕ → Bool) (lo : ℕ) (a : Array ℕ) : Array ℕ := ps.foldl (fun b p => denseStageVisit p hit lo b) a
def sparseRun (ps : List ℕ) (indices : ℕ → List ℕ) (n : ℕ) : Array ℕ := sparseSweep ps indices (Array.replicate n 0)
def denseRun (ps : List ℕ) (hit : ℕ → ℕ → Bool) (lo n : ℕ) : Array ℕ := denseSweep ps hit lo (Array.replicate n 0)

theorem sparseSweep_eq_dense (ps : List ℕ) (indices : ℕ → List ℕ) (hit : ℕ → ℕ → Bool) (lo : ℕ) (a : Array ℕ)
    (hc : ∀ p ∈ ps, ∀ j, j < a.size → (j ∈ indices p ↔ hit p (lo + j) = true)) :
    sparseSweep ps indices a = denseSweep ps hit lo a := by
  induction ps generalizing a with | nil => rfl | cons p ps ih =>
    have hp := sparseStageVisit_eq_dense p (indices p) a hit lo (hc p List.mem_cons_self)
    change sparseSweep ps indices (sparseStageVisit p (indices p) a) = denseSweep ps hit lo (denseStageVisit p hit lo a)
    rw [ih (sparseStageVisit p (indices p) a) (fun q hq j hj => hc q (List.mem_cons_of_mem p hq) j (by simpa using hj)), hp]

def foldOwnerCodes (stages : List ℕ) (hit : ℕ → Bool) (init : ℕ) : ℕ :=
  stages.foldl (fun c p => if hit p then ownerCodeMerge c p else c) init

private theorem denseSweep_read (ps : List ℕ) (hit : ℕ → ℕ → Bool) (lo : ℕ) (a : Array ℕ) (j : ℕ) (hj : j < a.size) :
    arrayRead (denseSweep ps hit lo a) j = foldOwnerCodes ps (fun p => hit p (lo + j)) (arrayRead a j) := by
  induction ps generalizing a with | nil => rfl | cons p ps ih =>
    have hd_sz : (denseStageVisit p hit lo a).size = a.size := by simp [denseStageVisit]
    have hd_rd : arrayRead (denseStageVisit p hit lo a) j =
        if hit p (lo + j) then ownerCodeMerge (arrayRead a j) p else arrayRead a j := by
      unfold denseStageVisit
      rw [arrayRead_arrayVisits _ (fun k c => by cases hit p (lo + k) <;> simp [ownerCodeMerge_repeat]) _ a j hj]; simp [hj]
    change arrayRead (denseSweep ps hit lo (denseStageVisit p hit lo a)) j =
      foldOwnerCodes ps (fun q => hit q (lo + j)) (if hit p (lo + j) then ownerCodeMerge (arrayRead a j) p else arrayRead a j)
    rw [ih (denseStageVisit p hit lo a) (hd_sz ▸ hj), hd_rd]

private theorem foldOwnerCodes_eq_finset_min (stages : List ℕ) (hit : ℕ → Bool) (init : ℕ) (hpos : ∀ p ∈ stages, 0 < p) :
    foldOwnerCodes stages hit init =
      ownerCodeMerge init (if h : (stages.toFinset.filter (fun p => hit p = true)).Nonempty then
        (stages.toFinset.filter (fun p => hit p = true)).min' h else 0) := by
  induction stages generalizing init with
  | nil => simp [foldOwnerCodes]
  | cons p ps ih =>
    have hps_pos : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
    have hp_pos : 0 < p := hpos p List.mem_cons_self
    set H := ps.toFinset.filter (fun q => hit q = true); set H' := (p :: ps).toFinset.filter (fun q => hit q = true)
    change foldOwnerCodes ps hit (if hit p then ownerCodeMerge init p else init) = _; rw [ih _ hps_pos]
    by_cases hp_hit : hit p = true
    · have hH'_eq : H' = insert p H := by
        ext q; simp only [H', H, List.toFinset_cons, Finset.filter_insert, hp_hit, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
      have hne' : H'.Nonempty := ⟨p, hH'_eq ▸ Finset.mem_insert_self p H⟩
      rw [hp_hit]; simp only [↓reduceIte, hne', ↓reduceDIte]; rw [ownerCodeMerge_assoc]; congr 1
      by_cases hH : H.Nonempty
      · simp only [hH, ↓reduceDIte]
        have hmin_pos : 0 < H.min' hH := hps_pos _ (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem H hH)).1)
        have hmin_eq : min p (H.min' hH) = H'.min' hne' := le_antisymm
          (let hm := Finset.min'_mem H' hne'; (Finset.mem_insert.mp (hH'_eq ▸ hm)).elim
            (fun e => e ▸ min_le_left _ _) fun h => (min_le_right _ _).trans (Finset.min'_le H _ h))
          (le_min (Finset.min'_le H' p (hH'_eq ▸ Finset.mem_insert_self p H))
            (Finset.min'_le H' _ (hH'_eq ▸ Finset.mem_insert_of_mem (Finset.min'_mem H hH))))
        unfold ownerCodeMerge; simp only [Nat.ne_of_gt hp_pos, ↓reduceIte, Nat.ne_of_gt hmin_pos, hmin_eq]
      · simp only [hH, ↓reduceDIte, ownerCodeMerge_zero_right]
        have hsing : H' = {p} := by rw [hH'_eq, Finset.not_nonempty_iff_eq_empty.mp hH]; rfl
        simp_rw [hsing, Finset.min'_singleton]
    · have hp_f : hit p = false := Bool.eq_false_iff.mpr hp_hit
      have hH'_eq : H' = H := by
        ext q; simp only [H', H, List.toFinset_cons, Finset.filter_insert, hp_f, Bool.false_eq_true, ↓reduceIte]
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte, hH'_eq]

private theorem minFac_mem_modularActiveOddStages {M x : ℕ}
    (hx3 : 3 ≤ x) (hx2M : x ≤ 2 * M) (hx_odd : x % 2 = 1) (hx_np : ¬ Nat.Prime x) :
    x.minFac ∈ modularActiveOddStages M ∧ (qrEncode x x.minFac).2 = 0 ∧ x.minFac < x := by
  have hm_pr : Nat.Prime x.minFac := Nat.minFac_prime (by linarith)
  have hm_dvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hm_ne2 : x.minFac ≠ 2 := fun h2 => by linarith [Nat.mod_eq_zero_of_dvd (h2 ▸ hm_dvd)]
  obtain ⟨_, hm_sq⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec (by linarith) hx_np
  have hm_le : x.minFac ≤ Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) := hm_sq.trans (by
    rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt, Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]; exact Nat.sqrt_le_sqrt hx2M)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_ne hm_pr.two_le hm_ne2.symm), hm_le⟩, hm_pr⟩,
    Nat.mod_eq_zero_of_dvd hm_dvd, lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun heq => hx_np (heq ▸ hm_pr)⟩

/-- **Soundness wrt `#072` `modularActiveOddStages` and `#067` `omcStrictFirstOwnerSlice`.** -/
theorem sparseRun_sound_modularActiveOddStages_and_firstOwnerSlice
    {M : ℕ} (hM : 3 ≤ M) (ps : List ℕ) (hps_mem : ∀ p, p ∈ ps ↔ p ∈ modularActiveOddStages M)
    (indices : ℕ → List ℕ) (hidx : ∀ p ∈ ps, ∀ j < rowCount M, (j ∈ indices p ↔ properPairRayHit M p j = true))
    {j : ℕ} (hj : j < rowCount M) :
    let code := arrayRead (sparseRun ps indices (rowCount M)) j
    let R := offsetAt M j
    let H := (modularActiveOddStages M).filter (fun q => omcProperPairedAt M q R)
    code = (if h : H.Nonempty then H.min' h else 0) ∧
    (code = 0 ↔ Nat.Prime (M - R) ∧ Nat.Prime (M + R)) ∧
    (0 < code → code ∈ modularActiveOddStages M ∧ R ∈ modularNewHitsOdd M code) ∧
    (0 < code → Nat.Prime (M - R) → 1 ≤ R → M - R ∈ omcStrictFirstOwnerSlice M code) := by
  dsimp only; set R := offsetAt M j; set P_M := modularActiveOddStages M; set H := P_M.filter (fun q => omcProperPairedAt M q R)
  have hps_pos : ∀ p ∈ ps, 0 < p := fun p hp => ((Finset.mem_filter.mp ((hps_mem p).mp hp)).2).pos
  have hrun_eq : sparseRun ps indices (rowCount M) = denseRun ps (properPairRayHit M) 0 (rowCount M) :=
    sparseSweep_eq_dense ps indices (properPairRayHit M) 0 _ fun p hp k hk => by
      simpa [Nat.zero_add] using hidx p hp k (by simpa [Array.size_replicate] using hk)
  have hread0 : arrayRead (Array.replicate (rowCount M) 0) j = 0 := by
    unfold arrayRead; have hlt : j < (Array.replicate (rowCount M) 0).size := by simpa [Array.size_replicate] using hj
    rw [Array.getElem?_eq_getElem hlt]; simp
  have hH_eq : ps.toFinset.filter (fun p => properPairRayHit M p (0 + j) = true) = H := by
    ext q; simp only [H, P_M, R, Finset.mem_filter, List.mem_toFinset, hps_mem, Nat.zero_add, properPairRayHit_iff_omcProperPairedAt]
  have hcode : arrayRead (sparseRun ps indices (rowCount M)) j = if h : H.Nonempty then H.min' h else 0 := by
    rw [hrun_eq]; unfold denseRun
    rw [denseSweep_read ps (properPairRayHit M) 0 _ j (by simpa [Array.size_replicate] using hj), hread0,
      foldOwnerCodes_eq_finset_min ps _ 0 hps_pos, ownerCodeMerge_zero_left]
    simp_rw [hH_eq]
  have hR_mem := (offsetAt_bounds hM hj).2.2
  obtain ⟨_, _, hlo3, hhi3, hhi2M, _, _, hlo_odd, hhi_odd⟩ :=
    LimitsAndBounds.LPFownershipRules.mem_midpointOddRadiusFinset_bounds hR_mem
  have hzero_iff : (if h : H.Nonempty then H.min' h else 0) = 0 ↔ Nat.Prime (M - R) ∧ Nat.Prime (M + R) := by
    refine ⟨fun h0 => ?_, fun ⟨hplo, hphi⟩ => ?_⟩
    · have hH_empty : ¬ H.Nonempty := fun hne => by
        simp only [hne, ↓reduceDIte] at h0; linarith [((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem H hne)).1).2).two_le]
      by_contra hnot; by_cases hplo : Nat.Prime (M - R)
      · obtain ⟨hm_in, hmod, hlt⟩ := minFac_mem_modularActiveOddStages hhi3 hhi2M hhi_odd (fun hp => hnot ⟨hplo, hp⟩)
        exact hH_empty ⟨(M + R).minFac, Finset.mem_filter.mpr ⟨hm_in, Or.inr ⟨hmod, hlt⟩⟩⟩
      · obtain ⟨hm_in, hmod, hlt⟩ := minFac_mem_modularActiveOddStages hlo3 ((Nat.sub_le M R).trans (by linarith : M ≤ 2 * M)) hlo_odd hplo
        exact hH_empty ⟨(M - R).minFac, Finset.mem_filter.mpr ⟨hm_in, Or.inl ⟨hmod, hlt⟩⟩⟩
    · have hH_empty : ¬ H.Nonempty := fun ⟨q, hq⟩ => by
        obtain ⟨hq_in, hprop⟩ := Finset.mem_filter.mp hq; have hq_pr := (Finset.mem_filter.mp hq_in).2
        rcases hprop with ⟨hmod, _⟩ | ⟨hmod, _⟩
        · rcases hplo.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> linarith [hq_pr.two_le]
        · rcases hphi.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> linarith [hq_pr.two_le]
      simp only [hH_empty, ↓reduceDIte]
  refine ⟨hcode, hcode ▸ hzero_iff, ?_, ?_⟩
  · intro hpos; rw [hcode] at hpos ⊢
    have hne : H.Nonempty := by by_contra hno; simp only [hno, ↓reduceDIte] at hpos; exact Nat.lt_irrefl 0 hpos
    simp only [hne, ↓reduceDIte]; obtain ⟨hq₀_in, hq₀_prop⟩ := Finset.mem_filter.mp (Finset.min'_mem H hne)
    exact ⟨hq₀_in, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hR_mem, fun q hq hlt hqp =>
      not_le_of_gt hlt (Finset.min'_le H q (Finset.mem_filter.mpr ⟨hq, hqp⟩))⟩, Finset.mem_filter.mpr ⟨hR_mem, hq₀_prop⟩⟩⟩
  · intro hpos hplo hR1; rw [hcode] at hpos ⊢
    have hne : H.Nonempty := by by_contra hno; simp only [hno, ↓reduceDIte] at hpos; exact Nat.lt_irrefl 0 hpos
    simp only [hne, ↓reduceDIte]; set q₀ := H.min' hne
    obtain ⟨hq₀_in, hq₀_prop⟩ := Finset.mem_filter.mp (Finset.min'_mem H hne); have hq₀_pr := (Finset.mem_filter.mp hq₀_in).2
    have hhi_prop : (qrEncode (M + R) q₀).2 = 0 ∧ q₀ < M + R := hq₀_prop.elim
      (fun ⟨hmod, _⟩ => False.elim ((hplo.eq_one_or_self_of_dvd q₀ (Nat.dvd_of_mod_eq_zero hmod)).elim
        (fun _ => by linarith [hq₀_pr.two_le]) (fun _ => by linarith))) id
    have hhi_np : ¬ Nat.Prime (M + R) := fun hp =>
      (hp.eq_one_or_self_of_dvd q₀ (Nat.dvd_of_mod_eq_zero hhi_prop.1)).elim
        (fun _ => by linarith [hq₀_pr.two_le]) (fun _ => by linarith [hhi_prop.2])
    have hlpf_eq : LimitsAndBounds.LPFownershipRules.lpfOf (M + R) = q₀ := by
      apply le_antisymm (Nat.minFac_le_of_dvd hq₀_pr.two_le (Nat.dvd_of_mod_eq_zero hhi_prop.1)); by_contra hlt_min
      obtain ⟨hm_in, hmod, hm_lt⟩ := minFac_mem_modularActiveOddStages hhi3 hhi2M hhi_odd hhi_np
      exact hlt_min (Finset.min'_le H (M + R).minFac (Finset.mem_filter.mpr ⟨hm_in, Or.inr ⟨hmod, hm_lt⟩⟩))
    have h2M_sub : 2 * M - (M - R) = M + R := Nat.sub_eq_of_eq_add (by linarith)
    have hsrc : M - R ∈ omcStrictOddPrimeSources M :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo3, Nat.le_sub_of_add_le (by linarith)⟩, hplo⟩
    exact Finset.mem_filter.mpr ⟨hsrc, h2M_sub ▸ ⟨by linarith, hhi_np⟩, h2M_sub ▸ hlpf_eq⟩

-- SECTION 3: ASSOCIATIVE/COMMUTATIVE `OMCSegmentSummary` MONOID FOLD
structure OMCSegment where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  deriving DecidableEq, Repr

def OMCSegment.indices (s : OMCSegment) : Finset ℕ := Finset.Ico s.lo s.hi
def wholeOMCSegment (M : ℕ) : OMCSegment := ⟨0, rowCount M, Nat.zero_le _⟩
theorem wholeOMCSegment_indices (M : ℕ) : (wholeOMCSegment M).indices = Finset.range (rowCount M) := by
  unfold wholeOMCSegment OMCSegment.indices; ext x; simp [Finset.mem_range]
def ValidOMCPartition (M : ℕ) (segments : List OMCSegment) : Prop :=
  (∀ s ∈ segments, s.hi ≤ rowCount M) ∧ segments.Pairwise (fun a b => Disjoint a.indices b.indices) ∧
  (∀ j, j < rowCount M ↔ ∃ s ∈ segments, j ∈ s.indices)

structure OMCSegmentSummary where
  rows : ℕ
  unhit : ℕ
  owners : ℕ → ℕ
  depths : ℕ → ℕ

def emptySummary : OMCSegmentSummary := ⟨0, 0, fun _ => 0, fun _ => 0⟩
def mergeSummary (a b : OMCSegmentSummary) : OMCSegmentSummary :=
  ⟨a.rows + b.rows, a.unhit + b.unhit, fun p => a.owners p + b.owners p, fun d => a.depths d + b.depths d⟩
theorem mergeSummary_comm (a b : OMCSegmentSummary) : mergeSummary a b = mergeSummary b a := by cases a; cases b; simp [mergeSummary, Nat.add_comm]
theorem mergeSummary_assoc (a b c : OMCSegmentSummary) : mergeSummary (mergeSummary a b) c = mergeSummary a (mergeSummary b c) := by
  cases a; cases b; cases c; simp [mergeSummary, Nat.add_assoc]
theorem mergeSummary_empty_left (a : OMCSegmentSummary) : mergeSummary emptySummary a = a := by cases a; simp [mergeSummary, emptySummary]
theorem mergeSummary_empty_right (a : OMCSegmentSummary) : mergeSummary a emptySummary = a := by rw [mergeSummary_comm, mergeSummary_empty_left]

def firstPairOwner (M : ℕ) (P : Finset ℕ) (j : ℕ) : ℕ :=
  let H := P.filter (fun q => omcProperPairedAt M q (offsetAt M j)); if h : H.Nonempty then H.min' h else 0
def hitPairDepth (M : ℕ) (P : Finset ℕ) (j : ℕ) : ℕ := (P.filter (fun q => omcProperPairedAt M q (offsetAt M j))).card
def summarizeOMCSegment (M : ℕ) (P : Finset ℕ) (s : OMCSegment) : OMCSegmentSummary :=
  ⟨s.indices.card, (s.indices.filter (fun j => hitPairDepth M P j = 0)).card,
   fun p => (s.indices.filter (fun j => firstPairOwner M P j = p ∧ 0 < p)).card,
   fun d => (s.indices.filter (fun j => hitPairDepth M P j = d)).card⟩
def foldOMCSummaries (M : ℕ) (P : Finset ℕ) (segments : List OMCSegment) : OMCSegmentSummary :=
  (segments.map (summarizeOMCSegment M P)).foldr mergeSummary emptySummary

private theorem foldOMCSummaries_fields (M : ℕ) (P : Finset ℕ) (segments : List OMCSegment) (p d : ℕ) :
    (foldOMCSummaries M P segments).rows = (segments.map (fun s => (summarizeOMCSegment M P s).rows)).sum ∧
    (foldOMCSummaries M P segments).unhit = (segments.map (fun s => (summarizeOMCSegment M P s).unhit)).sum ∧
    (foldOMCSummaries M P segments).owners p = (segments.map (fun s => (summarizeOMCSegment M P s).owners p)).sum ∧
    (foldOMCSummaries M P segments).depths d = (segments.map (fun s => (summarizeOMCSegment M P s).depths d)).sum := by
  induction segments with
  | nil => simp only [foldOMCSummaries, List.map_nil, List.foldr_nil, List.sum_nil, emptySummary, and_self]
  | cons s rest ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    simp only [foldOMCSummaries, List.map_cons, List.foldr_cons, mergeSummary, List.sum_cons] at h1 h2 h3 h4 ⊢
    exact ⟨congrArg (_ + ·) h1, congrArg (_ + ·) h2, congrArg (_ + ·) h3, congrArg (_ + ·) h4⟩

/-- **Universal Disjoint-Cover Summation Law:** any row weight `f` adds over any disjoint cover. -/
theorem sum_over_omcSegments_eq_sum_over_domain (f : ℕ → ℕ) :
    ∀ (segments : List OMCSegment) (U : Finset ℕ),
      segments.Pairwise (fun a b => Disjoint a.indices b.indices) →
      (∀ j, j ∈ U ↔ ∃ s ∈ segments, j ∈ s.indices) →
      (segments.map (fun s => ∑ j ∈ s.indices, f j)).sum = ∑ j ∈ U, f j
  | [], U, _, hcov => by
    have hU : U = ∅ := by
      ext j
      refine ⟨fun hj => ?_, fun hj => ?_⟩
      · obtain ⟨s, hs, _⟩ := (hcov j).1 hj
        simp at hs
      · simp at hj
    simp only [hU, List.map_nil, List.sum_nil, Finset.sum_empty]
  | s :: rest, U, hpw, hcov => by
    rw [List.pairwise_cons] at hpw; obtain ⟨hhead, htail⟩ := hpw
    have hsub : s.indices ⊆ U := fun j hj => (hcov j).2 ⟨s, List.mem_cons_self, hj⟩
    have hcov' : ∀ j, j ∈ U \ s.indices ↔ ∃ b ∈ rest, j ∈ b.indices := fun j => by
      refine ⟨fun hj => ?_, fun ⟨b, hb, hjb⟩ => ?_⟩
      · rw [Finset.mem_sdiff] at hj; obtain ⟨x, hx, hjx⟩ := (hcov j).1 hj.1
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact absurd hjx hj.2
        · exact ⟨x, hx', hjx⟩
      · exact Finset.mem_sdiff.mpr ⟨(hcov j).2 ⟨b, List.mem_cons_of_mem s hb, hjb⟩, fun hjs => Finset.disjoint_left.1 (hhead b hb) hjs hjb⟩
    have hdisj : Disjoint s.indices (U \ s.indices) := Finset.disjoint_left.2 fun _ ha ha' => (Finset.mem_sdiff.1 ha').2 ha
    simp only [List.map_cons, List.sum_cons]
    rw [sum_over_omcSegments_eq_sum_over_domain f rest (U \ s.indices) htail hcov', ← Finset.sum_union hdisj, Finset.union_sdiff_of_subset hsub]

theorem segmented_equals_whole (M : ℕ) (P : Finset ℕ) (segments : List OMCSegment) (h : ValidOMCPartition M segments) :
    foldOMCSummaries M P segments = summarizeOMCSegment M P (wholeOMCSegment M) := by
  have hcov : ∀ j, j ∈ Finset.range (rowCount M) ↔ ∃ s ∈ segments, j ∈ s.indices := fun j => by rw [Finset.mem_range]; exact h.2.2 j
  have hext : ∀ {a b : OMCSegmentSummary}, a.rows = b.rows → a.unhit = b.unhit →
      (∀ p, a.owners p = b.owners p) → (∀ d, a.depths d = b.depths d) → a = b := by
    intro a b hr hu ho hd; cases a; cases b; simp only [OMCSegmentSummary.mk.injEq]; exact ⟨hr, hu, funext ho, funext hd⟩
  have hsum : ∀ Q : ℕ → Prop, [DecidablePred Q] →
      (segments.map (fun s => (s.indices.filter Q).card)).sum = ((wholeOMCSegment M).indices.filter Q).card := fun Q _ => by
    simp only [wholeOMCSegment_indices, Finset.card_filter]; exact sum_over_omcSegments_eq_sum_over_domain _ segments _ h.2.1 hcov
  refine hext ?_ ?_ (fun p => ?_) (fun d => ?_)
  · rw [(foldOMCSummaries_fields M P segments 0 0).1]; simp only [summarizeOMCSegment, wholeOMCSegment_indices, Finset.card_eq_sum_ones]
    exact sum_over_omcSegments_eq_sum_over_domain _ segments _ h.2.1 hcov
  · rw [(foldOMCSummaries_fields M P segments 0 0).2.1]; exact hsum _
  · rw [(foldOMCSummaries_fields M P segments p 0).2.2.1]; exact hsum _
  · rw [(foldOMCSummaries_fields M P segments 0 d).2.2.2]; exact hsum _

theorem summary_partition_independent (M : ℕ) (P : Finset ℕ) (segs₁ segs₂ : List OMCSegment)
    (h₁ : ValidOMCPartition M segs₁) (h₂ : ValidOMCPartition M segs₂) : foldOMCSummaries M P segs₁ = foldOMCSummaries M P segs₂ := by
  rw [segmented_equals_whole M P segs₁ h₁, segmented_equals_whole M P segs₂ h₂]

theorem foldl_segments_eq_whole (M : ℕ) (P : Finset ℕ) (segments : List OMCSegment) (h : ValidOMCPartition M segments) :
    (segments.map (summarizeOMCSegment M P)).foldl mergeSummary emptySummary = summarizeOMCSegment M P (wholeOMCSegment M) := by
  have hfold : ∀ (l : List OMCSegmentSummary) (init : OMCSegmentSummary),
      l.foldl mergeSummary init = mergeSummary init (l.foldr mergeSummary emptySummary) := fun l => by
    induction l with
    | nil => intro init; simp [mergeSummary_empty_right]
    | cons a rest ih => intro init; simp only [List.foldl_cons, List.foldr_cons, ih, mergeSummary_assoc]
  show (segments.map (summarizeOMCSegment M P)).foldl mergeSummary emptySummary = _
  rw [hfold, mergeSummary_empty_left]; exact segmented_equals_whole M P segments h

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPairedPeriodicMaskAndSparseSweepEngine
