module

public import Goldbach.Research.JhObstruction.JhHeadTurnover
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


/-- Re-express the same physical endpoints on the next generated ruler. -/
theorem promoted_marks (W q t h : ℕ) :
    t*(q*W) = t*q*W ∧ (t+h)*(q*W) = (t*q+h*q)*W :=
  ⟨by ring,by ring⟩

theorem promoted_prime_slots {W q t : ℕ} (hw : 2 ≤ W) (hq : 2 ≤ q) (ht : 1 ≤ t) (h : ℕ) :
    blockPure (q*W) t h = blockPure W (t*q) (h*q) := by
  have hw' : 0 < W := by linarith
  have hq' : 0 < q*W := Nat.mul_pos (by linarith) hw'
  rw [← prime_fiber_count hq',← prime_fiber_count hw']
  have hn := Nat.not_prime_mul (show q ≠ 1 by linarith) (show W ≠ 1 by linarith)
  have he : spanW (q*W) t h = spanW W (t*q) (h*q) := by
    rw [spanW,spanW,(promoted_marks W q t h).1,(promoted_marks W q t h).2]
  apply congrArg Finset.card
  ext x
  constructor
  · intro hx
    obtain ⟨hb,hk⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he ▸ hl,
      Nat.Coprime.of_dvd_right (dvd_mul_left W q) hc⟩,hk⟩
  · intro hx
    obtain ⟨hb,hk⟩ := Finset.mem_filter.mp hx
    have hl : x ∈ spanW (q*W) t h := he.symm ▸ (Finset.mem_filter.mp hb).1
    have hle : q*W ≤ x :=
      (by simpa using Nat.mul_le_mul_right (q*W) ht : q*W ≤ t*(q*W)).trans (Finset.mem_Ico.mp hl).1
    have hp := (pure_one_iff_prime (by nlinarith : 2 ≤ x)).mp hk
    have hlt := lt_of_le_of_ne hle (fun h => hn (h.symm ▸ hp))
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hl,
      hp.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd hq' hd))⟩,hk⟩

theorem promoted_spill_le {q Q z Z y Y : ℕ} (hq : q ≤ Q) (hz : z ≤ Z) (hy : y ≤ Y)
    (W t h : ℕ) :
    headSpill (q*W) t h Q Z Y ≤ headSpill W (t*q) (h*q) q z y := by
  unfold headSpill stepBank pairBank cofactorBand
  rw [(promoted_marks W q t h).1,(promoted_marks W q t h).2]
  have hs : sourceBank Q ((t*q+h*q)*W-1) ⊆ sourceBank q ((t*q+h*q)*W-1) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc hq le_rfl)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hs)
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases he : p ≤ Z
  · rw [ite_eq_left he]; exact Nat.zero_le _
  rw [ite_eq_right he,ite_eq_right (show ¬p ≤ z from fun a => he (a.trans hz))]
  exact Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ (step_antitone hy))

/-- Signed lower margins can only improve on a coextensive promoted
block. Both cutoffs may increase. No upper bound on h*q is used. -/
theorem promoted_margin {W n t h z Z y Y : ℕ} (hw : W = (generatedStage n).primorial)
    (ht : 1 ≤ t) (hy : y ≤ z) (hY : Y ≤ Z) (hy' : y ≤ Y) (hz : z ≤ Z)
    (hc : (t*genPrimeAt (n+1)+h*genPrimeAt (n+1))*W-1 < (z+1)*(z+1)*(z+1)) :
    let q := genPrimeAt (n+1)
    let Q := genPrimeAt (n+2)
    headSupply W (t*q) (h*q) q z + headBill (q*W) t h Q Z Y ≤
      headSupply (q*W) t h Q Z + headBill W (t*q) (h*q) q z y := by
  let q := genPrimeAt (n+1)
  have hw' : 2 ≤ W := hw.symm ▸ (stage_floor n).1
  have hq : 2 ≤ q := (stage_floor n).2.1
  have hb : q*W = (generatedStage (n+1)).primorial := by
    rw [hw,(generatedStage_invariant n).2.2.1,(generatedStage_invariant (n+1)).2.2.1,
      genPrimorial_succ]
  have htop : (t+h)*(q*W)-1 < (Z+1)*(Z+1)*(Z+1) := by
    rw [(promoted_marks W q t h).2]
    have h1 := Nat.add_le_add_right hz 1
    exact hc.trans_le (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1)
  have h1 := cofactor_head_balance hw (by nlinarith : 1 ≤ t*q) hc hy
  have h2 := cofactor_head_balance hb ht htop hY
  have h3 := promoted_spill_le (genPrimeAt_step_lt (n+1)).le hz hy' W t h
  dsimp only at h1 h2 ⊢
  rw [promoted_prime_slots hw' hq ht] at h2
  unfold q at *
  linarith

/-- Transfer of the square-gap minimum uses every old subwave in place. -/
theorem promoted_gap_floor {W q t h : ℕ} (hw : 2 ≤ W) (hq : 2 ≤ q) (hh : 0 < h)
    (hprev : t*q < JhSq W (h*q)) : t < JhSq (q*W) h := by
  obtain ⟨ht,hb,hg,_⟩ := first_gap_obstruction (by nlinarith : 2 ≤ q*W) hh
  let j := JhSq (q*W) h
  have he := promoted_marks W q j h
  change SquareGap (q*W) j h at hg
  unfold SquareGap at hg
  rw [he.1,he.2] at hg
  change Blocked (q*W) j h at hb
  unfold Blocked spanW at hb
  rw [he.1,he.2] at hb
  apply lt_of_not_ge
  intro hj
  apply (first_gap_obstruction hw (Nat.mul_pos hh (by linarith : 0 < q))).2.2.2 (j*q)
    (Nat.mul_pos ht (by linarith)) ((Nat.mul_le_mul_right q hj).trans_lt hprev) hg hb

end

end ExactFlickerTheorem.Research.FirstWave
