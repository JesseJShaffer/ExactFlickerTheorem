module

public import Goldbach.Research.JhObstruction.JhWide
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


open ExactSpecies.PrimeEX.DehydratingPrimeEx
open LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds LimitsAndBounds.GPFownershipRules
open FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)

/-- Survivors of the early clock pass, excluding physical squares. -/
def postHead (S : Finset ℕ) (W z : ℕ) :=
  letI : DecidablePred (fun x => ∀ p ∈ Finset.Icc 2 z, p.Prime → x ∉ gridHits S W p) :=
    fun _ => by infer_instance
  (nonsquares S).filter (fun x => ∀ p ∈ Finset.Icc 2 z, p.Prime → x ∉ gridHits S W p)

/-- At a dead residual row the indexed record is pure P-2 and both
sources exceed the early cutoff. The diagonal shear sees the same owner. -/
theorem postHead_composite {W t h U z x : ℕ} {S : Finset ℕ} (hw : 2 ≤ W)
    (he : 2 ∣ W) (ht : 1 ≤ t) (hs : S ⊆ board W t h) (hu : ∀ y ∈ S, y ≤ U)
    (hc : U < (z+1)*(z+1)*(z+1)) (hx : x ∈ postHead S W z) (hn : ¬ x.Prime) :
    z < lpfOf x ∧ sourceCount x = 2 ∧
    lpfOf x ∣ x % W + W * ((x / W) % lpfOf x) := by
  obtain ⟨ha,hgrid⟩ := Finset.mem_filter.mp hx
  have hb := (Finset.mem_filter.mp ha).1
  have hco : IsProperComposite x := ⟨(board_lower hw ht (hs hb)).2,hn⟩
  have hp := (composite_lpfOf_le_lpfCofactor hco).1
  have hm : x ∈ screened (nonsquares S) (lpfOf x) U :=
    (screened_iff_owner hp (hu x hb)).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,hco⟩,rfl⟩)
  have hz : z < lpfOf x := by
    apply lt_of_not_ge
    intro hle
    apply hgrid _ (Finset.mem_Icc.mpr ⟨hp.two_le,hle⟩) hp
    rw [grid_hits_exact S (by linarith) hp]
    exact Finset.mem_filter.mpr ⟨hb,(Finset.mem_filter.mp (screened_subset_hits _ _ _ hm)).2⟩
  have hpr := terminal_pincer hp (board_odd he (hs hb)) (hu x hb) hc hz hm
  exact ⟨hz,pure_sourceCount hpr.2.2.1,(owner_grid_shear (by linarith : 0 < W) hp hm).1⟩

/-- Move the first eligible source to the new bank without changing W or
the lane. Both product inequalities hold on the very same addresses. -/
theorem promoted_column_birth {n m W t h U z : ℕ} {S T : Finset ℕ}
    (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t) (hh : h ≤ genPrimeAt (n+1))
    (hs : S ⊆ board W t h) (hu : ∀ x ∈ S, x ≤ U) (hc : U < (z+1)*(z+1)*(z+1))
    (hm : ∀ a, a.Prime → z < a → genPrimeAt m ≤ a)
    (ha : T ⊆ postHead S W z) (hr : ∀ x ∈ T, ∀ y ∈ T, x % W = y % W)
    (hd : ∀ x ∈ T, ¬ x.Prime) :
    max (korialPrimeProdNat (n+1) (2*T.card)) (korialPrimeProdNat m (2*T.card)) ≤
      ∏ x ∈ T, x := by
  subst W
  obtain ⟨hw,_,hf⟩ := stage_floor n
  have hsub : T ⊆ board (generatedStage n).primorial t h :=
    fun _ hx => hs (Finset.mem_filter.mp (Finset.mem_filter.mp (ha hx)).1).1
  have hdis := column_support hw ht hf hh hsub hr
  have hl : ∀ x ∈ T, 1 ≤ x := fun x hx => Nat.le_of_lt (board_lower hw ht (hsub hx)).2
  have hrow := fun x hx => postHead_composite hw (generated_even n) ht hs hu hc (ha hx) (hd x hx)
  have he : ∑ x ∈ T, sourceCount x = 2*T.card := by
    rw [Finset.sum_congr (s₂ := T) (g := fun _ => 2) rfl (fun x hx => (hrow x hx).2.1)]
    simp [mul_comm]
  have horig := column_korial_birth ht hh hsub hr
  rw [he] at horig
  apply max_le horig
  have hsize : (T.biUnion primeSupportFinset).card = 2*T.card := by
    rw [← he,Finset.card_biUnion hdis]
    exact Finset.sum_congr rfl fun x hx => (sourceCount_eq (hl x hx)).symm
  have hbank : ∀ p ∈ T.biUnion primeSupportFinset, p.Prime ∧ nativePrimeAt m ≤ p := by
    intro p hp
    obtain ⟨x,hx,hdv⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpr,hpx⟩ := (mem_primeSupportFinset_iff (hl x hx)).mp hdv
    rw [← genPrimeAt_eq_nativePrimeAt]
    exact ⟨hpr,hm _ hpr ((hrow x hx).1.trans_le (Nat.minFac_le_of_dvd hpr.two_le hpx))⟩
  refine (korialPrimeProdNat_le_prod_primes _ _ _ hbank hsize).trans ?_
  rw [Finset.prod_biUnion hdis]
  exact Finset.prod_le_prod fun x hx => prod_primeSupportFinset_le_self (hl x hx)

def postColumn (S : Finset ℕ) (W z r : ℕ) :=
  (postHead S W z).filter (fun x => x % W = r)

def forcedColumns (S : Finset ℕ) (W z m : ℕ) :=
  (Finset.range W).filter fun r =>
    let T := postColumn S W z r
    (∏ x ∈ T, x) < korialPrimeProdNat m (2*T.card)

/-- Charge one surviving prime per forced column. This bound does not
read the prime status of any candidate cofactor above the cutoff. -/
theorem forced_column_floor {n m W t h U z : ℕ} {S : Finset ℕ}
    (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t) (hh : h ≤ genPrimeAt (n+1))
    (hs : S ⊆ board W t h) (hu : ∀ x ∈ S, x ≤ U) (hc : U < (z+1)*(z+1)*(z+1))
    (hm : ∀ a, a.Prime → z < a → genPrimeAt m ≤ a) :
    (forcedColumns S W z m).card ≤ (primeLanes S).card := by
  have hw' : 2 ≤ W := hw.symm ▸ (stage_floor n).1
  refine le_trans (Finset.card_le_card (t := (primeLanes S).image (· % W)) ?_) Finset.card_image_le
  intro r hr
  have ha : postColumn S W z r ⊆ postHead S W z := Finset.filter_subset _ _
  have hcol : ∀ x ∈ postColumn S W z r, ∀ y ∈ postColumn S W z r, x % W = y % W :=
    fun _ hx _ hy => (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  by_contra hn
  have hd : ∀ x ∈ postColumn S W z r, ¬ x.Prime := by
    intro x hx hp
    have hm' := (Finset.mem_filter.mp (Finset.mem_filter.mp (ha hx)).1).1
    exact hn (Finset.mem_image.mpr ⟨x,(prime_lane_mem (board_lower hw' ht (hs hm')).2).mpr
      ⟨hm',hp⟩,(Finset.mem_filter.mp hx).2⟩)
  exact (Finset.mem_filter.mp hr).2.not_ge
    ((le_max_right _ _).trans (promoted_column_birth hw ht hh hs hu hc hm ha hcol hd))

end

end ExactFlickerTheorem.Research.FirstWave
