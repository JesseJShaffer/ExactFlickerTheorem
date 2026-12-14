module

public import Goldbach.Research.JhObstruction.JhCapacity
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource

open ExactSpecies.RSC_canonicalDefinitions ExactSpecies.PrimeEX.DehydratingPrimeEx
open LimitsAndBounds.GPFownershipRules LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
open Topologies.Domains.ExactExponentDomains_PrimeEx
open FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)
open FlickerWaveform.ExactFlicker

/-- The count of distinct contributors after removing the shared S,C register. -/
def sourceCount (x : ℕ) : ℕ :=
  let I := indexedRSC5Of x
  I.k + I.j0 + I.ell

theorem sourceCount_eq {x : ℕ} (hx : 1 ≤ x) :
    sourceCount x = (primeSupportFinset x).card :=
  (indexedRSC5_omega_and_bigOmega_conservation hx).2.2.2.2.1

theorem pure_sourceCount {x k : ℕ} (hp : IsPurePk k x) : sourceCount x = k := by
  obtain ⟨hx,hk,hj,he⟩ := hp
  have h0 := (indexedRSC5_omega_and_bigOmega_conservation hx).2.2.1
  simp only [sourceCount,hk,h0,hj,he,Nat.zero_sub,add_zero]

/-- Disjointness is for complete prime sets, even on non-squarefree rows. -/
theorem column_support {W q t h : ℕ} {S : Finset ℕ}
    (hw : 2 ≤ W) (ht : 1 ≤ t) (hf : PrefixFloor W q) (hh : h ≤ q)
    (hs : S ⊆ board W t h) (hr : ∀ x ∈ S, ∀ y ∈ S, x % W = y % W) :
    (S : Set ℕ).PairwiseDisjoint primeSupportFinset := by
  intro x hx y hy hne
  have hc := same_slot_coprime (by linarith : 0 < W) hf hh (hs hx) (hs hy) (hr x hx y hy) hne
  apply Finset.disjoint_left.mpr
  intro p hp hpy
  have hxp := (mem_primeSupportFinset_iff (Nat.le_of_lt (board_lower hw ht (hs hx)).2)).mp hp
  have hyp := (mem_primeSupportFinset_iff (Nat.le_of_lt (board_lower hw ht (hs hy)).2)).mp hpy
  exact outside_prefix hc hxp.1 hxp.2 hyp.2

/-- Simultaneous birth bound. Each column pays the product of all its
distinct contributors exactly once before repeated exponents enter. -/
theorem column_korial_birth {n t h : ℕ} {S : Finset ℕ}
    (ht : 1 ≤ t) (hh : h ≤ genPrimeAt (n + 1))
    (hs : S ⊆ board (generatedStage n).primorial t h)
    (hr : ∀ x ∈ S, ∀ y ∈ S, x % (generatedStage n).primorial =
      y % (generatedStage n).primorial) :
    korialPrimeProdNat (n + 1) (∑ x ∈ S, sourceCount x) ≤ ∏ x ∈ S, x := by
  obtain ⟨hw,_,hf⟩ := stage_floor n
  have hdis := column_support hw ht hf hh hs hr
  have hx : ∀ x ∈ S, 1 ≤ x := fun x ha => Nat.le_of_lt (board_lower hw ht (hs ha)).2
  have hsize : (S.biUnion primeSupportFinset).card = ∑ x ∈ S, sourceCount x := by
    rw [Finset.card_biUnion hdis]
    exact Finset.sum_congr rfl fun x ha => (sourceCount_eq (hx x ha)).symm
  have hbank : ∀ p ∈ S.biUnion primeSupportFinset, p.Prime ∧ nativePrimeAt (n + 1) ≤ p := by
    intro p hp
    obtain ⟨x,ha,hd⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpr,hpx⟩ := (mem_primeSupportFinset_iff (hx x ha)).mp hd
    rw [← genPrimeAt_eq_nativePrimeAt]
    exact ⟨hpr,hf p hpr (outside_prefix (Finset.mem_filter.mp (hs ha)).2 hpr hpx)⟩
  refine (korialPrimeProdNat_le_prod_primes _ _ _ hbank hsize).trans ?_
  rw [Finset.prod_biUnion hdis]
  exact Finset.prod_le_prod fun x ha => prod_primeSupportFinset_le_self (hx x ha)

theorem pure_k_birth {n t h x k : ℕ} (ht : 1 ≤ t)
    (hx : x ∈ board (generatedStage n).primorial t h) (hk : IsPurePk k x) :
    korialPrimeProdNat (n + 1) k ≤ x := by
  let W := (generatedStage n).primorial
  have hw := (stage_floor n).1
  obtain ⟨hl,_,hr⟩ := (board_grid (show 0 < W by unfold W; linarith)).mp hx
  have hs : ({x} : Finset ℕ) ⊆ board W (x / W) 1 := by
    rw [Finset.singleton_subset_iff,board_grid (by unfold W; linarith)]
    exact ⟨le_rfl,Nat.lt_succ_self _,hr⟩
  have h := column_korial_birth (ht.trans hl) (Nat.le_of_lt (stage_floor n).2.1) hs
    (by simp)
  simpa only [Finset.sum_singleton, Finset.prod_singleton,pure_sourceCount hk] using h

/-- F47, with the full indexed record as both labels. A can be the
factorial anchor while the prefix is still the W-primorial. -/
def lanes (A W : ℕ) := (Finset.range A).filter (fun r => r.Coprime W)

def rscAt (A t r : ℕ) : IndexedRSC5Tuple := indexedRSC5Of (A * t + r)

def indexedFlow (A W t : ℕ) (a b : IndexedRSC5Tuple) : ℕ :=
  (((lanes A W).filter (fun r => rscAt A t r = a)).filter
    (fun r => rscAt A (t + 1) r = b)).card

theorem indexed_F47_marginals (A W t : ℕ) (a b : IndexedRSC5Tuple) :
    (∑ v ∈ (lanes A W).image (rscAt A (t + 1)), indexedFlow A W t a v) =
      ((lanes A W).filter (fun r => rscAt A t r = a)).card ∧
    (∑ u ∈ (lanes A W).image (rscAt A t), indexedFlow A W t u b) =
      ((lanes A W).filter (fun r => rscAt A (t + 1) r = b)).card := by
  constructor
  · exact (Finset.card_eq_sum_card_fiberwise (f := rscAt A (t + 1))
      (fun r hr => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hr).1)).symm
  · symm
    refine (Finset.card_eq_sum_card_fiberwise (f := rscAt A t)
      (t := (lanes A W).image (rscAt A t)) (fun r hr =>
        Finset.mem_image_of_mem _ (Finset.mem_filter.mp hr).1)).trans ?_
    exact Finset.sum_congr rfl fun u _ => by
      simp only [indexedFlow,Finset.filter_filter,and_comm]

theorem indexed_F47_conservation {A W : ℕ} (t : ℕ) (hw : 1 ≤ W) (hd : W ∣ A) :
    (∑ u ∈ (lanes A W).image (rscAt A t), ∑ v ∈ (lanes A W).image (rscAt A (t+1)),
      indexedFlow A W t u v) = conditionalAnchorCapacity A W := by
  calc
    _ = ∑ u ∈ (lanes A W).image (rscAt A t),
        ((lanes A W).filter (fun r => rscAt A t r = u)).card :=
      Finset.sum_congr rfl fun u _ => (indexed_F47_marginals A W t u u).1
    _ = (lanes A W).card := (Finset.card_eq_sum_card_fiberwise (f := rscAt A t)
      (fun _ ha => Finset.mem_image_of_mem _ ha)).symm
    _ = _ := by
      rw [← sum_bFilterW_eq_conditionalAnchorCapacity hw hd]
      simp only [lanes, bFilterW, Nat.Coprime, beq_iff_eq, ← Finset.sum_filter,
        Finset.sum_const, smul_eq_mul, mul_one]

def pureSlots (A W t k : ℕ) : Finset ℕ :=
  letI : DecidablePred (IsPurePk k) := fun _ => by unfold IsPurePk; infer_instance
  (lanes A W).filter (fun r => IsPurePk k (A * t + r))

theorem pure_k_turnover (A W t k : ℕ) :
    (pureSlots A W (t+1) k).card + (pureSlots A W t k \ pureSlots A W (t+1) k).card =
    (pureSlots A W t k).card + (pureSlots A W (t+1) k \ pureSlots A W t k).card :=
  (wave_adjacent_flicker_net_drift_and_turnover (lanes A W)
    (pureSlots A W t k) (pureSlots A W (t+1) k) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)).1

end

end ExactFlickerTheorem.Research.FirstWave
