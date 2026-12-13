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


/-- A nested filter on the cofactor axis. The selected addresses, early
clocks and the two endpoints remain unchanged as y increases. -/
def stepBank (W t h p y : ℕ) :=
  letI : DecidablePred (fun u : ℕ => ∀ a ∈ Finset.Icc 2 y, a.Prime → ¬ a ∣ u) :=
    fun _ => by infer_instance
  (cofactorBand W t h p).filter fun u => ∀ a ∈ Finset.Icc 2 y, a.Prime → ¬ a ∣ u

theorem step_antitone {W t h p y z : ℕ} (hy : y ≤ z) :
    stepBank W t h p z ⊆ stepBank W t h p y := by
  intro u hu
  obtain ⟨hb,hf⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨hb,?_⟩
  intro a ha
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp ha
  exact hf a (Finset.mem_Icc.mpr ⟨hl,hh.trans hy⟩)

theorem step_exact {W t h p z : ℕ} (hc : (t+h)*W-1 < (z+1)*(z+1)*(z+1))
    (hz : z < p) : stepBank W t h p z = pairBank W t h p := by
  ext u
  simp only [stepBank,pairBank,Finset.mem_filter]
  apply and_congr_right
  intro hu
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hu
  have hs := (le_max_left _ _).trans hl
  have hu' : u ≤ ((t+h)*W-1)/(z+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    exact (Nat.mul_le_mul_left u hz).trans ((Nat.le_div_iff_mul_le (by linarith : 0 < p)).mp hh)
  exact (reciprocal_prime_bank hc (by linarith : z < u) (by linarith) hu').symm

theorem step_deficit_live {W t h n z y : ℕ} {S : Finset ℕ}
    (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t) (hh : h ≤ genPrimeAt (n+1))
    (hs : S ⊆ board W t h) (hc : (t+h)*W-1 < (z+1)*(z+1)*(z+1)) (hy : y ≤ z)
    (hg : wideBill (nonsquares S) W (genPrimeAt (n+1)) ((t+h)*W-1) z
        (fun p => (stepBank W t h p y).card) <
      (nonsquares S).card + earlyExtra (nonsquares S) (genPrimeAt (n+1)) ((t+h)*W-1) z) :
    ¬ Blocked W t h := by
  subst W
  obtain ⟨hw,_,hf⟩ := stage_floor n
  have hu : ∀ x ∈ S, x ≤ (t+h)*(generatedStage n).primorial-1 :=
    fun _ hx => Nat.le_sub_one_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp (hs hx)).1).2
  intro hb
  apply hg.not_ge
  apply wide_dead_demand hw ht hf hh (fun _ hx => hs (Finset.mem_filter.mp hx).1)
    (fun _ hx => hu _ (Finset.mem_filter.mp hx).1) hb
  intro p hp hz
  have hpr := (Finset.mem_filter.mp hp).2
  have hsub := (late_subset_caps (by linarith) (generated_even n) ht hs hu hc hpr hz).1
  rw [← step_exact hc hz] at hsub
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (Finset.card_le_card (step_antitone hy)))

/-- The terminal decision has no primality predicate on the wave addresses.
The only domain guard concerns the prime 2 at the very first mark of W=2. -/
theorem blocked_iff_full_step {W t h z n : ℕ}
    (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t) (ha : ¬ W.Prime ∨ 1 < t)
    (hc : (t+h)*W-1 < (z+1)*(z+1)*(z+1)) :
    let S := nonsquares (board W t h)
    let q := genPrimeAt (n+1)
    let U := (t+h)*W-1
    Blocked W t h ↔ S.card + earlyExtra S q U z =
      wideBill S W q U z (fun p => (stepBank W t h p z).card) := by
  have hu : ∀ x ∈ board W t h, x ≤ (t+h)*W-1 :=
    fun _ hx => Nat.le_sub_one_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
  have he := wide_prime_balance hw ht hu hc
  have hw' : 2 ≤ W := hw.symm ▸ (stage_floor n).1
  let S := nonsquares (board W t h)
  let q := genPrimeAt (n+1)
  let U := (t+h)*W-1
  have hprice : wideBill S W q U z (fun p => (stepBank W t h p z).card) =
      wideBill S W q U z (fun p => (pairBank W t h p).card) := by
    apply Finset.sum_congr rfl
    intro p _
    split
    · rfl
    · exact congrArg Finset.card (step_exact hc (lt_of_not_ge (by assumption)))
  dsimp only
  have ha0 : ∀ a b : ℕ, a + b = b ↔ a = 0 := by intros; constructor <;> intro hn <;> linarith
  rw [hprice,he,ha0,Finset.card_eq_zero,blocked_iff_board hw' ht ha]
  constructor
  · intro hd
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hb := (Finset.mem_filter.mp hx).1
    exact (hd x hb).2 ((prime_lane_mem (board_lower hw' ht hb).2).mp hx).2
  · intro hd x hx
    have hl := (board_lower hw' ht hx).2
    refine ⟨hl,fun hp => ?_⟩
    have hm : x ∈ primeLanes (board W t h) := (prime_lane_mem hl).mpr ⟨hx,hp⟩
    rw [hd] at hm
    exact Finset.notMem_empty _ hm

end

end ExactFlickerTheorem.Research.FirstWave
