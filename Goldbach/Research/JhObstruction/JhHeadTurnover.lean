module

public import Goldbach.Research.JhObstruction.JhHeadSteps
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


/-- Count P-1 on the indexed columns, with no collapse of higher P-k. -/
def blockPure (W t h : ℕ) := ∑ i ∈ Finset.range h, (pureSlots W W (t+i) 1).card

theorem prime_fiber_count {W t h : ℕ} (hw : 0 < W) :
    (primeLanes (board W t h)).card = blockPure W t h := by
  let f := fun x : ℕ => x / W - t
  have hf : Set.MapsTo f ↑(primeLanes (board W t h)) ↑(Finset.range h) := by
    intro x hx
    obtain ⟨hl,hu,_⟩ := (board_grid hw).mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_range.mpr (by unfold f; linarith [Nat.sub_add_cancel hl])
  rw [Finset.card_eq_sum_card_fiberwise hf,blockPure]
  apply Finset.sum_congr rfl
  intro i hi
  refine Finset.card_bij (fun x _ => x%W) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨hb,hk⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,_,hr⟩ := (board_grid hw).mp hb
    refine Finset.mem_filter.mpr ⟨hr,?_⟩
    rw [← he,show t+f x = x/W from Nat.add_sub_of_le hl,Nat.div_add_mod]
    exact hk
  · intro x hx y hy he
    obtain ⟨hp,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hq,hy'⟩ := Finset.mem_filter.mp hy
    have hu := Nat.add_sub_of_le ((board_grid hw).mp (Finset.mem_filter.mp hp).1).1
    have hv := Nat.add_sub_of_le ((board_grid hw).mp (Finset.mem_filter.mp hq).1).1
    have hq' : x/W = y/W := by unfold f at hx' hy'; linarith
    have ha := Nat.div_add_mod x W
    rw [hq',he,Nat.div_add_mod] at ha
    exact ha.symm
  · intro r hr
    obtain ⟨hl,hk⟩ := Finset.mem_filter.mp hr
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    refine ⟨W*(t+i)+r,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,hk⟩,?_⟩,?_⟩
    · rw [mul_comm W]
      exact address_mem (Finset.mem_range.mp hi) hl
    · simp only [f,Nat.mul_add_div hw,Nat.div_eq_of_lt hlt,add_zero,Nat.add_sub_cancel_left]
    · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hlt]

/-- Every excess cofactor is charged with its p coordinate. A repeated
address struck by two late sources contributes twice to this difference. -/
def headSpill (W t h q z y : ℕ) :=
  ∑ p ∈ sourceBank q ((t+h)*W-1), if p ≤ z then 0 else
    (stepBank W t h p y \ pairBank W t h p).card

def headBill (W t h q z y : ℕ) :=
  wideBill (nonsquares (board W t h)) W q ((t+h)*W-1) z
    (fun p => (stepBank W t h p y).card)

def headSupply (W t h q z : ℕ) :=
  let S := nonsquares (board W t h)
  S.card + earlyExtra S q ((t+h)*W-1) z

theorem cofactor_head_balance {W t h z y n : ℕ} (hw : W = (generatedStage n).primorial)
    (ht : 1 ≤ t) (hc : (t+h)*W-1 < (z+1)*(z+1)*(z+1)) (hy : y ≤ z) :
    let q := genPrimeAt (n+1)
    headSupply W t h q z + headSpill W t h q z y = blockPure W t h + headBill W t h q z y := by
  have he := wide_prime_balance (h := h) hw ht (fun _ hx =>
    Nat.le_sub_one_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2) hc
  have hw' : 2 ≤ W := hw.symm ▸ (stage_floor n).1
  dsimp only [headSupply,headBill,headSpill] at *
  rw [he,prime_fiber_count (by linarith : 0 < W),add_assoc]
  apply congrArg (blockPure W t h + ·)
  unfold wideBill
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split
  · simp
  · rename_i hp
    rw [add_comm]
    apply Finset.card_sdiff_add_card_eq_card
    rw [← step_exact hc (lt_of_not_ge hp)]
    exact step_antitone hy

/-- This strict order is equivalent to passing the partial-head test.
The signed margin is represented without truncating negative values. -/
theorem cofactor_head_pass_iff {W t h z y n : ℕ} (hw : W = (generatedStage n).primorial)
    (ht : 1 ≤ t) (hc : (t+h)*W-1 < (z+1)*(z+1)*(z+1)) (hy : y ≤ z) :
    let q := genPrimeAt (n+1)
    headBill W t h q z y < headSupply W t h q z ↔ headSpill W t h q z y < blockPure W t h := by
  have he := cofactor_head_balance hw ht hc hy
  dsimp only at he ⊢
  exact ⟨fun _ => by linarith,fun _ => by linarith⟩

/-- F47 replacement on the same physical slots, summed across all h offsets.
Each birth pays a unit of extra cofactor spill without losing margin. -/
theorem block_pure_turnover (W t h : ℕ) :
    blockPure W (t+1) h +
      (∑ i ∈ Finset.range h, (pureSlots W W (t+i) 1 \ pureSlots W W (t+i+1) 1).card) =
    blockPure W t h +
      (∑ i ∈ Finset.range h, (pureSlots W W (t+i+1) 1 \ pureSlots W W (t+i) 1).card) := by
  unfold blockPure
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show t+1+i=t+i+1 by linarith]
  exact pure_k_turnover W W (t+i) 1

end

end ExactFlickerTheorem.Research.FirstWave
