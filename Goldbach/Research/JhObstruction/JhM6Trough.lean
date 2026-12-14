module

public import Goldbach.Research.JhObstruction.JhM6Split
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- Compare signed margins using only addition. The first point of a
    plateau owns it. A missing neighbour imposes no comparison. -/
def marginTrough (I : Finset ℕ) (A B : ℕ → ℕ) (t : ℕ) : Prop :=
  (∀ a ∈ I, a+1 = t → A t + B a < A a + B t) ∧
  (t+1 ∈ I → A t + B (t+1) ≤ A (t+1) + B t)

/-- If a failure exists, choose the first point of maximal debt among
    failures. This also detects zero ties. No truncation of a positive
    margin can introduce a spurious minimizer. -/
theorem trough_reduction (I : Finset ℕ) (A B : ℕ → ℕ) :
    (∀ t ∈ I, marginTrough I A B t → B t < A t) ↔ ∀ t ∈ I, B t < A t := by
  refine ⟨?_,fun h t ht _ => h t ht⟩
  intro good a ha
  by_contra! hbad
  let bad := I.filter fun i => A i ≤ B i
  have hn : bad.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hbad⟩⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image bad (fun i => B i - A i) hn
  let D := B s - A s
  let F := I.filter fun i => A i + D ≤ B i
  have he : F.Nonempty :=
    ⟨s,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,
      (Nat.add_sub_of_le (Finset.mem_filter.mp hs).2).le⟩⟩
  let t := F.min' he
  obtain ⟨ht,hdt⟩ := Finset.mem_filter.mp (show t ∈ F from F.min'_mem he)
  have ub : ∀ i ∈ I, B i ≤ A i + D := by
    intro i hi
    rcases le_or_gt (A i) (B i) with hl|hl
    · have h : B i - A i ≤ D := hmax i (Finset.mem_filter.mpr ⟨hi,hl⟩)
      linarith [Nat.sub_add_cancel hl]
    · linarith
  apply (good t ht _).not_ge (by linarith)
  constructor
  · intro i hi hit
    have hh : B i < A i + D := by
      by_contra! hx
      have := show t ≤ i from F.min'_le i (Finset.mem_filter.mpr ⟨hi,hx⟩)
      linarith
    linarith
  · intro hi
    linarith [ub (t+1) hi]

/-- F47 on exactly the same marks. The split head removes the curved
    component from both differences, with no additional birth credit. -/
theorem split_turnover {W t h n y z : ℕ} (hw : W = (generatedStage n).primorial)
    (ht : 1 ≤ t) (hc : (t+1+h)*W-1 < (z+1)*(z+1)*(z+1)) (hy : y ≤ z) :
    let q := genPrimeAt (n+1)
    let A := fun i => headSupply W i h q z
    let B := fun i => splitBill W i h q z y
    let E := fun i => wideSpill W i h q z y
    let lost := ∑ i ∈ Finset.range h, (pureSlots W W (t+i) 1 \ pureSlots W W (t+i+1) 1).card
    let born := ∑ i ∈ Finset.range h, (pureSlots W W (t+i+1) 1 \ pureSlots W W (t+i) 1).card
    A (t+1) + B t + lost + E (t+1) = A t + B (t+1) + born + E t := by
  have hc' := lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.mul_le_mul_right W
    (show t+h ≤ t+1+h by linarith)) 1) hc
  have h1 := split_balance hw ht hc' hy
  have h2 := split_balance hw (Nat.succ_pos t) hc hy
  dsimp only at h1 h2 ⊢
  linarith [block_pure_turnover W t h]

/-- Count precisely the wide spills released by a change of head. -/
def releaseCount (W t h q z y Y : ℕ) :=
  ∑ p ∈ sourceBank q ((t+h)*W-1), if p ≤ z then 0 else
    (wideLeaks W t h p y \ wideLeaks W t h p Y).card

theorem step_release (W t h q z : ℕ) {y Y : ℕ} (hy : y ≤ Y) :
    wideSpill W t h q z Y + releaseCount W t h q z y Y = wideSpill W t h q z y := by
  unfold wideSpill releaseCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split
  · simp
  · rw [add_comm]
    apply Finset.card_sdiff_add_card_eq_card
    exact Finset.filter_subset_filter _ (Finset.sdiff_subset_sdiff_left _ (step_antitone hy))

end

end ExactFlickerTheorem.Research.FirstWave
