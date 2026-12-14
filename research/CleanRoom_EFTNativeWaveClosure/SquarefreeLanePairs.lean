module

public import SquarefreeLaneSupply
public import NativeFlickerWaveTurnover

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)

@[expose] public section

/-- The pairs use disjoint consecutive copies. -/
def squarefreePairIndices (A X Y : ℕ) : Finset ℕ :=
  (Finset.range Y).filter fun j =>
    Squarefree (A*(2*j)+X) ∧ Squarefree (A*(2*j+1)+X)

theorem lane_disjoint_pairs (A X Y : ℕ) :
    (squarefreeLane A X Y).card ≤ Y + (squarefreePairIndices A X Y).card := by
  let D := Finset.range (2*Y) \ squarefreeLane A X Y
  have h : Finset.range Y ⊆ squarefreePairIndices A X Y ∪ D.image (fun i => i/2) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases h1 : Squarefree (A*(2*j)+X)
    · by_cases h2 : Squarefree (A*(2*j+1)+X)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,h1,h2⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨2*j+1,?_,?_⟩)
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by linarith [Nat.succ_le_of_lt hj']),
            fun he => h2 (Finset.mem_filter.mp he).2⟩
        · rw [add_comm, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
          norm_num
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨2*j,?_,Nat.mul_div_cancel_left _ (by norm_num)⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by linarith),
        fun he => h1 (Finset.mem_filter.mp he).2⟩
  have hle := ((Finset.card_le_card h).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left Finset.card_image_le _)
  have hd : D.card + (squarefreeLane A X Y).card = 2*Y :=
    (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).trans (Finset.card_range _)
  rw [Finset.card_range] at hle
  linarith

/-- If every anchor square is already excluded, the early charge is zero. -/
theorem squarefree_pairs_cubic {N A r : ℕ} (h6 : 6 ∣ A) (hA : 1 ≤ A) (hc : A^3 ≤ N)
    (hr : 1 ≤ r) (hra : r ≤ A) (hhead : laneDepthCondition A r 1) :
    let X := A*((N^2-r)/A+1)+r
    13*(N/A) ≤ 12*(squarefreeLane A X (N/A)).card ∧
    N/A ≤ 12*(squarefreePairIndices A X (N/A)).card := by
  intro X
  have hy : A^2 ≤ N/A := (Nat.le_div_iff_mul_le hA).mpr (by rwa [← pow_succ])
  have hA6 := Nat.le_of_dvd hA h6
  have hY : 6 ≤ N/A := by nlinarith
  have h := squarefree_lane_ledger h6 hA hY (Nat.lt_mul_div_succ N hA)
    (lane_depth_shift hhead _) (lane_placement hA hc hr hra).2.2
  change 15*(N/A) ≤ 12*(squarefreeLane A X (N/A)).card +
    12*(laneAnchorRepeats A X (N/A) 1).card + 2*A^2 at h
  have hz : laneAnchorRepeats A X (N/A) 1 = ∅ := by
    ext i
    simp [laneAnchorRepeats]
  rw [hz,Finset.card_empty] at h
  constructor <;> linarith [lane_disjoint_pairs A X (N/A)]

theorem unit_depth_condition {r A : ℕ} (hr : r.Coprime A) : laneDepthCondition A r 1 := by
  intro p hp ha hpr
  exact False.elim ((hp.coprime_iff_not_dvd.mp (hr.coprime_dvd_left hpr)) ha)

/-- Each old unit lane carries two adjacent squarefree addresses inside
the shell. Their full prime-source sets are disjoint before reset. -/
theorem native_unit_adjacent_squarefree {N n r : ℕ}
    (h6 : 6 ∣ (generatedStage n).primorial)
    (hc : (generatedStage n).primorial^3 ≤ N)
    (hr : r ∈ (generatedStage n).rawUnitCoset) :
    let A := (generatedStage n).primorial
    ∃ t : ℕ, 1 ≤ t ∧ N^2 < A*t+r ∧ A*(t+1)+r < (N+1)^2 ∧
      Squarefree (A*t+r) ∧ Squarefree (A*(t+1)+r) ∧
      Disjoint (primeSupportFinset (A*t+r)) (primeSupportFinset (A*(t+1)+r)) := by
  intro A
  have he : A = genPrimorial n := (generatedStage_invariant n).2.2.1
  have ha : 2 ≤ A := he.symm ▸ genPrimorial_two_le n
  have hunit := hr
  rw [(generatedStage_invariant n).2.2.2.1, ← he] at hunit
  have hs : r < A := Finset.mem_range.mp (Finset.mem_filter.mp hunit).1
  have hu : r.Coprime A := (Finset.mem_filter.mp hunit).2
  have hr1 : 1 ≤ r := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h] at hu
    simp at hu
    linarith
  have ha1 : 1 ≤ A := by linarith
  let t₀ := (N^2-r)/A+1
  let X := A*t₀+r
  have hY : 0 < N/A := Nat.div_pos ((Nat.le_self_pow (by norm_num : 3 ≠ 0) A).trans hc) ha1
  have hpair : 0 < (squarefreePairIndices A X (N/A)).card := by
    have h := (squarefree_pairs_cubic h6 ha1 hc hr1 hs.le (unit_depth_condition hu)).2
    exact Nat.pos_of_mul_pos_left (hY.trans_le h)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hpair
  obtain ⟨hj,h1,h2⟩ := Finset.mem_filter.mp hj
  have hj' := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  let t := t₀+2*j
  have ht : 1 ≤ t := (Nat.le_add_left 1 ((N^2-r)/A)).trans (Nat.le_add_right t₀ _)
  have row := (lane_placement ha1 hc hr1 hs.le).2.2
  have hl := (row (2*j) (by linarith)).1
  have hh := (row (2*j+1) (by linarith)).2
  have e1 : A*t+r = A*(2*j)+X := by unfold t X; ring
  have e2 : A*(t+1)+r = A*(2*j+1)+X := by unfold t X; ring
  refine ⟨t,ht,?_,?_,e1.symm ▸ h1,e2.symm ▸ h2,?_⟩
  · rwa [e1]
  · rw [e2]
    change A*(2*j+1)+X ≤ N^2+2*N at hh
    nlinarith
  · simpa only [Nat.add_zero] using native_full_source_sets_disjoint_before_reset n t r 0 1 ht hr
      (by norm_num) (genPrimeAt_prime (n+1)).two_le

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
