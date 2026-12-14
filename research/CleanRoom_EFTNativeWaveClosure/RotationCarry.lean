module

public import RotationScale

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem turn_interval {z : ℚ} {N D a b : ℕ} (hD : 1 ≤ D) (hN : D^64 ≤ N)
    (ha : (N:ℚ)/D^3 ≤ a+1) (hb : b ≤ N)
    (hmin : (N:ℚ)^2/D^4 ≤ z) (hmax : z ≤ 2*(N:ℚ)^2) :
    |∑ v ∈ Finset.Ioc a b, turnPhase z v| ≤ 29*N/(D:ℚ)^5 := by
  let J := D^25
  let T := D^5
  let A := 3*D^11
  let η := 7/(D:ℚ)^5
  let σ := 1/((N:ℚ)*D^4)
  have hd : 0 < D := hD
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hJ : 0 < J := by unfold J; positivity
  have hT : 0 < T := by unfold T; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have hη : 0 ≤ η := by unfold η; positivity
  have hD' : (1:ℚ) ≤ D := by exact_mod_cast hD
  have hN' : (D:ℚ)^64 ≤ N := by exact_mod_cast hN
  have hz : 0 ≤ z := le_trans (by positivity) hmin
  have hp (v : ℕ) (hv : a+1 ≤ v) : ∃ t : ℕ, 0 < t ∧ t ≤ J ∧
      |∑ i ∈ Finset.range t, turnPhase z (v+i)| ≤
        t*η + ∑ i ∈ Finset.range t, turnCrowd z J T A (v+i) := by
    have hv' : (N:ℚ)/D^3 ≤ v := ha.trans (by exact_mod_cast hv)
    obtain ⟨hm,he⟩ := turn_scale hD' hN' hv' hz hmax
    apply turn_cover_step hJ hT (lt_of_lt_of_le (Nat.succ_pos _) hv) hz
    · unfold T A turnSlope
      push_cast
      exact hm
    · unfold T J η
      push_cast
      exact he
  let n := b+1-(a+1)
  have he (i : ℕ) (hi : i ∈ Finset.range n) : a+1+i ≤ N := by
    have h : i+(a+1)<b+1 := Nat.lt_sub_iff_add_lt.mp (Finset.mem_range.mp hi)
    linarith
  have hg : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≤ j →
      (j-i:ℚ)*σ ≤ turnSlope z (a+1+j) - turnSlope z (a+1+i) := by
    intro i _ j hj hij
    have h := turn_slope_spacing (v:=(↑(a+1+i):ℚ)) (w:=(↑(a+1+j):ℚ))
      (by positivity) (by exact_mod_cast Nat.add_le_add_left hij (a+1))
      (by exact_mod_cast he _ hj) (by positivity) hmin
    rw [Nat.cast_add,Nat.cast_add (a+1) i,add_sub_add_left_eq_sub] at h
    simpa only [turnSlope,σ,Nat.cast_add,Nat.cast_one] using h
  have hi : Finset.Ioc a b = Finset.Ico (a+1) (b+1) := by
    ext v
    rw [Finset.mem_Ioc,Finset.mem_Ico,Nat.lt_succ_iff,Nat.succ_le_iff]
  rw [hi,Finset.sum_Ico_eq_sum_range]
  refine (turn_partition hη (turn_crowd_nonneg z J T A) (turn_unit_error z)
    (a+1) n hp).trans ?_
  have hc := turn_total_crowd hJ hσ hg T A
  have hle : (n:ℚ) ≤ N := by
    exact_mod_cast (show n ≤ N by unfold n; rw [Nat.add_sub_add_right]; exact (Nat.sub_le _ _).trans hb)
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle hη)) hc).trans ?_
  unfold T A J η σ
  push_cast
  exact turn_cost hD' hN'


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
