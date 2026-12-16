import ArcColumns

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N H K p t : ℕ}

/-- Each odd column and its horizontal copies are priced together. -/
def arcBill (H K p : ℕ) := (H/p+1)*(K/p)

theorem arc_bill_step (hk : K ≤ H) (j : ℕ) :
    2*arcBill H K (2*(j+1)+1) + (H*K)/(j+2) ≤ (H*K)/(j+1) := by
  let q := 2*(j+1)+1
  have hq : 0 < q := by unfold q; positivity
  have hi : 2*arcBill H K q*(j+1)*(j+2) ≤ H*K := by
    rcases le_or_gt q K with h|h
    · have hu : q*(H/q+1) ≤ 2*H := by
        nlinarith only [Nat.mul_div_le H q,h.trans hk]
      have hv := Nat.mul_le_mul hu (Nat.mul_div_le K q)
      have hj : 4*(j+1)*(j+2) ≤ q*q := by unfold q; nlinarith
      have hw := Nat.mul_le_mul_right ((H/q+1)*(K/q)) hj
      unfold arcBill
      nlinarith only [hw,hv]
    · simp [arcBill,Nat.div_eq_of_lt h]
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < j+2 by positivity)
  have hw := Nat.mul_le_mul_right (j+1) (Nat.div_mul_le_self (H*K) (j+2))
  nlinarith only [hi,hw]

theorem arc_bill_total (hk : K ≤ H) :
    2 * ∑ j ∈ range K, arcBill H K (2*(j+1)+1) ≤ H*K := by
  suffices ∀ k, 2 * (∑ j ∈ range k, arcBill H K (2*(j+1)+1)) +
      (H*K)/(k+1) ≤ H*K from (Nat.le_add_right ..).trans (this K)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, add_assoc]
    exact (Nat.add_le_add_left (arc_bill_step hk k) _).trans ih

def arcBands (K : ℕ) := (range K).image (fun j => 2*(j+1)+1)

theorem arc_small_band (ht : t < N) :
    ∑ p ∈ arcSources (N-t), K/p ≤
      ∑ p ∈ arcBands K, if p ∣ N-t then K/p else 0 := by
  rw [←sum_filter]
  let J := (arcSources (N-t)).filter fun p => p ≤ K
  have he : ∑ p ∈ arcSources (N-t), K/p = ∑ p ∈ J, K/p := by
    refine (sum_subset (filter_subset ..) ?_).symm
    intro p hp hh
    exact Nat.div_eq_of_lt (lt_of_not_ge fun he => hh (mem_filter.mpr ⟨hp,he⟩))
  rw [he]
  refine sum_le_sum_of_subset ?_
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hn,hq,hd⟩ := (arc_source_mem (Nat.sub_pos_of_lt ht)).mp ha
  obtain ⟨j,rfl⟩ := hq.odd_of_ne_two hn
  refine mem_filter.mpr ⟨?_,hd⟩
  obtain _|j := j
  · exact False.elim (by have := hq.two_le; linarith)
  exact mem_image.mpr ⟨j,mem_range.mpr (by linarith),rfl⟩

theorem arc_joint_cost (hh : H ≤ N) (hk : K ≤ H) :
    2 * (∑ t ∈ range H, ∑ p ∈ arcSources (N-t), K/p) ≤ H*K := by
  have he := sum_le_sum (s := range H) (fun t ht =>
    arc_small_band (K := K) ((mem_range.mp ht).trans_le hh))
  rw [sum_comm (s := range H) (t := arcBands K)] at he
  apply le_trans (Nat.mul_le_mul_left _ he)
  have hu : (∑ p ∈ arcBands K, ∑ t ∈ range H, if p ∣ N-t then K/p else 0) ≤
      ∑ p ∈ arcBands K, arcBill H K p := by
    apply sum_le_sum
    intro p hp
    rw [←sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (arc_column_count hh p)
  apply le_trans (Nat.mul_le_mul_left _ hu)
  have hf : Function.Injective (fun j : ℕ => 2*(j+1)+1) :=
    fun _ _ h => by dsimp at h; linarith
  rw [arcBands,sum_image hf.injOn]
  exact arc_bill_total hk

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
