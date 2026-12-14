module

public import PackedPulseCounts

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def packedMiddle (N T : ℕ) := (Finset.Ioc T (N/T)).biUnion fun w =>
  (repShell N).filter fun x => w*w ∣ x

theorem packed_clock_count (N p : ℕ) (hp : 0 < p) :
    (((repShell N).filter (fun x => p*p ∣ x)).card : ℚ) ≤
      1+2*N/((p:ℚ)*p) := by
  have he := packed_pulse_count (N*N) (2*N) (Nat.mul_pos hp hp)
  have hb : (((repShell N).filter (fun x => p*p ∣ x)).card : ℚ)*(↑(p*p):ℚ) <
      ↑(2*N:ℕ)+↑(p*p:ℕ) := by exact_mod_cast he
  push_cast at hb
  field_simp
  linarith only [hb]

theorem packed_middle_count {N T : ℕ} (ht : 0 < T) (hc : T^3 ≤ N) :
    ((packedMiddle N T).card:ℚ)*T ≤ 3*N := by
  have hh : T ≤ N/T := (Nat.le_div_iff_mul_le ht).mpr (by
    rw [← pow_two]
    exact (Nat.pow_le_pow_right ht (by norm_num : 2 ≤ 3)).trans hc)
  have h : ((packedMiddle N T).card : ℚ) ≤
      ∑ p ∈ Finset.Ioc T (N/T), (1+2*N/((p:ℚ)*p)) := by
    unfold packedMiddle
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun p hp => packed_clock_count N p (ht.trans (Finset.mem_Ioc.mp hp).1)
  have he : (↑(N/T):ℚ)*T ≤ N := by exact_mod_cast Nat.div_mul_le_self N T
  have hp : 0 < N/T := ht.trans_le hh
  have hu := (h.trans (rep_middle_sum N ht hh)).trans (sub_le_self _ (by positivity))
  have hb := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg T)
  rw [add_mul,div_mul_cancel₀ _ (show (T:ℚ) ≠ 0 by positivity)] at hb
  linarith only [he,hb,sq_nonneg (T:ℚ)]

theorem packed_square_count {N T : ℕ} (ht : 0 < T) (hc : T^3 ≤ N) :
    (((repShell N).filter (packedSquare T)).card:ℚ)*T ≤ 4*N := by
  have hsub : (repShell N).filter (packedSquare T) ⊆
      packedMiddle N T ∪ (repShell N).filter (packedSquare (N/T)) := by
    intro x hx
    obtain ⟨hx,p,hp,hd⟩ := Finset.mem_filter.mp hx
    rcases le_or_gt p (N/T) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨p,Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hp).1,h⟩,Finset.mem_filter.mpr ⟨hx,hd⟩⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,p,Finset.mem_Ioc.mpr ⟨h,(Finset.mem_Ioc.mp hp).2⟩,hd⟩)
  have h := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left (packed_square_tail N ht) _)
  have he : (((repShell N).filter (packedSquare T)).card:ℚ) ≤ (packedMiddle N T).card + (T:ℚ)*T := by
    exact_mod_cast h
  have hr : (T:ℚ)^3 ≤ N := by exact_mod_cast hc
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg T),packed_middle_count ht hc,hr]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
