module

public import RepeatSquareFibers

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def repMiddle (N T : ℕ) := (Finset.Ioc T (N/T)).biUnion fun p =>
  (repShell N).filter fun x => p.Prime ∧ p*p ∣ x

theorem rep_middle_sum (N : ℕ) {T M : ℕ} (ht : 0 < T) (hm : T ≤ M) :
    (∑ p ∈ Finset.Ioc T M,(1+2*N/((p:ℚ)*p))) ≤
      (M:ℚ)-T+2*N/(T:ℚ)-2*N/(M:ℚ) := by
  induction M,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he : Finset.Ioc T (m+1) = insert (m+1) (Finset.Ioc T m) := by
      ext j
      simp only [Finset.mem_Ioc,Finset.mem_insert]
      constructor
      · rintro ⟨h,h'⟩
        exact h'.eq_or_lt.imp id (fun k => ⟨h,Nat.le_of_lt_succ k⟩)
      · rintro (rfl|h)
        · exact ⟨Nat.lt_succ_of_le hm,le_rfl⟩
        exact ⟨h.1,h.2.trans (Nat.le_succ _)⟩
    rw [he,Finset.sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    have hv : 0 < (m:ℚ) := by exact_mod_cast ht.trans_le hm
    have hk : 2*N/(((m:ℚ)+1)*(m+1)) ≤ 2*N/(m:ℚ)-2*N/((m:ℚ)+1) := by
      field_simp
      linarith [Nat.cast_nonneg (α:=ℚ) N]
    linarith only [ih,hk]

theorem rep_middle_count {N T : ℕ} (ht : 0 < T) (hc : T^3 ≤ N) :
    ((repMiddle N T).card:ℚ)*T ≤ 3*N := by
  have hh : T ≤ N/T := (Nat.le_div_iff_mul_le ht).mpr (by
    rw [← pow_two]
    exact (Nat.pow_le_pow_right ht (by norm_num : 2 ≤ 3)).trans hc)
  have h : ((repMiddle N T).card : ℚ) ≤
      ∑ p ∈ Finset.Ioc T (N/T), (1+2*N/((p:ℚ)*p)) := by
    unfold repMiddle
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun p hp => rep_clock_count N p (ht.trans (Finset.mem_Ioc.mp hp).1)
  have he : (↑(N/T):ℚ)*T ≤ N := by exact_mod_cast Nat.div_mul_le_self N T
  have hp : 0 < N/T := ht.trans_le hh
  have hu := (h.trans (rep_middle_sum N ht hh)).trans (sub_le_self _ (by positivity))
  have hb := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg T)
  rw [add_mul,div_mul_cancel₀ _ (show (T:ℚ) ≠ 0 by positivity)] at hb
  linarith only [he,hb,sq_nonneg (T:ℚ)]

theorem rep_shell_count {N T : ℕ} (ht : 0 < T) (hc : T^3 ≤ N) :
    (((repShell N).filter (repLarge T)).card:ℚ)*T ≤ 4*N := by
  have hsub : (repShell N).filter (repLarge T) ⊆
      repMiddle N T ∪ (repShell N).filter (repLarge (N/T)) := by
    intro x hx
    obtain ⟨hx,p,hp,hl,hd⟩ := Finset.mem_filter.mp hx
    rcases le_or_gt p (N/T) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨p,Finset.mem_Ioc.mpr ⟨hl,h⟩,Finset.mem_filter.mpr ⟨hx,Nat.prime_of_mem_primeFactors hp,hd⟩⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,p,hp,h,hd⟩)
  have h := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left (rep_tail_count N ht) _)
  have he : (((repShell N).filter (repLarge T)).card:ℚ) ≤ (repMiddle N T).card + (T:ℚ)*T := by
    exact_mod_cast h
  have hr : (T:ℚ)^3 ≤ N := by exact_mod_cast hc
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg T),rep_middle_count ht hc,hr]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
