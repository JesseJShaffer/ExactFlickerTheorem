module

public import RepeatSquareCut

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def repHeight (N a x : ℕ) : ℚ :=
  if repLarge (2^a) x then slotCenter N x.minFac else 0

theorem rep_height_pos (N a x : ℕ) : 0 ≤ repHeight N a x := by
  unfold repHeight
  split
  · exact slot_center_nonneg _ (Nat.minFac_pos _)
  exact le_rfl

theorem rep_height_base {N a : ℕ} (hn : 0 < N) (hs : (2^a)^3 ≤ N)
    (hu : N < (2^(a+1))^3) :
    (∑ x ∈ repShell N,repHeight N a x)*(2:ℚ)^a ≤ 12*(a+3:ℚ)*N := by
  have hl : slotCenter N N ≤ 3*(a+1:ℚ) := by
    rw [← pow_mul] at hu
    refine ((slot_center_mono N hu.le).trans (slot_center_octave hn _)).trans_eq ?_
    push_cast
    ring
  have he : (∑ x ∈ repShell N,repHeight N a x) ≤
      ((repShell N).filter (repLarge (2^a))).card * (3*(a+1:ℚ)) := by
    unfold repHeight
    rw [← Finset.sum_filter,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hx,p,hp,_,hd⟩ := Finset.mem_filter.mp hx
    have hh := Finset.mem_Ioc.mp hx
    have h1 : p*p ≤ x := Nat.le_of_dvd (Nat.zero_lt_of_lt hh.1) hd
    have h2 : p ≤ N := by
      by_contra! h
      have h3 := Nat.mul_le_mul h h
      nlinarith only [h3,h1,hh.2]
    have hp' := Nat.mem_primeFactors.mp hp
    exact (slot_center_mono N ((Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1).trans h2)).trans hl
  have h := rep_shell_count (by positivity) hs
  push_cast at h
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (2:ℚ)^a by positivity),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 3*(a+1:ℚ) by positivity),Nat.cast_nonneg (α:=ℚ) N]

theorem rep_height_step {N a : ℕ} (hn : 0 < N) (hs : (2^a)^3 ≤ N) :
    (∑ x ∈ repShell N,repHeight N a x)*(2:ℚ)^a ≤
      (∑ x ∈ repShell N,repHeight N (a+1) x)*(2:ℚ)^a + 3*(a+1:ℚ)*N := by
  have he : (∑ x ∈ repShell N,repHeight N a x) ≤
      ∑ x ∈ repShell N,(repHeight N (a+1) x +
        (if x ∈ repBand N (2^a) then (a+1:ℚ) else 0)) := by
    apply Finset.sum_le_sum
    intro x hx
    by_cases h : repLarge (2^(a+1)) x
    · have hh : repHeight N a x ≤ repHeight N (a+1) x := by
        unfold repHeight
        rw [ite_eq_left h]
        split
        · exact le_rfl
        exact slot_center_nonneg _ (Nat.minFac_pos _)
      exact hh.trans (le_add_of_nonneg_right (by split <;> positivity))
    unfold repHeight
    rw [ite_eq_right h,zero_add]
    rw [pow_succ'] at h
    split
    · rename_i hg
      have hb := (rep_window_split hx hg).resolve_left h
      rw [ite_eq_left hb]
      obtain ⟨p,hp,hx'⟩ := Finset.mem_biUnion.mp hb
      have hr := (Finset.mem_filter.mp hx').2
      have hc := (Nat.minFac_le_of_dvd hr.1.two_le ((dvd_mul_right p p).trans hr.2)).trans
        (Finset.mem_Ioc.mp hp).2
      rw [← pow_succ'] at hc
      simpa using ((slot_center_mono N hc).trans (slot_center_octave hn _))
    split <;> positivity
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at he
  have hc := rep_band_price (by positivity) hs
  have hb := Finset.card_le_card (show (repShell N).filter (fun x => x ∈ repBand N (2^a)) ⊆ repBand N (2^a)
    from fun _ h => (Finset.mem_filter.mp h).2)
  have hd := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb)
    (Nat.cast_nonneg (α:=ℚ) ((2:ℕ)^a))).trans hc
  push_cast at hd
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (2:ℚ)^a by positivity),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ (a+1:ℚ) by positivity)]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
