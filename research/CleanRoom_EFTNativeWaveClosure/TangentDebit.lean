module

public import TangentTerminal

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem tangent_late_charge {N Q x j : ℕ} (hn : 0<N) (he : Q ≤ quadCover N)
    (hj : 1≤j) (hb : N≤2^((j+1)*192)) (hl : N*N < x) (hu : x ≤ N*N+2*N) :
    quadRelayRest N Q (N/64) x - tangentRest N Q x ≤
      if tangentLate N x then (N.factorial:ℚ)*N*(384*j) else 0 := by
  unfold tangentRest
  by_cases ht : tangentLate N x
  · rw [ite_eq_left ht,ite_eq_left ht]
    have hz : quadRelayBank N Q (N/64) x = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hp
      exact quad_relay_off Q he hp' (Nat.zero_lt_of_lt hl) fun hd =>
        ((Finset.mem_Icc.mp hi).2.trans_lt ht.2).not_ge (Nat.minFac_le_of_dvd hp'.two_le hd)
    have hf := terminal_debit hn le_rfl hl (by linarith : x < (N+1)*(N+1)) ht.1
    have ho := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht.1.1).1).2
    have hg : terminalPrice N N x ≤ 384*j := by
      rw [terminalPrice,ite_eq_left ht.1]
      refine (slot_center_mono N (ho.trans hb)).trans ((slot_center_octave hn _).trans ?_)
      exact_mod_cast (show (j+1)*192≤384*j by linarith)
    have hv := hf.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    rw [quadRelayRest,hz,mul_zero,sub_zero]
    rcases le_total 0 (taperedDebit N N.factorial x) with h|h
    · rw [min_eq_left h,sub_zero]
      exact hv
    rw [min_eq_right h,sub_self]
    positivity
  simp only [ite_eq_right ht,sub_self,le_refl]

theorem tangent_clip {N Q j i : ℕ} (hi : i<N) (he : Q ≤ quadCover N)
    (hj : 1≤j) (hn : 2^(j*192)≤N) (hb : N≤2^((j+1)*192)) :
    let F := fun x => quadRelayRest N Q (N/64) x - tangentRest N Q x
    (j:ℚ)*(∑ k∈Finset.range N,F (N*N+i+k+1)) ≤
      38400000*(N.factorial:ℚ)*N^2 := by
  intro F
  let I := Finset.Ioc (N*N+i) (N*N+i+N)
  let S := I.filter (tangentLate N)
  have hs (x : ℕ) (h : x∈I) : N*N<x ∧ x≤N*N+2*N := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp h
    constructor <;> linarith
  have hN := Nat.zero_lt_of_lt hi
  have hc := tangent_terminal_count hj hn (S:=S) (by
    intro x h
    obtain ⟨hx,ht⟩ := Finset.mem_filter.mp h
    exact ⟨(hs x hx).1,(hs x hx).2,ht⟩)
  have hw : (j:ℚ)^2*S.card ≤ 100000*N := by exact_mod_cast hc
  have hu : (∑ x∈I,F x) ≤ ∑ _x∈S,(N.factorial:ℚ)*N*(384*j) := by
    unfold S
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum fun x hx => tangent_late_charge hN he hj hb (hs x hx).1 (hs x hx).2
  rw [slot_rank_translate]
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg j)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ (N.factorial:ℚ)*N by positivity)]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
