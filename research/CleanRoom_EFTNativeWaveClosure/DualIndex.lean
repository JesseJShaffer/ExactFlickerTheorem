module

public import DualFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def dualWidth (J a j : ℕ) : ℕ := if j ≤ J then 2^(J+3-j)*a else 0

theorem dual_width_price {x : ℕ} (J a : ℕ) (hj : 3 ≤ x.primeFactors.card) :
    (2:ℚ)^(x.primeFactors.card-3)*dualWidth J a x.primeFactors.card = repBase J a x := by
  unfold dualWidth repBase
  split
  · rename_i hh
    have hv : x.primeFactors.card-3+(J+3-x.primeFactors.card) = J := by
      have ht : x.primeFactors.card ≤ J+3 := by linarith
      linarith only [Nat.sub_add_cancel ht,Nat.sub_add_cancel hj]
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← pow_add,hv]
  simp

theorem dual_positive_price {N J a b x : ℕ} {l : Bool} (h : 0 < dualRest N J a b l x) :
    0 < packedRest N J a b l x ∧
    (N.factorial:ℚ)*(packedSum (N/4096) x + repBase J a x*N) < taperedDebit N N.factorial x := by
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  obtain h3 := (lt_max_iff.mp h2).resolve_left (not_lt.mpr (min_le_right _ _))
  exact ⟨h1,(dual_available N J a x).trans_lt (sub_pos.mp h3)⟩

theorem dual_terminal_base {N x J a b : ℕ} {l : Bool}
    (hn : 0 < N) (hj : 2 ≤ J) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (ht : slotTerminal N N x) (h : 0 < dualRest N J a b l x) :
    2^(2^J*a) < x.minFac := by
  have hp := (Finset.mem_filter.mp ht.1).2
  have hr := ht.2.2
  have hc : x.primeFactors.card ≤ J := by
    have he := Nat.primeFactors_mul hp.ne_zero hr.ne_zero
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd x),hp.primeFactors,hr.primeFactors] at he
    rw [he]
    exact (Finset.card_union_le _ _).trans (by simpa using hj)
  by_contra! hh
  have he := terminal_debit hn le_rfl hl hu ht
  rw [terminalPrice,ite_eq_left ht] at he
  have ha := (slot_center_mono N hh).trans (slot_center_octave hn _)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ha
  have hb := (dual_positive_price h).2
  rw [repBase,ite_eq_left hc] at hb
  linarith only [hb,he,mul_le_mul_of_nonneg_left ha
    (by positivity : (0:ℚ)≤↑N.factorial*N),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) N.factorial) (packed_sum_pos (N/4096) x)]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
