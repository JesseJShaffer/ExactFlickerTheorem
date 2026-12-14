module

public import DualLabels

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- If there is no such even face, its signed charge is paid by either
the full small-label allocation or the common price for even faces. -/
theorem dual_cell {N A q r d k j : ℕ} (hn : 0 < N) (ha : A ≤ N)
    (hq : 0 < q) (hr : 0 < r) (hd : 0 < d)
    (h : Even j → A < q*(r*d) → dualBond N q r d ≤ k) :
    (-1:ℚ)^j*dualBond N q r d*N ≤
      dualFee A (q*(r*d)) + ((-1:ℚ)^j+1)*(k:ℚ)*N/2 := by
  rcases Nat.even_or_odd j with he|ho
  · rw [he.neg_one_pow]
    rcases le_or_gt (q*(r*d)) A with hh|hh
    · rw [dualFee,ite_eq_left hh,one_mul]
      exact (dual_small_label hn hq hr hd (hh.trans ha)).trans (le_add_of_nonneg_right (by positivity))
    rw [dualFee,ite_eq_right hh.not_ge]
    linarith only [mul_le_mul_of_nonneg_right (h he hh) (Nat.cast_nonneg (α:=ℚ) N)]
  rw [ho.neg_one_pow]
  linarith only [mul_nonneg (dual_bond_sides hn hq hr hd).1 (Nat.cast_nonneg (α:=ℚ) N),
    dual_fee_pos A (q*(r*d))]

theorem dual_sign_mass {T : Finset ℕ} (ht : T.Nonempty) (k N : ℕ) :
    (∑ t ∈ T.powerset, ((-1:ℚ)^t.card+1)*(k:ℚ)*N/2) =
      (2:ℚ)^(T.card-1)*k*N := by
  have hz := shadow_constant_zero ht 1
  unfold shadowDivisorWeight at hz
  simp only [mul_one] at hz
  rw [← Finset.sum_div,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_add_distrib,hz,
    Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  have hp := Finset.card_pos.mpr ht
  have he : (2:ℚ)^T.card=(2:ℚ)^(T.card-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel hp]
  rw [he]
  ring

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
