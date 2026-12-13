module

public import LiftedDenominator

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_outer_read {N q v P : ℕ} (hq : 0 < q) (hh : 2 ≤ N/q)
    (hp : P.Prime) (he : N < P) (hv : 0 < v) (hm : v ≤ N) (hd : q ∣ v) :
    -shadowDivisorWeight (P*v/q).primeFactors (slotG (N/q))*N ≤ 2*packedSum N v := by
  let y := v/q
  have hy : 0 < y := Nat.div_pos (Nat.le_of_dvd hv hd) hq
  have hmul : q*y=v := Nat.mul_div_cancel' hd
  have hprod : P*v/q=P*y := by
    conv_lhs => rw [← hmul,mul_left_comm,Nat.mul_div_cancel_left _ hq]
  rw [hprod]
  let D := shadowDivisorWeight (P*y).primeFactors (slotG (N/q))
  have hs := lifted_outer_score (show 0<N/q by linarith) hy (Nat.div_le_div_right hm)
    hp ((Nat.div_le_self N q).trans_lt he)
  have hu := lifted_labels (N:=N) hq hmul
  have hb : (N:ℚ) ≤ 2*q*(↑(N/q):ℚ) := by exact_mod_cast lifted_scale_quotient hq hh
  change -D*(N:ℚ) ≤ _
  rcases le_total 0 (-D) with hpos|hneg
  · refine (mul_le_mul_of_nonneg_left hb hpos).trans ?_
    change -D*↑(N/q) ≤ _ at hs
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℚ) q),hu]
  exact (mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg _)).trans
    (mul_nonneg (by norm_num) (packed_sum_pos _ _))

theorem lifted_outer_cell {N q v P : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hq : q.Prime) (hle : q ≤ liftedCut N)
    (hp : P.Prime) (he : N < P) (hv : 0 < v) (hm : v ≤ N) (hd : q ∣ v) :
    -(liftedCell N q (P*v))*N*slotH N ≤ 6*packedSum N v*slotCenter N q := by
  have hn' := hv.trans_le hm
  obtain ⟨hh,hb⟩ := lifted_height_compare hn hq.pos hle
  have hqN := hle.trans (show liftedCut N ≤ N by linarith [(lifted_cut_range hn).1])
  have hf := lifted_outer_read hq.pos hh hp he hv hm hd
  have ha := lifted_cell_product hq.pos hh (Nat.mul_pos hp.pos hv) (dvd_mul_of_dvd_right hd P)
  have hc := dual_bond_pos hn' hq.pos (show 0<1 by norm_num)
  have hu := sub_nonneg.mp (slot_center_range hn' hq.pos
    (show 0<1 by norm_num) (by simpa using hqN)).1
  have hs := packed_sum_pos N v
  let y := -liftedCell N q (P*v)*N
  change y*slotH N ≤ _
  rcases le_total 0 y with hpos|hneg
  · refine (mul_le_mul_of_nonneg_left hb hpos).trans ?_
    unfold y
    linarith only [congrArg (fun w : ℚ => w*N) ha, mul_le_mul_of_nonneg_left hf hc,
      mul_le_mul_of_nonneg_left hu hs]
  exact (mul_nonpos_of_nonpos_of_nonneg hneg (show 0 ≤ slotH N from
    Finset.sum_nonneg fun _ _ => by positivity)).trans
      (mul_nonneg (mul_nonneg (by norm_num) hs) (slot_center_nonneg _ hq.pos))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
