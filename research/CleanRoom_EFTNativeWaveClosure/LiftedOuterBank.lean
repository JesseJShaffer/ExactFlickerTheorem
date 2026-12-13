module

public import LiftedOuterCell

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_outer_bank {N Q v P : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hQ : Q ≤ liftedCut N) (hp : P.Prime) (he : N < P) (hv : 0 < v) (hm : v ≤ N) :
    -liftedBank N Q (P*v)*N ≤ 6*packedSum N v := by
  let A := (rungPrimes Q).filter (fun q => q ∣ v)
  have hn' := hv.trans_le hm
  have hs : A ⊆ v.primeFactors := by
    intro p h
    obtain ⟨hg,hd⟩ := Finset.mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hg).2,hd,hv.ne'⟩
  have hsum : liftedBank N Q (P*v) = ∑ q ∈ A,liftedCell N q (P*v) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro q h hq
    have hr := Finset.mem_filter.mp h
    have hqN : q ≤ N := ((Finset.mem_Icc.mp hr.1).2.trans hQ).trans
      (by linarith [(lifted_cut_range hn).1])
    apply lifted_cell_clear
    intro ha
    have hb := (hr.2.dvd_mul.mp ha).resolve_left
      (fun hd => (hqN.trans_lt he).ne ((Nat.prime_dvd_prime_iff_eq hr.2 hp).mp hd))
    exact hq (Finset.mem_filter.mpr ⟨h,hb⟩)
  have hcol := Finset.sum_le_sum (s:=A) (fun q h => lifted_outer_cell hn
    (Nat.prime_of_mem_primeFactors (hs h))
    ((Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2.trans hQ)
    hp he hv hm (Finset.mem_filter.mp h).2)
  rw [← Finset.sum_mul,← Finset.sum_mul,Finset.sum_neg_distrib,← hsum,← Finset.mul_sum] at hcol
  have hb := (slot_center_row hn' hv hs).trans
    ((cube_center_H hn' hv).trans (slotH_mono hm))
  have hpos : (0:ℚ) < slotH N := by
    have h := slotH_mono (show 1 ≤ N from hn')
    exact lt_of_lt_of_le (by norm_num [slotH]) h
  exact le_of_mul_le_mul_right (hcol.trans (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (by norm_num) (packed_sum_pos _ _)))) hpos

theorem lifted_outer_labels {N M x P v : ℕ} (hM : 0 < M) (hn : 2 ≤ N)
    (hh : x < (N+1)*(N+1)) (hpr : P.Prime) (hg : N < P) (he : x=P*v)
    (hu : 0 < v) (hv : v ≤ N) :
    (N.factorial:ℚ)*packedSum N v ≤ dualOuter N M x := by
  unfold dualOuter
  refine mul_le_mul_of_nonneg_left
    ((packed_split hM hu hv (show v ∣ x by rw [he]; exact dvd_mul_left _ _)).trans
      (add_le_add_right ?_ _)) (Nat.cast_nonneg _)
  split
  · rename_i hk
    have h1 : N < v*M := (Nat.div_lt_iff_lt_mul hM).mp hk
    have h2 : x ≤ 2*N*N := by nlinarith
    have h3 : P*N < (2*M*N)*N := calc
      P*N < P*(v*M) := Nat.mul_lt_mul_of_pos_left h1 (Nat.zero_lt_of_lt hg)
      _ = x*M := by rw [he,mul_assoc]
      _ ≤ 2*N*N*M := Nat.mul_le_mul_right _ h2
      _ = (2*M*N)*N := by ring
    have hp' := lt_of_mul_lt_mul_right' h3
    have hx : packedNear N M x := ⟨P,Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hg,hp'.le.trans (Nat.le_add_left _ _)⟩,hpr⟩,
        by rw [he]; exact dvd_mul_right _ _⟩
    rw [ite_eq_left hx]
  split <;> positivity


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
