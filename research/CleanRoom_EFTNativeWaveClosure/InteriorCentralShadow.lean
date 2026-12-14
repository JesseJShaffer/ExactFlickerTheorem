module

public import InteriorRankWindow

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ArithmeticFunction
@[expose] public section

/-- A source occurring once recovers the entire central shadow. For a
repeated source the quotient still contains it, giving a second prefix. -/
theorem interior_central_mark {x p : ℕ} (N : ℕ) (hx : 0 < x)
    (hp : p.Prime) (hd : p ∣ x) :
    (interiorMark N N x p : ℚ) = fullShadowLow x.primeFactors N -
      (if p*p ∣ x then fullShadowLow x.primeFactors (N/p) else 0) := by
  obtain ⟨v,rfl⟩ := hd
  have hv := Nat.pos_of_dvd_of_pos (dvd_mul_left v p) hx
  rw [interior_mark_shadow N N v hp.pos hv,Nat.primeFactors_mul hp.ne_zero hv.ne',
    hp.primeFactors,Finset.singleton_union]
  simp only [Nat.mul_dvd_mul_iff_left hp.pos]
  by_cases he : p ∣ v
  · have hm := (Nat.mem_primeFactors_of_ne_zero hv.ne').mpr ⟨hp,he⟩
    rw [Finset.insert_eq_of_mem hm,ite_eq_left he]
    simp only [shadowDivisorWeight,fullShadowLow,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_sub]
    have ht : N/p ≤ N := Nat.div_le_self _ _
    unfold interiorBand
    split_ifs <;> first | ring1 | (exfalso; grind only)
  · have hm : p ∉ v.primeFactors := fun h =>
      he ((Nat.mem_primeFactors_of_ne_zero hv.ne').mp h).2
    rw [ite_eq_right he,sub_zero,fullShadowLow,shadow_divisor_weight_pivot
      (Finset.mem_insert_self p v.primeFactors),Finset.erase_insert hm]
    apply congrArg (shadowDivisorWeight v.primeFactors)
    funext d
    have ht := Nat.le_mul_of_pos_left d hp.pos
    simp only [interiorBand,Nat.div_lt_iff_lt_mul hp.pos,mul_comm d p]
    split_ifs <;> first | ring1 | (exfalso; grind only)

def interiorCutEdge (N C x p : ℕ) : ℤ :=
  ∑ d ∈ Finset.Icc 1 N, if N < p*d ∧ p*d ≤ C ∧ p*d ∣ x then moebius d else 0

theorem interior_cut_step {N C : ℕ} (x p : ℕ) (hc : N ≤ C) :
    interiorMark N C x p + interiorCutEdge N C x p = interiorMark N N x p := by
  rw [interiorMark,interiorCutEdge,interiorMark,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> first | ring1 | (exfalso; grind only)

theorem interior_central_row {N C x : ℕ} (a : ℕ → ℤ) (hx : 0 < x) (hc : N ≤ C) :
    (interiorRow N C a x : ℚ) +
      (∑ p ∈ sharpFrontierSources N x, (a p : ℚ) * (interiorCutEdge N C x p : ℚ)) +
      (∑ p ∈ (sharpFrontierSources N x).filter (fun p => p*p ∣ x),
        (a p : ℚ) * fullShadowLow x.primeFactors (N/p)) =
      (∑ p ∈ sharpFrontierSources N x, (a p : ℚ)) * fullShadowLow x.primeFactors N := by
  rw [interiorRow,Int.cast_sum,Finset.sum_filter,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨_,h,hd,_⟩ := Finset.mem_filter.mp hp
  rw [Int.cast_mul,← mul_add,← Int.cast_add,interior_cut_step x p hc,
    interior_central_mark N hx h hd,mul_sub,mul_ite,mul_zero]
  ring

/-- A squarefree even row needs only the moving edge at any width. -/
theorem interior_even_edge {N C x : ℕ} (a : ℕ → ℤ) (hc : N ≤ C)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hs : Squarefree x) (he : Even x.primeFactors.card) :
    (interiorRow N C a x : ℚ) +
      (∑ p ∈ sharpFrontierSources N x, (a p : ℚ) * (interiorCutEdge N C x p : ℚ)) = 0 := by
  have hx := Nat.zero_lt_of_lt hl
  have hh := interior_central_row a hx hc
  have hem : (sharpFrontierSources N x).filter (fun p => p*p ∣ x) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ht,hd⟩ := Finset.mem_filter.mp hp
    exact (Finset.mem_filter.mp ht).2.1.not_isUnit (hs p hd)
  rw [hem,Finset.sum_empty,add_zero] at hh
  rw [hh]
  by_cases hf : x.primeFactors.Nonempty
  · have ht := Nat.prod_primeFactors_of_squarefree hs
    rw [even_full_shadow_square_midpoint hf he (by rwa [ht]) (by rwa [ht]),mul_zero]
  · have hg : sharpFrontierSources N x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_,h,hd,_⟩ := Finset.mem_filter.mp hp
      exact hf ⟨p,(Nat.mem_primeFactors_of_ne_zero hx.ne').mpr ⟨h,hd⟩⟩
    rw [hg,Finset.sum_empty,zero_mul]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
