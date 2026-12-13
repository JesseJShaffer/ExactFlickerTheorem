module

public import QuadDepth

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open ArithmeticFunction
open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd
  bPulse_eq_zero_iff_not_dvd)

theorem quad_divisor_read (f : ℕ → ℚ) {v : ℕ} (hv : 0 < v) :
    ∑ d ∈ v.divisors,(moebius d:ℚ)*f d = shadowDivisorWeight v.primeFactors f := by
  have ht : ∀ d ∈ v.divisors, d ∉ v.divisors.filter Squarefree →
      (moebius d : ℚ)*f d = 0 := by
    intro d hd h
    have he : ¬Squarefree d := fun ha => h (Finset.mem_filter.mpr ⟨hd,ha⟩)
    simp [moebius_eq_zero_of_not_squarefree he]
  rw [← Finset.sum_subset (Finset.filter_subset Squarefree v.divisors) ht,
    Nat.sum_divisors_filter_squarefree hv.ne',Nat.factors_eq,shadowDivisorWeight]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hs : t ⊆ v.primeFactors := Finset.mem_powerset.mp ht
  have hm : (∏ p ∈ t, moebius p) = ∏ _p ∈ t, (-1:ℤ) := by
    exact Finset.prod_congr rfl fun p hp =>
      moebius_apply_prime (Nat.prime_of_mem_primeFactors (hs hp))
  rw [t.prod_val,Function.id_def,isMultiplicative_moebius.map_prod_of_subset_primeFactors v t hs,
    hm,Finset.prod_const,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem quad_wave_read {v h : ℕ} (hv : 0 < v) (f : ℕ → ℚ) (hf : ∀ d, h < d → f d = 0) :
    shadowDivisorWeight v.primeFactors f =
    ∑ d ∈ Finset.Icc 1 h,if d ∣ v then (moebius d:ℚ)*f d else 0 := by
  rw [← quad_divisor_read f hv,← Finset.sum_filter]
  have hs : (Finset.Icc 1 h).filter (fun d => d ∣ v) ⊆ v.divisors :=
    fun _ hd => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hv.ne'⟩
  symm
  refine Finset.sum_subset hs ?_
  intro d hd hx
  have hvd := (Nat.mem_divisors.mp hd).1
  have hg : h < d := lt_of_not_ge fun hg => hx (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hvd hv,hg⟩,hvd⟩)
  rw [hf _ hg,mul_zero]

def quadCoef (h d : ℕ) := (moebius d:ℚ)*(slotG h d)^2/d

theorem quad_wave_lift (h : ℕ) {q x : ℕ} (hq : 0 < q) (hx : 0 < x) :
    quadRay h q x = ∑ d ∈ Finset.Icc 1 h, quadCoef h d *
      (↑(q*d:ℕ)*↑(bPulse (q*d) x 0)) := by
  rw [quadRay]
  split
  · rename_i hd
    have hv := Nat.div_pos (Nat.le_of_dvd hx hd) hq
    rw [quadRead,quad_wave_read hv _ (fun d he => by rw [slotG_off he];norm_num),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hm => ?_
    have hp : 0 < d := (Finset.mem_Icc.mp hm).1
    have he := lifted_pulse hq hp hx
    rw [ite_eq_left hd] at he
    rw [← he,quadCoef,Nat.cast_mul]
    have hd' : (d:ℚ) ≠ 0 := by positivity
    have ht : 1 ≤ x/q+0 := hv
    split
    · rename_i hh
      rw [(bPulse_eq_one_iff_dvd hp ht).mpr hh]
      push_cast
      field_simp
    rename_i hh
    rw [(bPulse_eq_zero_iff_not_dvd hp ht).mpr hh]
    simp
  rename_i hd
  symm
  apply Finset.sum_eq_zero
  intro d hm
  rw [← lifted_pulse hq (Finset.mem_Icc.mp hm).1 hx,ite_eq_right hd]
  simp


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
