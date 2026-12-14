module

public import InteriorFactorialBalance

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ArithmeticFunction
@[expose] public section

def interiorBand (N h d : ℕ) : ℚ := if h < d ∧ d ≤ N then 1 else 0

/-- After p has fired, retain p as a possible divisor of the quotient
precisely when its next pulse fires. -/
theorem interior_mark_shadow {p : ℕ} (N C v : ℕ) (hp : 0 < p) (hv : 0 < v) :
    (interiorMark N C (p*v) p : ℚ) =
      shadowDivisorWeight v.primeFactors (interiorBand N (C/p)) := by
  have hf : ((Finset.Icc 1 N).filter (fun d => C < p*d ∧ p*d ∣ p*v)) =
      v.divisors.filter (fun d => C/p < d ∧ d ≤ N) := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors,Nat.mul_dvd_mul_iff_left hp,
      Nat.div_lt_iff_lt_mul hp,mul_comm d p]
    exact ⟨fun h => ⟨⟨h.2.2,hv.ne'⟩,h.2.1,h.1.2⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hv,h.2.2⟩,h.2.1,h.1.1⟩⟩
  have h1 : (interiorMark N C (p*v) p : ℚ) =
      ∑ d ∈ v.divisors, (moebius d : ℚ) * interiorBand N (C/p) d := by
    rw [interiorMark,← Finset.sum_filter,hf,Int.cast_sum]
    simp only [interiorBand,mul_ite,mul_one,mul_zero,Finset.sum_filter]
  rw [h1]
  have ht : ∀ d ∈ v.divisors, d ∉ v.divisors.filter Squarefree →
      (moebius d : ℚ) * interiorBand N (C/p) d = 0 := by
    intro d hd h
    have he : ¬ Squarefree d := fun ha => h (Finset.mem_filter.mpr ⟨hd,ha⟩)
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

theorem interior_mark_complement {p : ℕ} (N C v : ℕ) (hp : 0 < p) (hv : 0 < v) :
    let S := v.primeFactors
    let A := ∏ a ∈ S, a
    (interiorMark N C (p*v) p : ℚ) =
      (-1 : ℚ)^S.card * shadowDivisorWeight S
        (fun e => if A ≤ N*e ∧ C*e < p*A then 1 else 0) := by
  intro S A
  rw [interior_mark_shadow N C v hp hv,shadow_divisor_reverse,shadowDivisorWeight]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hs : t ⊆ S := Finset.mem_powerset.mp ht
  have ha : (∏ r ∈ S \ t, r) * (∏ r ∈ t, r) = A := Finset.prod_sdiff hs
  have he : 0 < ∏ r ∈ t, r :=
    Finset.prod_pos fun r hr => (Nat.prime_of_mem_primeFactors (hs hr)).pos
  change _ * interiorBand N (C/p) (∏ r ∈ S \ t, r) = _
  simp only [interiorBand,Nat.div_lt_iff_lt_mul hp,mul_comm (∏ r ∈ S \ t, r) p]
  have h1 : C < p*(∏ r ∈ S \ t, r) ↔ C*(∏ r ∈ t, r) < p*A := by
    rw [← ha,← mul_assoc,mul_lt_mul_iff_left₀ he]
  have h2 : (∏ r ∈ S \ t, r) ≤ N ↔ A ≤ N*(∏ r ∈ t, r) := by
    rw [← ha,mul_le_mul_iff_left₀ he]
  simp only [h1,h2,and_comm]

def interiorEdge (s T d : ℕ) : ℚ := if T < s*d ∧ s*d ≤ s*T then 1 else 0

theorem interior_two_edges {s h N : ℕ} (d : ℕ) (hs : 0 < s) (hh : h ≤ N) :
    interiorBand N h d - interiorBand N h (s*d) =
      interiorEdge s N d - interiorEdge s h d := by
  have hd : d ≤ s*d := Nat.le_mul_of_pos_left _ hs
  simp only [interiorBand,interiorEdge,mul_le_mul_iff_right₀ hs]
  split_ifs <;> first | ring1 | (exfalso; tauto) | (exfalso; grind only)

theorem interior_mark_edges {v p s N C : ℕ} (hp : 0 < p) (hv : 0 < v)
    (hs : s ∈ v.primeFactors) (h : C/p ≤ N) :
    (interiorMark N C (p*v) p : ℚ) =
      shadowDivisorWeight (v.primeFactors.erase s)
        (fun d => interiorEdge s N d - interiorEdge s (C/p) d) := by
  rw [interior_mark_shadow N C v hp hv,shadow_divisor_weight_pivot hs]
  exact congrArg (shadowDivisorWeight (v.primeFactors.erase s))
    (funext fun d => interior_two_edges d (Nat.prime_of_mem_primeFactors hs).pos h)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
