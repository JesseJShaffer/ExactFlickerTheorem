import ReciprocalTensorGram
import ReciprocalTensorClip

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

variable {k d D : ℕ}

theorem support_read_product {s : Finset ℕ} (h : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s e ih =>
    have ht : ∀ q ∈ s, q.Prime := fun q hq => h q (mem_insert_of_mem hq)
    have hp := h p (mem_insert_self ..)
    have hm : 0 < ∏ q ∈ s, q := prod_pos fun q hq => (ht q hq).pos
    rw [prod_insert e,Nat.primeFactors_mul hp.pos.ne' hm.ne',hp.primeFactors,ih ht,
      singleton_union]

/-- A subset of the actual prime sources occurs at just one divisor.
    Repeated powers are still present in the denominator on the left. -/
theorem support_term_cost (hd : 0 < d) :
    supportCost d.primeFactors / d ≤ ∑ k ∈ d.divisors, 1 / (k:ℚ) := by
  let s := d.primeFactors.powerset
  let mark := fun A : Finset ℕ => ∏ p ∈ A, p
  have ha (A : Finset ℕ) (hA : A ∈ s) : (mark A).primeFactors = A :=
    support_read_product (fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hA hp))
  have hi : Set.InjOn mark s := by
    intro a ha' b hb' e
    rw [← ha a ha', e, ha b hb']
  have ht : s.image mark ⊆ d.divisors := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset a d.primeFactors id
      (mem_powerset.mp ha)).trans (Nat.prod_primeFactors_dvd d),hd.ne'⟩
  have hb : supportCost d.primeFactors =
      ∑ k ∈ s.image mark, (k:ℚ) := by
    rw [sum_image hi,supportCost,prod_one_add]
    simp only [s,mark,Nat.cast_prod]
  rw [hb,div_eq_mul_inv,sum_mul,← Nat.sum_div_divisors d (fun k => (1:ℚ)/k)]
  simp only [← div_eq_mul_inv]
  refine (sum_le_sum_of_subset_of_nonneg ht (f := fun k : ℕ => (k:ℚ)/d)
    (fun _ _ _ => by positivity)).trans_eq ?_
  refine sum_congr rfl fun k hk => ?_
  have h1 := Nat.pos_of_mem_divisors hk
  have hm := Nat.mul_div_cancel' (Nat.mem_divisors.mp hk).1
  have h2 : 0 < d/k := Nat.pos_of_mul_pos_left (hm.symm ▸ hd : 0 < k*(d/k))
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul]
  exact_mod_cast hm

theorem harmonic_square_cost (D : ℕ) :
    ∑ k ∈ Icc 1 D, (1:ℚ) / ((k:ℚ)*k) ≤ 2 - 1 / (D:ℚ) := by
  cases D with
  | zero => norm_num
  | succ d =>
    induction d with
    | zero => norm_num
    | succ n ih =>
      have h : ∀ m : ℕ, 0 < m →
          (1:ℚ)/(((m:ℚ)+1)*(m+1)) ≤ 1/(m:ℚ)-1/((m:ℚ)+1) := by
        intro m hm
        field_simp
        linarith
      rw [sum_Icc_succ_top (by linarith),Nat.cast_succ]
      exact (add_le_add ih (h _ (Nat.succ_pos n))).trans (by linarith)

theorem total_support_cost (D : ℕ) :
    ∑ d ∈ Icc 1 D, supportCost d.primeFactors / d ≤ 2*(D:ℚ) := by
  have h (d : ℕ) (hd : d ∈ Icc 1 D) :
      supportCost d.primeFactors / d ≤ ∑ k ∈ Icc 1 D, if k ∣ d then 1/(k:ℚ) else 0 := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    apply le_trans (support_term_cost h1)
    rw [←sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk,
       (Nat.le_of_dvd h1 (Nat.mem_divisors.mp hk).1).trans h2⟩,(Nat.mem_divisors.mp hk).1⟩)
      (fun _ _ _ => by positivity)
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  have hc : ∀ k ∈ Icc 1 D, (∑ d ∈ Icc 1 D, if k ∣ d then (1:ℚ)/k else 0) ≤
      (D:ℚ)*(1/((k:ℚ)*k)) := by
    intro k hk
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    rw [←sum_filter,show Icc 1 D = Ioc 0 D by rfl,shear_sum 0 D hk0 (fun _ => 1/(k:ℚ)),
        sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.zero_div,Nat.sub_zero]
    field_simp
    exact_mod_cast Nat.div_mul_le_self D k
  refine (sum_le_sum hc).trans ?_
  rw [←mul_sum,mul_comm (2:ℚ)]
  exact mul_le_mul_of_nonneg_left ((harmonic_square_cost D).trans (by
    exact sub_le_self _ (by positivity))) (Nat.cast_nonneg D)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
