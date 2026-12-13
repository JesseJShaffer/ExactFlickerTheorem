module

public import InteriorFrontier

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ArithmeticFunction
@[expose] public section

theorem interior_divisor_sum {N v : ℕ} (hv : 0 < v) (hn : v ≤ N) :
    (∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∣ v), moebius d) =
      if v = 1 then (1 : ℤ) else 0 := by
  have he : (Finset.Icc 1 N).filter (fun d => d ∣ v) = v.divisors := by
    ext d
    rw [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hv.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hv,
      (Nat.le_of_dvd hv h.1).trans hn⟩,h.1⟩⟩
  rw [he,← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]

/-- Every exterior multiplier loses its entire signed mass except the unit. -/
theorem interior_exterior_transport {N B : ℕ} (A : ℕ) (a : ℕ → ℤ)
    (hn : 1 ≤ N) (hu : B ≤ N*N + 2*N) :
    (∑ d ∈ Finset.Icc 1 N, moebius d * exteriorRay N A B d a) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, a p := by
  conv_lhs => simp only [exteriorRay,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  conv_rhs => rw [← ray_terminal_unit A hu]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)]
  · simp only [← Finset.mul_sum]
    rw [← Finset.sum_filter,← Finset.sum_mul,interior_divisor_sum Nat.zero_lt_one hn,ite_eq_left rfl,one_mul]
  · intro v hv he
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_filter,← Finset.sum_mul,
      interior_divisor_sum (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hv).2,
      ite_eq_right he,zero_mul]

theorem interior_count_pulse {m : ℕ} (A B : ℕ) (hm : 0 < m) :
    ((Finset.Ioc A B).filter (fun x => m ∣ x)).card = B/m - A/m := by
  rw [← Nat.card_Ioc]
  apply Finset.card_bij (fun x _ => x/m)
  · intro x hx
    obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_Ioc.mpr
    rw [Nat.div_lt_iff_lt_mul hm,Nat.le_div_iff_mul_le hm,mul_comm (x/m),
      Nat.mul_div_cancel' hd]
    exact Finset.mem_Ioc.mp hr
  · intro x hx y hy h
    exact (Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2).symm.trans
      ((congrArg (m*·) h).trans (Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2))
  · intro v hv
    rw [Finset.mem_Ioc,Nat.div_lt_iff_lt_mul hm,Nat.le_div_iff_mul_le hm,
      mul_comm v] at hv
    exact ⟨m*v,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hv,dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left v hm⟩

def interiorTopPulse (A B C p d : ℕ) : ℤ :=
  if C < p*d then ((B/(p*d) - A/(p*d) : ℕ) : ℤ) else 0

theorem interior_first_sum {p d : ℕ} (A B C : ℕ) (hp : 0 < p) (hd : 0 < d) :
    (∑ x ∈ Finset.Ioc A B, if C < p*d ∧ p*d ∣ x then moebius d else 0) =
      moebius d * interiorTopPulse A B C p d := by
  by_cases hh : C < p*d
  · simp only [hh,true_and,interiorTopPulse,ite_true,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,interior_count_pulse A B (Nat.mul_pos hp hd),mul_comm]
  · simp [interiorTopPulse,hh]

theorem interior_marked_sum {N A : ℕ} (B C : ℕ) (a : ℕ → ℤ) (hl : N*N ≤ A) :
    (∑ x ∈ Finset.Ioc A B, interiorRow N C a x) =
      ∑ d ∈ Finset.Icc 1 N, moebius d *
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, a p * interiorTopPulse A B C p d := by
  rw [Finset.sum_congr rfl (fun x hx =>
    interior_row_grid C a (hl.trans_lt (Finset.mem_Ioc.mp hx).1)),Finset.sum_comm]
  conv_rhs => simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mul_sum]
  unfold interiorMark
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [interior_first_sum A B C (Finset.mem_filter.mp hp).2.pos (Finset.mem_Icc.mp hd).1]
  ring

/-- Retain the full factorial valuation. Only the first pulse is
moved back into the physical sum above the joint product threshold. -/
def interiorPrice (N A B C : ℕ) (a : ℕ → ℤ) : ℤ :=
  let U := N*N+2*N
  ∑ d ∈ Finset.Icc 1 N, moebius d *
    ((∑ p ∈ (Finset.Icc 2 U).filter Nat.Prime, a p * exteriorFactorialTerm A B d p) -
     ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, a p *
       (exteriorPulseTerm U A B d p - interiorTopPulse A B C p d))

theorem interior_factorial_balance {N A B : ℕ} (C : ℕ) (a : ℕ → ℤ) (hn : 2 ≤ N)
    (hl : N*N ≤ A) (ha : A ≤ B) (hu : B ≤ N*N + 2*N) :
    interiorPrice N A B C a =
      (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, a p) +
        ∑ x ∈ Finset.Ioc A B, interiorRow N C a x := by
  have he : (((Finset.Icc 2 (N*N+2*N)).filter Nat.Prime).filter (fun p => p ≤ N)) =
      (Finset.Icc 2 N).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · exact fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩
    · exact fun h => ⟨⟨⟨h.1.1,h.1.2.trans (by nlinarith)⟩,h.2⟩,h.1.2⟩
  rw [← interior_exterior_transport A a (by linarith : 1 ≤ N) hu,
    interior_marked_sum B C a hl,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [exterior_ray_factorial a hn (Finset.mem_Icc.mp hd).1 hl ha hu]
  rw [he,← mul_add]
  congr 1
  simp only [mul_sub,Finset.sum_sub_distrib,sub_sub_eq_add_sub]
  ring

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
