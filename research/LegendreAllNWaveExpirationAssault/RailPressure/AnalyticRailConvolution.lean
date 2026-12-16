import ChartCharacters
import AnalyticRailTail
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
variable {x n d t : ℕ}

/-- One vertical step of the kernel's factorial law. Only divisor rows advance. -/
theorem rail_log_pulse (hn : 0 < n) (hx : n ≤ x) :
    Real.log n = ∑ d ∈ Icc 1 x, if d ∣ n then mangoldtReal d else 0 := by
  have hs : (∑ d ∈ Icc 1 n, if d ∣ n then mangoldtReal d else 0) =
      ∑ d ∈ Icc 1 x, if d ∣ n then mangoldtReal d else 0 :=
    sum_subset (Icc_subset_Icc_right hx) fun d hd h => ite_eq_right (fun hh =>
      h (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,Nat.le_of_dvd hn hh⟩))
  rw [←hs]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := legendre_factorial_log_valuation_eq (k+1)
  rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity)
    (by exact_mod_cast Nat.factorial_ne_zero k),legendre_factorial_log_valuation_eq k] at h
  rw [show ∑ d ∈ Icc 1 k, ((k/d:ℕ):ℝ)*mangoldtReal d =
      ∑ d ∈ Icc 1 (k+1), ((k/d:ℕ):ℝ)*mangoldtReal d by
      rw [sum_Icc_succ_top (Nat.succ_pos k),Nat.div_eq_of_lt (Nat.lt_succ_self k)]
      simp] at h
  apply add_right_cancel (b:=∑ d ∈ Icc 1 (k+1), ((k/d:ℕ):ℝ)*mangoldtReal d)
  rw [h,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [Nat.succ_div]
  split_ifs <;> push_cast <;> ring

theorem rail_multiples (hd : 0 < d) (x : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 x, if d ∣ n then f n else 0) = ∑ j ∈ Icc 1 (x/d), f (j*d) := by
  rw [←sum_filter]
  refine sum_bij' (fun n _ => n/d) (fun j _ => j*d) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h,dv⟩ := mem_filter.mp hn
    have he := Nat.div_mul_cancel dv
    apply mem_Icc.mpr
    exact ⟨Nat.pos_of_mul_pos_right (by rw [he]; exact (mem_Icc.mp h).1),
      Nat.div_le_div_right (mem_Icc.mp h).2⟩
  · intro j hj
    obtain ⟨h,g⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h hd,
      (Nat.le_div_iff_mul_le hd).mp g⟩,dvd_mul_left ..⟩
  · exact fun n hn => Nat.div_mul_cancel (mem_filter.mp hn).2
  · exact fun j _ => Nat.mul_div_cancel _ hd
  · exact fun n hn => congrArg f (Nat.div_mul_cancel (mem_filter.mp hn).2).symm

def railLogMark (t d : ℕ) := (chartSign t d:ℝ)*mangoldtReal d/d

theorem rail_factorial_fold (ht : t ∈ chartLabels) (x : ℕ) :
    ∑ j ∈ Icc 1 x, (chartSign t j:ℝ)*(Real.log j/j) =
      ∑ d ∈ Icc 1 x, railLogMark t d * railH t (x/d) := by
  have hf (n : ℕ) (hn : n ∈ Icc 1 x) :
      (chartSign t n:ℝ)*(Real.log n/n) = ∑ d ∈ Icc 1 x,
        if d ∣ n then (chartSign t n:ℝ)*(mangoldtReal d/n) else 0 := by
    rw [rail_log_pulse (mem_Icc.mp hn).1 (mem_Icc.mp hn).2,div_eq_mul_inv,sum_mul,mul_sum]
    exact sum_congr rfl (fun _ _ => by split <;> simp [div_eq_mul_inv])
  rw [sum_congr rfl hf,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [rail_multiples (mem_Icc.mp hd).1 x
    (fun n => (chartSign t n:ℝ)*(mangoldtReal d/n)),railH,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [chart_sign_mul ht,railLogMark,Int.cast_mul,Nat.cast_mul]
  ring

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
