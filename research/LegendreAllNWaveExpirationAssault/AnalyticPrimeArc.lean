import AnalyticPivotRates
import AnalyticArcSpectrum
import AnalyticClippedAxis
import AnalyticRulerPhase
import AnalyticCrestSample
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open scoped ComplexConjugate

theorem rate_tone_abs (S : Finset ℕ) (w : ℕ → ℝ) (b t : ℝ) :
    ‖arcTone S w |b| t‖ = ‖arcTone S w b t‖ := by
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,show arcTone S w (-b) t = conj (arcTone S w b t) by
    simp [arcTone,map_sum,wave_conj],Complex.norm_conj]

theorem source_arc_bound {A U D R V m B : ℕ} {x y : ℝ}
    (h : axisRoom A U D R V) (he : D=R^4) (ha : A ≤ U)
    (hm : B^3 ≤ m) (hp : 0 < m) (hb : B*m ≤ R)
    (hx : (A:ℝ)^2 ≤ 30*x) (hx' : m*x ≤ (R:ℝ)^4*A^2)
    (hy : (A:ℝ)^2 ≤ 30*y) (hy' : m*y ≤ (R:ℝ)^4*A^2) :
    let S := (Ioc A U).filter Nat.Prime
    (B:ℝ)*|arcRead S sourceRate x-arcRead S sourceRate y| ≤
      (18*V*((Nat.log 2 A:ℝ)+2)*A+4*U)*sourceRate U := by
  intro S
  have hb' : (B:ℝ)*m ≤ R := by exact_mod_cast hb
  have hz (b t : ℝ) (hc : 1 ≤ |b|) (hd : |b| ≤ m)
      (ht : (A:ℝ)^2 ≤ 30*t) (ht' : m*t ≤ (R:ℝ)^4*A^2) :
      (B:ℝ)*m*‖arcTone S sourceRate b t‖ ≤ sourceRate U*(9*V*((Nat.log 2 A:ℝ)+2)*A) := by
    have ht0 : 0 ≤ t := by linarith only [sq_nonneg (A:ℝ),ht]
    have hf := source_tone_bound (Z:=|b| * t) h he ha
      (by linarith only [le_mul_of_one_le_left ht0 hc,ht])
      ((mul_le_mul_of_nonneg_right hd ht0).trans ht')
    rw [←rate_tone_abs]
    apply le_trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
    simp only [S,arcTone,neg_div,mul_div_assoc] at hf ⊢
    exact hf
  have hh (a : ℕ) (ha' : a ∈ range m) (c : ℕ) (hc' : c ∈ range m) :
      (B:ℝ)*m*‖arcTone S sourceRate (a-c:ℝ) x-arcTone S sourceRate (a-c:ℝ) y‖ ≤
        2*(sourceRate U*(9*V*((Nat.log 2 A:ℝ)+2)*A)) := by
    have hh' : |(a:ℝ)-c| ≤ (m:ℝ) := by
      rw [abs_le]
      have hh1 : (a:ℝ) ≤ m := by exact_mod_cast (mem_range.mp ha').le
      have hh2 : (c:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hc').le
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) c]
    rcases (span_of_grid_marks (Nat.le_self_pow (by norm_num : 4 ≠ 0) m) ha' hc').1 with hf|hf
    · simp only [hf,arcTone,zero_mul,sub_self,norm_zero,mul_zero]
      have := source_rate_nonneg U
      positivity
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity))
    rw [mul_add,two_mul]
    exact add_le_add (hz _ _ hf hh' hx hx') (hz _ _ hf hh' hy hy')
  have hsum : ∑ p ∈ S, |sourceRate p| ≤ (U:ℝ)*sourceRate U := by
    trans ∑ _p ∈ S, sourceRate U
    · refine sum_le_sum fun p hp' => ?_
      rw [abs_of_nonneg (source_rate_nonneg _)]
      exact source_rate_mono (mem_Ioc.mp (mem_filter.mp hp').1).2
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (source_rate_nonneg _)
    exact_mod_cast ((card_filter_le ..).trans (by rw [Nat.card_Ioc];exact Nat.sub_le U A) :
      S.card ≤ U)
  exact (arc_price_bound hm hp hh).trans (by linarith only [hsum])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
