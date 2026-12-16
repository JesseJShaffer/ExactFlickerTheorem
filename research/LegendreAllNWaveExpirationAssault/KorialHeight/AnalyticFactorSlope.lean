import AnalyticRailWidth
import AnalyticStrikeFold
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}

/-- Include the entire valuation tower for each allowed label. -/
def towerSlope (n : ℕ) := ∑ p ∈ pulseBank n, Real.log p / (p-1:ℝ)

theorem factorial_ramp (hn : 1 ≤ n) :
    (n:ℝ)*Real.log n - n ≤ Real.log (n.factorial:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [Real.log_div (by positivity) hv.ne'] at h
    have he := mul_le_mul_of_nonneg_left h hv.le
    rw [mul_sub (n:ℝ) (_/_),mul_div_cancel₀ _ hv.ne'] at he
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    push_cast
    linarith only [he,ih]

theorem tower_lower (hn : 1 ≤ n) : Real.log n - 1 ≤ towerSlope n := by
  have hr : n.factorial.primeFactors = pulseBank n := by
    ext p
    simp only [Nat.mem_primeFactors, Nat.factorial_ne_zero, ne_eq, not_false_eq_true, and_true,
      pulseBank,mem_filter,mem_Icc]
    have hd (hp : p.Prime) (k : ℕ) (hh : p ∣ k.factorial) : p ≤ k := by
      induction k with
      | zero => exact False.elim (hp.not_dvd_one hh)
      | succ k ih =>
        rw [Nat.factorial_succ,hp.dvd_mul] at hh
        exact hh.elim (Nat.le_of_dvd (Nat.succ_pos k)) (fun h => (ih h).trans (Nat.le_succ _))
    exact ⟨fun h => ⟨⟨h.1.two_le,hd h.1 _ h.2⟩,h.1⟩,
      fun h => ⟨h.2,Nat.dvd_factorial h.2.pos h.1.2⟩⟩
  have he : (∏ p ∈ pulseBank n, (p:ℝ)^n.factorial.factorization p) = n.factorial := by
    have hf := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
    rw [Finsupp.prod,Nat.support_factorization,hr] at hf
    exact_mod_cast hf
  have h := factorial_ramp hn
  rw [←he,Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (mem_filter.mp hp).2.ne_zero))] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n from Nat.cast_pos.mpr hn)
  rw [mul_sub,mul_one,towerSlope,mul_sum]
  refine h.trans (sum_le_sum fun p hp => ?_)
  have hp' := (mem_filter.mp hp).2
  rw [Real.log_pow,mul_div_assoc',←div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
  have he' : (1:ℝ)<p := by exact_mod_cast hp'.one_lt
  apply (le_div_iff₀ (by linarith : 0<(p:ℝ)-1)).mpr
  have ht := (Nat.mul_le_mul_right (p-1) (Nat.factorization_factorial_le_div_pred hp' n)).trans
    (Nat.div_mul_le_self _ _)
  rw [← Nat.cast_one (R:=ℝ),←Nat.cast_sub hp'.one_le]
  exact_mod_cast ht

theorem tower_gap (hn : 1 ≤ n) :
    towerSlope n ≤ railSlope (pulseBank n) + 100 + (Real.log n+3)/10000000 := by
  let m : ℕ := 10^7
  let f (p : ℕ) := Real.log p / (p:ℝ)
  have he (p : ℕ) (hp : p ∈ pulseBank n) :
      Real.log p / (p-1:ℝ) ≤ f p + (if p≤m then f p else 0) + f p/10000000 := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hf : 0 ≤ f p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
    have hi : Real.log p / (p-1:ℝ) = f p + f p/(p-1:ℝ) := by
      unfold f
      have ht : (p:ℝ)-1 ≠ 0 := by linarith
      have ht' : (p:ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [hi]
    split
    · exact le_trans (add_le_add_right (div_le_self hf (by linarith)) _)
        (le_add_of_nonneg_right (by positivity))
    rename_i ha
    have hh : 10000001 ≤ (p:ℝ) := by exact_mod_cast (lt_of_not_ge ha : m < p)
    rw [add_zero]
    exact add_le_add_right (div_le_div_of_nonneg_left hf (by positivity) (by linarith)) _
  have h := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,show (∑ p ∈ pulseBank n, f p/10000000) =
    (∑ p ∈ pulseBank n, f p)/10000000 by rw [div_eq_mul_inv,sum_mul]; simp only [div_eq_mul_inv]] at h
  have hs : (pulseBank n).filter (· ≤ m) ⊆ pulseBank m := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp h1).2.two_le,h2⟩,(mem_filter.mp h1).2⟩
  have hp := sum_le_sum_of_subset_of_nonneg (f:=f) hs fun p _ _ =>
    div_nonneg (Real.log_natCast_nonneg p) (by positivity)
  have hl : Real.log m ≤ 97 := by
    rw [show (m:ℝ) = (10:ℝ)^7 by norm_num [m],Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  exact h.trans (add_le_add (add_le_add_right
    (hp.trans ((railSlope_le (by norm_num [m] : 1 ≤ m)).trans (by linarith))) _)
    (div_le_div_of_nonneg_right (railSlope_le hn) (by norm_num)))

theorem factorial_slope_band (hn : 1 ≤ n) (h : Real.log n ≤ X) (hx : 10^12 ≤ X) :
    Real.log n - X/1000000 ≤ railSlope (pulseBank n) ∧
    towerSlope n ≤ Real.log n + X/1000000 := by
  constructor <;> linarith only [tower_lower hn,railSlope_le hn,tower_gap hn,h,hx]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
