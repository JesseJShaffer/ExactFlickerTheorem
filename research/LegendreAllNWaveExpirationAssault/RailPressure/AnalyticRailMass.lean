import AnalyticRailConvolution
import AnalyticRailTail
import ChartCharacters
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
variable {x d t : ℕ}

theorem rail_mangoldt_nonneg (d : ℕ) : 0 ≤ mangoldtReal d := by
  unfold mangoldtReal
  split
  · exact Real.log_nonneg (by exact_mod_cast Nat.minFac_pos d)
  exact le_rfl

theorem rail_tail_price (ht : t ∈ chartLabels) (hd : d ∈ Icc 1 x) :
    |railLogMark t d * (railH t x - railH t (x/d))| ≤
      mangoldtReal d * (3 / (x:ℝ)) := by
  have hdp : 0 < d := (mem_Icc.mp hd).1
  have hxp := hdp.trans_le (mem_Icc.mp hd).2
  have hd' : (0:ℝ)<d := by exact_mod_cast hdp
  have hx' : (0:ℝ)<x := by exact_mod_cast hxp
  have h1 : |railLogMark t d| ≤ mangoldtReal d / d := by
    rw [railLogMark,abs_div,abs_mul,abs_of_nonneg (rail_mangoldt_nonneg d),abs_of_pos hd']
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (rail_mangoldt_nonneg d) (by exact_mod_cast chart_sign_small t d)) hd'.le
  have h2 : |railH t x - railH t (x/d)| ≤ 3*(d:ℝ)/x := by
    refine (rail_weight_tail ht (Nat.div_le_self x d)).trans ?_
    rw [div_le_div_iff₀ (by positivity) hx']
    have : (x:ℝ) < d * (((x/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ x hdp
    linarith
  rw [abs_mul]
  refine (mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (rail_mangoldt_nonneg d) hd'.le)).trans_eq ?_
  field_simp

theorem rail_log_mass_bound (ht : t ∈ chartLabels) (hx : 0 < x) :
    |∑ d ∈ Icc 1 x, railLogMark t d| ≤ 14 := by
  let S := ∑ d ∈ Icc 1 x, railLogMark t d
  let T := ∑ d ∈ Icc 1 x, railLogMark t d * railH t (x/d)
  have hb : |T| ≤ 2 := by
    unfold T
    rw [←rail_factorial_fold ht]
    exact weighted_rail_abs ht hx
  have he : |S * railH t x - T| ≤ 6 := by
    have hxp : (0:ℝ)<x := by exact_mod_cast hx
    unfold S T
    rw [sum_mul,←sum_sub_distrib]
    simp only [←mul_sub]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun _ hd => rail_tail_price ht hd)).trans ?_)
    rw [←sum_mul,←chebyshevPsi]
    refine (mul_le_mul_of_nonneg_right (chebyshev_psi_le_two_mul x)
      (show (0:ℝ) ≤ 3/(x:ℝ) by positivity)).trans_eq ?_
    field_simp
    ring
  have hu : |S| * railH t x ≤ 8 := by
    have hi := rail_inverse_pos ht hx
    rw [←abs_of_nonneg (show 0 ≤ railH t x by linarith),←abs_mul]
    exact (abs_le.mpr (by constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
      (abs_le.mp hb).1,(abs_le.mp hb).2]))
  change |S| ≤ 14
  linarith only [hu,mul_le_mul_of_nonneg_left (rail_inverse_pos ht hx) (abs_nonneg S)]

def splitLogWeight (t d : ℕ) := (1+(chartSign t d:ℝ)) * mangoldtReal d/d

theorem split_log_band (ht : t ∈ chartLabels) (hx : 0 < x) :
    -15 ≤ (∑ d ∈ Icc 1 x, splitLogWeight t d) - Real.log x ∧
      (∑ d ∈ Icc 1 x, splitLogWeight t d) - Real.log x ≤ 16 := by
  have h : (∑ d ∈ Icc 1 x, splitLogWeight t d) =
      recipPrimePowerMass x + ∑ d ∈ Icc 1 x, railLogMark t d := by
    rw [recipPrimePowerMass,←sum_add_distrib]
    exact sum_congr rfl fun d _ => by rw [splitLogWeight,railLogMark]; ring
  rw [h]
  obtain ⟨hl,hu⟩ := reciprocal_primePower_log_sandwich hx
  obtain ⟨h1,h2⟩ := abs_le.mp (rail_log_mass_bound ht hx)
  constructor <;> linarith

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
