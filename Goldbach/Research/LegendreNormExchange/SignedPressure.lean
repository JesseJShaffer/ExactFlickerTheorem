import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreNormExchange.ChartHead
import Goldbach.Research.LegendreNormExchange.ChartRate
import Goldbach.Research.LegendreConicPairs.ChartCharacters
import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N t a b : ℕ}

def referenceCells (N : ℕ) : ℚ := ∑ t ∈ chartLabels, chartBase N t N.sqrt

/-- The same clipped prime contact is used both before and after centering. -/
def signedPressure (N : ℕ) : ℚ :=
  ∑ t ∈ chartLabels, (chartExcess N t +
    (1-chartRate t N.sqrt N)*chartDrift N t N.sqrt)

def largestRate (N : ℕ) : ℚ :=
  max (chartRate 5 N.sqrt N) (max (chartRate 7 N.sqrt N) (chartRate 11 N.sqrt N))

theorem chart_rate_max (N : ℕ) (ht : t ∈ chartLabels) :
    chartRate t N.sqrt N ≤ largestRate N := by
  simp only [chartLabels,mem_insert,mem_singleton] at ht
  unfold largestRate
  rcases ht with rfl|rfl|rfl
  · exact le_max_left ..
  · exact (le_max_left ..).trans (le_max_right ..)
  exact (le_max_right ..).trans (le_max_right ..)

theorem chart_retention_pos (t : ℕ) (ha : 3 ≤ a) (b : ℕ) :
    0 < chartRetention t a b := by
  apply prod_pos
  intro p hp
  unfold chartStep
  split
  · have h1 : (3:ℚ)<p := by exact_mod_cast ha.trans_lt (mem_Ioc.mp hp).1
    have h2 : (chartSign t p:ℚ) ≤ 1 := by exact_mod_cast (abs_le.mp (chart_sign_small t p)).2
    apply sub_pos.mpr
    rw [chartRateAt,div_lt_iff₀ (by positivity)]
    linarith
  norm_num

theorem chart_base_nonneg (N t s : ℕ) : 0 ≤ chartBase N t s :=
  mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (chart_retention_pos t le_rfl s).le

theorem signed_pressure_balance (hs : 3 ≤ N.sqrt) :
    (conicFirst N N.sqrt:ℚ) - conicBill N N.sqrt + signedPressure N =
    ∑ t ∈ chartLabels, (1-chartRate t N.sqrt N)*chartBase N t N.sqrt := by
  rw [signedPressure,sum_add_distrib,chart_pressure_exact,←chart_supply_total]
  have he (t : ℕ) (_ : t ∈ chartLabels) :
      (1-chartRate t N.sqrt N)*chartBase N t N.sqrt =
      chartSupply N t N.sqrt - chartRate t N.sqrt N*chartSupply N t N.sqrt +
      (1-chartRate t N.sqrt N)*chartDrift N t N.sqrt := by
    rw [←chart_head_exact N t hs]
    ring
  rw [sum_congr rfl he,sum_add_distrib,sum_sub_distrib]
  ring

theorem signed_pressure_floor {r : ℚ} (hs : 3 ≤ N.sqrt)
    (hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ r) :
    (1-r)*referenceCells N ≤
      (conicFirst N N.sqrt:ℚ) - conicBill N N.sqrt + signedPressure N := by
  rw [signed_pressure_balance hs,referenceCells,mul_sum]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right
    (sub_le_sub_left (hr t ht) 1) (chart_base_nonneg ..)

theorem signed_pressure_receiver (cut : ℕ → ℚ)
    (hc : ∀ N, 30 ≤ N → ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ cut N)
    (h : ∀ N, 30 ≤ N → signedPressure N < (1-cut N)*referenceCells N) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  apply conic_pair_reduction
  intro N hn
  have hs : 3 ≤ N.sqrt := Nat.le_sqrt.mpr (by linarith)
  have hv : (conicBill N N.sqrt:ℚ) < conicFirst N N.sqrt := by
    linarith only [signed_pressure_floor hs (hc N hn),h N hn]
  exact_mod_cast hv

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
