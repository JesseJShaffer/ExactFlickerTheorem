import Goldbach.Research.LegendreConicPairs.ChartCharacters
import Topologies.PrimeModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.PrimeModularSignatures
variable {t : ℕ}

def chartLevel (t i : ℕ) : ℤ :=
  if i = 0 ∨ 11 ≤ i then 0 else
  if i < 5 then 1 else
  if i < 7 then (if t=5 then 2 else 0) else (if t=11 then -1 else 1)

theorem chart_step (ht : t ∈ chartLabels) (n : ℕ) :
    chartLevel t (n%12) + chartSign t (n+1) = chartLevel t ((n+1)%12) := by
  unfold chartSign
  rw [Nat.add_mod]
  have h := Nat.mod_lt n (by norm_num : 0<12)
  generalize n%12 = j at *
  simp only [chartLabels,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> interval_cases j <;>
    norm_num [chartLevel,mod12UnitRailsFinset]

theorem chart_level_window (ht : t ∈ chartLabels) (a b : ℕ) :
    ∑ j ∈ Ioc a b, chartSign t j =
      chartLevel t (max a b % 12) - chartLevel t (a%12) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    induction b, h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ioc_succ_top hk,ih]
      linarith only [chart_step ht k]
  rw [max_eq_left h,Ioc_eq_empty_of_le h,sum_empty,sub_self]

theorem chart_level_span (t i : ℕ) :
    -1 ≤ chartLevel t i ∧ chartLevel t i ≤ 2 := by
  unfold chartLevel
  split_ifs <;> norm_num

theorem chart_level_cut (ht : t ∈ chartLabels) (a b : ℕ) :
    |∑ j ∈ Ioc a b, chartSign t j| ≤ 3 := by
  rw [chart_level_window ht,abs_le]
  constructor <;> linarith [chart_level_span t (max a b%12),chart_level_span t (a%12)]

theorem chart_level_first (ht : t ∈ chartLabels) (b : ℕ) :
    |∑ j ∈ Ioc 4 b, chartSign t j| ≤ 2 := by
  rw [chart_level_window ht,abs_le,show chartLevel t (4%12)=1 from rfl]
  constructor <;> linarith [chart_level_span t (max 4 b%12)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
