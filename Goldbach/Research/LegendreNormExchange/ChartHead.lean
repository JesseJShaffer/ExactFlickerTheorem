import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreNormExchange.ChartRate
import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N t p s x : ℕ}

theorem chart_head_succ (hp : 2 ≤ p+1) :
    chartRows N t (p+1) = (chartRows N t p).filter
      (fun x => ¬ ((p+1).Prime ∧ p+1 ∣ x)) := by
  have hg (v : ℕ) :
      isZRough (p+1) v ↔ isZRough p v ∧ ¬((p+1).Prime ∧ p+1 ∣ v) := by
    constructor
    · intro h
      refine ⟨fun q hq => h q ?_,fun h1 => h (p+1) ?_ h1.2⟩
      · obtain ⟨hi,hq⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨Icc_subset_Icc_right (Nat.le_succ _) hi,hq⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,le_rfl⟩,h1.1⟩
    rintro ⟨h,g⟩ q hq hd
    obtain ⟨hi,hq⟩ := mem_filter.mp hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    rcases hu.eq_or_lt with rfl|h'
    · exact g ⟨hq,hd⟩
    exact h q (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,Nat.le_of_lt_succ h'⟩,hq⟩) hd
  ext v
  simp only [chartRows,conicScreen,mem_filter,hg]
  tauto

def chartStep (t p : ℕ) : ℚ := if p.Prime then 1-chartRateAt t p else 1

def chartLoss (N t p : ℕ) : ℚ :=
  chartStep t p * chartSupply N t (p-1) - chartSupply N t p

theorem chart_loss_read (N t : ℕ) (hp : 2 ≤ p+1) :
    chartLoss N t (p+1) =
      if (p+1).Prime then chartContact N t p (p+1) -
        chartRateAt t (p+1)*chartSupply N t p else 0 := by
  have he : chartSupply N t (p+1) =
      chartSupply N t p - (if (p+1).Prime then chartContact N t p (p+1) else 0) := by
    by_cases h : (p+1).Prime
    · simp only [chartSupply,chartContact,chart_head_succ hp,ite_eq_left h,sum_filter,←sum_sub_distrib]
      apply sum_congr rfl
      intro x hx
      rw [chart_contact_pulse (mem_filter.mp hx).1 (Nat.succ_pos p)]
      by_cases hd : p+1 ∣ x <;> simp [h,hd]
    simp [chartSupply,chart_head_succ hp,h]
  rw [chartLoss,Nat.add_sub_cancel,he,chartStep]
  split <;> ring

def chartRetention (t a b : ℕ) : ℚ := ∏ p ∈ Ioc a b, chartStep t p

def chartDrift (N t s : ℕ) : ℚ :=
  ∑ p ∈ Ioc 3 s, chartLoss N t p * chartRetention t p s

def chartBase (N t s : ℕ) := chartSupply N t 3 * chartRetention t 3 s

/-- Every early first contact is transported through just the later marks. -/
theorem chart_head_exact (N t : ℕ) (hs : 3 ≤ s) :
    chartSupply N t s + chartDrift N t s = chartBase N t s := by
  unfold chartBase chartDrift chartRetention
  induction s,hs using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_succ_top hk,prod_Ioc_succ_top hk,Ioc_self,prod_empty]
    rw [show ∑ p ∈ Ioc 3 k, chartLoss N t p * ∏ j ∈ Ioc p (k+1), chartStep t j =
      (∑ p ∈ Ioc 3 k, chartLoss N t p * ∏ j ∈ Ioc p k, chartStep t j)*chartStep t (k+1) by
        rw [sum_mul]
        exact sum_congr rfl fun p hp => by rw [prod_Ioc_succ_top (mem_Ioc.mp hp).2,mul_assoc]]
    rw [show chartLoss N t (k+1) = chartStep t (k+1) * chartSupply N t k - chartSupply N t (k+1) by
      rw [chartLoss,Nat.add_sub_cancel]]
    linear_combination chartStep t (k+1) * ih

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
