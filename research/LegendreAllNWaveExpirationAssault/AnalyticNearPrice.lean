import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable def nearPrice (N D : ℕ) :=
  ∑ p ∈ (Ioc N (N*D)).filter Nat.Prime, Real.log p / p

/-- Pay the exterior prime band from the factorial valuation difference.
The omitted higher powers have nonnegative price. -/
theorem near_price_control {N D : ℕ} (hn : 1 ≤ N) (hd : 1 ≤ D) :
    0 ≤ nearPrice N D ∧ nearPrice N D ≤ Real.log D + 3 := by
  constructor
  · exact sum_nonneg fun p hp =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)) (by positivity)
  have hu := Nat.le_mul_of_pos_right N hd
  have hrs (m : ℕ) : recipPrimePowerMass m =
      ∑ d ∈ Ioc 0 m, mangoldtReal d / (d:ℝ) := by
    rw [recipPrimePowerMass,show Ioc 0 m = Icc 1 m by ext d; simp [Nat.succ_le_iff]]
  have hm : recipPrimePowerMass (N*D) = recipPrimePowerMass N +
      ∑ d ∈ Ioc N (N*D), mangoldtReal d / (d:ℝ) := by
    rw [hrs,hrs,←Ioc_union_Ioc_eq_Ioc (Nat.zero_le N) hu,
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  have hv := (reciprocal_primePower_log_sandwich (hn.trans hu)).2
  have ha : (0:ℝ)<N := by exact_mod_cast hn
  have hb : (0:ℝ)<D := by exact_mod_cast hd
  rw [Nat.cast_mul,Real.log_mul ha.ne' hb.ne'] at hv
  calc
    _ = ∑ p ∈ (Ioc N (N*D)).filter Nat.Prime, mangoldtReal p / (p:ℝ) := by
      apply sum_congr rfl
      intro p hp
      have ht := (mem_filter.mp hp).2
      rw [mangoldtReal,ite_eq_left ht.isPrimePow,ht.minFac_eq]
    _ ≤ ∑ d ∈ Ioc N (N*D), mangoldtReal d / (d:ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) ?_
      intro d _ _
      apply div_nonneg _ (by positivity)
      rw [mangoldtReal]
      split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime hp.ne_one).one_le)
      exact le_rfl
    _ ≤ _ := by linarith only [hm,hv,(reciprocal_primePower_log_sandwich hn).1]
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
