import AnalyticLayerMass
import LayeredBank
import UnitDensityPacking
import UnitColumnPacking
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

noncomputable def unitShare (y : ℕ) :=
  ∏ p ∈ derivedGeneratorFinset y, (1-(p:ℝ)⁻¹)

theorem unit_share_eq (y : ℕ) :
    (primorialUpTo y:ℝ)*unitShare y = (primorialUpTo y).totient := by
  have hp := primorialUpTo_pos y
  have he : (primorialUpTo y).primeFactors = derivedGeneratorFinset y := by
    ext p
    rw [Nat.mem_primeFactors,mem_derivedGeneratorFinset_iff_prime]
    exact ⟨fun h => ⟨(prime_dvd_primorialUpTo_iff h.1).mp h.2.1,h.1⟩,
      fun h => ⟨h.2,(prime_dvd_primorialUpTo_iff h.2).mpr h.1,Nat.ne_of_gt hp⟩⟩
  have h := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors (primorialUpTo y))
  rw [he] at h
  push_cast at h
  exact h.symm

theorem unit_share_bounds (b : ℕ) :
    0 ≤ unitShare (2^b) ∧ (b+2:ℝ)*unitShare (2^b) ≤ 2 := by
  have hh (p : ℕ) (hp : p.Prime) (h : p ≤ 2^b) :=
    (prime_dvd_primorialUpTo_iff hp).mpr h
  have hp := primorialUpTo_pos (2^b)
  have hv := multipleSlots_density hp hh
  have hx := Nat.mul_le_mul_right (primorialUpTo (2^b)).totient (early_lower b)
  have hw : (b+2)*(primorialUpTo (2^b)).totient ≤ 2*primorialUpTo (2^b) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^b by positivity)
    linarith only [hx,hv]
  have hpos : (0:ℝ) < primorialUpTo (2^b) := by exact_mod_cast hp
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    rw [mul_zero,unit_share_eq]
    positivity
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc,mul_comm (unitShare _),unit_share_eq]
  exact_mod_cast hw

noncomputable def bandShare (B : Finset ℕ) (k : ℕ) := (-1:ℝ)^k*bandMass B k

theorem unit_share_split {y z : ℕ} (hy : y ≤ z) :
    unitShare z = unitShare y *
      ∑ k ∈ range ((bankBetween y z).card+1), bandShare (bankBetween y z) k := by
  have h : derivedGeneratorFinset y ⊆ derivedGeneratorFinset z := by
    intro p hp
    have hh := mem_derivedGeneratorFinset_iff_prime.mp hp
    exact mem_derivedGeneratorFinset_iff_prime.mpr ⟨hh.1.trans hy,hh.2⟩
  have hv : (∏ p ∈ bankBetween y z, (1-(p:ℝ)⁻¹)) * unitShare y = unitShare z := prod_sdiff h
  rw [←hv,mul_comm]
  congr 1
  simp_rw [sub_eq_neg_add]
  rw [prod_add_one,sum_powerset]
  refine sum_congr rfl fun k _ => ?_
  rw [bandShare,bandMass,mul_sum]
  refine sum_congr rfl fun S hs => ?_
  rw [prod_neg,(mem_powersetCard.mp hs).2,bandProduct,Nat.cast_prod,prod_inv_distrib]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
