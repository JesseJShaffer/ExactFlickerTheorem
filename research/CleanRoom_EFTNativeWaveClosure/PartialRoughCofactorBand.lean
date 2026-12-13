module

public import LimitsAndBounds.PrimeGaps.TargetedWaveSegmentGeometry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- A composite cofactor clearing every source through `K` can appear at
physical product `p*u ≤ U` only if the source lies in this exact band. -/
theorem partial_rough_cofactor_band {K p u U : ℕ}
    (hu : 0 < u) (hcomp : ¬ Nat.Prime u)
    (hrough : K < u.minFac) (hprod : p * u ≤ U) :
    p * (K + 1) * (K + 1) ≤ U := by
  have hsq : u.minFac * u.minFac ≤ u := by
    simpa only [pow_two] using Nat.minFac_sq_le_self hu hcomp
  have hK : K + 1 ≤ u.minFac := Nat.succ_le_of_lt hrough
  have hco : (K + 1) * (K + 1) ≤ u :=
    (Nat.mul_le_mul hK hK).trans hsq
  calc
    p * (K + 1) * (K + 1) = p * ((K + 1) * (K + 1)) := by ring
    _ ≤ p * u := Nat.mul_le_mul_left p hco
    _ ≤ U := hprod

/-- Above the partial-root band cutoff, a cofactor clearing the `K` bank
is already prime. This is a pointwise source exclusion, not a shell count. -/
theorem partial_rough_cofactor_prime {K p u U : ℕ}
    (hu : 0 < u) (hrough : K < u.minFac)
    (hprod : p * u ≤ U) (hband : U < p * (K + 1) * (K + 1)) :
    Nat.Prime u := by
  by_contra hcomp
  exact (not_lt_of_ge (partial_rough_cofactor_band hu hcomp hrough hprod)) hband

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
