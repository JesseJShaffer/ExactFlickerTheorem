module

public import Topologies.Domains.SignedIntegerDomains
public import Topologies.SignedModularSignatures
public import Operations.MUR.MURWaveSymmetricSumRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.MUR.SignedMURReflection

@[expose] public section

open Topologies.Domains.SignedIntegerDomains
open Topologies.SignedModularSignatures

-- ============================================================================
-- SECTION 1: UNIFIED AFFINE MUR / LIGHTHOUSE REFLECTION ON `ℤ`
-- ============================================================================

/-- Unified bilateral MUR / Lighthouse reflection on `ℤ`: `murReflectInt M r = M - r`.
    - `M = E / 2` (`0 ≤ r ≤ M`): recovers bounded Goldbach / TwinPrime MUR reflection on `ℕ`.
    - `M = 0`: recovers unbounded Riemann Lighthouse origin reflection `r ↦ -r`. -/
def murReflectInt (M r : ℤ) : ℤ := M - r

/-- Exact involutivity `murReflectInt M (murReflectInt M x) = x` across all of `ℤ`. -/
theorem murReflectInt_involutive (M x : ℤ) :
    murReflectInt M (murReflectInt M x) = x := by
  unfold murReflectInt; ring

/-- Exact midpoint-sum conservation `(M - r) + (M + r) = 2 * M` with zero `ℕ` truncation. -/
theorem murReflectInt_midpoint_conservation (M r : ℤ) :
    murReflectInt M r + (M + r) = 2 * M := by
  unfold murReflectInt; ring

/-- Exact compatibility with bounded `ℕ` Goldbach / TwinPrime MUR windows (`M = E/2, r ≤ M`). -/
theorem murReflectInt_nat_window_compat (M r : ℕ) (hr : r ≤ M) :
    murReflectInt (M : ℤ) (r : ℤ) = ((M - r : ℕ) : ℤ) := by
  unfold murReflectInt
  exact (Int.ofNat_sub hr).symm

/-- Exact Lighthouse origin specialization (`M = 0`): `murReflectInt 0 x = -x`. -/
theorem murReflectInt_zero_origin (x : ℤ) :
    murReflectInt 0 x = -x := by
  unfold murReflectInt; ring

/-- Signed `MUR` reflection preserves the `SignedQRSignature` zero-phase and sheared carry laws
    at origin `M = 0` (`GUARD-44` quotient-preserving reflection). -/
theorem murReflectInt_origin_signedQR_carry (Q : ℤ) (F r : ℕ) (hF : 0 < F) :
    signedQRSignatureOf (murReflectInt 0 (Q * (F : ℤ))) F =
      { quotient := -Q, remainder := 0 } ∧
    (0 < r → r < F →
      signedQRSignatureOf (murReflectInt 0 (Q * (F : ℤ) + (r : ℤ))) F =
        { quotient := -Q - 1, remainder := F - r }) := by
  rw [murReflectInt_zero_origin, murReflectInt_zero_origin]
  exact ⟨signed_neg_zero_phase_carry Q F hF,
    fun hpos hlt => signed_neg_nonzero_phase_carry Q F r hpos hlt⟩

/-- Affine Lighthouse shift covariance: reflecting around `M = X * A` flips relative offset `u ↦ -u`
    and cancels odd-power signed dipole moments identically across mirrored pairs. -/
theorem murReflectInt_dipole_odd_cancellation (M r : ℤ) (m : ℕ) :
    (murReflectInt M r - M) ^ (2 * m + 1) + ((M + r) - M) ^ (2 * m + 1) = 0 := by
  unfold murReflectInt
  have h1 : M - r - M = -r := by ring
  have h2 : M + r - M = r := by ring
  rw [h1, h2, Odd.neg_pow ⟨m, rfl⟩]
  ring

end

#print axioms murReflectInt_involutive
#print axioms murReflectInt_midpoint_conservation
#print axioms murReflectInt_nat_window_compat
#print axioms murReflectInt_zero_origin
#print axioms murReflectInt_origin_signedQR_carry
#print axioms murReflectInt_dipole_odd_cancellation

end ExactFlickerTheorem.Operations.MUR.SignedMURReflection
