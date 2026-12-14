import Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge
import Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge
import Goldbach.Research.PairedContinuation.DualCayleyEndpointDecoder
import Goldbach.Research.PairedContinuation.CayleyShieldCensus
import Goldbach.Research.PairedContinuation.SemiprimeWitnessReturn

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetCanonicalBridge

/-! Canonical non-`module` equivalence bridge tying `M6`, `M7`, and `OMCPureRatchetCore`
to `DualCayleyEndpointDecoder`, `CayleyShieldCensus`, `WitnessReturn`, `ForwardBitmapStepping`,
and `FactorialCosetOMCRatchet`. -/

theorem dualAreaUpper_eq_canonical (M r : ℕ) :
    SemiprimeWitnessSecantCayleyMod12Bridge.dualAreaUpper M r =
      DualCayleyEndpointDecoder.dualAreaUpper M r := rfl

theorem dualAreaLower_eq_canonical (M r : ℕ) :
    SemiprimeWitnessSecantCayleyMod12Bridge.dualAreaLower M r =
      DualCayleyEndpointDecoder.dualAreaLower M r := rfl

theorem primitiveRows_eq_canonical (M : ℕ) :
    BilateralOMCRatchetAndSecondCompositeBridge.primitiveRows M =
      CayleyShieldCensus.primitiveRows M := rfl

theorem bothComposite_eq_canonical (M : ℕ) :
    BilateralOMCRatchetAndSecondCompositeBridge.bothComposite M =
      CayleyShieldCensus.bothComposite M := rfl

theorem goldbachDonors_eq_witnessReturn_donors {A F : ℕ} (hA : 0 < A) :
    BilateralOMCRatchetAndSecondCompositeBridge.goldbachDonors F = WitnessReturn.donors A F := by
  ext x
  rw [BilateralOMCRatchetAndSecondCompositeBridge.goldbachDonors, Finset.mem_filter, Finset.mem_Icc,
    WitnessReturn.mem_donors hA]
  exact ⟨fun ⟨⟨_, hxF⟩, hp, hq⟩ => ⟨hxF, hp, hq⟩,
         fun ⟨hxF, hp, hq⟩ => ⟨⟨hp.two_le, hxF⟩, hp, hq⟩⟩

theorem phase_of_shift_eq_canonical {F E x q : ℕ} (hx : x ≤ F) (hF : F ≤ E) (hq : q ∣ E - F) :
    BilateralOMCRatchetAndSecondCompositeBridge.phase_of_shift hx hF hq =
      WitnessReturn.phase_of_shift hx hF hq := rfl

theorem middleIndices_eq_canonical (P : ℕ) :
    BilateralOMCRatchetAndSecondCompositeBridge.middleIndices P =
      Goldbach.Research.ForwardBitmapStepping.middleIndices P :=
  BilateralOMCRatchetAndSecondCompositeBridge.middleIndices_eq_forwardBitmapStepping P

theorem oddSlot_eq_canonical (i : ℕ) :
    BilateralOMCRatchetAndSecondCompositeBridge.oddSlot i =
      Goldbach.Research.ForwardBitmapStepping.oddSlot i :=
  BilateralOMCRatchetAndSecondCompositeBridge.oddSlot_eq_forwardBitmapStepping i

theorem forwardBitmapIndicator_eq_canonical {P i : ℕ}
    (hi : BilateralOMCRatchetAndSecondCompositeBridge.oddSlot i ≤ P) :
    BilateralOMCRatchetAndSecondCompositeBridge.forwardBitmapIndicator P i =
      Goldbach.Research.ForwardBitmapStepping.forwardBitmapBit P i :=
  BilateralOMCRatchetAndSecondCompositeBridge.forwardBitmapIndicator_eq_forwardBitmapBit hi

theorem omcCore_defs_eq_factorialCosetOMCRatchet :
    OMCPureRatchetCore.omcLowerPrimes = FactorialCosetOMCRatchet.omcLowerPrimes ∧
    OMCPureRatchetCore.omcUpperPrimes = FactorialCosetOMCRatchet.omcUpperPrimes ∧
    OMCPureRatchetCore.omcWitnessPA = FactorialCosetOMCRatchet.omcWitnessPA ∧
    OMCPureRatchetCore.omcMissSet = FactorialCosetOMCRatchet.omcMissSet ∧
    OMCPureRatchetCore.omcCCSet = FactorialCosetOMCRatchet.omcCCSet ∧
    OMCPureRatchetCore.lpfOwnerSlice = FactorialCosetOMCRatchet.lpfOwnerSlice ∧
    OMCPureRatchetCore.chi4Sign = FactorialCosetOMCRatchet.chi4Sign ∧
    OMCPureRatchetCore.omcChiralSignedCount = FactorialCosetOMCRatchet.omcChiralSignedCount ∧
    OMCPureRatchetCore.properUpperShadowMult = FactorialCosetOMCRatchet.properUpperShadowMult ∧
    OMCPureRatchetCore.FactorialCosetSteppingSurvivalGate =
      FactorialCosetOMCRatchet.FactorialCosetSteppingSurvivalGate :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem binary_goldbach_of_core_stepping_above_fact7_sq
    (h_step : OMCPureRatchetCore.FactorialCosetSteppingSurvivalGate 7) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → Mod12SquareImmunityAndF37.HasGoldbachPair E :=
  FactorialCosetOMCRatchet.binary_goldbach_of_factorial_coset_stepping_above_fact7_sq h_step

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetCanonicalBridge
