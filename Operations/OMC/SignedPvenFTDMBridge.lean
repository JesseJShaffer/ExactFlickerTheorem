module

public import ExactSpecies.SignedPvenDefinitions
public import Operations.OMC.SignedOMC5iBER_Arithmetic

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OMC.SignedPvenFTDMBridge

@[expose] public section

open Topologies.Domains.SignedIntegerDomains
open ExactSpecies.SignedPvenDefinitions
open Operations.OMC.SignedOMC5iBER_Arithmetic

-- ============================================================================
-- SECTION 1: MOD-30 BASE P-VEN SLOT PARTITION & `!0` DEFECT INVARIANCE
-- ============================================================================

/-- Mod-30 Base P-ven Slot Partition (`2-vens`, `3-vens`, `5-vens`, and Open Wheel `U_30`):
    Every residue `r < 30` falls into exactly one of the four disjoint base P-ven channels. -/
inductive Mod30BasePvenSlot : Type
  | twoVenSlot    : Mod30BasePvenSlot  -- 15 slots: r % 2 = 0
  | threeVenSlot  : Mod30BasePvenSlot  --  5 slots: r % 2 ≠ 0 ∧ r % 3 = 0 ({3, 9, 15, 21, 27})
  | fiveVenSlot   : Mod30BasePvenSlot  --  2 slots: r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 = 0 ({5, 25})
  | openWheelSlot : Mod30BasePvenSlot  --  8 slots: gcd(r, 30) = 1 ({1, 7, 11, 13, 17, 19, 23, 29})
  deriving DecidableEq, Repr

def classifyMod30SlotExec (r : ℕ) : Mod30BasePvenSlot :=
  if r % 2 = 0 then .twoVenSlot
  else if r % 3 = 0 then .threeVenSlot
  else if r % 5 = 0 then .fiveVenSlot
  else .openWheelSlot

/-- **`!0` OMC Defect Slot-Invariance for Incorporated Base P-vens:**
    For any divisor `d ∣ A` and `r ≤ A`, `d ∣ r ↔ d ∣ (A - r)`.
    Consequently, `!0` reflection maps `2-vens → 2-vens`, `3-vens → 3-vens`,
    `5-vens → 5-vens`, and `U_30 → U_30`. -/
theorem base_pven_div_iff_omc_defect_div {A d r : ℕ}
    (hdA : d ∣ A) (hr_le : r ≤ A) :
    d ∣ r ↔ d ∣ (A - r) := by
  constructor
  · intro hdr
    exact Nat.dvd_sub hdA hdr
  · intro hd_sub
    have h_sum : r = A - (A - r) := (Nat.sub_sub_self hr_le).symm
    rw [h_sum]
    exact Nat.dvd_sub hdA hd_sub

/-- Explicit Mod-30 `!0`-Defect Preservation Across All 4 Base P-ven Channels (`r < 30`). -/
theorem mod30_slot_bangZero_defect_invariant {r : ℕ} (hr : r < 30) :
    classifyMod30SlotExec ((30 - r) % 30) = classifyMod30SlotExec r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp [classifyMod30SlotExec]
  · have hmod : (30 - r) % 30 = 30 - r := Nat.mod_eq_of_lt (Nat.sub_lt (by norm_num) hr_pos)
    rw [hmod]
    have h2 : ((30 - r) % 2 = 0) ↔ (r % 2 = 0) := by
      rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
      exact (base_pven_div_iff_omc_defect_div (by norm_num : 2 ∣ 30) hr.le).symm
    have h3 : ((30 - r) % 3 = 0) ↔ (r % 3 = 0) := by
      rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
      exact (base_pven_div_iff_omc_defect_div (by norm_num : 3 ∣ 30) hr.le).symm
    have h5 : ((30 - r) % 5 = 0) ↔ (r % 5 = 0) := by
      rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
      exact (base_pven_div_iff_omc_defect_div (by norm_num : 5 ∣ 30) hr.le).symm
    unfold classifyMod30SlotExec
    simp only [h2, h3, h5]

-- ============================================================================
-- SECTION 2: SYNC/DESYNC OMC FOLD, DUAL-BANDPASS LEDGER & ROTOR P-VEN SWITCH
-- ============================================================================

/-- **Synchronized vs. Desynchronized Signed OMC Fold Law (`Step88` + Stage 8 MUR Bridge):**
    Under `c_E(x) = E - x`, a divisor `d` divides BOTH `x` and `E - x` on a struck ray `d ∣ x`
    if and only if `d ∣ E` (Synchronized Fold, including `E = 0` at `!0`). When `¬((d : ℤ) ∣ E)`,
    the lower `d`-ven strike `d ∣ x` guarantees its upper OMC complement `E - x` clears `d`! -/
theorem signed_omc_sync_iff_dvd_target (E x : ℤ) (d : ℕ) (hdx : (d : ℤ) ∣ x) :
    (d : ℤ) ∣ signedOMCComplement E x ↔ (d : ℤ) ∣ E := by
  unfold signedOMCComplement
  constructor
  · intro hd_sub
    have h_eq : E = (E - x) + x := by ring
    rw [h_eq]
    exact dvd_add hd_sub hdx
  · intro hdE
    exact dvd_sub hdE hdx

/-- **Dual-Bandpass P-ven v2 (`BP1` + `BP2`) Sign-Free Conservation Ledger:**
    Packages raw strikes on any finite signed carrier into mutually disjoint `!0`, unit,
    signed prime survivor, `BP1`-owned, and `BP2` true-tail closures (`0` Möbius alternating signs). -/
structure DualBandpassPvenLedger where
  carrierCard       : ℕ
  bangZeroCount     : ℕ
  unitCount         : ℕ
  survivorPrimeCard : ℕ
  bp1OwnedCard      : ℕ
  bp2TrueTailCard   : ℕ
  h_conservation    :
    bangZeroCount + unitCount + survivorPrimeCard + bp1OwnedCard + bp2TrueTailCard = carrierCard

/-- **Unit-Circle Rotor P-ven Channel Switch (`GaussInt` Half-Turn `i^2 = -1`):**
    `unitCircleRotor 2` switches every positive `d`-ven composite `(x, 0)` (`x ∈ V_d^{comp, +}`)
    into its `!0`-reflected negative `d`-ven partner `(-x, 0)` (`-x ∈ V_d^{comp, -}`) and back. -/
theorem unitCircleRotor_halfTurn_switches_pven_rays (d : ℕ) (x : ℤ) :
    (inPosPvenComp d x ↔ inNegPvenComp d (unitCircleRotor 2 * ⟨x, 0⟩).re) ∧
    (inNegPvenComp d (-x) ↔ inPosPvenComp d (unitCircleRotor 2 * ⟨-x, 0⟩).re) := by
  have h_re1 : (unitCircleRotor 2 * ⟨x, 0⟩).re = -x := by
    rw [(unitCircleRotor_halfTurn_switches_bangZero_omc x).1, bangZeroOMCComplement_eq_neg]
  have h_re2 : (unitCircleRotor 2 * ⟨-x, 0⟩).re = x := by
    have h2 := (unitCircleRotor_halfTurn_switches_bangZero_omc x).2
    rw [bangZeroOMCComplement_eq_neg] at h2
    rw [h2]
  rw [h_re1, h_re2]
  exact ⟨inPosPvenComp_iff_neg_inNegPvenComp d x, (inPosPvenComp_iff_neg_inNegPvenComp d x).symm⟩

/-- **Quarter-Turn `unitCircleRotor 1` Supplies the Exact `i`-Cofactor in `S` for Negative Square-Contributors:**
    Lifting the square component `S` via `S_G = unitCircleRotor 1 * ⟨S, 0⟩` produces the unique
    purely imaginary square-root channel realizing `-(R * S^2 * C^3)` inside `GaussInt`. -/
theorem unitCircleRotor_quarterTurn_supplies_neg_rsc_S_cofactor {R S C : ℕ}
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hC : 1 ≤ C) :
    let S_G := unitCircleRotor 1 * ⟨(S : ℤ), 0⟩
    S_G.re = 0 ∧ S_G.im = (S : ℤ) ∧
    (⟨(R : ℤ), 0⟩ : GaussInt) * S_G ^ 2 * (⟨(C : ℤ), 0⟩ : GaussInt) ^ 3 =
      ⟨-((R * S ^ 2 * C ^ 3 : ℕ) : ℤ), 0⟩ := by
  dsimp only
  have hq : unitCircleRotor 1 * ⟨(S : ℤ), 0⟩ = ⟨0, (S : ℤ)⟩ :=
    (unitCircleRotor_quarterTurn_to_bangZero_imag (S : ℤ)).1
  have h1 : unitCircleRotor 1 = gaussI := by unfold unitCircleRotor; exact pow_one gaussI
  refine ⟨by rw [hq], by rw [hq], ?_⟩
  rw [h1]
  exact (neg_rsc_square_contributor_forces_imag_S_cofactor hR hS hC).2.2.1

end

#print axioms base_pven_div_iff_omc_defect_div
#print axioms mod30_slot_bangZero_defect_invariant
#print axioms signed_omc_sync_iff_dvd_target
#print axioms unitCircleRotor_halfTurn_switches_pven_rays
#print axioms unitCircleRotor_quarterTurn_supplies_neg_rsc_S_cofactor

end ExactFlickerTheorem.Operations.OMC.SignedPvenFTDMBridge
