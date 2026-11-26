import Goldbach.Research.ForwardBitmapStepping
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse

/-!+# Coordinate-complete fractional frame shear

Targets and endpoint addresses move together. The opposite complete FTDM
sample is retained, while the moved endpoint must be read at its new address.
The unit anchor is the native zero-factorial value one. All quotient carries,
wave/coset coordinates, reflected borrows, and physical bank counts are kept.

A common fixed prime bank gives an exact two-frame success/failure ledger.
Its witness receiver requires a strict union bound; the coordinate identities
alone supply no prime condition at the shifted endpoint.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.Topologies.ModularTopologies
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  (readTDMBurauState)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission
  (pairedRead pairedRead_at frameWinners)
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open ExactFlickerTheorem.LimitsAndBounds.CompositeKnowledgeRules
  (reflectedQRWithBorrow signature_complement_qr_with_borrow)

/-- The zero-factorial anchor is unit modulus, with full address in the quotient. -/
theorem native_unit_anchor_address (n : ℕ) :
    factorialLighthouse 0 = 1 ∧
    qrEncode n (factorialLighthouse 0) = (n, 0) ∧
    (decodeFTDMSample (factorialLighthouse 0) n).waveQuot = n ∧
    (decodeFTDMSample (factorialLighthouse 0) n).waveSlot = 0 := by
  change 1 = 1 ∧ (n / 1, n % 1) = (n, 0) ∧ n / 1 = n ∧ n % 1 = 0
  exact ⟨rfl, Prod.ext (Nat.div_one n) (Nat.mod_one n), Nat.div_one n, Nat.mod_one n⟩

/-- The native sample's three-level projection is its full physical coordinate. -/
theorem native_sample_threeLevel_address (A W n : ℕ) :
    (decodeFTDMSample A n).threeLevelAt W = toThreeLevelWaveCoset A W n := rfl

/-- Reconstruction retains the wave, coset, and local slot, for arbitrary addresses. -/
theorem native_threeLevel_reconstruction (A W n : ℕ) :
    let C := toThreeLevelWaveCoset A W n
    C.waveJ * A + C.cosetC * W + C.slotA = n := by
  dsimp only [toThreeLevelWaveCoset]
  calc
    n / A * A + n % A / W * W + n % A % W =
        A * (n / A) + (W * ((n % A) / W) + (n % A) % W) := by ring
    _ = n := by rw [Nat.div_add_mod, Nat.div_add_mod]

/-- Canonical addition keeps the carry quotient as well as the residue. -/
theorem native_qr_shear_carry {W : ℕ} (hW : 0 < W) (a delta : ℕ) :
    qrEncode (a + delta) W = qrAdd W (qrEncode a W) (qrEncode delta W) := by
  have hsum : a + delta = (a % W + delta % W) + (a / W + delta / W) * W := by
    calc
      a + delta = (W * (a / W) + a % W) + (W * (delta / W) + delta % W) := by
        rw [Nat.div_add_mod, Nat.div_add_mod]
      _ = _ := by ring
  apply Prod.ext
  · change (a + delta) / W = a / W + delta / W + (a % W + delta % W) / W
    rw [hsum, Nat.add_mul_div_right _ _ hW]
    ring
  · exact Nat.add_mod a delta W

/-- A shear updates every level of the native wave/coset address. -/
theorem native_threeLevel_shear_carry {A : ℕ} (hA : 0 < A) (W a delta : ℕ) :
    toThreeLevelWaveCoset A W (a + delta) =
      { waveJ := a / A + delta / A + (a % A + delta % A) / A
        cosetC := ((a % A + delta % A) % A) / W
        slotA := ((a % A + delta % A) % A) % W } := by
  have hq := congrArg Prod.fst (native_qr_shear_carry hA a delta)
  change (a + delta) / A = a / A + delta / A + (a % A + delta % A) / A at hq
  unfold toThreeLevelWaveCoset
  rw [hq, Nat.add_mod]

/-- Native guarded witnesses attach both quotient pairs to their exact physical cardinals. -/
theorem native_shear_quotient_witnesses {A W : ℕ} (hA : 1 ≤ A) (hW : 1 ≤ W)
    (a delta : ℕ) :
    ∃ old new : WaveShearQuotientWitness,
      old.A = A ∧ new.A = A ∧ old.d = W ∧ new.d = W ∧
      old.cardinal = a ∧ new.cardinal = a + delta ∧
      (new.u_cof, new.rem) = qrAdd W (old.u_cof, old.rem) (qrEncode delta W) := by
  obtain ⟨old, hoA, hoW, hoc, hoq⟩ := mkWaveShearQuotientWitness A hA W hW a
  obtain ⟨new, hnA, hnW, hnc, hnq⟩ := mkWaveShearQuotientWitness A hA W hW (a + delta)
  refine ⟨old, new, hoA, hnA, hoW, hnW, hoc, hnc, ?_⟩
  rw [hnq, hoq]
  exact native_qr_shear_carry hW a delta

/-- Simultaneous target and lower-address translation preserves the opposite address. -/
theorem guarded_reflection_shear (E a delta : ℕ) :
    E + delta - (a + delta) = E - a := Nat.add_sub_add_right E delta a

/-- The physical sum changes by exactly the lower-address displacement. -/
theorem fractional_pair_sum {E a b : ℕ} (hab : a + b = E) (delta : ℕ) :
    (a + delta) + b = E + delta := by
  calc
    (a + delta) + b = (a + b) + delta := by ring
    _ = E + delta := by rw [hab]

/-- The entire opposite FTDM record survives the shear; the lower record is reread. -/
theorem native_pairedRead_shear {A E a : ℕ} (hA : 0 < A) (ha : a ≤ E) (delta : ℕ) :
    pairedRead A (E + delta) (readTDMBurauState A (a + delta)) =
      (decodeFTDMSample A (a + delta),
        (pairedRead A E (readTDMBurauState A a)).2) := by
  rw [pairedRead_at hA (Nat.add_le_add_right ha delta), pairedRead_at hA ha]
  rw [guarded_reflection_shear]

/-- The retained opposite record has the same complete quotient/borrow signature. -/
theorem native_reflectedQR_shear {W E a : ℕ} (hW : 0 < W) (ha : a ≤ E) (delta : ℕ) :
    reflectedQRWithBorrow W ((E + delta) / W) ((E + delta) % W)
      ((a + delta) / W) ((a + delta) % W) =
    reflectedQRWithBorrow W (E / W) (E % W) (a / W) (a % W) := by
  have hold := signature_complement_qr_with_borrow hW ha
  have hnew := signature_complement_qr_with_borrow hW (Nat.add_le_add_right ha delta)
  rw [guarded_reflection_shear] at hnew
  exact Prod.ext (hnew.1.symm.trans hold.1) (hnew.2.symm.trans hold.2)

/-- Exact divisibility makes a rational frame fraction an integer displacement. -/
theorem fractional_target_of_divisibility {d E : ℕ} (_hd : 0 < d) (hdiv : d ∣ E) :
    d * (E / d) = E ∧ E + E / d = (d + 1) * (E / d) := by
  have hreconstruct : d * (E / d) = E := Nat.mul_div_cancel' hdiv
  refine ⟨hreconstruct, ?_⟩
  calc
    E + E / d = d * (E / d) + E / d := by rw [hreconstruct]
    _ = (d + 1) * (E / d) := by ring

/-- Denominator twelve gives target thirteen times t, not a fixed two-step move. -/
theorem twelfth_frame_geometry (t : ℕ) :
    t + 11 * t = 12 * t ∧ (t + t) + 11 * t = 13 * t ∧
    12 * t + (12 * t) / 12 = 13 * t ∧
    13 * t - 2 * t = 11 * t := by
  refine ⟨by ring, by ring, ?_, ?_⟩
  · rw [Nat.mul_div_cancel_left t (by norm_num : 0 < 12)]
    ring
  · exact Nat.sub_eq_of_eq_add (by ring)

/-- The changed target is even precisely on even t. -/
theorem twelfth_target_parity (t : ℕ) : (13 * t) % 2 = t % 2 := by
  simp [Nat.mul_mod]

/-- The shifted left coordinate satisfies the native unordered lower-frame guard. -/
theorem twelfth_lower_frame_guard (t : ℕ) : 2 * t ≤ (13 * t) / 2 := by
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
  nlinarith

/-- Denominator-twelve geometry is read as two complete native endpoint records. -/
theorem twelfth_native_pairedRead {A : ℕ} (hA : 0 < A) (t : ℕ) :
    pairedRead A (13 * t) (readTDMBurauState A (2 * t)) =
      (decodeFTDMSample A (2 * t), decodeFTDMSample A (11 * t)) := by
  rw [pairedRead_at hA (by nlinarith : 2 * t ≤ 13 * t)]
  rw [(twelfth_frame_geometry t).2.2.2]

/-- A moved endpoint needs its new prime condition even when its complement is retained. -/
theorem native_shear_winner_iff {A E a : ℕ} (hA : 0 < A) (_ha : a ≤ E) (delta : ℕ)
    (hhalf : a + delta ≤ (E + delta) / 2) :
    a + delta ∈ frameWinners A (E + delta) ↔ (a + delta).Prime ∧ (E - a).Prime := by
  rw [mem_frameWinners hA, guarded_reflection_shear]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨h.1.two_le, hhalf⟩, h⟩

/-- A physical bank translation is injective and preserves its full cardinality. -/
theorem shear_bank_card (D : Finset ℕ) (delta : ℕ) :
    (D.image (fun a => a + delta)).card = D.card :=
  Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

/-- Reflected physical banks agree exactly when target and lower bank move together. -/
theorem shear_reflected_bank (E delta : ℕ) (D : Finset ℕ) :
    (D.image (fun a => a + delta)).image (fun a => E + delta - a) =
      D.image (fun a => E - a) := by
  rw [Finset.image_image]
  congr 1
  funext a
  exact guarded_reflection_shear E a delta

/-- Fixing the upper address raises its reflected lower address by the target increment. -/
theorem fixed_upper_reflection_shear {E g : ℕ} (hg : g ≤ E) (delta : ℕ) :
    E + delta - g = (E - g) + delta := by
  have hsum := Nat.sub_add_cancel hg
  exact Nat.sub_eq_of_eq_add (by linarith)

/-- A fixed physical upper address is retained as the same complete sample. -/
theorem native_fixed_upper_pairedRead {A E g : ℕ} (hA : 0 < A) (hg : g ≤ E) :
    pairedRead A E (readTDMBurauState A (E - g)) =
      (decodeFTDMSample A (E - g), decodeFTDMSample A g) := by
  rw [pairedRead_at hA (Nat.sub_le E g), Nat.sub_sub_self hg]

/-- Reflection preserves every selected upper-bank address under the physical guard. -/
theorem fixed_upper_reflection_card (E : ℕ) (D : Finset ℕ)
    (hD : ∀ g ∈ D, g ≤ E) :
    (D.image (fun g => E - g)).card = D.card := by
  apply Finset.card_image_of_injOn
  intro g hg k hk heq
  have htwice := congrArg (fun n : ℕ => E - n) heq
  simpa only [Nat.sub_sub_self (hD g hg), Nat.sub_sub_self (hD k hk)] using htwice

/-- The two lower banks are the actual reflections of one common fixed upper bank. -/
theorem fixed_upper_reflected_bank_shear (E delta : ℕ) (D : Finset ℕ)
    (hD : ∀ g ∈ D, g ≤ E) :
    (D.image (fun g => E - g)).image (fun a => a + delta) =
      D.image (fun g => E + delta - g) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro g hg
  exact (fixed_upper_reflection_shear (hD g hg) delta).symm

def frameReflectionFailures (E : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.filter (fun g => ¬ (E - g).Prime)

def dualFrameSuccesses (E delta : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.filter (fun g => (E - g).Prime ∧ (E + delta - g).Prime)

def dualFrameFailureUnion (E delta : ℕ) (D : Finset ℕ) : Finset ℕ :=
  frameReflectionFailures E D ∪ frameReflectionFailures (E + delta) D

/-- The common bank partitions exactly into two-frame successes and the union of failures. -/
theorem dual_success_add_badUnion_eq (E delta : ℕ) (D : Finset ℕ) :
    (dualFrameSuccesses E delta D).card + (dualFrameFailureUnion E delta D).card = D.card := by
  have hunion : dualFrameFailureUnion E delta D =
      D.filter (fun g => ¬ ((E - g).Prime ∧ (E + delta - g).Prime)) := by
    ext g
    simp only [dualFrameFailureUnion, frameReflectionFailures, Finset.mem_union,
      Finset.mem_filter, not_and_or, and_or_left]
  rw [hunion]
  exact Finset.card_filter_add_card_filter_not (fun g =>
    (E - g).Prime ∧ (E + delta - g).Prime)

/-- Shared failures are credited once in the exact two-frame union count. -/
theorem dual_badUnion_card_eq (E delta : ℕ) (D : Finset ℕ) :
    (dualFrameFailureUnion E delta D).card =
      (frameReflectionFailures E D).card + (frameReflectionFailures (E + delta) D).card -
        (frameReflectionFailures E D ∩ frameReflectionFailures (E + delta) D).card :=
  Finset.card_union _ _

/-- An additive ledger exposes the exact overlap credit without truncated subtraction. -/
theorem dual_success_add_badRows_eq_supply_add_overlap (E delta : ℕ) (D : Finset ℕ) :
    (dualFrameSuccesses E delta D).card +
      (frameReflectionFailures E D).card + (frameReflectionFailures (E + delta) D).card =
    D.card + (frameReflectionFailures E D ∩ frameReflectionFailures (E + delta) D).card := by
  have hbalance := dual_success_add_badUnion_eq E delta D
  have hunion := Finset.card_union_add_card_inter
    (frameReflectionFailures E D) (frameReflectionFailures (E + delta) D)
  change (dualFrameFailureUnion E delta D).card + _ = _ at hunion
  linarith

/-- Joint prime reflections yield native winners at both targets on the common upper bank. -/
theorem dual_success_native_winners {A E delta g : ℕ} (hA : 0 < A) (D : Finset ℕ)
    (hD : ∀ x ∈ D, x.Prime ∧ x ≤ E ∧ E - x ≤ E / 2 ∧
      E + delta - x ≤ (E + delta) / 2)
    (hg : g ∈ dualFrameSuccesses E delta D) :
    E - g ∈ frameWinners A E ∧ E + delta - g ∈ frameWinners A (E + delta) := by
  obtain ⟨hgD, hold, hnew⟩ := Finset.mem_filter.mp hg
  obtain ⟨hgPrime, hgE, holdhalf, hnewhalf⟩ := hD g hgD
  have hgNew : g ≤ E + delta := hgE.trans (Nat.le_add_right E delta)
  constructor
  · exact (mem_frameWinners hA).mpr
      ⟨⟨hold.two_le, holdhalf⟩, hold, by simpa only [Nat.sub_sub_self hgE] using hgPrime⟩
  · exact (mem_frameWinners hA).mpr
      ⟨⟨hnew.two_le, hnewhalf⟩, hnew, by simpa only [Nat.sub_sub_self hgNew] using hgPrime⟩

/-- Conditional joint receiver: a strict bound on the actual failure union wins both frames. -/
theorem native_dual_witness_of_union_cap {A E delta k : ℕ} (hA : 0 < A) (D : Finset ℕ)
    (hD : ∀ x ∈ D, x.Prime ∧ x ≤ E ∧ E - x ≤ E / 2 ∧
      E + delta - x ≤ (E + delta) / 2)
    (hcap : (dualFrameFailureUnion E delta D).card ≤ k) (hmargin : k < D.card) :
    ∃ g ∈ D, E - g ∈ frameWinners A E ∧ E + delta - g ∈ frameWinners A (E + delta) := by
  have hbalance := dual_success_add_badUnion_eq E delta D
  have hpositive : 0 < (dualFrameSuccesses E delta D).card := by linarith
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hpositive
  exact ⟨g, (Finset.mem_filter.mp hg).1, dual_success_native_winners hA D hD hg⟩

/-- A common-bank receiver for the actual fractional targets twelve t and thirteen t. -/
theorem twelfth_native_dual_witness_of_union_cap {A t k : ℕ} (hA : 0 < A)
    (ht : t % 2 = 0) (D : Finset ℕ)
    (hD : ∀ x ∈ D, x.Prime ∧ x ≤ 12 * t ∧ 12 * t - x ≤ (12 * t) / 2 ∧
      13 * t - x ≤ (13 * t) / 2)
    (hcap : (dualFrameFailureUnion (12 * t) t D).card ≤ k) (hmargin : k < D.card) :
    (13 * t) % 2 = 0 ∧
    ∃ g ∈ D, 12 * t - g ∈ frameWinners A (12 * t) ∧
      13 * t - g ∈ frameWinners A (13 * t) := by
  have htarget : 12 * t + t = 13 * t := by ring
  have hguard : ∀ x ∈ D, x.Prime ∧ x ≤ 12 * t ∧ 12 * t - x ≤ (12 * t) / 2 ∧
      12 * t + t - x ≤ (12 * t + t) / 2 := by
    simpa only [htarget] using hD
  refine ⟨(twelfth_target_parity t).trans ht, ?_⟩
  simpa only [htarget] using native_dual_witness_of_union_cap hA D hguard hcap hmargin

end FiveUP.MUR.ReciprocalCofactor
