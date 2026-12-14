module

public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge

open scoped BigOperators
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (depthPulse)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
  (mirroredGram mirroredJointPulse mirroredJointPulse_eq_zero_of_not_dvd mirroredGram_eq_jointPulse_expansion)
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
  (constructive_coprime_of_prime_not_dvd)
open ExactFlickerTheorem.Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open ExactFlickerTheorem.Goldbach.limits.EvenToMidpointRelationships (MidpointWaveActivationWitness)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
  (bilatHeadRough bilatHeadRough_iff genTailBank genCompPlus genGood)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
  (icbrtNat icbrtNat_eq_of_bounds nextPrimeAbove_spec extremisP0 extremisP0_cube_gt
   extremisCarrierV extremis_lower_prime_and_Lcd_eq_zero extremis_single_arm_conservation
   extremis_single_arm_goldbach_and_wave_activation_receiver
   binary_goldbach_from_extremis_single_arm_margin_above_30030)

@[expose] public section

/-!
# Goldbach `A.7` Extremis `#169` Weighted-Gram Cauchy–Schwarz, `gpf_dbl_ext` Guardrail & Signed OMC Telescope Bridge
Pure discrete `ℕ / ℤ / ℚ` opt-in research bridge (`LAW-1`–`LAW-5` clean; zero real/complex imports):
1. **Section 1 (`#169` Zero-Mean Mirrored Gram):** Exact integer & pure-`ℚ` identity linking
   `mirroredGram (S.image Nat.cast) (E : ℤ) q 0 0` to `armRightCount` (`N_R`) and `armRightDiscrepancy`
   (`d_R`), instantiated unconditionally on `extremisCarrierV E` for every prime `q ∤ E`.
2. **Section 2 (`v3.29-GUARD-GB-GPF-DBL` Conservation & Witness):** Unconditional `U_cd_ext.card ≤ ∑ N_R(q)`
   via `Finset.card_biUnion_le` (never assuming `gpf_dbl_ext = 0`), exact `U_cd_ext.card + gpf_dbl_ext.card = ∑ N_R(q)`
   under multiplicity `≤ 2` (proved unconditionally on `extremisCarrierV E`), and the pure-`ℕ` twin-prime
   witness `E = 9740646` (`6247 + 3119 * 3121 = 9740646`) certifying `1 ≤ gpf_dbl_ext`.
3. **Section 3 (Pointwise `K = 1` Pure-`ℚ` `#169` Weighted-Gram Cauchy–Schwarz Receiver):** Square-root-free
   pure-`ℚ` weighted Cauchy–Schwarz inequality, Extremis receiver certifying `W_ext(E) ≥ 1`, and direct
   wiring into `binary_goldbach_from_extremis_single_arm_margin_above_30030`.
4. **Section 4 (Pure-`ℚ` Single-Arm Signed OMC Telescope):** Exact finite-induction identity `S_final = A - D`,
   exact 4-band split `D = D_head + D_cube + D_mid + D_zone2`, positivity corollary `D < A → 0 < S_final`,
   Extremis Goldbach wiring, and capstone summary bundle.
-/

/-! ## Section 1: Exact Extremis `#169` Zero-Mean Mirrored Gram Identity -/

/-- Left-arm slice `{x ∈ S : q ∣ x}`, right-arm slice `{x ∈ S : q ∣ E - x}`, and pure-`ℚ` discrepancy `d_R`. -/
def armLeftHits (S : Finset ℕ) (q : ℕ) : Finset ℕ := S.filter fun x => q ∣ x
def armLeftCount (S : Finset ℕ) (q : ℕ) : ℕ := (armLeftHits S q).card
def armRightHits (S : Finset ℕ) (E q : ℕ) : Finset ℕ := S.filter fun x => q ∣ E - x
def armRightCount (S : Finset ℕ) (E q : ℕ) : ℕ := (armRightHits S E q).card
def armRightDiscrepancy (S : Finset ℕ) (E q : ℕ) : ℚ :=
  (armRightCount S E q : ℚ) / (S.card : ℚ) - 1 / (q : ℚ)

private theorem nat_cast_injective : Function.Injective (fun x : ℕ => (x : ℤ)) :=
  fun _ _ h => Nat.cast_inj.mp h

private theorem mirroredJointPulse_zero_zero_nat (S : Finset ℕ) (E q : ℕ) :
    mirroredJointPulse (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 = (S.card : ℤ) := by
  unfold mirroredJointPulse; rw [Finset.sum_image (fun _ _ _ _ h => nat_cast_injective h)]
  have hterm : ∀ x ∈ S, depthPulse q 0 (x : ℤ) * depthPulse q 0 ((E : ℤ) - (x : ℤ)) = 1 := by
    intro _ _; unfold depthPulse; simp only [pow_zero, one_dvd, ↓reduceIte, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem mirroredJointPulse_one_zero_nat (S : Finset ℕ) (E q : ℕ) :
    mirroredJointPulse (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 1 0 = (armLeftCount S q : ℤ) := by
  unfold mirroredJointPulse armLeftCount armLeftHits
  rw [Finset.sum_image (fun _ _ _ _ h => nat_cast_injective h), Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; unfold depthPulse
  simp only [pow_one, pow_zero, one_dvd, ↓reduceIte, mul_one, Int.ofNat_dvd]
  by_cases h : q ∣ x <;> simp [h]

private theorem mirroredJointPulse_zero_one_nat (S : Finset ℕ) (E q : ℕ) (hS : ∀ x ∈ S, x ≤ E) :
    mirroredJointPulse (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 1 = (armRightCount S E q : ℤ) := by
  unfold mirroredJointPulse armRightCount armRightHits
  rw [Finset.sum_image (fun _ _ _ _ h => nat_cast_injective h), Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_; unfold depthPulse
  rw [← Int.ofNat_sub (hS x hx)]
  simp only [pow_zero, one_dvd, ↓reduceIte, one_mul, pow_one, Int.ofNat_dvd]
  by_cases h : q ∣ E - x <;> simp [h]

/-- Exact integer `#169` `(0, 0)` mirrored Gram identity on any carrier `S ⊆ [0, E]` with `q ∤ E`. -/
theorem mirroredGram_zero_zero_nat_carrier (S : Finset ℕ) (E q : ℕ)
    (hS : ∀ x ∈ S, x ≤ E) (hnd : ¬ (q ∣ E)) :
    mirroredGram (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 =
      -(q : ℤ) * (armRightCount S E q : ℤ) + (S.card : ℤ) - (q : ℤ) * (armLeftCount S q : ℤ) := by
  rw [mirroredGram_eq_jointPulse_expansion]
  have h11 : mirroredJointPulse (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 1 1 = 0 :=
    mirroredJointPulse_eq_zero_of_not_dvd _ (E : ℤ) q 1 1
      (by simpa only [min_self, pow_one, Int.ofNat_dvd] using hnd)
  rw [h11, mirroredJointPulse_one_zero_nat, mirroredJointPulse_zero_one_nat S E q hS,
    mirroredJointPulse_zero_zero_nat]; ring

/-- When every left-arm `q`-multiple in `S` equals `q`, `armLeftCount S q = 1_{q ∈ S}`. -/
theorem armLeftCount_eq_indicator_of_dvd_eq (S : Finset ℕ) (q : ℕ)
    (hleft : ∀ x ∈ S, q ∣ x → x = q) :
    armLeftCount S q = if q ∈ S then 1 else 0 := by
  unfold armLeftCount armLeftHits; by_cases hqS : q ∈ S
  · have hsing : S.filter (fun x => q ∣ x) = {q} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hxS, hdx⟩ => hleft x hxS hdx, fun h => by subst h; exact ⟨hqS, dvd_refl x⟩⟩
    rw [hsing, Finset.card_singleton]; simp only [hqS, ↓reduceIte]
  · have hemp : S.filter (fun x => q ∣ x) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      exact fun ⟨hxS, hdx⟩ => hqS (hleft x hxS hdx ▸ hxS)
    rw [hemp, Finset.card_empty]; simp only [hqS, ↓reduceIte]

/-- **Exact `#169` Zero-Mean Mirrored Gram Identity (Integer + Pure-`ℚ`):**
On any carrier `S ⊆ [0, E]` with `Nat.Prime q`, `q ∤ E`, and `∀ x ∈ S, q ∣ x → x = q`:
`G_{0,0}(S, E, q) = -q * N_R(S, E, q) + |S| - q * 1_{q ∈ S}`, and for `0 < |S|` in pure `ℚ`:
`G_{0,0}(S, E, q) = -q * |S| * d_R(S, E, q) - q * 1_{q ∈ S}`. -/
theorem mirroredGram_zero_zero_zero_mean_identity (S : Finset ℕ) (E q : ℕ)
    (hS : ∀ x ∈ S, x ≤ E) (hq : Nat.Prime q) (hnd : ¬ (q ∣ E))
    (hleft : ∀ x ∈ S, q ∣ x → x = q) :
    mirroredGram (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 =
      -(q : ℤ) * (armRightCount S E q : ℤ) + (S.card : ℤ) - (q : ℤ) * (if q ∈ S then (1 : ℤ) else 0) ∧
    (0 < S.card →
      ((mirroredGram (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 : ℤ) : ℚ) =
        -(q : ℚ) * (S.card : ℚ) * armRightDiscrepancy S E q -
          (q : ℚ) * (if q ∈ S then (1 : ℚ) else 0)) ∧
    (0 < S.card →
      armRightDiscrepancy S E q =
        -(((mirroredGram (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 : ℤ) : ℚ) +
          (q : ℚ) * (if q ∈ S then (1 : ℚ) else 0)) / ((q : ℚ) * (S.card : ℚ))) := by
  have hZ : mirroredGram (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 =
      -(q : ℤ) * (armRightCount S E q : ℤ) + (S.card : ℤ) - (q : ℤ) * (if q ∈ S then (1 : ℤ) else 0) := by
    rw [mirroredGram_zero_zero_nat_carrier S E q hS hnd, armLeftCount_eq_indicator_of_dvd_eq S q hleft]
    by_cases hqS : q ∈ S <;> simp [hqS]
  have hQ : 0 < S.card →
      ((mirroredGram (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 : ℤ) : ℚ) =
        -(q : ℚ) * (S.card : ℚ) * armRightDiscrepancy S E q -
          (q : ℚ) * (if q ∈ S then (1 : ℚ) else 0) := fun hSpos => by
    have hq_ne : (q : ℚ) ≠ 0 := ne_of_gt ((Nat.cast_pos (α := ℚ)).mpr hq.pos)
    have hS_ne : (S.card : ℚ) ≠ 0 := ne_of_gt ((Nat.cast_pos (α := ℚ)).mpr hSpos)
    rw [hZ]; push_cast; unfold armRightDiscrepancy
    have h1 : (q : ℚ) * (S.card : ℚ) * ((armRightCount S E q : ℚ) / (S.card : ℚ)) =
        (q : ℚ) * (armRightCount S E q : ℚ) := by rw [mul_assoc, mul_div_cancel₀ _ hS_ne]
    have h2 : (q : ℚ) * (S.card : ℚ) * (1 / (q : ℚ)) = (S.card : ℚ) := by
      rw [mul_comm (q : ℚ) (S.card : ℚ), mul_assoc, mul_one_div_cancel hq_ne, mul_one]
    have h3 : -(q : ℚ) * (S.card : ℚ) * ((armRightCount S E q : ℚ) / (S.card : ℚ) - 1 / (q : ℚ)) =
        -((q : ℚ) * (S.card : ℚ) * ((armRightCount S E q : ℚ) / (S.card : ℚ))) +
        (q : ℚ) * (S.card : ℚ) * (1 / (q : ℚ)) := by ring
    linarith
  refine ⟨hZ, hQ, fun hSpos => ?_⟩
  have hqS_ne : (q : ℚ) * (S.card : ℚ) ≠ 0 :=
    mul_ne_zero (ne_of_gt ((Nat.cast_pos (α := ℚ)).mpr hq.pos)) (ne_of_gt ((Nat.cast_pos (α := ℚ)).mpr hSpos))
  rw [hQ hSpos]
  have hnum : -(-(q : ℚ) * (S.card : ℚ) * armRightDiscrepancy S E q -
      (q : ℚ) * (if q ∈ S then (1 : ℚ) else 0) + (q : ℚ) * (if q ∈ S then (1 : ℚ) else 0)) =
      ((q : ℚ) * (S.card : ℚ)) * armRightDiscrepancy S E q := by ring
  rw [hnum, mul_div_cancel_left₀ _ hqS_ne]

/-- Unconditional `#169` zero-mean mirrored Gram specialization to `extremisCarrierV E` (`∀ q` prime, `q ∤ E`). -/
theorem extremis_mirroredGram_zero_zero_identity (E q : ℕ) (hq : Nat.Prime q) (hnd : ¬ (q ∣ E)) :
    mirroredGram ((extremisCarrierV E).image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 =
      -(q : ℤ) * (armRightCount (extremisCarrierV E) E q : ℤ) + ((extremisCarrierV E).card : ℤ) -
        (q : ℤ) * (if q ∈ extremisCarrierV E then (1 : ℤ) else 0) ∧
    (0 < (extremisCarrierV E).card →
      ((mirroredGram ((extremisCarrierV E).image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 : ℤ) : ℚ) =
        -(q : ℚ) * ((extremisCarrierV E).card : ℚ) * armRightDiscrepancy (extremisCarrierV E) E q -
          (q : ℚ) * (if q ∈ extremisCarrierV E then (1 : ℚ) else 0)) := by
  have hle : ∀ x ∈ extremisCarrierV E, x ≤ E := fun x hx => by
    have h2sub : 2 ≤ E - x := (Finset.mem_filter.mp hx).2.1
    by_contra hgt; have h0 : E - x = 0 := Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_ge hgt)); linarith
  have hleft : ∀ x ∈ extremisCarrierV E, q ∣ x → x = q := fun x hx hdx =>
    (((extremis_lower_prime_and_Lcd_eq_zero E).2.1 x hx).eq_one_or_self_of_dvd q hdx).elim
      (fun h1 => False.elim (hq.ne_one h1)) (fun heq => heq.symm)
  have h := mirroredGram_zero_zero_zero_mean_identity (extremisCarrierV E) E q hle hq hnd hleft
  exact ⟨h.1, h.2.1⟩

/-! ## Section 2: `gpf_dbl_ext`-Safe Conservation (`v3.29-GUARD-GB-GPF-DBL`) & Twin-Prime Witness -/

/-- Upper-arm composite hits `U_cd_ext`, double-counted hits `gpf_dbl_ext`, and Extremis late prime banks. -/
def upperCompositeHits (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  S.filter fun x => ∃ q ∈ Q, q ∣ E - x
def upperDoubleHits (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  S.filter fun x => 2 ≤ (Q.filter fun q => q ∣ E - x).card
def extremisLateBank (E : ℕ) : Finset ℕ := genTailBank E (icbrtNat E)
def extremisLateUnshieldedBank (E : ℕ) : Finset ℕ := (extremisLateBank E).filter fun q => ¬ (q ∣ E)
def extremisLateDivisorBank (E : ℕ) : Finset ℕ := (extremisLateBank E).filter fun q => q ∣ E
def extremisDivisorHits (E : ℕ) : Finset ℕ :=
  upperCompositeHits (extremisCarrierV E) E (extremisLateDivisorBank E)

/-- **`v3.29-GUARD-GB-GPF-DBL` Unconditional Union Bound:**
`U_cd_ext.card ≤ ∑ q ∈ Q, N_R(S, E, q)` via `Finset.card_biUnion_le` (never assuming `gpf_dbl_ext = 0`). -/
theorem extremis_Ucd_le_sum_NR_safe (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) :
    (upperCompositeHits S E Q).card ≤ ∑ q ∈ Q, armRightCount S E q := by
  have hbi : upperCompositeHits S E Q = Q.biUnion (fun q => armRightHits S E q) := by
    ext x; simp only [upperCompositeHits, armRightHits, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hxS, q, hqQ, hd⟩ => ⟨q, hqQ, hxS, hd⟩, fun ⟨q, hqQ, hxS, hd⟩ => ⟨hxS, q, hqQ, hd⟩⟩
  rw [hbi]; exact Finset.card_biUnion_le

/-- **Exact `gpf_dbl_ext` Conservation (`v3.29-GUARD-GB-GPF-DBL`):**
When every `x ∈ U_cd_ext` has at most `2` divisors of `E - x` in `Q`,
`U_cd_ext.card + gpf_dbl_ext.card = ∑ q ∈ Q, N_R(S, E, q)` holds identically. -/
theorem extremis_Ucd_add_gpf_dbl_eq_sum_NR (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ)
    (hle2 : ∀ x ∈ upperCompositeHits S E Q, (Q.filter fun q => q ∣ E - x).card ≤ 2) :
    (upperCompositeHits S E Q).card + (upperDoubleHits S E Q).card = ∑ q ∈ Q, armRightCount S E q := by
  have hswap : ∑ x ∈ S, (Q.filter fun q => q ∣ E - x).card = ∑ q ∈ Q, armRightCount S E q := by
    unfold armRightCount armRightHits; simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [← hswap]; unfold upperCompositeHits upperDoubleHits
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hxS => ?_
  set m := (Q.filter fun q => q ∣ E - x).card
  have hex_iff : (∃ q ∈ Q, q ∣ E - x) ↔ 0 < m := by
    change (∃ q ∈ Q, q ∣ E - x) ↔ 0 < (Q.filter fun q => q ∣ E - x).card
    rw [Finset.card_pos]
    exact ⟨fun ⟨q, hqQ, hd⟩ => ⟨q, Finset.mem_filter.mpr ⟨hqQ, hd⟩⟩,
      fun ⟨q, hq⟩ => let ⟨hqQ, hd⟩ := Finset.mem_filter.mp hq; ⟨q, hqQ, hd⟩⟩
  by_cases hpos : 0 < m
  · have hm_le : m ≤ 2 := hle2 x (Finset.mem_filter.mpr ⟨hxS, hex_iff.mpr hpos⟩)
    have hex : ∃ q ∈ Q, q ∣ E - x := hex_iff.mpr hpos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with hm1 | hm2
    · have hm1' : m = 1 := hm1.symm; simp only [hex, hm1', ↓reduceIte, Nat.not_le.mpr (by norm_num : 1 < 2)]
    · have hm2' : m = 2 := le_antisymm hm_le (Nat.succ_le_of_lt hm2); simp only [hex, hm2', le_refl, ↓reduceIte]
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hpos
    have hnex : ¬ (∃ q ∈ Q, q ∣ E - x) := mt hex_iff.mp hpos
    simp only [hnex, hm0, ↓reduceIte, Nat.not_le.mpr (by norm_num : 0 < 2)]

private theorem prime_finset_prod_dvd {y : ℕ} :
    ∀ F : Finset ℕ, (∀ q ∈ F, Nat.Prime q ∧ q ∣ y) → (∏ q ∈ F, q) ∣ y := by
  intro F; induction F using Finset.induction_on with
  | empty => intro _; rw [Finset.prod_empty]; exact one_dvd y
  | @insert a s ha ih =>
    intro hF; rw [Finset.prod_insert ha]
    have ha_spec := hF a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        constructive_coprime_of_prime_not_dvd ha_spec.1 fun hda =>
          ((hF q (Finset.mem_insert_of_mem hq)).1.eq_one_or_self_of_dvd a hda).elim
            ha_spec.1.ne_one (fun heq => ha (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd ha_spec.2 (ih fun q hq => hF q (Finset.mem_insert_of_mem hq))

/-- Unconditional multiplicity `≤ 2`, exact `U_cd + gpf_dbl = ∑ N_R` on `extremisCarrierV E`,
and `genCompPlus` split into `q ∣ E` hits and unshielded `q ∤ E` hits. -/
theorem extremis_late_bank_mult_le_two_and_exact_conservation (E : ℕ)
    (Q : Finset ℕ) (hQ : Q ⊆ extremisLateBank E) :
    (∀ x ∈ extremisCarrierV E, (Q.filter fun q => q ∣ E - x).card ≤ 2) ∧
    (upperCompositeHits (extremisCarrierV E) E Q).card +
        (upperDoubleHits (extremisCarrierV E) E Q).card =
      ∑ q ∈ Q, armRightCount (extremisCarrierV E) E q ∧
    (genCompPlus (extremisCarrierV E) (fun x => E - x) E (icbrtNat E)).card ≤
      (extremisDivisorHits E).card +
        ∑ q ∈ extremisLateUnshieldedBank E, armRightCount (extremisCarrierV E) E q := by
  have hle2 : ∀ x ∈ extremisCarrierV E, (Q.filter fun q => q ∣ E - x).card ≤ 2 := fun x hx => by
    set F := Q.filter fun q => q ∣ E - x
    have hy_pos : 0 < E - x := lt_of_lt_of_le (by norm_num : 0 < 2) (Finset.mem_filter.mp hx).2.1
    have hprod_le : ∏ q ∈ F, q ≤ E := le_trans (Nat.le_of_dvd hy_pos (prime_finset_prod_dvd F fun q hq =>
      let ⟨hqQ, hd⟩ := Finset.mem_filter.mp hq; ⟨(Finset.mem_filter.mp (hQ hqQ)).2, hd⟩)) (Nat.sub_le E x)
    have hpow_le : (extremisP0 E) ^ F.card ≤ ∏ q ∈ F, q := by
      calc (extremisP0 E) ^ F.card = ∏ _q ∈ F, extremisP0 E := (Finset.prod_const (extremisP0 E)).symm
        _ ≤ ∏ q ∈ F, q := Finset.prod_le_prod fun q hq => by
            obtain ⟨hqIoc, hqPr⟩ := Finset.mem_filter.mp (hQ (Finset.mem_filter.mp hq).1)
            exact (nextPrimeAbove_spec (icbrtNat E)).2.1 q hqPr (Finset.mem_Ioc.mp hqIoc).1
    by_contra hgt
    have hcube : (extremisP0 E) ^ 3 ≤ E :=
      le_trans (Nat.pow_le_pow_right (nextPrimeAbove_spec (icbrtNat E)).1.1.pos (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)))
        (le_trans hpow_le hprod_le)
    exact Nat.not_le_of_gt (extremisP0_cube_gt E) hcube
  have hsub : genCompPlus (extremisCarrierV E) (fun x => E - x) E (icbrtNat E) ⊆
      extremisDivisorHits E ∪ upperCompositeHits (extremisCarrierV E) E (extremisLateUnshieldedBank E) := by
    intro x hx; obtain ⟨hxV, q, hqBank, hd, _⟩ := Finset.mem_filter.mp hx; rw [Finset.mem_union]
    by_cases hqE : q ∣ E
    · exact Or.inl (Finset.mem_filter.mpr ⟨hxV, q, Finset.mem_filter.mpr ⟨hqBank, hqE⟩, hd⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hxV, q, Finset.mem_filter.mpr ⟨hqBank, hqE⟩, hd⟩)
  exact ⟨hle2,
    extremis_Ucd_add_gpf_dbl_eq_sum_NR (extremisCarrierV E) E Q (fun x hx => hle2 x (Finset.mem_filter.mp hx).1),
    le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (extremis_Ucd_le_sum_NR_safe _ _ _) _))⟩

/-- **Pure-`ℕ` Adversarial Twin-Prime Witness (`v3.29-GUARD-GB-GPF-DBL`):**
At `E = 9740646`, `x = 6247`, `q₁ = 3119`, `q₂ = 3121`: all three are prime, `3119 < 3121 ≤ √E`,
`6247 + 3119 * 3121 = 9740646`, both `3119` and `3121` are unshielded late primes dividing `E - x`,
and `1 ≤ (upperDoubleHits (extremisCarrierV 9740646) 9740646 (extremisLateBank 9740646)).card`. -/
theorem adversarial_gpf_dbl_ext_witness_9740646 :
    Nat.Prime 3119 ∧ Nat.Prime 3121 ∧ Nat.Prime 6247 ∧
    3119 < 3121 ∧ 3121 * 3121 ≤ 9740646 ∧ 6247 + 3119 * 3121 = 9740646 ∧
    3119 ∣ 9740646 - 6247 ∧ 3121 ∣ 9740646 - 6247 ∧ ¬ (3119 ∣ 9740646) ∧ ¬ (3121 ∣ 9740646) ∧
    1 ≤ (upperDoubleHits (extremisCarrierV 9740646) 9740646 (extremisLateBank 9740646)).card := by
  have hp1 : Nat.Prime 3119 := by norm_num
  have hp2 : Nat.Prime 3121 := by norm_num
  have hpx : Nat.Prime 6247 := by norm_num
  have hc3 : icbrtNat 9740646 = 213 := icbrtNat_eq_of_bounds (by norm_num) (by norm_num)
  have hx_lt_sq : 6247 < (extremisP0 9740646) ^ 2 :=
    lt_of_lt_of_le (by norm_num : 6247 < 214 ^ 2)
      (Nat.pow_le_pow_left (Nat.succ_le_of_lt (hc3 ▸ (nextPrimeAbove_spec (icbrtNat 9740646)).1.2.1)) 2)
  have hx_rough : bilatHeadRough (icbrtNat 9740646) 6247 := by
    rw [hc3, bilatHeadRough_iff]; intro p hp hp213 hpd
    rcases hpx.eq_one_or_self_of_dvd p hpd with h1 | hself <;> [exact hp.ne_one h1; linarith]
  have hy_eq : 9740646 - 6247 = 3119 * 3121 := by norm_num
  have hy_rough : bilatHeadRough (icbrtNat 9740646) (9740646 - 6247) := by
    rw [hc3, hy_eq, bilatHeadRough_iff]; intro p hp hp213 hpd
    rcases hp.dvd_mul.mp hpd with h1 | h2
    · rcases hp1.eq_one_or_self_of_dvd p h1 with h | h <;> [exact hp.ne_one h; linarith]
    · rcases hp2.eq_one_or_self_of_dvd p h2 with h | h <;> [exact hp.ne_one h; linarith]
  have hx_mem : 6247 ∈ extremisCarrierV 9740646 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by norm_num, hx_lt_sq⟩, by norm_num, hx_rough, hy_rough⟩
  have hq1_bank : 3119 ∈ extremisLateBank 9740646 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by rw [hc3]; norm_num, Nat.le_sqrt.mpr (by norm_num)⟩, hp1⟩
  have hq2_bank : 3121 ∈ extremisLateBank 9740646 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by rw [hc3]; norm_num, Nat.le_sqrt.mpr (by norm_num)⟩, hp2⟩
  have hpair_sub : ({3119, 3121} : Finset ℕ) ⊆ (extremisLateBank 9740646).filter (fun q => q ∣ 9740646 - 6247) := by
    intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq2
    · exact Finset.mem_filter.mpr ⟨hq1_bank, by rw [hy_eq]; exact dvd_mul_right 3119 3121⟩
    · rw [Finset.mem_singleton.mp hq2]; exact Finset.mem_filter.mpr ⟨hq2_bank, by rw [hy_eq]; exact dvd_mul_left 3121 3119⟩
  have hcard2 : 2 ≤ ((extremisLateBank 9740646).filter (fun q => q ∣ 9740646 - 6247)).card :=
    (show ({3119, 3121} : Finset ℕ).card = 2 by rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]) ▸
      Finset.card_le_card hpair_sub
  exact ⟨hp1, hp2, hpx, by norm_num, by norm_num, by norm_num,
    by rw [hy_eq]; exact dvd_mul_right 3119 3121, by rw [hy_eq]; exact dvd_mul_left 3121 3119, by norm_num, by norm_num,
    Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨6247, Finset.mem_filter.mpr ⟨hx_mem, hcard2⟩⟩)⟩

/-! ## Section 3: Pointwise `K = 1` Pure-`ℚ` `#169` Weighted-Gram Cauchy–Schwarz Extremis Receiver -/

/-- **Pure-`ℚ` Weighted Cauchy–Schwarz Inequality (Zero Square Roots):**
`(∑ q ∈ Q, d q)^2 ≤ (∑ q ∈ Q, 1 / w q) * (∑ q ∈ Q, w q * (d q)^2)` for `∀ q ∈ Q, 0 < w q`. -/
theorem finset_weighted_cauchy_schwarz_rat (Q : Finset ℕ) (w d : ℕ → ℚ)
    (hw : ∀ q ∈ Q, 0 < w q) :
    (∑ q ∈ Q, d q) ^ 2 ≤ (∑ q ∈ Q, 1 / w q) * (∑ q ∈ Q, w q * (d q) ^ 2) := by
  by_cases hQ : Q = ∅
  · subst hQ; simp
  · set A : ℚ := ∑ q ∈ Q, 1 / w q; set B : ℚ := ∑ q ∈ Q, d q; set C : ℚ := ∑ q ∈ Q, w q * (d q) ^ 2
    have hApos : 0 < A := Finset.sum_pos (fun q hq => div_pos zero_lt_one (hw q hq))
      (Finset.nonempty_iff_ne_empty.mpr hQ)
    set t : ℚ := B / A
    have hquad_nn : 0 ≤ ∑ q ∈ Q, w q * (d q - t / w q) ^ 2 :=
      Finset.sum_nonneg fun q hq => mul_nonneg (le_of_lt (hw q hq)) (sq_nonneg _)
    have hexp : ∑ q ∈ Q, w q * (d q - t / w q) ^ 2 = C - 2 * t * B + t ^ 2 * A := by
      have hpt : ∀ q ∈ Q, w q * (d q - t / w q) ^ 2 =
          w q * (d q) ^ 2 - (2 * t) * d q + t ^ 2 * (1 / w q) := fun q hq => by
        have h1 : w q * (t / w q) = t := mul_div_cancel₀ t (ne_of_gt (hw q hq))
        have h2 : w q * (t / w q) ^ 2 = t ^ 2 * (1 / w q) := by rw [sq, ← mul_assoc, h1]; ring
        calc w q * (d q - t / w q) ^ 2
            = w q * (d q) ^ 2 - 2 * d q * (w q * (t / w q)) + w q * (t / w q) ^ 2 := by ring
          _ = w q * (d q) ^ 2 - (2 * t) * d q + t ^ 2 * (1 / w q) := by rw [h1, h2]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hAt : A * t = B := mul_div_cancel₀ B (ne_of_gt hApos)
    have hmul : 0 ≤ A * (C - 2 * t * B + t ^ 2 * A) := mul_nonneg (le_of_lt hApos) (hexp ▸ hquad_nn)
    have hident : A * (C - 2 * t * B + t ^ 2 * A) = A * C - B ^ 2 := by
      calc A * (C - 2 * t * B + t ^ 2 * A) = A * C - 2 * (A * t) * B + (A * t) ^ 2 := by ring
        _ = A * C - B ^ 2 := by rw [hAt]; ring
    linarith

/-- Harmonic weight sum `H_late(Q) = ∑_{q ∈ Q} 1 / q` and weighted `#169` Gram energy `E_{169,w}(S, E, Q)`. -/
def harmonicSumRat (Q : Finset ℕ) : ℚ := ∑ q ∈ Q, (1 : ℚ) / (q : ℚ)
def weightedGramEnergyRat (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) : ℚ :=
  ∑ q ∈ Q, (q : ℚ) * (armRightDiscrepancy S E q) ^ 2

/-- Exact identity rewriting `weightedGramEnergyRat` directly in terms of Lean's `#169` `mirroredGram`. -/
theorem weightedGramEnergyRat_eq_mirroredGram_sum (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ)
    (hSpos : 0 < S.card) (hS : ∀ x ∈ S, x ≤ E)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ ¬ (q ∣ E) ∧ ∀ x ∈ S, q ∣ x → x = q) :
    weightedGramEnergyRat S E Q =
      ∑ q ∈ Q, (((mirroredGram (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 : ℤ) : ℚ) +
        (q : ℚ) * (if q ∈ S then (1 : ℚ) else 0)) ^ 2 / ((q : ℚ) * (S.card : ℚ) ^ 2) := by
  unfold weightedGramEnergyRat; refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hqPr, hnd, hleft⟩ := hQ q hq
  have hdR := (mirroredGram_zero_zero_zero_mean_identity S E q hS hqPr hnd hleft).2.2 hSpos
  set g : ℚ := ((mirroredGram (S.image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 : ℤ) : ℚ) +
    (q : ℚ) * (if q ∈ S then (1 : ℚ) else 0)
  rw [hdR, div_pow, neg_sq, mul_pow, mul_div_assoc']
  have hfac : (q : ℚ) * g ^ 2 / ((q : ℚ) ^ 2 * (S.card : ℚ) ^ 2) =
      ((q : ℚ) * g ^ 2) / ((q : ℚ) * ((q : ℚ) * (S.card : ℚ) ^ 2)) := by congr 1; ring
  rw [hfac, mul_div_mul_left _ _ (ne_of_gt ((Nat.cast_pos (α := ℚ)).mpr hqPr.pos))]

/-- **Pointwise `K = 1` Pure-`ℚ` Square-Root-Free `#169` Weighted-Gram Cauchy–Schwarz Receiver (`⇒ W_ext ≥ 1`):**
If `0 < |S|`, `U_cd ⊆ S`, `|U_cd| ≤ U_div_E + ∑_{q ∈ Q} N_R(q)`, `H_late + U_div_E / |S| < 1`, and
`H_late * E_{169,w} < (1 - H_late - U_div_E / |S|)^2`, then `|U_cd| < |S|` and `0 < |S \ U_cd|`. -/
theorem extremis_pointwise_gram_cs_receiver_W_pos
    (S U_cd Q : Finset ℕ) (E U_div_E : ℕ)
    (hSpos : 0 < S.card) (hUsub : U_cd ⊆ S) (hQpos : ∀ q ∈ Q, 0 < q)
    (hcov : U_cd.card ≤ U_div_E + ∑ q ∈ Q, armRightCount S E q)
    (hhead : harmonicSumRat Q + (U_div_E : ℚ) / (S.card : ℚ) < 1)
    (hcs : harmonicSumRat Q * weightedGramEnergyRat S E Q <
      (1 - harmonicSumRat Q - (U_div_E : ℚ) / (S.card : ℚ)) ^ 2) :
    U_cd.card < S.card ∧ 0 < (S \ U_cd).card := by
  set s : ℚ := (S.card : ℚ); have hs_pos : 0 < s := (Nat.cast_pos (α := ℚ)).mpr hSpos
  set H : ℚ := harmonicSumRat Q; set D : ℚ := ∑ q ∈ Q, armRightDiscrepancy S E q
  set M : ℚ := 1 - H - (U_div_E : ℚ) / s
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hCS_ineq : D ^ 2 ≤ H * weightedGramEnergyRat S E Q :=
    finset_weighted_cauchy_schwarz_rat Q (fun q => (q : ℚ)) (armRightDiscrepancy S E)
      (fun q hq => (Nat.cast_pos (α := ℚ)).mpr (hQpos q hq))
  have hD_lt_M : D < M := by
    by_contra hge; have hMleD : M ≤ D := not_lt.mp hge; have hsq : M ^ 2 ≤ D ^ 2 := by nlinarith
    linarith
  have hsum_dR : D = ((∑ q ∈ Q, armRightCount S E q : ℕ) : ℚ) / s - H := by
    dsimp only [D, H]; unfold armRightDiscrepancy harmonicSumRat
    rw [Finset.sum_sub_distrib]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Nat.cast_sum]
  have hcovQ : (U_cd.card : ℚ) / s ≤ (U_div_E : ℚ) / s + H + D := by
    have hcov' : (U_cd.card : ℚ) ≤ (U_div_E : ℚ) + ((∑ q ∈ Q, armRightCount S E q : ℕ) : ℚ) := by
      exact_mod_cast hcov
    have hdiv := div_le_div_of_nonneg_right hcov' (le_of_lt hs_pos); rw [add_div] at hdiv; linarith
  have hltN : U_cd.card < S.card :=
    (Nat.cast_lt (α := ℚ)).mp ((div_lt_one hs_pos).mp (by dsimp only [M] at hD_lt_M; linarith))
  have hsdiff : (S \ U_cd).card + U_cd.card = S.card := Finset.card_sdiff_add_card_eq_card hUsub
  exact ⟨hltN, by linarith⟩

/-- Single-even Extremis Goldbach receiver from the pure-`ℚ` `#169` Weighted-Gram Cauchy–Schwarz inequality. -/
theorem extremis_gram_cs_goldbach_receiver {E : ℕ} (hE : 50 ≤ E) (hEven : E % 2 = 0)
    (hSpos : 0 < (extremisCarrierV E).card)
    (hhead : harmonicSumRat (extremisLateUnshieldedBank E) +
      ((extremisDivisorHits E).card : ℚ) / ((extremisCarrierV E).card : ℚ) < 1)
    (hcs : harmonicSumRat (extremisLateUnshieldedBank E) *
        weightedGramEnergyRat (extremisCarrierV E) E (extremisLateUnshieldedBank E) <
      (1 - harmonicSumRat (extremisLateUnshieldedBank E) -
        ((extremisDivisorHits E).card : ℚ) / ((extremisCarrierV E).card : ℚ)) ^ 2) :
    (genCompPlus (extremisCarrierV E) (fun x => E - x) E (icbrtNat E)).card < (extremisCarrierV E).card ∧
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = E) ∧
    Nonempty (GoldbachPrimePair E) ∧ Nonempty (MidpointWaveActivationWitness (E / 2)) := by
  have hlt := (extremis_pointwise_gram_cs_receiver_W_pos (extremisCarrierV E)
    (genCompPlus (extremisCarrierV E) (fun x => E - x) E (icbrtNat E))
    (extremisLateUnshieldedBank E) E (extremisDivisorHits E).card
    hSpos (Finset.filter_subset _ _)
    (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.pos)
    (extremis_late_bank_mult_le_two_and_exact_conservation E
      (extremisLateUnshieldedBank E) (Finset.filter_subset _ _)).2.2
    hhead hcs).1
  exact ⟨hlt, extremis_single_arm_goldbach_and_wave_activation_receiver hE hEven hlt⟩

/-- **`#113` Global Binary Goldbach Hook from Pointwise `#169` Weighted-Gram Cauchy–Schwarz Above `30,030`.** -/
theorem binary_goldbach_from_extremis_gram_cs_above_30030
    (h_cs : ∀ M : ℕ, 30030 < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      0 < (extremisCarrierV (2 * M)).card ∧
      harmonicSumRat (extremisLateUnshieldedBank (2 * M)) +
        ((extremisDivisorHits (2 * M)).card : ℚ) / ((extremisCarrierV (2 * M)).card : ℚ) < 1 ∧
      harmonicSumRat (extremisLateUnshieldedBank (2 * M)) *
          weightedGramEnergyRat (extremisCarrierV (2 * M)) (2 * M) (extremisLateUnshieldedBank (2 * M)) <
        (1 - harmonicSumRat (extremisLateUnshieldedBank (2 * M)) -
          ((extremisDivisorHits (2 * M)).card : ℚ) / ((extremisCarrierV (2 * M)).card : ℚ)) ^ 2) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) :=
  binary_goldbach_from_extremis_single_arm_margin_above_30030 fun M hM hres => by
    obtain ⟨hSpos, hhead, hcs⟩ := h_cs M hM hres
    exact (extremis_gram_cs_goldbach_receiver (E := 2 * M) (by linarith) (Nat.mul_mod_right 2 M)
      hSpos hhead hcs).1

/-! ## Section 4: Pure-`ℚ` Single-Arm Signed OMC Telescope Identity (`G(M) = A(M) - D(M)`) -/

/-- Pure-`ℚ` density products, local ratio `r_k = ν_k / p_k`, main term `A`, and discrepancy `D`. -/
def omcProdRange (r : ℕ → ℚ) (lo hi : ℕ) : ℚ := ∏ j ∈ Finset.Ico lo hi, (1 - r j)
def omcProdTail (ps : List ℕ) (r : ℕ → ℚ) (k : ℕ) : ℚ := omcProdRange r (k + 1) ps.length
def omcPrimeRate (ps : List ℕ) (ν : ℕ → ℕ) (k : ℕ) : ℚ := (ν k : ℚ) / (ps.getD k 0 : ℚ)
def omcMainTerm (S₀ : ℚ) (r : ℕ → ℚ) (n : ℕ) : ℚ := S₀ * omcProdRange r 0 n
def omcStepDiscrepancy (S H r : ℕ → ℚ) (n k : ℕ) : ℚ := omcProdRange r (k + 1) n * (H k - r k * S k)
def omcTotalDiscrepancy (S H r : ℕ → ℚ) (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, omcStepDiscrepancy S H r n k

/-- Four-band decomposition of `omcTotalDiscrepancy` across `(head, cube, mid, zone2)`. -/
def omcBandDiscrepancyHead (ps : List ℕ) (S H r : ℕ → ℚ) (headCut : ℕ) : ℚ :=
  ∑ k ∈ (Finset.range ps.length).filter (fun k => ps.getD k 0 ≤ headCut), omcStepDiscrepancy S H r ps.length k
def omcBandDiscrepancyCube (ps : List ℕ) (S H r : ℕ → ℚ) (headCut c3 : ℕ) : ℚ :=
  ∑ k ∈ (Finset.range ps.length).filter (fun k => headCut < ps.getD k 0 ∧ ps.getD k 0 ≤ c3), omcStepDiscrepancy S H r ps.length k
def omcBandDiscrepancyMid (ps : List ℕ) (S H r : ℕ → ℚ) (c3 halfSqrt : ℕ) : ℚ :=
  ∑ k ∈ (Finset.range ps.length).filter (fun k => c3 < ps.getD k 0 ∧ ps.getD k 0 ≤ halfSqrt), omcStepDiscrepancy S H r ps.length k
def omcBandDiscrepancyZone2 (ps : List ℕ) (S H r : ℕ → ℚ) (halfSqrt : ℕ) : ℚ :=
  ∑ k ∈ (Finset.range ps.length).filter (fun k => halfSqrt < ps.getD k 0), omcStepDiscrepancy S H r ps.length k

private theorem omcProdRange_succ (r : ℕ → ℚ) {lo n : ℕ} (hlo : lo ≤ n) :
    omcProdRange r lo (n + 1) = (1 - r n) * omcProdRange r lo n := by
  unfold omcProdRange
  have hIco : Finset.Ico lo (n + 1) = insert n (Finset.Ico lo n) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le (Nat.le_of_lt_succ h2)).elim Or.inl (fun hlt => Or.inr ⟨h1, hlt⟩),
      fun h => h.elim (fun e => by subst e; exact ⟨hlo, Nat.lt_succ_self j⟩)
        (fun ⟨h1, h2⟩ => ⟨h1, Nat.lt_succ_of_lt h2⟩)⟩
  rw [hIco, Finset.prod_insert (fun h => Nat.lt_irrefl n (Finset.mem_Ico.mp h).2)]

private theorem signed_omc_telescope_exact_nat (S H r : ℕ → ℚ) :
    ∀ n : ℕ, (∀ k < n, S (k + 1) = S k - H k) →
      S n = omcMainTerm (S 0) r n - omcTotalDiscrepancy S H r n
  | 0, _ => by unfold omcMainTerm omcTotalDiscrepancy omcProdRange; simp
  | n + 1, hstep => by
    have ih := signed_omc_telescope_exact_nat S H r n fun k hk => hstep k (Nat.lt_succ_of_lt hk)
    have hmain : omcMainTerm (S 0) r (n + 1) = (1 - r n) * omcMainTerm (S 0) r n := by
      unfold omcMainTerm; rw [omcProdRange_succ r (Nat.zero_le n)]; ring
    have hdisc : omcTotalDiscrepancy S H r (n + 1) =
        (1 - r n) * omcTotalDiscrepancy S H r n + (H n - r n * S n) := by
      unfold omcTotalDiscrepancy; rw [Finset.sum_range_succ, Finset.mul_sum]
      have hhead : ∑ k ∈ Finset.range n, omcStepDiscrepancy S H r (n + 1) k =
          ∑ k ∈ Finset.range n, (1 - r n) * omcStepDiscrepancy S H r n k :=
        Finset.sum_congr rfl fun k hk => by
          unfold omcStepDiscrepancy
          rw [omcProdRange_succ r (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]; ring
      have hlast : omcStepDiscrepancy S H r (n + 1) n = H n - r n * S n := by
        unfold omcStepDiscrepancy omcProdRange; simp
      rw [hhead, hlast]
    rw [hmain, hdisc, hstep n (Nat.lt_succ_self n), ih]; ring

/-- **Pure-`ℚ` Single-Arm Signed OMC Telescope Identity (`G(M) = A(M) - D(M)`):**
`S ps.length = S 0 * ∏_{j < ps.length} (1 - r j) - ∑_{k < ps.length} prodTail(k) * (H k - r k * S k)`. -/
theorem signed_omc_telescope_exact_rat (ps : List ℕ) (S H r : ℕ → ℚ)
    (hstep : ∀ k < ps.length, S (k + 1) = S k - H k) :
    S ps.length = omcMainTerm (S 0) r ps.length - omcTotalDiscrepancy S H r ps.length ∧
    omcTotalDiscrepancy S H r ps.length =
      ∑ k ∈ Finset.range ps.length, omcProdTail ps r k * (H k - r k * S k) :=
  ⟨signed_omc_telescope_exact_nat S H r ps.length hstep, rfl⟩

/-- Explicit `r_k = ν_k / p_k` specialization of `signed_omc_telescope_exact_rat`. -/
theorem signed_omc_telescope_prime_rate_rat (ps : List ℕ) (ν : ℕ → ℕ) (S H : ℕ → ℚ)
    (hstep : ∀ k < ps.length, S (k + 1) = S k - H k) :
    S ps.length = omcMainTerm (S 0) (omcPrimeRate ps ν) ps.length -
      omcTotalDiscrepancy S H (omcPrimeRate ps ν) ps.length :=
  (signed_omc_telescope_exact_rat ps S H (omcPrimeRate ps ν) hstep).1

/-- **Exact 4-Band Signed OMC Discrepancy Partition (`D = D_head + D_cube + D_mid + D_zone2`):**
For any non-decreasing thresholds `headCut ≤ c3 ≤ halfSqrt`, `D` splits identically into the 4 bands. -/
theorem signed_omc_telescope_four_band_split (ps : List ℕ) (S H r : ℕ → ℚ)
    {headCut c3 halfSqrt : ℕ} (h1 : headCut ≤ c3) (h2 : c3 ≤ halfSqrt) :
    omcTotalDiscrepancy S H r ps.length =
      omcBandDiscrepancyHead ps S H r headCut + omcBandDiscrepancyCube ps S H r headCut c3 +
      omcBandDiscrepancyMid ps S H r c3 halfSqrt + omcBandDiscrepancyZone2 ps S H r halfSqrt := by
  unfold omcTotalDiscrepancy omcBandDiscrepancyHead omcBandDiscrepancyCube
    omcBandDiscrepancyMid omcBandDiscrepancyZone2
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; set p := ps.getD k 0
  rcases le_or_gt p headCut with hp1 | hp1
  · simp [hp1, Nat.not_lt_of_ge hp1, Nat.not_lt_of_ge (le_trans hp1 h1), Nat.not_lt_of_ge (le_trans (le_trans hp1 h1) h2)]
  · rcases le_or_gt p c3 with hp2 | hp2
    · simp [hp1, hp2, Nat.not_le_of_gt hp1, Nat.not_lt_of_ge hp2, Nat.not_lt_of_ge (le_trans hp2 h2)]
    · rcases le_or_gt p halfSqrt with hp3 | hp3
      · simp [hp2, hp3, Nat.not_le_of_gt hp1, Nat.not_le_of_gt hp2, Nat.not_lt_of_ge hp3]
      · simp [hp3, Nat.not_le_of_gt hp1, Nat.not_le_of_gt hp2, Nat.not_le_of_gt hp3]

/-- Positivity corollary `D < A → 0 < S_final`. -/
theorem signed_omc_telescope_pos_of_lt (ps : List ℕ) (S H r : ℕ → ℚ)
    (hstep : ∀ k < ps.length, S (k + 1) = S k - H k)
    (hlt : omcTotalDiscrepancy S H r ps.length < omcMainTerm (S 0) r ps.length) :
    0 < S ps.length := by
  rw [(signed_omc_telescope_exact_rat ps S H r hstep).1]; linarith

/-- Direct Extremis Goldbach receiver from the pure-`ℚ` Signed OMC Telescope (`D < A ⇒ GoldbachPrimePair E`). -/
theorem extremis_signed_omc_telescope_goldbach_receiver {E : ℕ} (hE : 50 ≤ E) (hEven : E % 2 = 0)
    (ps : List ℕ) (S H r : ℕ → ℚ)
    (hstep : ∀ k < ps.length, S (k + 1) = S k - H k)
    (hfinal : S ps.length = ((genGood (extremisCarrierV E) (fun x => E - x)).card : ℚ))
    (hlt : omcTotalDiscrepancy S H r ps.length < omcMainTerm (S 0) r ps.length) :
    (genCompPlus (extremisCarrierV E) (fun x => E - x) E (icbrtNat E)).card < (extremisCarrierV E).card ∧
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = E) ∧
    Nonempty (GoldbachPrimePair E) ∧ Nonempty (MidpointWaveActivationWitness (E / 2)) := by
  have hgood_pos : 0 < (genGood (extremisCarrierV E) (fun x => E - x)).card :=
    (Nat.cast_pos (α := ℚ)).mp (hfinal ▸ signed_omc_telescope_pos_of_lt ps S H r hstep hlt)
  have hcons := extremis_single_arm_conservation hE
  have hltU : (genCompPlus (extremisCarrierV E) (fun x => E - x) E (icbrtNat E)).card <
      (extremisCarrierV E).card := by linarith
  exact ⟨hltU, extremis_single_arm_goldbach_and_wave_activation_receiver hE hEven hltU⟩

/-- **Capstone Summary Bundle (`V329-PROMO-GB-01`):**
Bundles the unconditional Extremis `#169` zero-mean mirrored Gram identity, `v3.29-GUARD-GB-GPF-DBL`
exact conservation and `E = 9740646` witness, pure-`ℚ` weighted Cauchy–Schwarz inequality, and
exact 4-band Signed OMC Telescope identity (`S_final = A - D`). -/
theorem goldbach_v329_extremis_gram_cs_and_omc_bundle :
    (∀ E q : ℕ, Nat.Prime q → ¬ (q ∣ E) →
      mirroredGram ((extremisCarrierV E).image fun x : ℕ => (x : ℤ)) (E : ℤ) q 0 0 =
        -(q : ℤ) * (armRightCount (extremisCarrierV E) E q : ℤ) + ((extremisCarrierV E).card : ℤ) -
          (q : ℤ) * (if q ∈ extremisCarrierV E then (1 : ℤ) else 0)) ∧
    (∀ E : ℕ, ∀ Q : Finset ℕ, Q ⊆ extremisLateBank E →
      (upperCompositeHits (extremisCarrierV E) E Q).card +
          (upperDoubleHits (extremisCarrierV E) E Q).card =
        ∑ q ∈ Q, armRightCount (extremisCarrierV E) E q) ∧
    (1 ≤ (upperDoubleHits (extremisCarrierV 9740646) 9740646 (extremisLateBank 9740646)).card) ∧
    (∀ Q : Finset ℕ, ∀ w d : ℕ → ℚ, (∀ q ∈ Q, 0 < w q) →
      (∑ q ∈ Q, d q) ^ 2 ≤ (∑ q ∈ Q, 1 / w q) * (∑ q ∈ Q, w q * (d q) ^ 2)) ∧
    (∀ ps : List ℕ, ∀ S H r : ℕ → ℚ, ∀ headCut c3 halfSqrt : ℕ,
      headCut ≤ c3 → c3 ≤ halfSqrt → (∀ k < ps.length, S (k + 1) = S k - H k) →
      S ps.length = omcMainTerm (S 0) r ps.length -
        (omcBandDiscrepancyHead ps S H r headCut + omcBandDiscrepancyCube ps S H r headCut c3 +
         omcBandDiscrepancyMid ps S H r c3 halfSqrt + omcBandDiscrepancyZone2 ps S H r halfSqrt)) :=
  ⟨fun E q hq hnd => (extremis_mirroredGram_zero_zero_identity E q hq hnd).1,
   fun E Q hQ => (extremis_late_bank_mult_le_two_and_exact_conservation E Q hQ).2.1,
   adversarial_gpf_dbl_ext_witness_9740646.2.2.2.2.2.2.2.2.2.2,
   finset_weighted_cauchy_schwarz_rat,
   fun ps S H r headCut c3 halfSqrt h1 h2 hstep => by
     rw [← signed_omc_telescope_four_band_split ps S H r h1 h2]
     exact (signed_omc_telescope_exact_rat ps S H r hstep).1⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
