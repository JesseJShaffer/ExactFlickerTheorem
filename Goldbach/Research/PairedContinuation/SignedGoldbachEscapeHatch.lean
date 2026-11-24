import TwinPrimes.SignedPolignacTwinBridge
import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SignedGoldbachEscapeHatch

open ExactFlickerTheorem.TwinPrimes.SignedPolignacTwinBridge
  (IsSignedOMCTargetPair postBangZeroNegSqStruckLanes
   signedOMCTargetPair_trichotomy_across_bangZero
   postBangZero_eight_of_eight_wheel_sqa_immune_of_mod_six_eq_two)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
  (signedOMCComplement)
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
  (mod30WheelLanes)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec factorialExec_pos_and_dvd)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (goldbach_through_fact6_sq goldbach_through_fact7_sq goldbach_through_primorial23)

/-!
# Jesse's Quarantined Escape Hatch (`Route J-ESC`): `ℕ ↪ ℤ` Signed Goldbach Across `!0`

> **STRICT QUARANTINE NOTICE (`ℕ` vs `ℤ`):**
> This module is strictly quarantined as an integer (`ℕ ↪ ℤ`, pure discrete, `0` `ℝ`/`ℂ`) escape
> hatch across `!0`. It NEVER claims or silently substitutes for classical positive-only `ℕ` Binary
> Goldbach (`p₁ + p₂ = E` with `p₁, p₂ > 0`). Any witness on the pre-`!0` branch (`p₁ < E`)
> projects back cleanly to classical `ℕ` Binary Goldbach; any witness on the post-`!0` branch
> (`p₁ > E`) certifies the signed prime-difference branch `p₁ + (-|p₂|) = E`.

Formalizes:
1. Canonical `#138`/`#149` `SignedGoldbachTarget` and exact `!0` trichotomy split into classical
   sum vs. post-`!0` signed prime difference.
2. Clean pre-`!0` classical projection + automatic certification of `E = 2` (via `5 - 3 = 2`)
   and all even targets up to `(7!)^2 = 25,401,600` (and `23# = 223,092,870`).
3. **Unclipped Complete-Wave Period Theorem:** On the unclipped post-`!0` domain `[E + 1, ∞)`,
   arbitrarily many complete factorial/primorial wave periods `[a, a + K·A)` fit with ZERO
   boundary clipping and exact balanced residue count `K` per residue class modulo `A`.
4. **Post-`!0` `8/8` Mod-30 Wheel Square Immunity on `E02/E08` (`E % 6 = 2`)** wired directly
   from `#149`.
5. Clean hanging `Prop` hypothesis `SignedUnclippedSurvivalGate` discharging `SignedGoldbachTarget`
   across all even `E ≥ 2` anchored at exact factorial coset `(7!)^2 = 25,401,600`.
-/

-- ============================================================================
-- Section 1: Quarantined `SignedGoldbachTarget` & `!0` Branch Separation
-- ============================================================================

/-- Quarantined `ℕ ↪ ℤ` Signed Goldbach Target (`#138` / `#149`):
    there exists a prime `p₁ : ℕ` whose signed OMC complement `E - p₁ : ℤ` has prime magnitude. -/
def SignedGoldbachTarget (E : ℕ) : Prop :=
  ∃ p₁ : ℕ, IsSignedOMCTargetPair (E : ℤ) p₁

/-- **Strict Quarantine Split Across `!0` (`#149`):**
    `SignedGoldbachTarget E` holds iff EITHER classical positive Binary Goldbach holds (`p₁ + p₂ = E`,
    pre-`!0` branch) OR a signed post-`!0` prime difference holds (`p₁ = p₂ + E`, post-`!0` branch). -/
theorem signedGoldbachTarget_iff_classical_or_postBangZero (E : ℕ) :
    SignedGoldbachTarget E ↔
      (∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = E) ∨
      (∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ = p₂ + E) := by
  constructor
  · rintro ⟨p₁, hpair⟩
    have htri := (signedOMCTargetPair_trichotomy_across_bangZero (E : ℤ) p₁ 1 le_rfl hpair).2
    rcases htri with hpre | hpost
    · left
      rcases hpre.2.2.2 with ⟨p₂, hp2, _, hsum⟩
      have hNat : p₁ + p₂ = E := by
        have hInt : ((p₁ + p₂ : ℕ) : ℤ) = (E : ℤ) := by push_cast; linarith
        exact Int.ofNat.inj hInt
      exact ⟨p₁, p₂, hpair.1, hp2, hNat⟩
    · right
      rcases hpost.2.2.2 with ⟨p₂, hp2, _, hdiff⟩
      have hNat : p₁ = p₂ + E := by
        have hInt : (p₁ : ℤ) = ((p₂ + E : ℕ) : ℤ) := by push_cast; linarith
        exact Int.ofNat.inj hInt
      exact ⟨p₁, p₂, hpair.1, hp2, hNat⟩
  · rintro (⟨p₁, p₂, hp1, hp2, hsum⟩ | ⟨p₁, p₂, hp1, hp2, hdiff⟩)
    · refine ⟨p₁, hp1, ?_⟩
      have hcomp : signedOMCComplement (E : ℤ) (p₁ : ℤ) = (p₂ : ℤ) := by
        unfold signedOMCComplement
        have : (E : ℤ) = (p₁ : ℤ) + (p₂ : ℤ) := by exact_mod_cast hsum.symm
        linarith
      rw [hcomp, Int.natAbs_natCast]
      exact hp2
    · refine ⟨p₁, hp1, ?_⟩
      have hcomp : signedOMCComplement (E : ℤ) (p₁ : ℤ) = -(p₂ : ℤ) := by
        unfold signedOMCComplement
        have : (p₁ : ℤ) = (p₂ : ℤ) + (E : ℤ) := by exact_mod_cast hdiff
        linarith
      rw [hcomp, Int.natAbs_neg, Int.natAbs_natCast]
      exact hp2

/-- Any classical `ℕ` Binary Goldbach witness embeds strictly on the pre-`!0` branch. -/
theorem signedGoldbachTarget_of_hasGoldbachPair {E : ℕ} (h : HasGoldbachPair E) :
    SignedGoldbachTarget E := by
  rcases h with ⟨a, _, haM, hpa, hpu⟩
  have haE : a ≤ E := le_trans haM (Nat.div_le_self E 2)
  exact (signedGoldbachTarget_iff_classical_or_postBangZero E).mpr
    (Or.inl ⟨a, E - a, hpa, hpu, Nat.add_sub_of_le haE⟩)

/-- **Strict Pre-`!0` Quarantine Projection:**
    Whenever a signed witness stays strictly before `!0` (`p₁ < E`), it projects cleanly back to
    classical positive-only `ℕ` Binary Goldbach (`HasGoldbachPair E`). -/
theorem hasGoldbachPair_of_preBangZero_signed_witness {E p₁ : ℕ}
    (hpair : IsSignedOMCTargetPair (E : ℤ) p₁) (hlt : p₁ < E) :
    HasGoldbachPair E := by
  have hcomp : signedOMCComplement (E : ℤ) (p₁ : ℤ) = ((E - p₁ : ℕ) : ℤ) := by
    unfold signedOMCComplement
    rw [Int.ofNat_sub (le_of_lt hlt)]
  have hp2 : Nat.Prime (E - p₁) := by
    have hpr := hpair.2
    rw [hcomp, Int.natAbs_natCast] at hpr
    exact hpr
  rcases le_or_gt p₁ (E / 2) with hle | hgt
  · exact ⟨p₁, hpair.1.two_le, hle, hpair.1, hp2⟩
  · have hsub_le : E - p₁ ≤ E / 2 := by
      have h2 : E ≤ 2 * (E / 2) + 1 := by
        have hdiv := Nat.div_add_mod E 2
        have hmod : E % 2 < 2 := Nat.mod_lt E (by norm_num)
        linarith
      have hleE : p₁ ≤ E := le_of_lt hlt
      have := Nat.sub_add_cancel hleE
      linarith
    have hsub_sub : E - (E - p₁) = p₁ := Nat.sub_sub_self (le_of_lt hlt)
    exact ⟨E - p₁, hp2.two_le, hsub_le, hp2, hsub_sub.symm ▸ hpair.1⟩

/-- Explicit `E = 2` Signed Goldbach witness on the post-`!0` Twin Prime branch (`5 + (-3) = 2`). -/
theorem signedGoldbachTarget_two : SignedGoldbachTarget 2 :=
  (signedGoldbachTarget_iff_classical_or_postBangZero 2).mpr
    (Or.inr ⟨5, 3, by norm_num, by norm_num, by norm_num⟩)

-- ============================================================================
-- Section 2: Unclipped Complete-Wave Period Exact Residue Balance
-- ============================================================================

private theorem single_period_residue_card {a A r : ℕ} (hA : 0 < A) (hr : r < A) :
    ((Finset.Ico a (a + A)).filter (fun x => x % A = r)).card = 1 := by
  let d := (r + A - a % A) % A
  have hd_lt : d < A := Nat.mod_lt _ hA
  have hmem : a + d ∈ Finset.Ico a (a + A) := Finset.mem_Ico.mpr ⟨Nat.le_add_right a d, by linarith⟩
  have hmod_d : (a + d) % A = r := by
    have ham_lt : a % A < A := Nat.mod_lt a hA
    have hle : a % A ≤ r + A := by linarith
    have hsub := Nat.sub_add_cancel hle
    calc (a + d) % A
        = (a % A + d % A) % A := Nat.add_mod a d A
      _ = (a % A + (r + A - a % A) % A) % A := by rw [Nat.mod_mod]
      _ = ((a % A) % A + (r + A - a % A) % A) % A := by rw [Nat.mod_mod]
      _ = (a % A + (r + A - a % A)) % A := (Nat.add_mod (a % A) (r + A - a % A) A).symm
      _ = (r + A) % A := by rw [Nat.add_comm (a % A), hsub]
      _ = r % A := Nat.add_mod_right r A
      _ = r := Nat.mod_eq_of_lt hr
  have hsing : (Finset.Ico a (a + A)).filter (fun x => x % A = r) = {a + d} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hax, hxA⟩, hxmod⟩
      have hdx_lt : x - a < A := by lia
      have hd_eq : (x - a) % A = d % A := by
        have h1 : (a + (x - a)) % A = (a + d) % A := by
          rw [Nat.add_sub_of_le hax, hxmod, hmod_d]
        have hmeq : a + (x - a) ≡ a + d [MOD A] := h1
        exact Nat.ModEq.add_left_cancel' a hmeq
      rw [Nat.mod_eq_of_lt hdx_lt, Nat.mod_eq_of_lt hd_lt] at hd_eq
      lia
    · rintro rfl
      exact ⟨⟨Nat.le_add_right a d, by linarith⟩, hmod_d⟩
  rw [hsing, Finset.card_singleton]

/-- **Unclipped Complete-Wave Balance Theorem (Why `J-ESC` Removes the Clip Wall):**
    For EVERY anchor `A > 0`, EVERY starting coordinate `a` (e.g. `a = E + 1` past `!0`),
    EVERY integer number of complete wave periods `K`, and EVERY residue `r < A`,
    the unclipped interval `[a, a + K·A)` hits residue class `r mod A` strictly `K` times —
    zero boundary clipping or partial-wave distortion. -/
theorem unclipped_complete_wave_residue_balance {a A K r : ℕ} (hA : 0 < A) (hr : r < A) :
    ((Finset.Ico a (a + K * A)).filter (fun x => x % A = r)).card = K := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hrew : a + (k + 1) * A = (a + k * A) + A := by ring
    have hsplit : Finset.Ico a (a + (k + 1) * A) =
        Finset.Ico a (a + k * A) ∪ Finset.Ico (a + k * A) ((a + k * A) + A) := by
      rw [hrew]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a (k * A))
        (Nat.le_add_right (a + k * A) A)).symm
    have hdisj : Disjoint (Finset.Ico a (a + k * A))
        (Finset.Ico (a + k * A) ((a + k * A) + A)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have := (Finset.mem_Ico.mp h1).2
      have := (Finset.mem_Ico.mp h2).1
      linarith
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, single_period_residue_card hA hr]

/-- Specialization to Factorial Coset Anchors `A = N!`: arbitrarily many complete `N!` wave
    periods fit cleanly on the unclipped post-`!0` ray `[E + 1, E + 1 + K · N!)`. -/
theorem unclipped_factorial_waves_fit_postBangZero (E N K r : ℕ) (hr : r < factorialExec N) :
    ((Finset.Ico (E + 1) (E + 1 + K * factorialExec N)).filter
      (fun x => x % factorialExec N = r)).card = K :=
  unclipped_complete_wave_residue_balance (factorialExec_pos_and_dvd N).1 hr

-- ============================================================================
-- Section 3: Post-`!0` `8/8` Mod-30 Wheel Square Immunity on `E02/E08` (`#149`)
-- ============================================================================

/-- On the Square Group (`E % 6 = 2`, i.e. `E02/E08`, including `E = 2`), crossing `!0` into the
    post-`!0` ray gives automatic `8/8` Mod-30 wheel square immunity via `#149`. -/
theorem escape_hatch_E02_E08_postBangZero_eight_of_eight_sq_immune {E : ℕ} (hE : E % 6 = 2) :
    (sdiff mod30WheelLanes (postBangZeroNegSqStruckLanes (E : ℤ))).card = 8 ∧
    ∀ p₁ T : ℕ, ((p₁ : ℤ) % 30) ∈ mod30WheelLanes →
      T % 2 ≠ 0 → T % 3 ≠ 0 → T % 5 ≠ 0 →
      signedOMCComplement (E : ℤ) (p₁ : ℤ) ≠ -((T * T : ℕ) : ℤ) := by
  have hZ : (E : ℤ) % 6 = 2 := by
    have : ((E % 6 : ℕ) : ℤ) = (E : ℤ) % 6 := Int.natCast_emod E 6
    rw [← this, hE]
    rfl
  have h149 := postBangZero_eight_of_eight_wheel_sqa_immune_of_mod_six_eq_two (E : ℤ) hZ
  exact ⟨h149.2.2.1, h149.2.2.2⟩

-- ============================================================================
-- Section 4: Hanging Lemma (`SignedUnclippedSurvivalGate`) & Quarantined Capstone
-- ============================================================================

/-- **Hanging Hypothesis for `Route J-ESC` (Quarantined `ℕ ↪ ℤ` Signed Hatch):**
    Above exact factorial coset `(N₀!)^2`, the unclipped prime bitmap `[2, ∞)` meets its
    signed reflection at some finite bound `M` (pre-`!0` OR post-`!0`). -/
def SignedUnclippedSurvivalGate (N₀ : ℕ) : Prop :=
  ∀ E : ℕ, (factorialExec N₀) ^ 2 ≤ E → 2 ∣ E →
    ∃ M : ℕ, ((Finset.Icc 2 M).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (signedOMCComplement (E : ℤ) (p : ℤ)).natAbs)).Nonempty

/-- **Quarantined `J-ESC` All-Even Capstone Anchored at `(7!)^2 = 25,401,600`:**
    Certifies `SignedGoldbachTarget E` for EVERY even `E ≥ 2` (`E = 2` via `5 - 3 = 2`,
    `4 ≤ E < (7!)^2` via `goldbach_through_fact7_sq`, and `E ≥ (7!)^2` via the hanging gate). -/
theorem signed_goldbach_of_unclipped_survival_above_fact7_sq
    (h_gate : SignedUnclippedSurvivalGate 7) :
    ∀ E : ℕ, 2 ≤ E → 2 ∣ E → SignedGoldbachTarget E := by
  intro E h2 hEven
  rcases eq_or_lt_of_le h2 with rfl | hgt2
  · exact signedGoldbachTarget_two
  · have h4 : 4 ≤ E := by
      rcases hEven with ⟨k, rfl⟩
      have hk2 : 2 ≤ k := by linarith
      linarith
    rcases lt_or_ge E ((factorialExec 7) ^ 2) with hlt | hge
    · exact signedGoldbachTarget_of_hasGoldbachPair (goldbach_through_fact7_sq E h4 hlt hEven)
    · obtain ⟨M, p, hp⟩ := h_gate E hge hEven
      exact ⟨p, (Finset.mem_filter.mp hp).2⟩

/-- **Quarantined `J-ESC` All-Even Capstone Anchored at `(6!)^2 = 518,400`:** -/
theorem signed_goldbach_of_unclipped_survival_above_fact6_sq
    (h_gate : SignedUnclippedSurvivalGate 6) :
    ∀ E : ℕ, 2 ≤ E → 2 ∣ E → SignedGoldbachTarget E := by
  intro E h2 hEven
  rcases eq_or_lt_of_le h2 with rfl | hgt2
  · exact signedGoldbachTarget_two
  · have h4 : 4 ≤ E := by
      rcases hEven with ⟨k, rfl⟩
      have hk2 : 2 ≤ k := by linarith
      linarith
    rcases lt_or_ge E ((factorialExec 6) ^ 2) with hlt | hge
    · exact signedGoldbachTarget_of_hasGoldbachPair (goldbach_through_fact6_sq E h4 hlt hEven)
    · obtain ⟨M, p, hp⟩ := h_gate E hge hEven
      exact ⟨p, (Finset.mem_filter.mp hp).2⟩

#print axioms signedGoldbachTarget_iff_classical_or_postBangZero
#print axioms hasGoldbachPair_of_preBangZero_signed_witness
#print axioms signedGoldbachTarget_two
#print axioms unclipped_complete_wave_residue_balance
#print axioms unclipped_factorial_waves_fit_postBangZero
#print axioms escape_hatch_E02_E08_postBangZero_eight_of_eight_sq_immune
#print axioms signed_goldbach_of_unclipped_survival_above_fact7_sq
#print axioms signed_goldbach_of_unclipped_survival_above_fact6_sq

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SignedGoldbachEscapeHatch
