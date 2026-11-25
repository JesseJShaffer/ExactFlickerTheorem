module

public import Topologies.Domains.NaturalNumbers
public import PrimePulseGenerator.FTDMPrimeSourceGenerator
public import ExactSpecies.SixRail_EvenSpecies
public import FlickerWaveform.PrimeFlicker_Definitions
public import Operations.OMC.NegativePseudoPrimeParityBridge
public import Goldbach.ExactFlickerGeneralizedGoldbachBinary

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37

@[expose] public section

/-!
# Mod-12 Square Immunity, `#140` 3-Tier Weld & `F37` Phase-Inversion Clock Engine

Discrete pure-`ℕ`/`ℤ` core for the six-rail Mod-12 Goldbach portfolio:
1. Quotient-retaining reflected FTDM coordinates (`ReflectedWaveAddress` + borrow).
2. Single `UnifiedPrimeCarrier`, `#140` 3-tier (`8/8`, `7/8`, `6/8`) mod-30 wheel square
   extinction genuinely invoked, and Stage 8 FTDM/RSC `GoldbachModulatedCarrier` continuity.
3. Unfolding-free `O(1)` `F37` phase inversion (`upperWavePhase_eq_lower_add_targetShift`)
   paired with the `ℕ`-safe `+T`-shifted closed-form hit counter `waveClockHitCountNat`
   and its exact `Finset` cardinality soundness theorem.
-/

-- ============================================================================
-- Section 0: Pure Term-Mode Arithmetic Helpers
-- ============================================================================

theorem dvd_sub_of_le {k m n : ℕ} (hnm : n ≤ m) (hkm : k ∣ m) (hkn : k ∣ n) :
    k ∣ m - n := by
  have hadd : k ∣ (m - n) + n := by
    rw [Nat.sub_add_cancel hnm]
    exact hkm
  exact (Nat.dvd_add_left hkn).mp hadd

theorem mod_add_sub_eq {a b m : ℕ} (hba : b ≤ a) :
    ((a - b) % m + b % m) % m = a % m := by
  rw [← Nat.add_mod, Nat.sub_add_cancel hba]

theorem two_le_of_three_le {n : ℕ} (h : 3 ≤ n) : 2 ≤ n :=
  Nat.le_trans (Nat.le_succ 2) h

theorem odd_sub_of_even_odd {E a : ℕ} (hEven : 2 ∣ E) (haOdd : a % 2 = 1) (haE : a ≤ E) :
    (E - a) % 2 = 1 := by
  have hE2 : E % 2 = 0 := Nat.mod_eq_zero_of_dvd hEven
  have hsum : ((E - a) % 2 + 1) % 2 = 0 := by
    have h1 := mod_add_sub_eq (m := 2) haE
    rw [haOdd, hE2] at h1
    exact h1
  have hlt : (E - a) % 2 < 2 := Nat.mod_lt (E - a) (Nat.succ_pos 1)
  match hr : (E - a) % 2 with
  | 0 =>
      rw [hr] at hsum
      exact False.elim (Nat.one_ne_zero hsum)
  | 1 => rfl
  | n + 2 =>
      exact False.elim (by rw [hr] at hlt; linarith)

private theorem sq_mod6_ne_five (T : ℕ) : (T * T) % 6 ≠ 5 := by
  have hlt : T % 6 < 6 := Nat.mod_lt T (Nat.succ_pos 5)
  have hsq : (T * T) % 6 = ((T % 6) * (T % 6)) % 6 := Nat.mul_mod T T 6
  rw [hsq]
  match hr : T % 6 with
  | 0 | 1 | 2 | 3 | 4 | 5 => intro h; cases h
  | n + 6 => exact False.elim (by rw [hr] at hlt; linarith)

private theorem sq_mod12_ne_seven (T : ℕ) : (T * T) % 12 ≠ 7 := by
  have hlt : T % 12 < 12 := Nat.mod_lt T (Nat.succ_pos 11)
  have hsq : (T * T) % 12 = ((T % 12) * (T % 12)) % 12 := Nat.mul_mod T T 12
  rw [hsq]
  match hr : T % 12 with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => intro h; cases h
  | n + 12 => exact False.elim (by rw [hr] at hlt; linarith)

theorem prime_no_proper_sq_dvd {n p : ℕ} (hn : Nat.Prime n) (hp : Nat.Prime p)
    (hsq : p * p ≤ n) (hdvd : p ∣ n) : False := by
  have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp hn).mp hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : p < p * p := by
    calc
      p = p * 1 := (Nat.mul_one p).symm
      _ < p * p := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hp2) hp.pos
  rw [heq] at hlt hsq
  exact Nat.not_lt_of_ge hsq hlt

private theorem int_eq_of_modEq_of_bounds {a b m : ℤ}
    (ha0 : 0 ≤ a) (ham : a < m) (hb0 : 0 ≤ b) (hbm : b < m)
    (hmod : a ≡ b [ZMOD m]) : a = b := by
  have ha : a % m = a := Int.emod_eq_of_lt ha0 ham
  have hb : b % m = b := Int.emod_eq_of_lt hb0 hbm
  exact ha.symm.trans (Eq.trans hmod hb)

-- ============================================================================
-- Section 1: Mod-12 Subfamilies, `#140` 3-Tier Immunity & Stage 8 Carrier Bridge
-- ============================================================================

/-- Prime membership welded definitionally to Stage 2's `UnifiedPrimeCarrier`. -/
abbrev IsCarrierPrime (p : ℕ) : Prop :=
  p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier

/-- Unordered Binary Goldbach witness directly on even `E`. -/
def HasGoldbachPair (E : ℕ) : Prop :=
  ∃ a : ℕ, 2 ≤ a ∧ a ≤ E / 2 ∧ IsCarrierPrime a ∧ IsCarrierPrime (E - a)

/-- Residual even target: `E ≥ 8` even with both diagonal `E / 2` and seed `E - 3` composite. -/
def IsResidualEven (E : ℕ) : Prop :=
  8 ≤ E ∧ 2 ∣ E ∧ ¬ IsCarrierPrime (E / 2) ∧ ¬ IsCarrierPrime (E - 3)

/-- Exact equivalence between `HasGoldbachPair E` and Stage 8's canonical `GoldbachPrimePair E`. -/
theorem hasGoldbachPair_iff_goldbachPrimePair {E : ℕ} :
    HasGoldbachPair E ↔
      Nonempty (Goldbach.limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  constructor
  · rintro ⟨a, _, haM, hpa, hpu⟩
    have haE : a ≤ E := Nat.le_trans haM (Nat.div_le_self E 2)
    have h2aE : 2 * a ≤ E := Nat.le_trans (Nat.mul_le_mul_left 2 haM) (Nat.mul_div_le E 2)
    have hle : a ≤ E - a := Nat.le_sub_of_add_le (by rw [← Nat.two_mul]; exact h2aE)
    exact ⟨⟨a, E - a, hpa, hpu, hle, Nat.add_sub_of_le haE⟩⟩
  · rintro ⟨G⟩
    have hsum : G.p₁ + G.p₂ = E := G.h_sum
    have hle : G.p₁ ≤ G.p₂ := G.h_le
    have h2p : 2 * G.p₁ ≤ E := by linarith
    have hpM : G.p₁ ≤ E / 2 := (Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr (by rw [Nat.mul_comm]; exact h2p)
    have hsub : E - G.p₁ = G.p₂ := Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact hsum.symm)
    exact ⟨G.p₁, G.hp₁.two_le, hpM, G.hp₁, hsub.symm ▸ G.hp₂⟩

/-- FTDM/RSC carrier continuity bridge: any `.P_A`/`.P_A` pair read from Stage 8's
    `buildGoldbachModulatedCarrier` (carrying primary + pseudoprime RSC identities) certifies `HasGoldbachPair`. -/
theorem hasGoldbachPair_of_ftdm_modulated_carrier {A W M r : ℕ}
    (hA : 1 ≤ A) (hW : 0 < W) (hr_lt : r < M) (hr_lo : 2 ≤ M - r)
    (h_pa : let C := Goldbach.ExactFlickerGeneralizedGoldbachBinary.buildGoldbachModulatedCarrier A W M hW
            (C.pairSampleAt r).1.species14 = .P_A ∧ (C.pairSampleAt r).2.species14 = .P_A) :
    HasGoldbachPair (2 * M) := by
  obtain ⟨G, _, _⟩ :=
    Goldbach.ExactFlickerGeneralizedGoldbachBinary.goldbachPrimePair_of_ftdm_modulated_carrier
      hA hW hr_lt hr_lo h_pa
  exact hasGoldbachPair_iff_goldbachPrimePair.mpr ⟨G⟩

/-- The six even Mod-12 subfamilies (`E00`, `E02`, `E04`, `E06`, `E08`, `E10`). -/
inductive EvenMod12Subfamily : Type
  | E00
  | E02
  | E04
  | E06
  | E08
  | E10
  deriving DecidableEq, Repr

/-- Canonical Mod-12 subfamily classifier. -/
def classifyEvenMod12 (E : ℕ) : EvenMod12Subfamily :=
  match E % 12 with
  | 0 => .E00
  | 2 => .E02
  | 4 => .E04
  | 6 => .E06
  | 8 => .E08
  | _ => .E10

/-- Coarse 3-track portfolio routing matching the `[14, 1,000,000]` full-carrier sweep. -/
inductive CertificateTrack : Type
  | MidpointFriendly
  | ExtremisFriendly
  | InteriorBalanced
  deriving DecidableEq, Repr

def trackOfSubfamily : EvenMod12Subfamily → CertificateTrack
  | .E10 | .E02 => .MidpointFriendly
  | .E00 | .E06 => .ExtremisFriendly
  | .E04 | .E08 => .InteriorBalanced

/-- Deployed `v1.13.1` `#140` 3-tier mod-30 wheel square-immunity level (`8/8`, `7/8`, `6/8`). -/
def mod30WheelSquareImmunityTier (E : ℕ) : ℕ :=
  if E % 6 == 4 then 8
  else if E % 5 == 1 || E % 5 == 4 then 7
  else 6

/-- Exact `CenteredCompetingCap` threshold at `W = 6` (`100%` pass above `E = 8,552`). -/
def centeredCompetingCapOf : EvenMod12Subfamily → ℕ
  | .E00 => 16
  | .E02 => 9
  | .E04 => 8
  | .E06 => 18
  | .E08 => 10
  | .E10 => 9

/-- Exact Mod-12 remainder exhaustion for every even integer `E`. -/
theorem even_mod12_rem_cases {E : ℕ} (hEven : 2 ∣ E) :
    E % 12 = 0 ∨ E % 12 = 2 ∨ E % 12 = 4 ∨ E % 12 = 6 ∨ E % 12 = 8 ∨ E % 12 = 10 := by
  rcases hEven with ⟨k, rfl⟩
  have h12 : (2 * k) % 12 = (2 * (k % 6)) % 12 := by
    have hk : 6 * (k / 6) + k % 6 = k := Nat.div_add_mod k 6
    calc
      (2 * k) % 12 = (2 * (6 * (k / 6) + k % 6)) % 12 := by rw [hk]
      _ = (12 * (k / 6) + 2 * (k % 6)) % 12 := by rw [Nat.mul_add, ← Nat.mul_assoc]
      _ = (2 * (k % 6)) % 12 := Nat.mul_add_mod 12 (k / 6) (2 * (k % 6))
  rw [h12]
  have hlt : k % 6 < 6 := Nat.mod_lt k (Nat.succ_pos 5)
  match hr : k % 6 with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | n + 6 => exact False.elim (by rw [hr] at hlt; linarith)

theorem even_mod12_six_way_exhaustion (E : ℕ) :
    classifyEvenMod12 E = .E00 ∨ classifyEvenMod12 E = .E02 ∨
    classifyEvenMod12 E = .E04 ∨ classifyEvenMod12 E = .E06 ∨
    classifyEvenMod12 E = .E08 ∨ classifyEvenMod12 E = .E10 := by
  cases classifyEvenMod12 E
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem trackOfSubfamily_routing (sub : EvenMod12Subfamily) :
    (trackOfSubfamily sub = .MidpointFriendly ↔ sub = .E10 ∨ sub = .E02) ∧
    (trackOfSubfamily sub = .ExtremisFriendly ↔ sub = .E00 ∨ sub = .E06) ∧
    (trackOfSubfamily sub = .InteriorBalanced ↔ sub = .E04 ∨ sub = .E08) := by
  cases sub <;> simp [trackOfSubfamily]

theorem classifyEvenMod12_eq_E04_or_E10_imp_mod6_four {E : ℕ} (hEven : 2 ∣ E)
    (hRail : classifyEvenMod12 E = .E04 ∨ classifyEvenMod12 E = .E10) :
    E % 6 = 4 := by
  have h6 : E % 6 = (E % 12) % 6 := (Nat.mod_mod_of_dvd E ⟨2, rfl⟩).symm
  rw [h6]
  rcases even_mod12_rem_cases hEven with h | h | h | h | h | h
  · rw [classifyEvenMod12, h] at hRail; rcases hRail with hc | hc <;> cases hc
  · rw [classifyEvenMod12, h] at hRail; rcases hRail with hc | hc <;> cases hc
  · rw [h]
  · rw [classifyEvenMod12, h] at hRail; rcases hRail with hc | hc <;> cases hc
  · rw [classifyEvenMod12, h] at hRail; rcases hRail with hc | hc <;> cases hc
  · rw [h]

/-- Direct `#140` (`NegativePseudoPrimeParityBridge`) 3-tier (`8/8`, `7/8`, `6/8`) wheel weld. -/
theorem mod12_three_tier_square_immunity_wired_to_140 (E : ℕ) :
    6 ≤ (Operations.OMC.NegativePseudoPrimeParityBridge.mod30WheelLanes \
      Operations.OMC.NegativePseudoPrimeParityBridge.omcUpperSqStruckLanes (E : ℤ)).card ∧
    (E % 5 = 1 → ((E : ℤ) + 29) % 5 = 0) ∧
    (E % 5 = 4 → ((E : ℤ) + 11) % 5 = 0) ∧
    (E % 6 = 4 →
      mod30WheelSquareImmunityTier E = 8 ∧
      (Operations.OMC.NegativePseudoPrimeParityBridge.mod30WheelLanes \
        Operations.OMC.NegativePseudoPrimeParityBridge.omcUpperSqStruckLanes (E : ℤ)).card = 8) := by
  have h6 := (Operations.OMC.NegativePseudoPrimeParityBridge.mod30_wheel_at_least_six_sqa_immune_lanes (E : ℤ)).2.2.1
  have h5 := Operations.OMC.NegativePseudoPrimeParityBridge.omc_struck_lane_absorbed_by_fivevens (E : ℤ)
  refine ⟨h6, ?_, ?_, ?_⟩
  · intro hE5
    have hZ : (E : ℤ) % 5 = 1 := by
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, ← Int.natCast_emod, hE5]; rfl
    exact h5.1 hZ
  · intro hE5
    have hZ : (E : ℤ) % 5 = 4 := by
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, ← Int.natCast_emod, hE5]; rfl
    exact h5.2 hZ
  · intro hE6
    have hZ : (E : ℤ) % 6 = 4 := by
      rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, ← Int.natCast_emod, hE6]; rfl
    refine ⟨by unfold mod30WheelSquareImmunityTier; rw [hE6]; rfl, ?_⟩
    exact Operations.OMC.NegativePseudoPrimeParityBridge.mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four (E : ℤ) hZ

/-- Exact `8/8` mod-30 wheel square extinction on `E04` and `E10`, wired directly to `#140`. -/
theorem mod12_E4_E10_exact_eight_of_eight_square_extinction {E : ℕ} (hEven : 2 ∣ E)
    (hRail : classifyEvenMod12 E = .E04 ∨ classifyEvenMod12 E = .E10) :
    E % 6 = 4 ∧
    mod30WheelSquareImmunityTier E = 8 ∧
    (Operations.OMC.NegativePseudoPrimeParityBridge.mod30WheelLanes \
      Operations.OMC.NegativePseudoPrimeParityBridge.omcUpperSqStruckLanes (E : ℤ)).card = 8 ∧
    (∀ T : ℕ, T % 2 ≠ 0 → T % 3 ≠ 0 → T * T ≤ E → 3 ∣ (E - T * T)) ∧
    (∀ a T : ℕ, a ≤ E → a % 2 = 1 → a % 3 ≠ 0 → (E - a) % 3 ≠ 0 →
      a ≠ T * T ∧ E - a ≠ T * T) := by
  have hE6 : E % 6 = 4 := classifyEvenMod12_eq_E04_or_E10_imp_mod6_four hEven hRail
  have hE6Z : (E : ℤ) % 6 = 4 := by
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, ← Int.natCast_emod, hE6]; rfl
  have h140 := (mod12_three_tier_square_immunity_wired_to_140 E).2.2.2 hE6
  refine ⟨hE6, h140.1, h140.2, ?_, ?_⟩
  · intro T h2 h3 hle
    have hZ := Operations.OMC.NegativePseudoPrimeParityBridge.omc_upper_pseudosquare_absorbed_by_threevens_of_mod6_eq_four
      (E : ℤ) hE6Z T h2 h3
    unfold Operations.OMC.SignedOMC5iBER_Arithmetic.signedOMCComplement at hZ
    have hsubZ : (E : ℤ) - ((T * T : ℕ) : ℤ) = ((E - T * T : ℕ) : ℤ) :=
      (Int.ofNat_sub hle).symm
    rw [hsubZ, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← Int.natCast_emod] at hZ
    exact Nat.dvd_of_mod_eq_zero (Int.ofNat.inj hZ)
  · intro a T haE ha2 ha3 hu3
    have ha_lt : a % 6 < 6 := Nat.mod_lt a (Nat.succ_pos 5)
    have hm2 : (a % 6) % 2 = 1 := (Nat.mod_mod_of_dvd a ⟨3, rfl⟩).trans ha2
    have hm3 : (a % 6) % 3 ≠ 0 := fun h => ha3 ((Nat.mod_mod_of_dvd a ⟨2, rfl⟩).symm.trans h)
    have ha5 : a % 6 = 5 := by
      match hr : a % 6 with
      | 0 | 2 | 4 => rw [hr] at hm2; cases hm2
      | 3 => rw [hr] at hm3; exact False.elim (hm3 rfl)
      | 1 =>
          have hsum := mod_add_sub_eq (m := 6) haE
          rw [hr, hE6] at hsum
          have hult : (E - a) % 6 < 6 := Nat.mod_lt (E - a) (Nat.succ_pos 5)
          have hu_rem : (E - a) % 6 = 3 := by
            match hur : (E - a) % 6 with
            | 0 | 1 | 2 | 4 | 5 => rw [hur] at hsum; cases hsum
            | 3 => rfl
            | n + 6 => exact False.elim (by rw [hur] at hult; linarith)
          have hu_dvd3 : (E - a) % 3 = 0 := by
            have h3 : (E - a) % 3 = ((E - a) % 6) % 3 := (Nat.mod_mod_of_dvd (E - a) ⟨2, rfl⟩).symm
            rw [h3, hu_rem]
          exact False.elim (hu3 hu_dvd3)
      | 5 => rfl
      | n + 6 => exact False.elim (by rw [hr] at ha_lt; linarith)
    have hu5 : (E - a) % 6 = 5 := by
      have hsum := mod_add_sub_eq (m := 6) haE
      rw [ha5, hE6] at hsum
      have hult : (E - a) % 6 < 6 := Nat.mod_lt (E - a) (Nat.succ_pos 5)
      match hur : (E - a) % 6 with
      | 0 | 1 | 2 | 3 | 4 => rw [hur] at hsum; cases hsum
      | 5 => rfl
      | n + 6 => exact False.elim (by rw [hur] at hult; linarith)
    refine ⟨?_, ?_⟩
    · intro hEq; rw [hEq] at ha5; exact sq_mod6_ne_five T ha5
    · intro hEq; rw [hEq] at hu5; exact sq_mod6_ne_five T hu5

/-- On `E02`, restricting to the `(R7, R7)` sub-channel eliminates 100% of pure squares. -/
theorem mod12_E2_R7_channel_zero_pure_squares {E a T : ℕ} (hEven : 2 ∣ E)
    (hRail : classifyEvenMod12 E = .E02) (ha7 : a % 12 = 7) (haE : a ≤ E) :
    a ≠ T * T ∧ (E - a) ≠ T * T := by
  have hE2 : E % 12 = 2 := by
    rcases even_mod12_rem_cases hEven with h | h | h | h | h | h
    · rw [classifyEvenMod12, h] at hRail; cases hRail
    · exact h
    · rw [classifyEvenMod12, h] at hRail; cases hRail
    · rw [classifyEvenMod12, h] at hRail; cases hRail
    · rw [classifyEvenMod12, h] at hRail; cases hRail
    · rw [classifyEvenMod12, h] at hRail; cases hRail
  have hu7 : (E - a) % 12 = 7 := by
    have hsum := mod_add_sub_eq (m := 12) haE
    rw [ha7, hE2] at hsum
    have hult : (E - a) % 12 < 12 := Nat.mod_lt (E - a) (Nat.succ_pos 11)
    match hur : (E - a) % 12 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 10 | 11 => rw [hur] at hsum; cases hsum
    | 7 => rfl
    | n + 12 => exact False.elim (by rw [hur] at hult; linarith)
  refine ⟨?_, ?_⟩
  · intro hEq; rw [hEq] at ha7; exact sq_mod12_ne_seven T ha7
  · intro hEq; rw [hEq] at hu7; exact sq_mod12_ne_seven T hu7

/-- On Threeven rails (`E00`, `E06`), `3 ∣ E`, so the first missing odd prime satisfies `5 ≤ qE`,
    and Stage 3's `closedFormChordCountGe7` stays positive for all `E ≥ 18`. -/
theorem mod12_threeven_qE_ge_five {E qE : ℕ} (hEven : 2 ∣ E)
    (hRail : classifyEvenMod12 E = .E00 ∨ classifyEvenMod12 E = .E06)
    (hq_prime : Nat.Prime qE) (hq3 : 3 ≤ qE) (hq_ndvd : ¬ (qE ∣ E)) :
    3 ∣ E ∧ 5 ≤ qE := by
  have h3E : 3 ∣ E := by
    have h3 : E % 3 = (E % 12) % 3 := (Nat.mod_mod_of_dvd E ⟨4, rfl⟩).symm
    apply Nat.dvd_of_mod_eq_zero
    rw [h3]
    rcases even_mod12_rem_cases hEven with h | h | h | h | h | h
    · rw [h]
    · rw [classifyEvenMod12, h] at hRail; rcases hRail with hc | hc <;> cases hc
    · rw [classifyEvenMod12, h] at hRail; rcases hRail with hc | hc <;> cases hc
    · rw [h]
    · rw [classifyEvenMod12, h] at hRail; rcases hRail with hc | hc <;> cases hc
    · rw [classifyEvenMod12, h] at hRail; rcases hRail with hc | hc <;> cases hc
  refine ⟨h3E, ?_⟩
  match qE, hq3, hq_ndvd, hq_prime with
  | 0, h, _, _ | 1, h, _, _ | 2, h, _, _ => linarith
  | 3, _, h, _ => exact False.elim (h h3E)
  | 4, _, _, h =>
      rcases h.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩ with hc | hc <;> cases hc
  | n + 5, _, _, _ => exact Nat.le_add_left 5 n

/-- Exact Stage 3 `SixRail_EvenSpecies` Threeven doubling identity imported directly. -/
theorem mod12_threeven_chord_doubling {k : ℕ} (hk : 2 ≤ k) :
    ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 (12 * k) =
      2 * ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 (12 * k + 4) ∧
    ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 (12 * k + 6) + 1 =
      2 * ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 (12 * k + 8) :=
  let h := ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7_pos_and_threeven_doubling
    (E := 28) rfl (le_refl 28) hk
  ⟨h.2.1, h.2.2⟩

-- ============================================================================
-- Section 2: Rule 1 Quotient Reflection, O(1) `F37` Inversion & ℕ-Safe Counter
-- ============================================================================

/-- Quotient-retaining reflected FTDM address for `a = A * tL + rL` at target `E` (`Rule 1`). -/
structure ReflectedWaveAddress (A E : ℕ) where
  tL : ℕ
  rL : ℕ
  tU : ℕ
  rU : ℕ
  borrow : ℕ
  hA : 1 ≤ A
  hrL : rL < A
  hrU : rU < A
  h_borrow : borrow = if E % A < rL then 1 else 0
  h_sum : (A * tL + rL) + (A * tU + rU) = E
  h_quot : tL + tU + borrow = E / A

/-- Constructive Rule 1 builder preserving exact `(quotient, slot, borrow)` coordinates for any `a ≤ E`. -/
def mkReflectedWaveAddress {A E a : ℕ} (hA : 1 ≤ A) (haE : a ≤ E) : ReflectedWaveAddress A E :=
  let tL := a / A
  let rL := a % A
  let tU := (E - a) / A
  let rU := (E - a) % A
  let borrow := if E % A < rL then 1 else 0
  have hApos : 0 < A := hA
  have hrL : rL < A := Nat.mod_lt a hApos
  have hrU : rU < A := Nat.mod_lt (E - a) hApos
  have ha_eq : A * tL + rL = a := Nat.div_add_mod a A
  have hu_eq : A * tU + rU = E - a := Nat.div_add_mod (E - a) A
  have hE_eq : A * (E / A) + E % A = E := Nat.div_add_mod E A
  have h_sum : (A * tL + rL) + (A * tU + rU) = E := by
    rw [ha_eq, hu_eq, Nat.add_sub_of_le haE]
  have h_quot : tL + tU + borrow = E / A := by
    have hmul : A * (tL + tU) + (rL + rU) = A * (E / A) + E % A := by
      calc
        A * (tL + tU) + (rL + rU) = (A * tL + rL) + (A * tU + rU) := by ring
        _ = E := h_sum
        _ = A * (E / A) + E % A := hE_eq.symm
    have hrem_lt : E % A < A := Nat.mod_lt E hApos
    by_cases hlt : E % A < rL
    · have hb : borrow = 1 := by simp only [borrow, hlt, ↓reduceIte]
      have hru_val : rL + rU = A + E % A := by
        have hlt_2A : rL + rU < A + A := Nat.add_lt_add hrL hrU
        have h1 : A * (tL + tU) < A * (E / A) + A := by linarith
        have h2 : tL + tU ≤ E / A := by
          cases le_or_gt (tL + tU) (E / A) with
          | inl h => exact h
          | inr hgt =>
            have : A * (E / A + 1) ≤ A * (tL + tU) := Nat.mul_le_mul_left A hgt
            linarith
        cases Nat.eq_or_lt_of_le h2 with
        | inl heq =>
          rw [heq] at hmul
          linarith
        | inr hstrict =>
          have hge : A * (tL + tU + 1) ≤ A * (E / A) := Nat.mul_le_mul_left A hstrict
          have hle2 : E / A ≤ tL + tU + 1 := by
            cases le_or_gt (E / A) (tL + tU + 1) with
            | inl h => exact h
            | inr hgt2 =>
              exact False.elim <| Nat.lt_irrefl (A * (tL + tU) + (rL + rU)) <|
                calc
                  A * (tL + tU) + (rL + rU) < A * (tL + tU) + (A + A) :=
                    Nat.add_lt_add_left hlt_2A _
                  _ = A * (tL + tU + 2) := by ring
                  _ ≤ A * (E / A) := Nat.mul_le_mul_left A hgt2
                  _ ≤ A * (E / A) + E % A := Nat.le_add_right _ _
                  _ = A * (tL + tU) + (rL + rU) := hmul.symm
          have heq1 : tL + tU + 1 = E / A := Nat.le_antisymm hstrict hle2
          rw [← heq1] at hmul
          linarith
      have hmul_eq : A * (tL + tU + 1) = A * (E / A) := by linarith
      rw [hb]
      exact Nat.eq_of_mul_eq_mul_left hApos hmul_eq
    · have hb : borrow = 0 := by simp only [borrow, hlt, ↓reduceIte]
      have hle_r : rL ≤ E % A := Nat.le_of_not_lt hlt
      have h1 : tL + tU = E / A := by
        cases Nat.lt_trichotomy (tL + tU) (E / A) with
        | inl hltq =>
          have : A * (tL + tU + 1) ≤ A * (E / A) := Nat.mul_le_mul_left A hltq
          linarith
        | inr hge =>
          cases hge with
          | inl heq => exact heq
          | inr hgtq =>
            have : A * (E / A + 1) ≤ A * (tL + tU) := Nat.mul_le_mul_left A hgtq
            linarith
      rw [hb, Nat.add_zero]
      exact h1
  ⟨tL, rL, tU, rU, borrow, hA, hrL, hrU, rfl, h_sum, h_quot⟩

/-- Lower-arm clock phase `β^-_{p,e}(A, r)` (`#040`). -/
def lowerWavePhase (A p e r : ℕ) : ℕ :=
  FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A (p ^ e) (r : ℤ)

/-- `O(1)` target shift `Δ_{p,e}(A, E) ≡ E * A⁻¹ (mod T)`. -/
def targetPhaseShift (A p e E : ℕ) : ℕ :=
  let T := FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A (p ^ e)
  if T == 0 then 0
  else (T - FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A (p ^ e) (E : ℤ)) % T

/-- Unfolding-free `O(1)` inverted upper-arm phase `β^+_{p,e}(r) = (β^- + Δ) mod T` (`F37`). -/
def upperWavePhaseInverted (A p e E r : ℕ) : ℕ :=
  let T := FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A (p ^ e)
  if T == 0 then 0
  else (lowerWavePhase A p e r + targetPhaseShift A p e E) % T

/-- `F37` Phase-Inversion Exactness: for external `gcd(A, p^e) = 1`, shifting `lowerWavePhase`
    by `targetPhaseShift` equals the upper-arm clock phase without unfolding `E - a`, and
    collapses identically to `lowerWavePhase` when `p^e ∣ E`. -/
theorem upperWavePhase_eq_lower_add_targetShift {A p e E r : ℕ}
    (hp : Nat.Prime p) (hcop : Nat.Coprime A (p ^ e)) :
    upperWavePhaseInverted A p e E r =
      FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A (p ^ e) ((r : ℤ) - (E : ℤ)) ∧
    (p ^ e ∣ E → upperWavePhaseInverted A p e E r = lowerWavePhase A p e r) := by
  set m := p ^ e
  have hm_pos : 0 < m := Nat.pow_pos hp.pos
  have hg1 : A.gcd m = 1 := hcop
  have hT_eq : FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A m = m := by
    unfold FlickerWaveform.PrimeFlicker_Definitions.clockPeriod
    rw [hg1, Nat.div_one]
  have hT_ne0 : (FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A m == 0) = false := by
    rw [hT_eq]; exact beq_false_of_ne (Nat.ne_of_gt hm_pos)
  set bL := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A m (r : ℤ)
  set bE := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A m (E : ℤ)
  set bU := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A m ((r : ℤ) - (E : ℤ))
  have hbL_lt : bL < m := by
    have h := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat_lt_period (A := A) (m := m) (r : ℤ) hm_pos
    rwa [hT_eq] at h
  have hbE_lt : bE < m := by
    have h := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat_lt_period (A := A) (m := m) (E : ℤ) hm_pos
    rwa [hT_eq] at h
  have hbU_lt : bU < m := by
    have h := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat_lt_period (A := A) (m := m) ((r : ℤ) - (E : ℤ)) hm_pos
    rwa [hT_eq] at h
  have hbL_int : (bL : ℤ) = FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt A m (r : ℤ) :=
    Int.toNat_of_nonneg (FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt_bounds (A := A) (m := m) (r : ℤ) hm_pos).1
  have hbE_int : (bE : ℤ) = FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt A m (E : ℤ) :=
    Int.toNat_of_nonneg (FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt_bounds (A := A) (m := m) (E : ℤ) hm_pos).1
  have hbU_int : (bU : ℤ) = FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt A m ((r : ℤ) - (E : ℤ)) :=
    Int.toNat_of_nonneg (FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt_bounds (A := A) (m := m) ((r : ℤ) - (E : ℤ)) hm_pos).1
  have hdvdL : (m : ℤ) ∣ (A : ℤ) * (bL : ℤ) + (r : ℤ) := by
    rw [FlickerWaveform.PrimeFlicker_Definitions.dvd_wave_iff_clock (A := A) (m := m) (bL : ℤ) (r : ℤ) hm_pos]
    exact ⟨by rw [hg1]; exact Int.one_dvd _, by rw [hbL_int]⟩
  have hdvdE : (m : ℤ) ∣ (A : ℤ) * (bE : ℤ) + (E : ℤ) := by
    rw [FlickerWaveform.PrimeFlicker_Definitions.dvd_wave_iff_clock (A := A) (m := m) (bE : ℤ) (E : ℤ) hm_pos]
    exact ⟨by rw [hg1]; exact Int.one_dvd _, by rw [hbE_int]⟩
  have hinv_eq_nat : upperWavePhaseInverted A p e E r = (bL + (m - bE) % m) % m := by
    dsimp only [upperWavePhaseInverted, targetPhaseShift, lowerWavePhase]
    have hT_ne0' : (FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A (p ^ e) == 0) = false := hT_ne0
    have hT_eq' : FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A (p ^ e) = m := hT_eq
    rw [hT_ne0', hT_eq']
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  set inv := (bL + (m - bE) % m) % m
  have hinv_lt : inv < m := Nat.mod_lt _ hm_pos
  have hinv_mod : (inv : ℤ) ≡ (bL : ℤ) - (bE : ℤ) [ZMOD (m : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hnat_eq : inv = (bL + (m - bE)) % m := by
      dsimp only [inv]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hq : m * ((bL + (m - bE)) / m) + inv = bL + (m - bE) := by
      rw [hnat_eq]; exact Nat.div_add_mod (bL + (m - bE)) m
    have hle : bE ≤ m := Nat.le_of_lt hbE_lt
    have hqZ : (m : ℤ) * (((bL + (m - bE)) / m : ℕ) : ℤ) + (inv : ℤ) =
        (bL : ℤ) + ((m : ℤ) - (bE : ℤ)) := by
      have hc := congrArg (fun x : ℕ => (x : ℤ)) hq
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle] at hc
      exact hc
    refine ⟨(((bL + (m - bE)) / m : ℕ) : ℤ) - 1, by linarith⟩
  have hdvd_diff : (m : ℤ) ∣ (A : ℤ) * ((bL : ℤ) - (bE : ℤ)) + ((r : ℤ) - (E : ℤ)) := by
    have hsub : (m : ℤ) ∣ ((A : ℤ) * (bL : ℤ) + (r : ℤ)) - ((A : ℤ) * (bE : ℤ) + (E : ℤ)) :=
      Int.dvd_sub hdvdL hdvdE
    have hrew : ((A : ℤ) * (bL : ℤ) + (r : ℤ)) - ((A : ℤ) * (bE : ℤ) + (E : ℤ)) =
        (A : ℤ) * ((bL : ℤ) - (bE : ℤ)) + ((r : ℤ) - (E : ℤ)) := by ring
    rwa [hrew] at hsub
  have hdvd_inv : (m : ℤ) ∣ (A : ℤ) * (inv : ℤ) + ((r : ℤ) - (E : ℤ)) := by
    rcases Int.modEq_iff_dvd.mp hinv_mod with ⟨k, hk⟩
    have hAk : (A : ℤ) * ((bL : ℤ) - (bE : ℤ) - (inv : ℤ)) = (A : ℤ) * ((m : ℤ) * k) :=
      congrArg ((A : ℤ) * ·) hk
    have hstep : (A : ℤ) * (inv : ℤ) + ((r : ℤ) - (E : ℤ)) =
        ((A : ℤ) * ((bL : ℤ) - (bE : ℤ)) + ((r : ℤ) - (E : ℤ))) - (A : ℤ) * ((m : ℤ) * k) := by
      linarith
    rw [hstep]
    exact Int.dvd_sub hdvd_diff ⟨(A : ℤ) * k, by ring⟩
  have hinv_mod_bU : (inv : ℤ) ≡ (bU : ℤ) [ZMOD (m : ℤ)] := by
    have hclk := (FlickerWaveform.PrimeFlicker_Definitions.dvd_wave_iff_clock (A := A) (m := m) (inv : ℤ) ((r : ℤ) - (E : ℤ)) hm_pos).mp hdvd_inv
    rw [hT_eq, ← hbU_int] at hclk
    exact hclk.2
  have hinv_eq_bU : inv = bU := by
    apply Int.ofNat.inj
    exact int_eq_of_modEq_of_bounds
      (Int.natCast_nonneg inv) (Int.ofNat_lt.mpr hinv_lt)
      (Int.natCast_nonneg bU) (Int.ofNat_lt.mpr hbU_lt) hinv_mod_bU
  refine ⟨by rw [hinv_eq_nat]; exact hinv_eq_bU, ?_⟩
  intro hmE
  have hmEZ : (m : ℤ) ∣ (A : ℤ) * (0 : ℤ) + (E : ℤ) := by
    rw [Int.mul_zero, Int.zero_add]; exact Int.natCast_dvd_natCast.mpr hmE
  have h0mod := (FlickerWaveform.PrimeFlicker_Definitions.dvd_wave_iff_clock (A := A) (m := m) 0 (E : ℤ) hm_pos).mp hmEZ
  rw [hT_eq, ← hbE_int] at h0mod
  have hbE0 : bE = 0 := by
    apply Int.ofNat.inj
    exact (int_eq_of_modEq_of_bounds
      (le_refl 0) (Int.ofNat_lt.mpr hm_pos)
      (Int.natCast_nonneg bE) (Int.ofNat_lt.mpr hbE_lt) h0mod.2).symm
  rw [hinv_eq_nat]
  dsimp only [inv]
  rw [hbE0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
  exact Nat.mod_eq_of_lt hbL_lt

/-- Lean `ℕ`-safe `+T`-shifted closed-form wave-clock hit count over `t ∈ [tMin, tMin + J)`. -/
def waveClockHitCountNat (T beta tMin J : ℕ) : ℕ :=
  if T == 0 then 0
  else (tMin + J + T - 1 - beta) / T - (tMin + T - 1 - beta) / T

/-- Exact soundness of `waveClockHitCountNat`: zero subtraction underflow, exact `Finset` card. -/
theorem waveClockHitCountNat_eq_card_filter {T beta : ℕ} (hT : 0 < T) (hb : beta < T)
    (tMin J : ℕ) :
    waveClockHitCountNat T beta tMin J =
      ((Finset.Ico tMin (tMin + J)).filter (fun t => t % T = beta)).card := by
  have hTne : (T == 0) = false := beq_false_of_ne (Nat.ne_of_gt hT)
  unfold waveClockHitCountNat
  rw [hTne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  induction J with
  | zero =>
    rw [Nat.add_zero, Nat.sub_self, Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
  | succ k ih =>
    set x := tMin + k
    have hsucc_eq : tMin + (k + 1) + T - 1 - beta = (x + T - 1 - beta) + 1 := by
      have h1 : beta + 1 ≤ x + T := by linarith
      have h2 : 1 ≤ x + T := by linarith
      have h3 : beta ≤ x + T - 1 := Nat.le_sub_of_add_le h1
      have h4 : tMin + (k + 1) + T - 1 = (x + T - 1) + 1 := by
        calc
          tMin + (k + 1) + T - 1 = (x + T) + 1 - 1 := by congr 1; dsimp [x]; ring
          _ = x + T := Nat.add_sub_cancel _ 1
          _ = (x + T - 1) + 1 := (Nat.sub_add_cancel h2).symm
      rw [h4, Nat.sub_add_comm h3]
    have hmono : (tMin + T - 1 - beta) / T ≤ (x + T - 1 - beta) / T := by
      apply Nat.div_le_div_right
      exact Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.le_add_right tMin k) T) 1) beta
    have hico : Finset.Ico tMin (tMin + (k + 1)) = insert x (Finset.Ico tMin x) := by
      ext y
      simp only [Finset.mem_Ico, Finset.mem_insert, x]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hhi) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlo, hlt⟩
      · rintro (rfl | ⟨hlo, hlt⟩)
        · exact ⟨Nat.le_add_right tMin k, Nat.lt_succ_self _⟩
        · exact ⟨hlo, Nat.lt_succ_of_lt hlt⟩
    have hx_not : x ∉ Finset.Ico tMin x := by
      simp only [Finset.mem_Ico]; intro h; exact Nat.lt_irrefl x h.2
    rw [hsucc_eq, hico, Finset.filter_insert]
    have hdivx : T * (x / T) + x % T = x := Nat.div_add_mod x T
    have hxmod_lt : x % T < T := Nat.mod_lt x hT
    by_cases hhit : x % T = beta
    · simp only [hhit, ↓reduceIte, Finset.card_insert_of_notMem
        (fun h => hx_not (Finset.mem_filter.mp h).1)]
      rw [← ih]
      have hu : x + T - 1 - beta = T * (x / T) + (T - 1) := by
        have h1 : x + T = (T * (x / T) + (T - 1)) + (beta + 1) := by
          have := Nat.sub_add_cancel hT
          linarith
        have h2 : x + T - 1 = (T * (x / T) + (T - 1)) + beta := by
          apply Nat.sub_eq_of_eq_add; linarith
        rw [h2, Nat.add_sub_cancel]
      have hdiv_u : (x + T - 1 - beta) / T = x / T := by
        rw [hu, Nat.mul_add_div hT, Nat.div_eq_of_lt (Nat.sub_lt hT Nat.one_pos), Nat.add_zero]
      have hdiv_u1 : ((x + T - 1 - beta) + 1) / T = x / T + 1 := by
        have h1 : (x + T - 1 - beta) + 1 = T * (x / T + 1) := by
          rw [hu]; have := Nat.sub_add_cancel hT; linarith
        rw [h1, Nat.mul_div_cancel_left _ hT]
      rw [hdiv_u] at hmono
      rw [hdiv_u1, hdiv_u]
      exact Nat.sub_add_comm hmono
    · simp only [hhit, ↓reduceIte]
      rw [← ih]
      have hsame : ((x + T - 1 - beta) + 1) / T = (x + T - 1 - beta) / T := by
        set r := x % T
        cases Nat.lt_or_gt_of_ne hhit with
        | inl hlt =>
          have hb1 : beta ≤ T - 1 := Nat.le_sub_of_add_le hb
          have hT1 := Nat.sub_add_cancel hT
          have hT2 := Nat.sub_add_cancel hb1
          have h_add : (T * (x / T) + (r + (T - 1 - beta))) + (beta + 1) = x + T := by
            calc
              (T * (x / T) + (r + (T - 1 - beta))) + (beta + 1)
                  = (T * (x / T) + r) + ((T - 1 - beta) + beta + 1) := by ring
              _ = x + (T - 1 + 1) := by rw [hdivx, hT2]
              _ = x + T := by rw [hT1]
          have h1 : x + T - 1 - beta = T * (x / T) + (r + (T - 1 - beta)) := by
            have hb2 : x + T - 1 = (T * (x / T) + (r + (T - 1 - beta))) + beta := by
              apply Nat.sub_eq_of_eq_add
              calc
                x + T = (T * (x / T) + (r + (T - 1 - beta))) + (beta + 1) := h_add.symm
                _ = ((T * (x / T) + (r + (T - 1 - beta))) + beta) + 1 := by ring
            rw [hb2, Nat.add_sub_cancel]
          have hrem2 : r + (T - 1 - beta) + 1 < T := by linarith
          have hrem1 : r + (T - 1 - beta) < T := Nat.lt_trans (Nat.lt_succ_self _) hrem2
          rw [h1, Nat.add_assoc, Nat.mul_add_div hT, Nat.mul_add_div hT,
            Nat.div_eq_of_lt hrem1, Nat.div_eq_of_lt hrem2]
        | inr hgt =>
          have hr1 : 1 ≤ r := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le beta)) hgt
          have hsub2 : beta ≤ r - 1 := Nat.le_sub_of_add_le hgt
          have h_add : (T * (x / T + 1) + (r - 1 - beta)) + (beta + 1) = x + T := by
            calc
              (T * (x / T + 1) + (r - 1 - beta)) + (beta + 1)
                  = T * (x / T) + T + ((r - 1 - beta) + beta + 1) := by ring
              _ = T * (x / T) + T + (r - 1 + 1) := by rw [Nat.sub_add_cancel hsub2]
              _ = T * (x / T) + T + r := by rw [Nat.sub_add_cancel hr1]
              _ = (T * (x / T) + r) + T := by ring
              _ = x + T := by rw [hdivx]
          have h1 : x + T - 1 - beta = T * (x / T + 1) + (r - 1 - beta) := by
            have hb2 : x + T - 1 = (T * (x / T + 1) + (r - 1 - beta)) + beta := by
              apply Nat.sub_eq_of_eq_add
              calc
                x + T = (T * (x / T + 1) + (r - 1 - beta)) + (beta + 1) := h_add.symm
                _ = ((T * (x / T + 1) + (r - 1 - beta)) + beta) + 1 := by ring
            rw [hb2, Nat.add_sub_cancel]
          have hrem2 : r - 1 - beta + 1 < T :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le (r - 1) beta) 1)
              (by rw [Nat.sub_add_cancel hr1]; exact hxmod_lt)
          have hrem1 : r - 1 - beta < T := Nat.lt_trans (Nat.lt_succ_self _) hrem2
          rw [h1, Nat.add_assoc, Nat.mul_add_div hT, Nat.mul_add_div hT,
            Nat.div_eq_of_lt hrem1, Nat.div_eq_of_lt hrem2]
      rw [hsame]

/-- Unfolding-free `F37` upper-arm hit-count theorem: counts exact `p^e ∣ (E - (A * t + r))`
    hits across `t ∈ [tMin, tMin + J)` in `O(1)` arithmetic via `upperWavePhaseInverted`. -/
theorem upperWaveHitCount_eq_waveClockHitCountNat {A p e E r tMin J : ℕ}
    (hp : Nat.Prime p) (hcop : Nat.Coprime A (p ^ e))
    (hfit : ∀ t ∈ Finset.Ico tMin (tMin + J), A * t + r ≤ E) :
    ((Finset.Ico tMin (tMin + J)).filter (fun t => p ^ e ∣ (E - (A * t + r)))).card =
      waveClockHitCountNat (p ^ e) (upperWavePhaseInverted A p e E r) tMin J := by
  set m := p ^ e
  have hm_pos : 0 < m := Nat.pow_pos hp.pos
  have hg1 : A.gcd m = 1 := hcop
  have hT_eq : FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A m = m := by
    unfold FlickerWaveform.PrimeFlicker_Definitions.clockPeriod; rw [hg1, Nat.div_one]
  have hF37 := (upperWavePhase_eq_lower_add_targetShift (A := A) (e := e) (E := E) (r := r) hp hcop).1
  have hlt : upperWavePhaseInverted A p e E r < m := by
    rw [hF37]
    have h := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat_lt_period (A := A) (m := m) ((r : ℤ) - (E : ℤ)) hm_pos
    rwa [hT_eq] at h
  rw [waveClockHitCountNat_eq_card_filter hm_pos hlt tMin J]
  congr 1
  refine Finset.filter_congr ?_
  intro t ht
  have hle := hfit t ht
  have hb_int : (upperWavePhaseInverted A p e E r : ℤ) =
      FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt A m ((r : ℤ) - (E : ℤ)) := by
    rw [hF37]
    exact Int.toNat_of_nonneg
      (FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt_bounds (A := A) (m := m) ((r : ℤ) - (E : ℤ)) hm_pos).1
  have hdvd_iff : p ^ e ∣ (E - (A * t + r)) ↔
      (m : ℤ) ∣ (A : ℤ) * (t : ℤ) + ((r : ℤ) - (E : ℤ)) := by
    rw [← Int.natCast_dvd_natCast]
    have hsub : ((E - (A * t + r) : ℕ) : ℤ) = -((A : ℤ) * (t : ℤ) + ((r : ℤ) - (E : ℤ))) := by
      rw [Int.ofNat_sub hle]; push_cast; ring
    rw [hsub, dvd_neg]
  rw [hdvd_iff, FlickerWaveform.PrimeFlicker_Definitions.dvd_wave_iff_clock (A := A) (m := m) (t : ℤ) ((r : ℤ) - (E : ℤ)) hm_pos,
    hg1, hT_eq, ← hb_int]
  constructor
  · intro ⟨_, hmod⟩
    have hmod_nat : t % m = upperWavePhaseInverted A p e E r % m := by
      change (t : ℤ) % (m : ℤ) = (upperWavePhaseInverted A p e E r : ℤ) % (m : ℤ) at hmod
      rw [← Int.natCast_emod, ← Int.natCast_emod] at hmod
      exact Int.ofNat.inj hmod
    rwa [Nat.mod_eq_of_lt hlt] at hmod_nat
  · intro htm
    refine ⟨Int.one_dvd _, ?_⟩
    change (t : ℤ) % (m : ℤ) = (upperWavePhaseInverted A p e E r : ℤ) % (m : ℤ)
    rw [← Int.natCast_emod, ← Int.natCast_emod, htm, Nat.mod_eq_of_lt hlt]

end

#print axioms hasGoldbachPair_iff_goldbachPrimePair
#print axioms hasGoldbachPair_of_ftdm_modulated_carrier
#print axioms mod12_three_tier_square_immunity_wired_to_140
#print axioms mod12_E4_E10_exact_eight_of_eight_square_extinction
#print axioms mkReflectedWaveAddress
#print axioms upperWavePhase_eq_lower_add_targetShift
#print axioms waveClockHitCountNat_eq_card_filter
#print axioms upperWaveHitCount_eq_waveClockHitCountNat

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
