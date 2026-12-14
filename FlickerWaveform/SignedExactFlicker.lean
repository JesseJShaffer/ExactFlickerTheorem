module

public import Topologies.SignedCoordinateGridTopology
public import ExactSpecies.SignedRSC_CarrierBridge
public import FlickerWaveform.ExactFlicker

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.SignedExactFlicker

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
  (SignedNatPoint signedNatPointOfInt reconstructInt chi4Int chi4Int_natCast chi4Int_neg)
open ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology
  (SignedGridCoord toSignedGridCoord ofSignedGridCoord
   toSignedGridCoord_nonneg_compat ofSignedGridCoord_toSignedGridCoord
   bangZero_grid_reflection_split)
open ExactFlickerTheorem.ExactSpecies.SignedRSC_CarrierBridge
  (SignedRSCCarrier signedRSCCarrierOf signedRSCCarrier_rehydrate_exact
   signedRSCCarrier_neg_species_invariant)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14)
open ExactFlickerTheorem.FlickerWaveform.ExactFlicker
  (gpfMaxPrime offsetFromLPF offsetFromGPF wavesetPlacementMonomial
   pulseGridFlickerPoly quotientZoneFlickerPoly ExactFlickerCertificate
   three_genealogical_tdm_distances_identities pulseGridFlickerPoly_eq_quotientZoneFlickerPoly
   exactFlicker_master_conservation)

/-!
# Module `#153` — `FlickerWaveform.SignedExactFlicker`

Stage 4 pure discrete (`ℕ / ℤ / ℚ`, `0 ℝ/ℂ`, `0 Classical`) signed integer extension of `#043`
(`FlickerWaveform.ExactFlicker`), carrying `#135` `!0`-anchored `SignedGridCoord A`, `#132`
`SignedRSCCarrier` (`sign * R * S^2 * C^3 = x`), bilateral `±` WaveSet Grid / Quotient-Zone
flicker polynomials, `χ_4` wave transport over `ℤ`, and signed reflection conservation.
-/

-- ============================================================================
-- SECTION 1: SIGNED EXACT-FLICKER COORDINATE POINT (`SignedExactFlickerPoint`)
-- ============================================================================

/-- Bilateral signed ExactFlicker coordinate sample at wave anchor `A`. -/
structure SignedExactFlickerPoint (A : ℕ) where
  x : ℤ
  grid : SignedGridCoord A
  rsc : SignedRSCCarrier
  lpf : ℕ
  gpf : ℕ
  offsetLPF : ℕ
  offsetGPF : ℕ
  chi4 : ℤ
  deriving DecidableEq, Repr

/-- Canonical constructor encoding `x : ℤ` into `SignedExactFlickerPoint A` using native EFT maps. -/
def signedExactFlickerPointOf (A : ℕ) (x : ℤ) : SignedExactFlickerPoint A :=
  { x := x
    grid := toSignedGridCoord A x
    rsc := signedRSCCarrierOf x
    lpf := x.natAbs.minFac
    gpf := gpfMaxPrime x.natAbs
    offsetLPF := offsetFromLPF x.natAbs
    offsetGPF := offsetFromGPF x.natAbs
    chi4 := chi4Int x }

/-- Exact coordinate reconstruction, `R * S^2 * C^3` signed rehydration, and native GPF offset law. -/
theorem signedExactFlickerPoint_reconstruct_and_rehydrate
    {A : ℕ} (hA : 1 ≤ A) {x : ℤ} (hx : x ≠ 0) :
    let pt := signedExactFlickerPointOf A x
    ofSignedGridCoord pt.grid = x ∧
    pt.rsc.point.sign * ((pt.rsc.rCore * pt.rsc.sCore ^ 2 * pt.rsc.cCore ^ 3 : ℕ) : ℤ) = x ∧
    (2 ≤ x.natAbs → pt.offsetGPF = x.natAbs - pt.gpf) := by
  dsimp only [signedExactFlickerPointOf]
  refine ⟨ofSignedGridCoord_toSignedGridCoord hA x,
    signedRSCCarrier_rehydrate_exact hx, fun hx2 => ?_⟩
  exact (three_genealogical_tdm_distances_identities (s := 1) (p := 2) (e := 2)
    le_rfl hx2).1

/-- Compatibility of `signedExactFlickerPointOf A (n : ℤ)` with `ℕ`-grid coordinates. -/
theorem signedExactFlickerPoint_nat_compat {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    let pt := signedExactFlickerPointOf A (n : ℤ)
    pt.grid.t_wave = (Topologies.CoordinateGridTopology.toGridCoord A hA n).t_wave ∧
    pt.grid.r_slot = (Topologies.CoordinateGridTopology.toGridCoord A hA n).r_slot ∧
    pt.rsc.point.mag = n := by
  dsimp only [signedExactFlickerPointOf]
  have hgrid := toSignedGridCoord_nonneg_compat hA n
  exact ⟨hgrid.1, hgrid.2, Int.natAbs_natCast n⟩

/-- **`!0` Reflection Invariance across `±x`:**
    Flipping `x ↦ -x` transforms `(t_wave, r_slot)` by `bangZero_grid_reflection_split`,
    negates `chi4`, and preserves all Primary + PseudoPrime `SignedRSCCarrier` invariants and offsets. -/
theorem signedExactFlickerPoint_neg_reflection {A : ℕ} (hA : 1 ≤ A) (x : ℤ) :
    let pt := signedExactFlickerPointOf A x
    let ptNeg := signedExactFlickerPointOf A (-x)
    (pt.grid.r_slot = 0 → ptNeg.grid.t_wave = -pt.grid.t_wave ∧ ptNeg.grid.r_slot = 0) ∧
    (0 < pt.grid.r_slot →
      ptNeg.grid.t_wave = -pt.grid.t_wave - 1 ∧ ptNeg.grid.r_slot = A - pt.grid.r_slot) ∧
    ptNeg.rsc.lpfSignature = pt.rsc.lpfSignature ∧
    ptNeg.rsc.exactSpecies = pt.rsc.exactSpecies ∧
    ptNeg.rsc.pseudoSpecies = pt.rsc.pseudoSpecies ∧
    ptNeg.lpf = pt.lpf ∧
    ptNeg.gpf = pt.gpf ∧
    ptNeg.offsetLPF = pt.offsetLPF ∧
    ptNeg.offsetGPF = pt.offsetGPF ∧
    ptNeg.chi4 = -pt.chi4 := by
  dsimp only [signedExactFlickerPointOf]
  have hgrid := bangZero_grid_reflection_split hA x
  have hrsc := signedRSCCarrier_neg_species_invariant x
  have habs : (-x).natAbs = x.natAbs := Int.natAbs_neg x
  refine ⟨hgrid.1, hgrid.2, hrsc.1, hrsc.2.2.2.2.2.1, hrsc.2.2.2.2.2.2,
    by rw [habs], by rw [habs], by rw [habs], by rw [habs], chi4Int_neg x⟩

-- ============================================================================
-- SECTION 2: BILATERAL `±` WAVESET FLICKER POLYNOMIALS & `χ_4` WAVE TRANSPORT
-- ============================================================================

/-- Positive-arm weight projection `ℕ → ℚ` of a signed bilateral weight `ℤ → ℚ`. -/
def posBranchWeight (w : ℤ → ℚ) (n : ℕ) : ℚ := w (n : ℤ)

/-- Negative-arm weight projection `ℕ → ℚ` of a signed bilateral weight `ℤ → ℚ`. -/
def negBranchWeight (w : ℤ → ℚ) (n : ℕ) : ℚ := w (-(n : ℤ))

/-- Bilateral signed WaveSet placement pair `(posArm, negArm)` indexed by `(t, r)` over `ℚ[x][q]`. -/
noncomputable def signedWavesetPlacementPair (A : ℕ) (n : ℕ) (w : ℤ → ℚ) :
    Polynomial (Polynomial ℚ) × Polynomial (Polynomial ℚ) :=
  (wavesetPlacementMonomial A n (posBranchWeight w),
   wavesetPlacementMonomial A n (negBranchWeight w))

/-- Bilateral Pulse-Grid WaveSet Flicker pair over positive (`+n`) and negative (`-n`) arms. -/
noncomputable def signedPulseGridFlickerPoly
    (sp : ExactSpecies14) (w : ℤ → ℚ) (A W U : ℕ) :
    Polynomial (Polynomial ℚ) × Polynomial (Polynomial ℚ) :=
  (pulseGridFlickerPoly sp (posBranchWeight w) A W U,
   pulseGridFlickerPoly sp (negBranchWeight w) A W U)

/-- Bilateral Disjoint GPF / Quotient-Zone Flicker pair over `+n` and `-n` arms. -/
noncomputable def signedQuotientZoneFlickerPoly
    (sp : ExactSpecies14) (w : ℤ → ℚ) (A W U : ℕ) :
    Polynomial (Polynomial ℚ) × Polynomial (Polynomial ℚ) :=
  (quotientZoneFlickerPoly sp (posBranchWeight w) A W U,
   quotientZoneFlickerPoly sp (negBranchWeight w) A W U)

/-- **Bilateral Grid = Quotient-Zone Identity (`#043` lifted to `±`):**
    Both positive and negative WaveSet branches obey exact Pulse-Grid = Quotient-Zone equality. -/
theorem signedPulseGridFlickerPoly_eq_signedQuotientZoneFlickerPoly
    (sp : ExactSpecies14) (hsp : sp ≠ .UNIT) (w : ℤ → ℚ)
    {A W U : ℕ} (hA : 1 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) :
    signedPulseGridFlickerPoly sp w A W U = signedQuotientZoneFlickerPoly sp w A W U := by
  unfold signedPulseGridFlickerPoly signedQuotientZoneFlickerPoly
  exact Prod.ext
    (pulseGridFlickerPoly_eq_quotientZoneFlickerPoly sp hsp (posBranchWeight w) hA hW hdvd)
    (pulseGridFlickerPoly_eq_quotientZoneFlickerPoly sp hsp (negBranchWeight w) hA hW hdvd)

private theorem int_mod_four_cases (x : ℤ) (hodd : x % 2 ≠ 0) :
    x % 4 = 1 ∨ x % 4 = 3 := by
  have hnn : 0 ≤ x % 4 := Int.emod_nonneg x (by norm_num)
  have hlt : x % 4 < 4 := Int.emod_lt_of_pos x (by norm_num)
  have hdm : 4 * (x / 4) + x % 4 = x := Int.mul_ediv_add_emod x 4
  set m := (x % 4).toNat
  have hm_eq : (m : ℤ) = x % 4 := Int.toNat_of_nonneg hnn
  have hm_lt : m < 4 := by exact_mod_cast (hm_eq ▸ hlt)
  rcases m with _ | _ | _ | _ | u
  · exfalso; apply hodd
    have h0 : x % 4 = 0 := by simpa using hm_eq.symm
    have hx : x = (2 * (x / 4)) * 2 := by linarith
    rw [hx, Int.mul_emod_left]
  · exact Or.inl (by simpa using hm_eq.symm)
  · exfalso; apply hodd
    have h2 : x % 4 = 2 := by simpa using hm_eq.symm
    have hx : x = (2 * (x / 4) + 1) * 2 := by linarith
    rw [hx, Int.mul_emod_left]
  · exact Or.inr (by simpa using hm_eq.symm)
  · linarith

/-- **Signed WaveSet `χ_4` Phase Transport over all `t : ℤ`:**
    For any even wave anchor `A`, `χ_4(A * t + r)` equals `±χ_4(r)` driven solely by `A % 4` and `t % 2`. -/
theorem signedWaveset_chi4Int_transport {A r : ℕ} (hA_even : A % 2 = 0) (t : ℤ) :
    chi4Int ((A : ℤ) * t + (r : ℤ)) =
      (if A % 4 == 2 then (if t % 2 == 0 then (1 : ℤ) else -1) else 1) * chi4Int (r : ℤ) := by
  have hpar_eq : ((A : ℤ) * t + (r : ℤ)) % 2 = (r : ℤ) % 2 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hA_even
    have hrew : (A : ℤ) * t + (r : ℤ) = (r : ℤ) + ((k : ℤ) * t) * 2 := by
      rw [hk]; push_cast; ring
    rw [hrew, Int.add_mul_emod_self_right]
  have hA_mod4 : A % 4 = 0 ∨ A % 4 = 2 := by
    have hlt4 : A % 4 < 4 := Nat.mod_lt A (by norm_num)
    have hdm4 : 4 * (A / 4) + A % 4 = A := Nat.div_add_mod A 4
    have h2 : (A % 4) % 2 = 0 := by
      have : (4 * (A / 4) + A % 4) % 2 = 0 := by rw [hdm4]; exact hA_even
      rw [show 4 * (A / 4) + A % 4 = A % 4 + (2 * (A / 4)) * 2 by ring,
        Nat.add_mul_mod_self_right] at this
      exact this
    rcases hr4 : A % 4 with _ | _ | _ | _ | u
    · exact Or.inl rfl
    · rw [hr4] at h2; contradiction
    · exact Or.inr rfl
    · rw [hr4] at h2; contradiction
    · rw [hr4] at hlt4; exact absurd hlt4 (by norm_num)
  rcases hA_mod4 with h0 | h2
  · have hb : (A % 4 == 2) = false := by rw [h0]; rfl
    simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
    have h4_eq : ((A : ℤ) * t + (r : ℤ)) % 4 = (r : ℤ) % 4 := by
      have hrew : (A : ℤ) * t + (r : ℤ) = (r : ℤ) + ((k : ℤ) * t) * 4 := by
        rw [hk]; push_cast; ring
      rw [hrew, Int.add_mul_emod_self_right]
    unfold chi4Int
    rw [hpar_eq, h4_eq]
  · have hb : (A % 4 == 2) = true := by rw [h2]; rfl
    simp only [hb, ↓reduceIte]
    have hA_eq : (A : ℤ) = 2 + 4 * ((A / 4 : ℕ) : ℤ) := by
      have hdm4 : 4 * (A / 4) + A % 4 = A := Nat.div_add_mod A 4
      rw [h2] at hdm4
      exact_mod_cast (by linarith : A = 2 + 4 * (A / 4))
    have ht_cases : t % 2 = 0 ∨ t % 2 = 1 := Int.emod_two_eq_zero_or_one t
    rcases ht_cases with ht0 | ht1
    · have htb : (t % 2 == 0) = true := by rw [ht0]; rfl
      simp only [htb, ↓reduceIte, one_mul]
      have ht2 : ∃ k : ℤ, t = 2 * k := Int.dvd_of_emod_eq_zero ht0
      obtain ⟨k, rfl⟩ := ht2
      obtain ⟨kA, hkA⟩ := Nat.dvd_of_mod_eq_zero hA_even
      have h4_eq : ((A : ℤ) * (2 * k) + (r : ℤ)) % 4 = (r : ℤ) % 4 := by
        have hrew : (A : ℤ) * (2 * k) + (r : ℤ) = (r : ℤ) + ((kA : ℤ) * k) * 4 := by
          rw [hkA]; push_cast; ring
        rw [hrew, Int.add_mul_emod_self_right]
      unfold chi4Int
      rw [hpar_eq, h4_eq]
    · have htb : (t % 2 == 0) = false := by rw [ht1]; rfl
      simp only [htb, Bool.false_eq_true, ↓reduceIte]
      have hdm2 : 2 * (t / 2) + t % 2 = t := Int.mul_ediv_add_emod t 2
      rw [ht1] at hdm2
      have h4_shift : ((A : ℤ) * t + (r : ℤ)) % 4 = (2 + (r : ℤ)) % 4 := by
        have hkA2 : A = 2 * (A / 2) := by
          have := Nat.div_add_mod A 2
          rw [hA_even] at this; exact this.symm
        have hA2z : (A : ℤ) = 2 * ((A / 2 : ℕ) : ℤ) := by exact_mod_cast hkA2
        have ht_rw : t = 2 * (t / 2) + 1 := by linarith
        have hrew : (A : ℤ) * t + (r : ℤ) =
            (2 + (r : ℤ)) + (((A / 4 : ℕ) : ℤ) + ((A / 2 : ℕ) : ℤ) * (t / 2)) * 4 := by
          have hstep1 : (A : ℤ) * t + (r : ℤ) = (A : ℤ) * (2 * (t / 2)) + (A : ℤ) + (r : ℤ) := by
            conv_lhs => rw [ht_rw]
            ring
          have hstep2 : (A : ℤ) * (2 * (t / 2)) =
              2 * ((A / 2 : ℕ) : ℤ) * (2 * (t / 2)) := by
            rw [hA2z]
          rw [hstep1, hstep2, hA_eq]
          ring
        rw [hrew, Int.add_mul_emod_self_right]
      unfold chi4Int
      rw [hpar_eq, h4_shift]
      by_cases hr2 : (r : ℤ) % 2 = 0
      · simp [hr2]
      · rcases int_mod_four_cases (r : ℤ) hr2 with hr1 | hr3
        · have h2r : (2 + (r : ℤ)) % 4 = 3 := by
            have hdm4 := Int.mul_ediv_add_emod (r : ℤ) 4
            rw [hr1] at hdm4
            have hrew : 2 + (r : ℤ) = 3 + ((r : ℤ) / 4) * 4 := by linarith
            rw [hrew, Int.add_mul_emod_self_right]; norm_num
          simp [hr2, hr1, h2r]
        · have h2r : (2 + (r : ℤ)) % 4 = 1 := by
            have hdm4 := Int.mul_ediv_add_emod (r : ℤ) 4
            rw [hr3] at hdm4
            have hrew : 2 + (r : ℤ) = 1 + ((r : ℤ) / 4 + 1) * 4 := by linarith
            rw [hrew, Int.add_mul_emod_self_right]; norm_num
          simp [hr2, hr3, h2r]

-- ============================================================================
-- SECTION 3: BILATERAL SIGNED EXACT-FLICKER CONSERVATION CERTIFICATE
-- ============================================================================

/-- Bilateral signed ExactFlicker ledger inheriting `#043`'s conservation across both `+` and `-`. -/
structure SignedExactFlickerCertificate (A t_0 J r : ℕ) where
  posCert : ExactFlickerCertificate A t_0 J r
  negSignConserved :
    ∀ x : ℤ,
      (signedRSCCarrierOf (-x)).exactSpecies = (signedRSCCarrierOf x).exactSpecies ∧
      (signedRSCCarrierOf (-x)).pseudoSpecies = (signedRSCCarrierOf x).pseudoSpecies

/-- Constructive existence of `SignedExactFlickerCertificate A t_0 J r`. -/
theorem signedExactFlicker_master_conservation {A t_0 J r : ℕ}
    (hA : 1 ≤ A) (hr_pos : 1 ≤ A * t_0 + r) :
    ∃ C : SignedExactFlickerCertificate A t_0 J r,
      C.posCert.unitQuota + C.posCert.primePAQuota +
        C.posCert.pseudoSquareQuota + C.posCert.compositeOtherQuota = J := by
  obtain ⟨cert, _, _⟩ := exactFlicker_master_conservation hA hr_pos
  refine ⟨{
    posCert := cert
    negSignConserved := fun x =>
      ⟨(signedRSCCarrier_neg_species_invariant x).2.2.2.2.2.1,
       (signedRSCCarrier_neg_species_invariant x).2.2.2.2.2.2⟩
  }, ?_⟩
  exact cert.h_conservation.trans cert.h_card_eq

end

end ExactFlickerTheorem.FlickerWaveform.SignedExactFlicker
