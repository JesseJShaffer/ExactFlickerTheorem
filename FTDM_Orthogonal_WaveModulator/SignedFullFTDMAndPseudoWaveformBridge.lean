module

public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import ExactSpecies.SignedPseudoRSC_AbsorberBridge
public import FlickerWaveform.SignedExactFlicker
public import FTDM_Orthogonal_WaveModulator.FTDMWaveform
public import FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
public import FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
  (GaussInt signedNatPointOfInt)
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
  (GridCoord toGridCoord ofGridCoord)
open ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology
  (SignedGridCoord toSignedGridCoord ofSignedGridCoord toSignedGridCoord_nonneg_compat
   ofSignedGridCoord_toSignedGridCoord)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness mkWaveShearQuotientWitness zeroFiberHit_iff_dvd)
open ExactFlickerTheorem.ExactSpecies.SignedRSC_CarrierBridge
  (SignedRSCCarrier signedRSCCarrierOf signedRSCCarrier_rehydrate_exact)
open ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge
  (SignedPseudoSquarePolarity GaussCanonicalRSC evalGaussRSC mkNegPseudoPrimeRSC
   mkNegPseudoPrimeRSC_eval)
open ExactFlickerTheorem.FlickerWaveform.SignedExactFlicker
  (SignedExactFlickerPoint signedExactFlickerPointOf)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  (TDMBurauState readTDMBurauState stepTDMBurauState)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation
  (FDMBandFlag burauHead3Channel3 PhysicalGapLabel physicalGapLabelOf)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
  (chi4BurauParam gaussFTDMWeight)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform
  (ExactFTDMSample decodeExactFTDMSample decodeExactFTDMSample_sound)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform
  (PseudoFTDMSample decodePseudoFTDMSample decodePseudoFTDMSample_sound)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMWaveform
  (OFMLighthouseRegime classifyOFMChannelRegime FTDMWindowDeconstruction
   buildFTDMWindowDeconstruction)

/-!
# Module `#154` — `FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge`

Stage 5 pure discrete (`ℕ / ℤ / GaussInt / ℚ`, `0 ℝ/ℂ`, `0 Classical`) repair bridging:
1. `#049` Timing Burau (`TDMBurauState`) directly onto `#010`/`#013`/`#135` `(t_wave, r_slot, u_cof, rem)`
   Coordinate-Grid and Wave-Shear quotient carriers (no 1D CRT proxy);
2. Signed full-carrier `SignedExactFTDMSample A` and `SignedPseudoFTDMSample A` covering all `14`
   `ExactSpecies14` channels and all `9` `PseudoSpecies9` exponential-offset variants + `rankA`/`rankB`
   + universal `GaussCanonicalRSC` lift across every nonzero `x : ℤ`;
3. `SignedFTDMWindowDeconstruction` under Square Cutoff `q ≤ isqrtExec |x|` and `#050` 3-channel
   Kronecker `GaussInt` Burau 4-beat supercycle invariance.
-/

-- ============================================================================
-- SECTION 1: DIRECT TIMING BURAU ↔ COORDINATE GRID & WAVE-SHEAR LOCK
-- ============================================================================

/-- Direct identity locking `#049` `TDMBurauState` onto `#010` `GridCoord A`. -/
theorem readTDMBurauState_eq_toGridCoord {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    (readTDMBurauState A n).zExp = (toGridCoord A hA n).t_wave ∧
    (readTDMBurauState A n).phase = (toGridCoord A hA n).r_slot ∧
    A * (readTDMBurauState A n).zExp + (readTDMBurauState A n).phase = n := by
  refine ⟨rfl, rfl, Nat.div_add_mod n A⟩

/-- Direct lift of `#049` `TDMBurauState` onto `#135` `SignedGridCoord A`. -/
theorem readTDMBurauState_eq_toSignedGridCoord {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    ((readTDMBurauState A n).zExp : ℤ) = (toSignedGridCoord A (n : ℤ)).t_wave ∧
    (readTDMBurauState A n).phase = (toSignedGridCoord A (n : ℤ)).r_slot := by
  have hcompat := toSignedGridCoord_nonneg_compat hA n
  exact ⟨hcompat.1.symm, hcompat.2.symm⟩

/-- Constructive coordinate-complete `#013` `WaveShearQuotientWitness` driven directly by Timing Burau
    states on anchor `A` and divisor `d` (`A * t_wave + r_slot = d * u_cof + rem`). -/
def mkTDMBurauWaveShearWitness (A : ℕ) (hA : 1 ≤ A) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    WaveShearQuotientWitness :=
  let stA := readTDMBurauState A n
  let std := readTDMBurauState d n
  { A := A
    t_wave := stA.zExp
    r_slot := stA.phase
    d := d
    u_cof := std.zExp
    rem := std.phase
    hA := hA
    hd := hd
    hr_lt := Nat.mod_lt n hA
    hrem_lt := Nat.mod_lt n hd
    h_grid_eq := (Nat.div_add_mod n A).trans (Nat.div_add_mod n d).symm }

theorem mkTDMBurauWaveShearWitness_spec {A : ℕ} (hA : 1 ≤ A) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    let W := mkTDMBurauWaveShearWitness A hA d hd n
    W.cardinal = n ∧
    (W.isZeroFiberHit ↔ d ∣ n) ∧
    W.t_wave = (readTDMBurauState A n).zExp ∧
    W.r_slot = (readTDMBurauState A n).phase ∧
    W.u_cof = (readTDMBurauState d n).zExp ∧
    W.rem = (readTDMBurauState d n).phase := by
  dsimp only [mkTDMBurauWaveShearWitness]
  have hcard : A * (readTDMBurauState A n).zExp + (readTDMBurauState A n).phase = n :=
    Nat.div_add_mod n A
  refine ⟨hcard, ?_, rfl, rfl, rfl, rfl⟩
  have hiff := zeroFiberHit_iff_dvd (mkTDMBurauWaveShearWitness A hA d hd n)
  simpa [WaveShearQuotientWitness.cardinal, mkTDMBurauWaveShearWitness, hcard] using hiff

/-- Exact carry transport for `#049` `stepTDMBurauState` aligned with `GridCoord A`. -/
theorem stepTDMBurauState_waveShear_transport {A : ℕ} (hA : 1 ≤ A) (n h : ℕ) :
    stepTDMBurauState A h (readTDMBurauState A n) = readTDMBurauState A (n + h) ∧
    A * (stepTDMBurauState A h (readTDMBurauState A n)).zExp +
      (stepTDMBurauState A h (readTDMBurauState A n)).phase = n + h := by
  have hA_pos : 0 < A := hA
  have h_dm : A * (n / A) + n % A = n := Nat.div_add_mod n A
  have h_sum : n + h = (n % A + h) + (n / A) * A := by linarith
  have h_div : (n + h) / A = n / A + (n % A + h) / A := by
    conv_lhs => rw [h_sum]
    rw [Nat.add_mul_div_right _ _ hA_pos, Nat.add_comm]
  have h_mod : (n + h) % A = (n % A + h) % A := by
    conv_lhs => rw [h_sum]
    rw [Nat.add_mul_mod_self_right]
  have hst : stepTDMBurauState A h (readTDMBurauState A n) = readTDMBurauState A (n + h) := by
    unfold stepTDMBurauState readTDMBurauState
    rw [h_div, h_mod]
  refine ⟨hst, ?_⟩
  rw [hst]
  exact Nat.div_add_mod (n + h) A

-- ============================================================================
-- SECTION 2: SIGNED FULL EXACT & ALL-9 PSEUDOSPECIES FTDM CARRIERS
-- ============================================================================

/-- Complete signed Exact FTDM sample combining `SignedGridCoord`, `TDMBurauState`,
    `SignedExactFlickerPoint`, `ExactFTDMSample`, and `PhysicalGapLabel`. -/
structure SignedExactFTDMSample (A : ℕ) where
  x : ℤ
  signedGrid : SignedGridCoord A
  burauMagState : TDMBurauState
  flickerPt : SignedExactFlickerPoint A
  exactSample : ExactFTDMSample A
  gapLabel : PhysicalGapLabel

/-- Constructive decoder for `SignedExactFTDMSample A`. -/
def decodeSignedExactFTDMSample (A : ℕ) (hA : 1 ≤ A) (x : ℤ) : SignedExactFTDMSample A :=
  { x := x
    signedGrid := toSignedGridCoord A x
    burauMagState := readTDMBurauState A x.natAbs
    flickerPt := signedExactFlickerPointOf A x
    exactSample := decodeExactFTDMSample A hA x.natAbs
    gapLabel := physicalGapLabelOf x.natAbs }

/-- Universal `GaussInt` RSC lift across ALL nonzero `x : ℤ`:
    uses `mkNegPseudoPrimeRSC S orientPos` (`sAmp = ±i * S`, `rSpine = 1, cPhase = 1`) for pure
    Negative PseudoPrimes `-S^2`, and `(sign * R, ⟨S, 0⟩, C)` otherwise so `R * S^2 * C^3 = x`
    holds unconditionally across all 14 `ExactSpecies14` and all 9 `PseudoSpecies9`! -/
def mkSignedGaussRSC (x : ℤ) (orientPos : Bool) : GaussCanonicalRSC :=
  let c := signedRSCCarrierOf x
  if x < 0 ∧ c.rCore = 1 ∧ c.cCore = 1 then
    mkNegPseudoPrimeRSC c.sCore orientPos
  else
    { rSpine := c.point.sign * (c.rCore : ℤ)
      sAmp := GaussInt.mk (c.sCore : ℤ) 0
      cPhase := (c.cCore : ℤ) }

/-- Exact evaluation `evalGaussRSC (mkSignedGaussRSC x orientPos) = ⟨x, 0⟩` for EVERY `x ≠ 0`. -/
theorem evalGaussRSC_mkSignedGaussRSC {x : ℤ} (hx : x ≠ 0) (orientPos : Bool) :
    evalGaussRSC (mkSignedGaussRSC x orientPos) = GaussInt.mk x 0 := by
  have hreh := signedRSCCarrier_rehydrate_exact hx
  dsimp only at hreh
  set c := signedRSCCarrierOf x
  unfold mkSignedGaussRSC
  dsimp only
  split_ifs with hneg
  · rw [mkNegPseudoPrimeRSC_eval c.sCore orientPos]
    have hsign : c.point.sign = -1 := by
      unfold c signedRSCCarrierOf signedNatPointOfInt
      simp [hneg.1]
    have hx_eq : x = -((c.sCore * c.sCore : ℕ) : ℤ) := by
      have h1 := hreh
      rw [hneg.2.1, hneg.2.2, hsign] at h1
      have hrw :
          (-1 : ℤ) * (((1 * c.sCore ^ 2 * 1 ^ 3 : ℕ) : ℤ)) =
            -((c.sCore * c.sCore : ℕ) : ℤ) := by
        push_cast; ring
      rw [hrw] at h1
      exact h1.symm
    rw [hx_eq]
  · unfold evalGaussRSC
    ext
    · simp only [Topologies.Domains.SignedIntegerDomains.gauss_mul_re,
        Topologies.Domains.SignedIntegerDomains.gauss_mul_im]
      push_cast
      have hreh2 : c.point.sign * (c.rCore : ℤ) *
          (c.sCore : ℤ) ^ 2 * (c.cCore : ℤ) ^ 3 = x := by
        push_cast at hreh
        linear_combination hreh
      linear_combination hreh2
    · simp only [Topologies.Domains.SignedIntegerDomains.gauss_mul_re,
        Topologies.Domains.SignedIntegerDomains.gauss_mul_im]
      ring

/-- Complete signed Pseudo-FTDM sample carrying ALL `9` `PseudoSpecies9` exponential-offset variants,
    `rankA`/`rankB`, universal `GaussCanonicalRSC`, polarity flag, and `PhysicalGapLabel`. -/
structure SignedPseudoFTDMSample (A : ℕ) where
  x : ℤ
  signedGrid : SignedGridCoord A
  pseudoSample : PseudoFTDMSample
  gaussRSC : GaussCanonicalRSC
  gapLabel : PhysicalGapLabel
  polarity : Option SignedPseudoSquarePolarity

/-- Constructive decoder for `SignedPseudoFTDMSample A`. -/
def decodeSignedPseudoFTDMSample (A : ℕ) (x : ℤ) (orientPos : Bool) : SignedPseudoFTDMSample A :=
  let ps := decodePseudoFTDMSample x.natAbs
  let pol : Option SignedPseudoSquarePolarity :=
    if ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf x.natAbs == .PS_SQ then
      if 0 ≤ x then some .realPosPS_SQ else some .imagNegPS_SQ
    else none
  { x := x
    signedGrid := toSignedGridCoord A x
    pseudoSample := ps
    gaussRSC := mkSignedGaussRSC x orientPos
    gapLabel := physicalGapLabelOf x.natAbs
    polarity := pol }

/-- **Full 14-Species + All-9 PseudoSpecies Signed FTDM Soundness Theorem:**
    Verifies coordinate reconstruction, Burau state lock, `GaussCanonicalRSC` evaluation, Model A/B ranks,
    all 9 `PseudoSpecies9` classifications, all 14 `ExactSpecies14` classifications, and Square-Cutoff primality. -/
theorem decodeSignedFullFTDM_sound {A : ℕ} (hA : 1 ≤ A) {x : ℤ} (hx : x ≠ 0) (orientPos : Bool) :
    let se := decodeSignedExactFTDMSample A hA x
    let sp := decodeSignedPseudoFTDMSample A x orientPos
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of x.natAbs
    ofSignedGridCoord se.signedGrid = x ∧
    ofGridCoord se.exactSample.grid = x.natAbs ∧
    se.burauMagState = readTDMBurauState A x.natAbs ∧
    evalGaussRSC sp.gaussRSC = GaussInt.mk x 0 ∧
    se.exactSample.rsc5 = I ∧
    se.exactSample.species = ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf x.natAbs ∧
    sp.pseudoSample.rankA = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I ∧
    sp.pseudoSample.rankB = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I ∧
    sp.pseudoSample.pseudoSpecies = ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf x.natAbs ∧
    (2 ≤ x.natAbs →
      (se.exactSample.species = .P_A ↔
        ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec x.natAbs →
          PrimeWavePulseFrequencyBridge.scaledFreqPulse q x.natAbs = 0)) := by
  have hx1 : 1 ≤ x.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  have hex := decodeExactFTDMSample_sound hA x.natAbs
  have hps := decodePseudoFTDMSample_sound hx1
  refine ⟨ofSignedGridCoord_toSignedGridCoord hA x, hex.1, rfl,
    evalGaussRSC_mkSignedGaussRSC hx orientPos, (hex.2.1 hx1).1, (hex.2.1 hx1).2,
    hps.1, hps.2.1, hps.2.2, hex.2.2⟩

-- ============================================================================
-- SECTION 3: SIGNED WINDOW DECONSTRUCTION & 3-CHANNEL BURAU SUPERCYCLE
-- ============================================================================

/-- Signed wrapper around `#059` `FTDMWindowDeconstruction W` carrying Square-Cutoff OFM regime classification. -/
structure SignedFTDMWindowDeconstruction (W : Finset ℕ) where
  base : FTDMWindowDeconstruction W
  ofmRegime : ℕ → ℕ → ℕ → OFMLighthouseRegime
  negSpeciesInvariance :
    ∀ x : ℤ,
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf (-x).natAbs =
        ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf x.natAbs

def buildSignedFTDMWindowDeconstruction (W : Finset ℕ) : SignedFTDMWindowDeconstruction W :=
  { base := buildFTDMWindowDeconstruction W
    ofmRegime := classifyOFMChannelRegime
    negSpeciesInvariance := fun x => by rw [Int.natAbs_neg] }

private theorem chi4BurauParam_poly_and_pow4 {p : ℕ} (hodd : p % 2 = 1) :
    (1 - chi4BurauParam p) * (1 + chi4BurauParam p * chi4BurauParam p) = 0 ∧
    (chi4BurauParam p) ^ 4 = 1 := by
  have hlt4 : p % 4 < 4 := Nat.mod_lt p (by norm_num)
  have hdm4 : 4 * (p / 4) + p % 4 = p := Nat.div_add_mod p 4
  have hmod2 : (p % 4) % 2 = 1 := by
    have : (4 * (p / 4) + p % 4) % 2 = 1 := by rw [hdm4]; exact hodd
    rw [show 4 * (p / 4) + p % 4 = p % 4 + (2 * (p / 4)) * 2 by ring,
      Nat.add_mul_mod_self_right] at this
    exact this
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hr : p % 4 with _ | _ | _ | _ | u
    · rw [hr] at hmod2; contradiction
    · exact Or.inl rfl
    · rw [hr] at hmod2; contradiction
    · exact Or.inr rfl
    · rw [hr] at hlt4; exact absurd hlt4 (by norm_num)
  unfold chi4BurauParam
  rcases h13 with h1 | h3
  · rw [h1]
    simp only [↓reduceIte]
    refine ⟨?_, ?_⟩
    · ext <;> simp
    · exact one_pow 4
  · rw [h3]
    simp only [↓reduceIte]
    refine ⟨?_, Topologies.Domains.SignedIntegerDomains.gaussI_pow_four⟩
    ext <;> simp

private theorem burauHead3Channel3_iter_eq_burauStep {R : Type*} [CommRing R] (t : R)
    (A B C : R × R × R) (rest : List (R × R × R)) (n : ℕ) :
    (burauHead3Channel3 t)^[n]
        ((A.1, B.1, C.1) :: (A.2.1, B.2.1, C.2.1) :: (A.2.2, B.2.2, C.2.2) :: rest) =
      (((SignedFTDMGaussBurauBridge.burauStep t)^[n] A).1,
       ((SignedFTDMGaussBurauBridge.burauStep t)^[n] B).1,
       ((SignedFTDMGaussBurauBridge.burauStep t)^[n] C).1) ::
      (((SignedFTDMGaussBurauBridge.burauStep t)^[n] A).2.1,
       ((SignedFTDMGaussBurauBridge.burauStep t)^[n] B).2.1,
       ((SignedFTDMGaussBurauBridge.burauStep t)^[n] C).2.1) ::
      (((SignedFTDMGaussBurauBridge.burauStep t)^[n] A).2.2,
       ((SignedFTDMGaussBurauBridge.burauStep t)^[n] B).2.2,
       ((SignedFTDMGaussBurauBridge.burauStep t)^[n] C).2.2) :: rest := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rfl

/-- **3-Channel Kronecker Burau 4-Beat Supercycle over `(Band1_PA, Band2_SQA, Band3_CA)`:**
    For every odd `p`, `#050`'s `burauHead3Channel3 (chi4BurauParam p)` has period `4` in pure `GaussInt`. -/
theorem burauHead3Channel3_iter_four_chi4 {p : ℕ} (hodd : p % 2 = 1)
    (ds : List (GaussInt × GaussInt × GaussInt)) :
    (burauHead3Channel3 (chi4BurauParam p))^[4] ds = ds := by
  rcases ds with _ | ⟨⟨a₁, b₁, c₁⟩, _ | ⟨⟨a₂, b₂, c₂⟩, _ | ⟨⟨a₃, b₃, c₃⟩, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rw [burauHead3Channel3_iter_eq_burauStep (chi4BurauParam p)
      (a₁, a₂, a₃) (b₁, b₂, b₃) (c₁, c₂, c₃) rest 4]
    rw [SignedFTDMGaussBurauBridge.chi4BurauParam_iter_four_eq_id hodd (a₁, a₂, a₃),
      SignedFTDMGaussBurauBridge.chi4BurauParam_iter_four_eq_id hodd (b₁, b₂, b₃),
      SignedFTDMGaussBurauBridge.chi4BurauParam_iter_four_eq_id hodd (c₁, c₂, c₃)]

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge
