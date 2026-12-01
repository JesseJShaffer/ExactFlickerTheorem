module

public import RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
public import FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
public import FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform
public import FlickerWaveform.ExactFlicker
public import FlickerWaveform.SignedExactFlicker
public import Mathlib.Data.Finsupp.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14)

/-!
# 2D Cube-Phase Gauge, `GaussExactFTDMSample` & 2D `ExactFlicker` Bridge (`LAW-4` Pure Discrete)

Pure-discrete algebraic bridge (zero Real/Complex imports) lifting FTDM and `#043`/`#153`
`ExactFlicker` onto `ℤ[i]` with strict Square-Cutoff primality (`N(π)² ≤ N(α)`, zero CubeShell):
1. **2-Bit Quantized Cube-Phase Gauge (`cPhase`-exclusive):** `(b_arc, b_imag) : Bool × Bool`,
   cubing bijection `u ↦ u^3` on `μ₄` with involution inverse `cubePhaseInv`, `CubePhasePinnedGaussRSC`
   (`rSpine, sAmp` pinned to `u_R = u_S = 1`), and stabilizer collapse `16 → 1`.
2. **`GaussExactFTDMSample A` & Strict 2D Square-Cutoff Pulses:** bundles `(α, grid, cubePhase,
   rsc, species)` with `gaussSquareCutoffPrimaryPulse`, `gaussPrimaryPrime_iff_zero_squareCutoff_pulses`,
   and real-axis compatibility with `ExactFTDMWaveform.decodeExactFTDMSample`.
3. **2D `IdeasConvoContinued` `ExactFlicker` Lift (`#043` / `#153`):** canonical lexicographic key
   `gaussLexKey`, `Finsupp (GaussInt × GaussInt) ℚ` placement monomials, Rep 1 (`PulseGrid`) = Rep 2
   (`QuotientZone`) equivalence, per-ray 3-tier gap polynomials `(G, H, Z)`, 2D TDM genealogical
   offsets, and orthogonal `+A` / `+iA` 14-species turnover matrices with conservation.
-/

-- ============================================================================
-- SECTION 1: 2-BIT QUANTIZED CUBE-PHASE GAUGE & `CubePhasePinnedGaussRSC`
-- ============================================================================

/-- 2-bit quantized unit in `μ₄ = {±1, ±i} ⊂ ℤ[i]` driven by `(b_arc, b_imag)`. -/
def cubePhaseUnit (b_arc b_imag : Bool) : GaussInt :=
  (if b_arc then -1 else 1) * (if b_imag then gaussI else 1)

/-- Involution inverting the cubing map `(b_arc, b_imag) ↦ (xor b_arc b_imag, b_imag)` on `μ₄`. -/
def cubePhaseInv (b_arc b_imag : Bool) : Bool × Bool :=
  (xor b_arc b_imag, b_imag)

theorem cubePhaseUnit_normSq (a b : Bool) : gaussNormSq (cubePhaseUnit a b) = 1 := by
  cases a <;> cases b <;> simp [cubePhaseUnit, gaussNormSq, gaussI]

theorem cubePhaseUnit_cube_eq (a b : Bool) :
    (cubePhaseUnit a b) ^ 3 = cubePhaseUnit (xor a b) b := by
  cases a <;> cases b <;> (ext <;> simp [cubePhaseUnit, gaussI, pow_succ])

theorem cubePhaseInv_involutive (a b : Bool) :
    cubePhaseInv (cubePhaseInv a b).1 (cubePhaseInv a b).2 = (a, b) := by
  cases a <;> cases b <;> rfl

theorem cubePhaseUnit_inj {p q : Bool × Bool}
    (h : cubePhaseUnit p.1 p.2 = cubePhaseUnit q.1 q.2) : p = q := by
  rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
  have hre := congrArg GaussInt.re h; have him := congrArg GaussInt.im h; dsimp only at hre him
  have h10 : (1 : ℤ) ≠ 0 := fun h => by cases h
  have h01 : (0 : ℤ) ≠ 1 := fun h => by cases h
  have h1n : (1 : ℤ) ≠ -1 := fun h => by cases h
  have hn1 : (-1 : ℤ) ≠ 1 := fun h => by cases h
  have hn0 : (-1 : ℤ) ≠ 0 := fun h => by cases h
  have h0n : (0 : ℤ) ≠ -1 := fun h => by cases h
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    (dsimp only [cubePhaseUnit, gaussI] at hre him
     first | exact Prod.ext rfl rfl |
       exact False.elim (h10 hre) | exact False.elim (h01 hre) | exact False.elim (h1n hre) |
       exact False.elim (hn1 hre) | exact False.elim (hn0 hre) | exact False.elim (h0n hre) |
       exact False.elim (h1n him) | exact False.elim (hn1 him))

theorem cubePhaseInv_bijective :
    Function.Bijective (fun p : Bool × Bool => cubePhaseInv p.1 p.2) := by
  refine ⟨fun p q h => ?_, fun p => ⟨cubePhaseInv p.1 p.2, cubePhaseInv_involutive p.1 p.2⟩⟩
  have h1 := congrArg (fun x : Bool × Bool => cubePhaseInv x.1 x.2) h
  rwa [cubePhaseInv_involutive p.1 p.2, cubePhaseInv_involutive q.1 q.2] at h1

theorem cubePhaseUnit_cube_inj :
    Function.Injective (fun p : Bool × Bool => (cubePhaseUnit p.1 p.2) ^ 3) := by
  intro p q h
  dsimp only at h
  rw [cubePhaseUnit_cube_eq, cubePhaseUnit_cube_eq] at h
  have hinv := congrArg (fun x : Bool × Bool => cubePhaseInv x.1 x.2)
    (@cubePhaseUnit_inj (xor p.1 p.2, p.2) (xor q.1 q.2, q.2) h)
  simpa [cubePhaseInv] using hinv

theorem gaussUnit_eq_cubePhaseUnit {u : GaussInt} (hu : gaussNormSq u = 1) :
    ∃ p : Bool × Bool, cubePhaseUnit p.1 p.2 = u := by
  unfold gaussNormSq at hu
  have hsq_nn : ∀ z : ℤ, 0 ≤ z * z := fun z => by
    rcases Int.le_total z 0 with hz | hz
    · exact Int.neg_mul_neg z z ▸ Int.mul_nonneg (Int.neg_nonneg_of_nonpos hz) (Int.neg_nonneg_of_nonpos hz)
    · exact Int.mul_nonneg hz hz
  have hz2 : (0 : ℤ) ≤ 2 := (by exact Int.natCast_nonneg 2 : (0 : ℤ) ≤ 2)
  have hsq4 : ∀ z : ℤ, 2 ≤ z → 4 ≤ z * z := fun z hz => Int.mul_le_mul hz hz hz2 (Int.le_trans hz2 hz)
  have hbd : ∀ z w : ℤ, z * z + w * w = 1 → z = -1 ∨ z = 0 ∨ z = 1 := fun z w h => by
    have hz_le1 : z * z ≤ 1 := by have ha := Int.add_le_add_left (hsq_nn w) (z * z); rwa [Int.add_zero, h] at ha
    rcases Int.le_total z (-2) with hz2n | hzn2
    · have hc := Int.le_trans (Int.neg_mul_neg z z ▸ hsq4 (-z) (by have hn := Int.neg_le_neg hz2n; rwa [show -(-2 : ℤ) = 2 by rfl] at hn)) hz_le1
      cases hc
    · rcases Int.lt_or_eq_of_le hzn2 with hgt2 | heq2
      · have hge1 : -1 ≤ z := by have ha := Int.add_one_le_of_lt hgt2; rwa [show (-2 : ℤ) + 1 = -1 by rfl] at ha
        rcases Int.lt_or_eq_of_le hge1 with hgt1 | heq1
        · have hge0 : 0 ≤ z := by have ha := Int.add_one_le_of_lt hgt1; rwa [show (-1 : ℤ) + 1 = 0 by rfl] at ha
          rcases Int.lt_or_eq_of_le hge0 with hgt0 | heq0
          · have hge1p : 1 ≤ z := by have ha := Int.add_one_le_of_lt hgt0; rwa [show (0 : ℤ) + 1 = 1 by rfl] at ha
            rcases Int.lt_or_eq_of_le hge1p with hgt1p | heq1p
            · have hz2p : 2 ≤ z := by have ha := Int.add_one_le_of_lt hgt1p; rwa [show (1 : ℤ) + 1 = 2 by rfl] at ha
              have hc := Int.le_trans (hsq4 z hz2p) hz_le1
              cases hc
            · exact Or.inr (Or.inr heq1p.symm)
          · exact Or.inr (Or.inl heq0.symm)
        · exact Or.inl heq1.symm
      · rw [← heq2] at hz_le1; cases hz_le1
  have hsq1 : ∀ x y : ℤ, x * x + y * y = 1 → (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨
      (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := fun x y h => by
    rcases hbd x y h with hx | hx | hx <;> rcases hbd y x (by rw [Int.add_comm]; exact h) with hy | hy | hy <;>
      first
      | exact Or.inl ⟨hx, hy⟩
      | exact Or.inr (Or.inl ⟨hx, hy⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))
      | (exfalso; rw [hx, hy] at h; first | cases (show (0 : ℤ) = 1 from h) | cases (show (2 : ℤ) = 1 from h))
  rcases hsq1 u.re u.im hu with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
  · refine ⟨(false, false), ?_⟩; ext <;> simp [cubePhaseUnit, hr, hi]
  · refine ⟨(true, false), ?_⟩; ext <;> simp [cubePhaseUnit, hr, hi]
  · refine ⟨(false, true), ?_⟩; ext <;> simp [cubePhaseUnit, gaussI, hr, hi]
  · refine ⟨(true, true), ?_⟩; ext <;> simp [cubePhaseUnit, gaussI, hr, hi]

/-- Exact bijection of `p ↦ (cubePhaseUnit p.1 p.2) ^ 3` onto `μ₄ = {u : GaussInt // gaussNormSq u = 1}`
    with explicit inverse via `cubePhaseInv`. -/
theorem cubePhaseUnit_cube_bijective :
    Function.Bijective (fun p : Bool × Bool =>
      (⟨(cubePhaseUnit p.1 p.2) ^ 3, by rw [cubePhaseUnit_cube_eq]; exact cubePhaseUnit_normSq _ _⟩ :
        { u : GaussInt // gaussNormSq u = 1 })) := by
  refine ⟨fun p q h => cubePhaseUnit_cube_inj (congrArg Subtype.val h), fun ⟨u, hu⟩ => ?_⟩
  obtain ⟨q, hq⟩ := gaussUnit_eq_cubePhaseUnit hu
  refine ⟨cubePhaseInv q.1 q.2, Subtype.ext ?_⟩
  dsimp only; rw [cubePhaseUnit_cube_eq]
  change cubePhaseUnit (cubePhaseInv (cubePhaseInv q.1 q.2).1 (cubePhaseInv q.1 q.2).2).1
      (cubePhaseInv (cubePhaseInv q.1 q.2).1 (cubePhaseInv q.1 q.2).2).2 = u
  rw [cubePhaseInv_involutive]; exact hq

/-- Canonical 2-bit `(b_arc, b_imag)` encoding the quadrant of `z : GaussInt`. -/
def gaussPrimaryCubePhase (z : GaussInt) : Bool × Bool :=
  if 0 < z.re ∧ 0 ≤ z.im then (false, false)
  else if z.re ≤ 0 ∧ 0 < z.im then (false, true)
  else if z.re < 0 ∧ z.im ≤ 0 then (true, false) else (true, true)

theorem gaussPrimaryUnit_eq_cubePhaseUnit (z : GaussInt) :
    let p := gaussPrimaryCubePhase z
    gaussPrimaryUnit z = cubePhaseUnit p.1 p.2 ∧
    (z ≠ 0 → z = cubePhaseUnit p.1 p.2 * gaussPrimaryPart z) := by
  dsimp only
  have hu : gaussPrimaryUnit z =
      cubePhaseUnit (gaussPrimaryCubePhase z).1 (gaussPrimaryCubePhase z).2 := by
    unfold gaussPrimaryUnit gaussPrimaryCubePhase; split_ifs <;> simp [cubePhaseUnit]
  exact ⟨hu, fun hz => by rw [← hu]; exact (gaussPrimaryDecompose hz).2.2.symm⟩

/-- `cPhase`-exclusive gauge-pinned Gaussian RSC carrier: pins `rSpine = ⟨R, 0⟩` and `sAmp = ⟨S, 0⟩`
    (`u_R = u_S = 1`) while isolating the 2-bit cube-phase `(b_arc, b_imag)` strictly in `cPhase`. -/
structure CubePhasePinnedGaussRSC where
  rMag    : ℕ
  sMag    : ℕ
  cMag    : ℕ
  b_arc   : Bool
  b_imag  : Bool
  k       : ℕ
  j       : ℕ
  ell     : ℕ
  sShared : ℕ
  B       : ℕ
  deriving DecidableEq, Repr

def CubePhasePinnedGaussRSC.cPhaseUnit (g : CubePhasePinnedGaussRSC) : GaussInt :=
  cubePhaseUnit g.b_arc g.b_imag

def CubePhasePinnedGaussRSC.toFullGaussRSC (g : CubePhasePinnedGaussRSC) : FullGaussRSC :=
  { rSpine  := ⟨(g.rMag : ℤ), 0⟩
    sAmp    := ⟨(g.sMag : ℤ), 0⟩
    cPhase  := cubePhaseUnit g.b_arc g.b_imag * ⟨(g.cMag : ℤ), 0⟩
    k := g.k, j := g.j, ell := g.ell, sShared := g.sShared, B := g.B }

def evalCubePhasePinnedGaussRSC (g : CubePhasePinnedGaussRSC) : GaussInt :=
  evalFullGaussRSC g.toFullGaussRSC

/-- Gauge stabilizer collapse (`16 → 1`): pinning `(u_R, u_S) = (1, 1)` leaves a unique
    `(b_arc, b_imag) = (false, false)` satisfying `(cubePhaseUnit b_arc b_imag)^3 = 1`. -/
theorem cubePhasePinned_stabilizer_card_eq_one :
    ((Finset.univ : Finset (Bool × Bool)).filter (fun p => (cubePhaseUnit p.1 p.2) ^ 3 = 1)).card = 1 := by
  have hfilt : (Finset.univ : Finset (Bool × Bool)).filter
      (fun p => (cubePhaseUnit p.1 p.2) ^ 3 = 1) = {(false, false)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    rw [cubePhaseUnit_cube_eq]
    constructor
    · intro h
      have h1 : cubePhaseUnit (xor a b) b = cubePhaseUnit false false := by simpa [cubePhaseUnit] using h
      obtain ⟨_, hb⟩ := Prod.mk.inj (cubePhaseUnit_inj h1)
      subst hb; cases a <;> simp_all
    · rintro ⟨rfl, rfl⟩; simp [cubePhaseUnit]
  rw [hfilt, Finset.card_singleton]

/-- Exact recovery for `CubePhasePinnedGaussRSC`. -/
theorem evalCubePhasePinnedGaussRSC_eq (g : CubePhasePinnedGaussRSC) :
    evalCubePhasePinnedGaussRSC g =
      cubePhaseUnit g.b_arc g.b_imag ^ 3 * ⟨((g.rMag * g.sMag ^ 2 * g.cMag ^ 3 : ℕ) : ℤ), 0⟩ := by
  unfold evalCubePhasePinnedGaussRSC evalFullGaussRSC CubePhasePinnedGaussRSC.toFullGaussRSC
  dsimp only
  have hreal : (⟨(g.rMag : ℤ), 0⟩ : GaussInt) * (⟨(g.sMag : ℤ), 0⟩ * ⟨(g.sMag : ℤ), 0⟩) *
      (⟨(g.cMag : ℤ), 0⟩ * ⟨(g.cMag : ℤ), 0⟩ * ⟨(g.cMag : ℤ), 0⟩) =
      ⟨((g.rMag * g.sMag ^ 2 * g.cMag ^ 3 : ℕ) : ℤ), 0⟩ := by
    ext
    · simp only [gauss_mul_re, gauss_mul_im, mul_zero, zero_mul, sub_zero, add_zero]; push_cast; ring
    · simp only [gauss_mul_im, mul_zero, zero_mul, add_zero]
  rw [show (⟨(g.rMag : ℤ), 0⟩ : GaussInt) * (⟨(g.sMag : ℤ), 0⟩ * ⟨(g.sMag : ℤ), 0⟩) *
      ((cubePhaseUnit g.b_arc g.b_imag * ⟨(g.cMag : ℤ), 0⟩) *
       (cubePhaseUnit g.b_arc g.b_imag * ⟨(g.cMag : ℤ), 0⟩) *
       (cubePhaseUnit g.b_arc g.b_imag * ⟨(g.cMag : ℤ), 0⟩)) =
      cubePhaseUnit g.b_arc g.b_imag ^ 3 *
        ((⟨(g.rMag : ℤ), 0⟩ : GaussInt) * (⟨(g.sMag : ℤ), 0⟩ * ⟨(g.sMag : ℤ), 0⟩) *
          (⟨(g.cMag : ℤ), 0⟩ * ⟨(g.cMag : ℤ), 0⟩ * ⟨(g.cMag : ℤ), 0⟩)) by ring, hreal]

-- SECTION 2: `GaussExactFTDMSample A` & STRICT 2D SQUARE-CUTOFF PRIME PULSES
/-- 2D Gaussian FTDM sample bundling `(α, grid, cubePhase, rsc, species)` with grid & gauge locks. -/
structure GaussExactFTDMSample (A : GaussInt) where
  α         : GaussInt
  grid      : GaussGridCoord A
  cubePhase : Bool × Bool
  rsc       : CubePhasePinnedGaussRSC
  species   : ExactSpecies14
  h_grid    : A ≠ 0 → ofGaussGridCoord grid = α
  h_unit    : cubePhaseUnit cubePhase.1 cubePhase.2 = rsc.cPhaseUnit

/-- Canonical real-axis constructor lifting `decodeExactFTDMSample A hA n` onto `GaussExactFTDMSample ⟨A, 0⟩`. -/
def decodeGaussRealAxisSample (A : ℕ) (hA : 1 ≤ A) (n : ℕ) :
    GaussExactFTDMSample ⟨(A : ℤ), 0⟩ :=
  let S := decodeExactFTDMSample A hA n; let D := ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n
  { α := ⟨(n : ℤ), 0⟩, grid := toGaussGridCoord ⟨(A : ℤ), 0⟩ ⟨(n : ℤ), 0⟩, cubePhase := (false, false)
    rsc := { rMag := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR D
             sMag := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS D
             cMag := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC D
             b_arc := false, b_imag := false, k := S.rsc5.k, j := S.rsc5.j, ell := S.rsc5.ell
             sShared := S.rsc5.s, B := S.rsc5.B }
    species := S.species, h_grid := fun hA0 => ofGaussGridCoord_toGaussGridCoord hA0 ⟨(n : ℤ), 0⟩, h_unit := rfl }

private lemma gauss_mul_conj_local_c8 (π : GaussInt) : π * gaussConj π = ⟨gaussNormSq π, 0⟩ := by
  ext <;> [ (simp [gaussConj, gaussNormSq]); (simp [gaussConj]; ring) ]

theorem gauss_dvd_iff_conj_mod_c8 {π α : GaussInt} (hπ : π ≠ 0) :
    ((α * gaussConj π).re % gaussNormSq π = 0 ∧ (α * gaussConj π).im % gaussNormSq π = 0) ↔ π ∣ α := by
  constructor
  · rintro ⟨hre, him⟩
    obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hre
    obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero him
    have hc_ne : gaussConj π ≠ 0 := fun hc => hπ (by
      have := congrArg gaussConj hc; rw [gaussConj_involutive] at this
      exact this.trans (by ext <;> simp [gaussConj]))
    have hsub : α * gaussConj π = (π * ⟨u, v⟩) * gaussConj π := by
      rw [mul_assoc, mul_comm ⟨u, v⟩ (gaussConj π), ← mul_assoc, gauss_mul_conj_local_c8]
      ext <;> simp [hu, hv, mul_comm]
    exact ⟨⟨u, v⟩, sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [sub_mul, hsub, sub_self])).resolve_right hc_ne)⟩
  · rintro ⟨q, rfl⟩
    rw [show π * q * gaussConj π = q * ⟨gaussNormSq π, 0⟩ by rw [mul_comm π q, mul_assoc, gauss_mul_conj_local_c8]]
    exact ⟨Int.emod_eq_zero_of_dvd ⟨q.re, by simp; ring⟩, Int.emod_eq_zero_of_dvd ⟨q.im, by simp; ring⟩⟩

local instance : DecidableRel (· ∣ · : GaussInt → GaussInt → Prop) := fun π α =>
  if hπ : π = 0 then
    decidable_of_iff (α = 0) (by rw [hπ]; exact (zero_dvd_iff (a := α)).symm)
  else
    decidable_of_iff ((α * gaussConj π).re % gaussNormSq π = 0 ∧ (α * gaussConj π).im % gaussNormSq π = 0)
      (gauss_dvd_iff_conj_mod_c8 hπ)

local instance : DecidablePred gaussInPrimaryQ1 := fun z =>
  decidable_of_iff (0 < z.re ∧ 0 ≤ z.im) Iff.rfl

/-- Strict 2D Square-Cutoff primary divisor pulse (`N(π)² ≤ N(α)`, zero CubeShell). -/
def gaussSquareCutoffPrimaryPulse (π α : GaussInt) : ℕ :=
  if gaussInPrimaryQ1 π ∧ 2 ≤ gaussNormSq π ∧
     gaussNormSq π * gaussNormSq π ≤ gaussNormSq α ∧ π ∣ α then 1 else 0

/-- 2D Square-Cutoff primality weld: primary `α` (`2 ≤ N(α)`) is a Gaussian prime iff all
    primary `π` with `2 ≤ N(π)` and `N(π)² ≤ N(α)` emit zero square-cutoff pulse. -/
theorem gaussPrimaryPrime_iff_zero_squareCutoff_pulses {α : GaussInt}
    (hQ : gaussInPrimaryQ1 α) (h2 : 2 ≤ gaussNormSq α) :
    isGaussPrimaryPrime α ↔
      ∀ π : GaussInt, gaussInPrimaryQ1 π → 2 ≤ gaussNormSq π →
        gaussNormSq π * gaussNormSq π ≤ gaussNormSq α →
        gaussSquareCutoffPrimaryPulse π α = 0 := by
  rw [gaussPrime_iff_squareCutoff hQ h2]
  refine forall_congr' fun π => forall_congr' fun hπQ =>
    forall_congr' fun hπ2 => forall_congr' fun hsq => ?_
  unfold gaussSquareCutoffPrimaryPulse
  by_cases hcond : gaussInPrimaryQ1 π ∧ 2 ≤ gaussNormSq π ∧
      gaussNormSq π * gaussNormSq π ≤ gaussNormSq α ∧ π ∣ α
  · rw [ite_eq_left hcond]
    exact ⟨fun h => False.elim (h hcond.2.2.2), fun h => False.elim (one_ne_zero h)⟩
  · rw [ite_eq_right hcond]
    exact ⟨fun _ => rfl, fun _ hd => hcond ⟨hπQ, hπ2, hsq, hd⟩⟩

/-- Real-axis compatibility between `toGaussAxisBoxCoord A ⟨n, 0⟩`, `decodeExactFTDMSample A hA n`,
    and `decodeGaussRealAxisSample A hA n` (`1 ≤ A`, `1 ≤ n`). -/
theorem gaussExactFTDMSample_realAxis_compat {A : ℕ} (hA : 1 ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    let bx := toGaussAxisBoxCoord A ⟨(n : ℤ), 0⟩
    let S_nat := decodeExactFTDMSample A hA n
    let S_gauss := decodeGaussRealAxisSample A hA n
    (bx.q = ⟨(S_nat.grid.t_wave : ℤ), 0⟩ ∧ bx.r = ⟨(S_nat.grid.r_slot : ℤ), 0⟩) ∧
    S_gauss.species = ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ∧
    S_gauss.species = S_nat.species ∧
    evalCubePhasePinnedGaussRSC S_gauss.rsc = ⟨(n : ℤ), 0⟩ ∧
    ofGaussGridCoord S_gauss.grid = ⟨(n : ℤ), 0⟩ := by
  dsimp only
  have hsound := (decodeExactFTDMSample_sound hA n).2.1 hn
  have hA0 : (⟨(A : ℤ), 0⟩ : GaussInt) ≠ 0 := fun h0 => by
    have hre := congrArg GaussInt.re h0
    change (A : ℤ) = 0 at hre
    linarith [Int.natCast_pos.mpr hA]
  refine ⟨(gaussAxisBoxCoord_realAxis_compat hA 0 n).2, hsound.2, rfl, ?_,
    (decodeGaussRealAxisSample A hA n).h_grid hA0⟩
  unfold decodeGaussRealAxisSample
  rw [evalCubePhasePinnedGaussRSC_eq]; dsimp only
  have hreh : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
        (ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n) *
      ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS
        (ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n) ^ 2 *
      ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC
        (ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n) ^ 3 = n :=
    ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn
  rw [hreh]
  have hu1 : cubePhaseUnit false false ^ 3 = 1 := by ext <;> simp [cubePhaseUnit]
  rw [hu1, one_mul]

-- ============================================================================
-- SECTION 3: 2D `IdeasConvoContinued` `ExactFlicker` LIFT (`#043` / `#153`)
-- ============================================================================

/-- Canonical lexicographic key `(N(z), z.re, z.im)` on `GaussInt`. -/
def gaussLexKey (z : GaussInt) : ℤ × ℤ × ℤ := (gaussNormSq z, z.re, z.im)

def gaussLexLT (a b : GaussInt) : Prop :=
  gaussNormSq a < gaussNormSq b ∨
  (gaussNormSq a = gaussNormSq b ∧ (a.re < b.re ∨ (a.re = b.re ∧ a.im < b.im)))

local instance : DecidableRel gaussLexLT := fun a b =>
  decidable_of_iff
    (gaussNormSq a < gaussNormSq b ∨
      (gaussNormSq a = gaussNormSq b ∧ (a.re < b.re ∨ (a.re = b.re ∧ a.im < b.im))))
    Iff.rfl

def gaussLexLE (a b : GaussInt) : Prop := gaussLexLT a b ∨ a = b

theorem gaussLexLT_irrefl (a : GaussInt) : ¬ gaussLexLT a a := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> exact Int.lt_irrefl _ h

theorem gaussLexLT_trans {a b c : GaussInt}
    (hab : gaussLexLT a b) (hbc : gaussLexLT b c) : gaussLexLT a c := by
  rcases hab with hn1 | ⟨hn1, hr1 | ⟨hr1, hi1⟩⟩ <;>
    rcases hbc with hn2 | ⟨hn2, hr2 | ⟨hr2, hi2⟩⟩
  · exact Or.inl (Int.lt_trans hn1 hn2)
  · exact Or.inl (hn2 ▸ hn1)
  · exact Or.inl (hn2 ▸ hn1)
  · exact Or.inl (hn1 ▸ hn2)
  · exact Or.inr ⟨hn1.trans hn2, Or.inl (Int.lt_trans hr1 hr2)⟩
  · exact Or.inr ⟨hn1.trans hn2, Or.inl (hr2 ▸ hr1)⟩
  · exact Or.inl (hn1 ▸ hn2)
  · exact Or.inr ⟨hn1.trans hn2, Or.inl (hr1 ▸ hr2)⟩
  · exact Or.inr ⟨hn1.trans hn2, Or.inr ⟨hr1.trans hr2, Int.lt_trans hi1 hi2⟩⟩

theorem gaussLexLT_trichotomy (a b : GaussInt) :
    gaussLexLT a b ∨ a = b ∨ gaussLexLT b a := by
  rcases Int.lt_trichotomy (gaussNormSq a) (gaussNormSq b) with hn | hn | hn
  · exact Or.inl (Or.inl hn)
  · rcases Int.lt_trichotomy a.re b.re with hr | hr | hr
    · exact Or.inl (Or.inr ⟨hn, Or.inl hr⟩)
    · rcases Int.lt_trichotomy a.im b.im with hi | hi | hi
      · exact Or.inl (Or.inr ⟨hn, Or.inr ⟨hr, hi⟩⟩)
      · exact Or.inr (Or.inl (by ext <;> assumption))
      · exact Or.inr (Or.inr (Or.inr ⟨hn.symm, Or.inr ⟨hr.symm, hi⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hn.symm, Or.inl hr⟩))
  · exact Or.inr (Or.inr (Or.inl hn))

theorem gaussLexLE_antisymm {a b : GaussInt}
    (hab : gaussLexLE a b) (hba : gaussLexLE b a) : a = b := by
  rcases hab with h1 | rfl
  · rcases hba with h2 | rfl
    · exact False.elim (gaussLexLT_irrefl a (gaussLexLT_trans h1 h2))
    · rfl
  · rfl

/-- 2D WaveSet placement monomial over `Finsupp (GaussInt × GaussInt) ℚ` at `(t_wave, r_slot)`. -/
noncomputable def gaussPlacementMonomial (A α : GaussInt) (w : GaussInt → ℚ) :
    Finsupp (GaussInt × GaussInt) ℚ :=
  let c := toGaussGridCoord A α
  Finsupp.single (c.t_wave, c.r_slot) (w α)

/-- **Representation 1 (`PulseGrid`):** sum over `t ∈ T` and coprime `r ∈ R` with `A * t + r ∈ C_U`. -/
noncomputable def gaussPulseGridFlickerPoly
    (A : GaussInt) (w : GaussInt → ℚ) (T R C_U : Finset GaussInt) :
    Finsupp (GaussInt × GaussInt) ℚ :=
  ∑ t ∈ T, ∑ r ∈ R, if A * t + r ∈ C_U then gaussPlacementMonomial A (A * t + r) w else 0

/-- **Representation 2 (`QuotientZone`):** sum over disjoint GPF primes `π ∈ P_U`, GPF-shell
    precursors `m ∈ M_U` (`m = 1 ∨ gpf(m) ≺ π`), and exponents `e ∈ E_U` with `m * π^e ∈ C_U`. -/
noncomputable def gaussQuotientZoneFlickerPoly
    (A : GaussInt) (w : GaussInt → ℚ) (gpf : GaussInt → GaussInt)
    (P_U M_U : Finset GaussInt) (E_U : Finset ℕ) (C_U : Finset GaussInt) :
    Finsupp (GaussInt × GaussInt) ℚ :=
  ∑ π ∈ P_U, ∑ m ∈ M_U, ∑ e ∈ E_U,
    if (m = 1 ∨ gaussLexLT (gpf m) π) ∧ m * π ^ e ∈ C_U then
      gaussPlacementMonomial A (m * π ^ e) w
    else 0

private lemma toGaussGridCoord_add_mul_of_slot0 {A : GaussInt} (hA : A ≠ 0) {t r : GaussInt}
    (hr0 : (toGaussGridCoord A r).t_wave = 0) :
    (toGaussGridCoord A (A * t + r)).t_wave = t ∧
    (toGaussGridCoord A (A * t + r)).r_slot = r := by
  have hrec_r := ofGaussGridCoord_toGaussGridCoord hA r
  unfold ofGaussGridCoord at hrec_r; rw [hr0, mul_zero, zero_add] at hrec_r
  have hne : ∀ x : GaussInt,
      (toGaussGridCoord A x).t_wave = (gaussQRSignature x A).quotient ∧
      (toGaussGridCoord A x).r_slot = (gaussQRSignature x A).remainder := fun x => by
    unfold toGaussGridCoord; split_ifs with h0
    · exact False.elim (hA h0)
    · exact ⟨rfl, rfl⟩
  have hsig := gaussQRSignature_add_mul hA (q := t) (x := r)
  have h1 := hne (A * t + r); have h2 := hne r
  exact ⟨by rw [h1.1, hsig]; dsimp only; rw [← h2.1, hr0, add_zero],
    by rw [h1.2, hsig]; dsimp only; rw [← h2.2, hrec_r]⟩

/-- **2D Master Dual WaveSet Flicker Equivalence:** Rep 1 (`PulseGrid`) equals Rep 2 (`QuotientZone`)
    over any GPF-factorized primary finite carrier `C_U`. -/
theorem gaussPulseGridFlickerPoly_eq_gaussQuotientZoneFlickerPoly
    {A : GaussInt} (hA : A ≠ 0) (w : GaussInt → ℚ) (gpf : GaussInt → GaussInt)
    (T R P_U M_U : Finset GaussInt) (E_U : Finset ℕ) (C_U : Finset GaussInt)
    (h_grid_cov : ∀ α ∈ C_U,
      (toGaussGridCoord A α).t_wave ∈ T ∧ (toGaussGridCoord A α).r_slot ∈ R)
    (h_grid_slot0 : ∀ r ∈ R, (toGaussGridCoord A r).t_wave = 0)
    (h_gpf_fact : ∀ α ∈ C_U, ∃! pme : GaussInt × GaussInt × ℕ,
      pme.1 ∈ P_U ∧ pme.2.1 ∈ M_U ∧ pme.2.2 ∈ E_U ∧
      (pme.2.1 = 1 ∨ gaussLexLT (gpf pme.2.1) pme.1) ∧ pme.2.1 * pme.1 ^ pme.2.2 = α) :
    gaussPulseGridFlickerPoly A w T R C_U =
      gaussQuotientZoneFlickerPoly A w gpf P_U M_U E_U C_U := by
  have hlhs : gaussPulseGridFlickerPoly A w T R C_U =
      ∑ α ∈ C_U, gaussPlacementMonomial A α w := by
    unfold gaussPulseGridFlickerPoly
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_bij (fun tr _ => A * tr.1 + tr.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun tr htr => (Finset.mem_filter.mp htr).2
    · intro tr₁ h₁ tr₂ h₂ heq
      have hc₁ := toGaussGridCoord_add_mul_of_slot0 hA
        (h_grid_slot0 tr₁.2 (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2) (t := tr₁.1)
      have hc₂ := toGaussGridCoord_add_mul_of_slot0 hA
        (h_grid_slot0 tr₂.2 (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2) (t := tr₂.1)
      exact Prod.ext (by rw [← hc₁.1, heq, hc₂.1]) (by rw [← hc₁.2, heq, hc₂.2])
    · intro α hα
      obtain ⟨ht, hr⟩ := h_grid_cov α hα
      have hrec := ofGaussGridCoord_toGaussGridCoord hA α
      have hrec' : A * (toGaussGridCoord A α).t_wave + (toGaussGridCoord A α).r_slot = α := hrec
      exact ⟨((toGaussGridCoord A α).t_wave, (toGaussGridCoord A α).r_slot),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, hr⟩, by dsimp only; rw [hrec']; exact hα⟩,
        hrec'⟩
  have hrhs : gaussQuotientZoneFlickerPoly A w gpf P_U M_U E_U C_U =
      ∑ α ∈ C_U, gaussPlacementMonomial A α w := by
    unfold gaussQuotientZoneFlickerPoly
    have h_inner : ∑ π ∈ P_U, ∑ m ∈ M_U, ∑ e ∈ E_U,
        (if (m = 1 ∨ gaussLexLT (gpf m) π) ∧ m * π ^ e ∈ C_U then
          gaussPlacementMonomial A (m * π ^ e) w else 0) =
        ∑ π ∈ P_U, ∑ me ∈ M_U ×ˢ E_U,
          (if (me.1 = 1 ∨ gaussLexLT (gpf me.1) π) ∧ me.1 * π ^ me.2 ∈ C_U then
            gaussPlacementMonomial A (me.1 * π ^ me.2) w else 0) :=
      Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_product']
    rw [h_inner, ← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_bij (fun pme _ => pme.2.1 * pme.1 ^ pme.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun pme hpme => (Finset.mem_filter.mp hpme).2.2
    · intro a ha b hb heq
      obtain ⟨ha_mem, ha_lex, ha_C⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb_mem, hb_lex, _⟩ := Finset.mem_filter.mp hb
      obtain ⟨haP, haME⟩ := Finset.mem_product.mp ha_mem
      obtain ⟨haM, haE⟩ := Finset.mem_product.mp haME
      obtain ⟨hbP, hbME⟩ := Finset.mem_product.mp hb_mem
      obtain ⟨hbM, hbE⟩ := Finset.mem_product.mp hbME
      obtain ⟨_, _, huniq⟩ := h_gpf_fact (a.2.1 * a.1 ^ a.2.2) ha_C
      exact (huniq a ⟨haP, haM, haE, ha_lex, rfl⟩).trans
        (huniq b ⟨hbP, hbM, hbE, hb_lex, heq.symm⟩).symm
    · intro α hα
      obtain ⟨pme, ⟨hpP, hpM, hpE, hlex, hprod⟩, _⟩ := h_gpf_fact α hα
      exact ⟨pme, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hpP, Finset.mem_product.mpr ⟨hpM, hpE⟩⟩,
          hlex, hprod.symm ▸ hα⟩, hprod⟩
  exact hlhs.trans hrhs.symm

/-- Non-negative norm-square step gap `(N(y) - N(x)).toNat`. -/
def gaussNormGap (x y : GaussInt) : ℕ := (gaussNormSq y - gaussNormSq x).toNat

/-- Per-ray 3-tier gap polynomials `(G, H, Z)` indexed by `gaussNormGap x y`. -/
noncomputable def gaussRayStepPolyG (w_ep : GaussInt → ℚ) : List GaussInt → Polynomial ℚ
  | [] | [_] => 0
  | x :: y :: xs =>
    Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ gaussNormGap x y +
      gaussRayStepPolyG w_ep (y :: xs)

noncomputable def gaussRayIntGapPolyH (w_ep : GaussInt → ℚ) : List GaussInt → Polynomial ℚ
  | [] | [_] => 0
  | x :: y :: xs =>
    Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ (gaussNormGap x y - 1) +
      gaussRayIntGapPolyH w_ep (y :: xs)

noncomputable def gaussRayInteriorPolyZ (w_ep : GaussInt → ℚ) : List GaussInt → Polynomial ℚ
  | [] | [_] => 0
  | x :: y :: xs =>
    Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ (gaussNormGap x y / 2 - 1) +
      gaussRayInteriorPolyZ w_ep (y :: xs)

/-- **Per-Ray 3-Tier Gap Identity (`G(X) = X * H(X) = X^2 * Z(X^2)`):**
    For any norm-increasing odd-norm ray list `zs`, the three tiers are algebraically coupled. -/
theorem gaussRay_gap_three_tier_identities (w_ep : GaussInt → ℚ) {zs : List GaussInt}
    (h_inc : List.IsChain (fun x y => gaussNormSq x < gaussNormSq y) zs)
    (h_odd : ∀ z ∈ zs, gaussNormSq z % 2 = 1) :
    gaussRayStepPolyG w_ep zs = Polynomial.X * gaussRayIntGapPolyH w_ep zs ∧
    gaussRayStepPolyG w_ep zs =
      (Polynomial.X : Polynomial ℚ) ^ 2 *
        (gaussRayInteriorPolyZ w_ep zs).comp ((Polynomial.X : Polynomial ℚ) ^ 2) := by
  match zs with
  | [] => simp [gaussRayStepPolyG, gaussRayIntGapPolyH, gaussRayInteriorPolyZ]
  | [_] => simp [gaussRayStepPolyG, gaussRayIntGapPolyH, gaussRayInteriorPolyZ]
  | x :: y :: xs =>
    obtain ⟨hxy, h_tail_inc⟩ := List.isChain_cons_cons.mp h_inc
    have hx_odd : gaussNormSq x % 2 = 1 := h_odd x List.mem_cons_self
    have hy_odd : gaussNormSq y % 2 = 1 := h_odd y (List.mem_cons_of_mem x List.mem_cons_self)
    obtain ⟨ih1, ih2⟩ := gaussRay_gap_three_tier_identities w_ep h_tail_inc
      (fun z hz => h_odd z (List.mem_cons_of_mem x hz))
    set g : ℕ := gaussNormGap x y
    have hg_int : (g : ℤ) = gaussNormSq y - gaussNormSq x := Int.toNat_of_nonneg (by linarith)
    have hg1 : 1 ≤ g := by exact_mod_cast Int.add_one_le_of_lt (by linarith : (0 : ℤ) < (g : ℤ))
    have hx_dm := Int.mul_ediv_add_emod (gaussNormSq x) 2
    have hy_dm := Int.mul_ediv_add_emod (gaussNormSq y) 2
    rw [hx_odd] at hx_dm; rw [hy_odd] at hy_dm
    set k_z : ℤ := gaussNormSq y / 2 - gaussNormSq x / 2
    set k : ℕ := k_z.toNat
    have hk_int : (k : ℤ) = k_z := Int.toNat_of_nonneg (by linarith)
    have hk1 : 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt (by linarith : (0 : ℤ) < (k : ℤ))
    have hdiff : g = 2 * k := by exact_mod_cast (by linarith : (g : ℤ) = 2 * (k : ℤ))
    have hdiv2 : g / 2 = k := by rw [hdiff, Nat.mul_div_right k (by norm_num)]
    have hpow_step1 : (Polynomial.X : Polynomial ℚ) ^ g =
        Polynomial.X * (Polynomial.X : Polynomial ℚ) ^ (g - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hg1, pow_succ']
    have hpow_step2 : (Polynomial.X : Polynomial ℚ) ^ g =
        (Polynomial.X : Polynomial ℚ) ^ 2 * ((Polynomial.X : Polynomial ℚ) ^ 2) ^ (k - 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; linarith [Nat.sub_add_cancel hk1]
    simp only [gaussRayStepPolyG, gaussRayIntGapPolyH, gaussRayInteriorPolyZ]
    refine ⟨?_, ?_⟩
    · rw [ih1]; change Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ g + _ = _
      rw [hpow_step1]; ring
    · rw [ih2, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      change Polynomial.C (w_ep x) * (Polynomial.X : Polynomial ℚ) ^ g + _ = _
      rw [hdiv2, hpow_step2]; ring

/-- 2D TDM genealogical offsets on `GaussInt`. -/
def gaussOffsetFromLPF (α lpf : GaussInt) : GaussInt := α - lpf
def gaussOffsetFromGPF (m_one gpf : GaussInt) : GaussInt := (m_one - 1) * gpf
def gaussPowerStepOffset (α lpf_cof : GaussInt) : GaussInt := α - lpf_cof

private lemma gaussNormSq_pow (z : GaussInt) (k : ℕ) :
    gaussNormSq (z ^ k) = gaussNormSq z ^ k := by
  induction k with
  | zero => simp [gaussNormSq]
  | succ k ih => rw [pow_succ, gaussNormSq_mul, ih, pow_succ]

/-- **2D TDM Genealogical Offset Laws (`Step253b` in `ℤ[i]`):**
    GPF cofactor identity, LPF vector/norm bounds, and prime-power step offset. -/
theorem gauss_three_genealogical_tdm_distances_identities
    (α lpf m_one gpf lpf_cof π : GaussInt) (e : ℕ) :
    (α = m_one * gpf →
      gaussOffsetFromGPF m_one gpf = α - gpf ∧
      gaussNormSq α - gaussNormSq gpf = (gaussNormSq m_one - 1) * gaussNormSq gpf) ∧
    (α = lpf * lpf_cof →
      gaussOffsetFromLPF α lpf = lpf * (lpf_cof - 1) ∧
      gaussNormSq (gaussOffsetFromLPF α lpf) = gaussNormSq lpf * gaussNormSq (lpf_cof - 1) ∧
      (gaussNormSq lpf ≤ gaussNormSq lpf_cof →
        gaussNormSq lpf * (gaussNormSq lpf - 1) ≤ gaussNormSq α - gaussNormSq lpf)) ∧
    (1 ≤ e →
      gaussPowerStepOffset (π ^ e) (π ^ (e - 1)) = π ^ (e - 1) * (π - 1) ∧
      gaussNormSq (π ^ e) - gaussNormSq (π ^ (e - 1)) =
        gaussNormSq π ^ (e - 1) * (gaussNormSq π - 1)) := by
  refine ⟨fun h => ⟨by unfold gaussOffsetFromGPF; rw [h]; ring,
      by rw [h, gaussNormSq_mul]; ring⟩, fun h => ?_, fun he1 => ?_⟩
  · have hvec : gaussOffsetFromLPF α lpf = lpf * (lpf_cof - 1) := by
      unfold gaussOffsetFromLPF; rw [h]; ring
    refine ⟨hvec, by rw [hvec, gaussNormSq_mul], fun hle => ?_⟩
    rw [h, gaussNormSq_mul]; nlinarith [gaussNormSq_nonneg lpf]
  · have hpe : π ^ e = π ^ (e - 1) * π := by
      conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ]
    refine ⟨by unfold gaussPowerStepOffset; rw [hpe]; ring, ?_⟩
    rw [gaussNormSq_pow, gaussNormSq_pow]
    have hnp : gaussNormSq π ^ e = gaussNormSq π ^ (e - 1) * gaussNormSq π := by
      conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ]
    rw [hnp]; ring

/-- Canonical finite set of all 14 `ExactSpecies14` labels. -/
def allExactSpecies14 : Finset ExactSpecies14 :=
  ([.UNIT, .P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
    .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] : List ExactSpecies14).toFinset

theorem mem_allExactSpecies14 (sp : ExactSpecies14) : sp ∈ allExactSpecies14 := by
  unfold allExactSpecies14; rw [List.mem_toFinset]; cases sp <;> simp

/-- Real-axis (`+A`) and imaginary-axis (`+iA`) 2D species turnover matrices over slot tile `T_r`. -/
def gaussTurnoverReal (sp : GaussInt → ExactSpecies14) (A t : GaussInt)
    (T_r : Finset GaussInt) (sp₁ sp₂ : ExactSpecies14) : ℕ :=
  (T_r.filter (fun r => sp (A * t + r) = sp₁ ∧ sp (A * t + r + A) = sp₂)).card

def gaussTurnoverImag (sp : GaussInt → ExactSpecies14) (A t : GaussInt)
    (T_r : Finset GaussInt) (sp₁ sp₂ : ExactSpecies14) : ℕ :=
  (T_r.filter (fun r => sp (A * t + r) = sp₁ ∧ sp (A * t + r + gaussI * A) = sp₂)).card

def gaussTotalSwitchingReal (sp : GaussInt → ExactSpecies14) (A t : GaussInt)
    (T_r : Finset GaussInt) : ℕ :=
  (T_r.filter (fun r => sp (A * t + r) ≠ sp (A * t + r + A))).card

def gaussTotalSwitchingImag (sp : GaussInt → ExactSpecies14) (A t : GaussInt)
    (T_r : Finset GaussInt) : ℕ :=
  (T_r.filter (fun r => sp (A * t + r) ≠ sp (A * t + r + gaussI * A))).card

private theorem finset_pair_species_conservation
    (T_r : Finset GaussInt) (f g : GaussInt → ExactSpecies14) :
    (∑ sp₁ ∈ allExactSpecies14, ∑ sp₂ ∈ allExactSpecies14,
      (T_r.filter (fun r => f r = sp₁ ∧ g r = sp₂)).card) = T_r.card ∧
    (∑ sp₀ ∈ allExactSpecies14,
      (T_r.filter (fun r => f r = sp₀ ∧ g r = sp₀)).card) +
      (T_r.filter (fun r => f r ≠ g r)).card = T_r.card := by
  refine ⟨?_, ?_⟩
  · symm
    calc T_r.card
        = ∑ sp₁ ∈ allExactSpecies14, (T_r.filter (fun r => f r = sp₁)).card :=
          Finset.card_eq_sum_card_fiberwise fun r _ => Finset.mem_coe.mpr (mem_allExactSpecies14 (f r))
      _ = ∑ sp₁ ∈ allExactSpecies14, ∑ sp₂ ∈ allExactSpecies14,
            (T_r.filter (fun r => f r = sp₁ ∧ g r = sp₂)).card :=
          Finset.sum_congr rfl fun sp₁ _ => by
            calc (T_r.filter (fun r => f r = sp₁)).card
                = ∑ sp₂ ∈ allExactSpecies14,
                    ((T_r.filter (fun r => f r = sp₁)).filter (fun r => g r = sp₂)).card :=
                  Finset.card_eq_sum_card_fiberwise fun r _ =>
                    Finset.mem_coe.mpr (mem_allExactSpecies14 (g r))
              _ = _ := Finset.sum_congr rfl fun _ _ => by
                  congr 1; ext r; simp [Finset.mem_filter, and_assoc]
  · set sameP : GaussInt → Prop := fun r => f r = g r
    have hpart : (T_r.filter sameP).card + (T_r.filter (fun r => ¬ sameP r)).card = T_r.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
        Finset.filter_union_filter_not_eq]
    have hdiag : (T_r.filter sameP).card =
        ∑ sp₀ ∈ allExactSpecies14, (T_r.filter (fun r => f r = sp₀ ∧ g r = sp₀)).card := by
      calc (T_r.filter sameP).card
          = ∑ sp₀ ∈ allExactSpecies14, ((T_r.filter sameP).filter (fun r => f r = sp₀)).card :=
            Finset.card_eq_sum_card_fiberwise fun r _ =>
              Finset.mem_coe.mpr (mem_allExactSpecies14 (f r))
        _ = _ := Finset.sum_congr rfl fun sp₀ _ => by
            congr 1; ext r; simp only [sameP, Finset.mem_filter]
            exact ⟨fun ⟨⟨hr, heq⟩, h1⟩ => ⟨hr, h1, heq ▸ h1⟩,
              fun ⟨hr, h1, h2⟩ => ⟨⟨hr, h1.trans h2.symm⟩, h1⟩⟩
    rw [← hdiag, show (T_r.filter (fun r => ¬ sameP r)).card =
      (T_r.filter (fun r => f r ≠ g r)).card from rfl, hpart]

/-- **Orthogonal 2D Turnover Matrix Conservation:** both real-axis (`+A`) and imaginary-axis (`+iA`)
    14-species turnover matrices and diagonal-plus-switching sums conserve `T_r.card`. -/
theorem gaussTurnover_2D_conservation
    (sp : GaussInt → ExactSpecies14) (A t : GaussInt) (T_r : Finset GaussInt) :
    (∑ sp₁ ∈ allExactSpecies14, ∑ sp₂ ∈ allExactSpecies14,
      gaussTurnoverReal sp A t T_r sp₁ sp₂) = T_r.card ∧
    (∑ sp₀ ∈ allExactSpecies14, gaussTurnoverReal sp A t T_r sp₀ sp₀) +
      gaussTotalSwitchingReal sp A t T_r = T_r.card ∧
    (∑ sp₁ ∈ allExactSpecies14, ∑ sp₂ ∈ allExactSpecies14,
      gaussTurnoverImag sp A t T_r sp₁ sp₂) = T_r.card ∧
    (∑ sp₀ ∈ allExactSpecies14, gaussTurnoverImag sp A t T_r sp₀ sp₀) +
      gaussTotalSwitchingImag sp A t T_r = T_r.card := by
  have hR := finset_pair_species_conservation T_r
    (fun r => sp (A * t + r)) (fun r => sp (A * t + r + A))
  have hI := finset_pair_species_conservation T_r
    (fun r => sp (A * t + r)) (fun r => sp (A * t + r + gaussI * A))
  exact ⟨hR.1, hR.2, hI.1, hI.2⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
