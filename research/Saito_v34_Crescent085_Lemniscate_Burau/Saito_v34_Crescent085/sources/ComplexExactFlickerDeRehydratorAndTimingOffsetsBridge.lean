module

public import ExactSpecies.PrimeEX.DehydratingPrimeEx
public import ExactSpecies.PrimeEX.RehydratingPrimeEx
public import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
public import ExactSpecies.PseudoRSC_canonicalDefinitions
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
public import RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
public import RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge
public import RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
public import RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions
  (LocalPrimeExSpecies classifyLocalExponent linExp sqExp cbExp local_primeEx_reconstruct_and_exclusivity)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple)
open ExactFlickerTheorem.ExactSpecies.PseudoRSC_canonicalDefinitions (pseudoRankModelA pseudoRankModelB)
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions (PseudoSpecies9 presenceCoarse9Of)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (omegaQuarterTurnRotor omegaQuarterTurnRotor_add)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
  (eisenInPrimaryS6 eisenPrimaryUnit eisenPrimaryPart eisenZeta6 eisenPrimaryDecompose
   gaussPrimaryUnit_mul_Q1_iff eisenPrimaryUnit_mul_S6_iff)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
  (bPulseGauss_eq_one_iff_dvd bPulseEisen_eq_one_iff_dvd)
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianFPSKPhaseKeyingBridge (mkFPSKRowClock)
open ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
  (evOmegaParity evPureSquareSpine evSquarefreeSpine evMobiusSpine)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge
  (GaussRat EisenRat gaussRatOfInt eisenRatOfInt gaussRatOfInt_mul eisenRatOfInt_mul
   gaussAngularRecip gaussAngularRecipInt eisenAngularRecip eisenAngularRecipInt
   gaussAngularRecip_normSq_and_unit_invariant eisenAngularRecip_normSq_and_unit_invariant
   gaussRatNormSq gaussRatScaleQ eisenRatNormSq eisenRatScaleQ)

/-! # Complex Exact Flicker De/Rehydrator & 2D Timing Offsets Bridge (`LAW-4` Constructive)
Constructive pure-discrete bridge (`0` `ℝ`/`ℂ`, `0` nonconstructive choice) for 2D `PrimeEX`
de/rehydration (`Q₁`/`S₆`), reversible `(R,S,C) ↔ (A_sq,T)` & all-`k` absorbers, radial & angular
2D timing offsets, `depthPulse2D`/`bandpass2D`, Walsh-Hadamard `Model-B r = -1`, and `π`-smooth recurrences. -/

-- SECTION 1: 2D `PrimeEX` DEHYDRATOR, REHYDRATOR & 1-BIT CHIRAL CARRIES
structure CanonicalSourceRow2D (R : Type*) where
  prime : R
  exp : ℕ
  localSpecies : LocalPrimeExSpecies
  linA : ℕ
  sqB : ℕ
  cbC : ℕ
  deriving DecidableEq, Repr

structure CanonicalSource2D (R : Type*) where
  unitCarry : R
  rows : List (CanonicalSourceRow2D R)
  rSpine : R
  sAmp : R
  cPhase : R
  aSq : R
  tRoot : R
  deriving DecidableEq, Repr

def listPrimePowProd2D {R : Type*} [CommRing R] (fs : List (R × ℕ)) : R := (fs.map (fun pe => pe.1 ^ pe.2)).prod
def dehydrateRows2D {R : Type*} (fs : List (R × ℕ)) : List (CanonicalSourceRow2D R) :=
  fs.map (fun pe => ⟨pe.1, pe.2, classifyLocalExponent pe.2, linExp pe.2, sqExp pe.2, cbExp pe.2⟩)
def rehydrateR2D {R : Type*} [CommRing R] (rows : List (CanonicalSourceRow2D R)) : R := (rows.map (fun r => r.prime ^ r.linA)).prod
def rehydrateS2D {R : Type*} [CommRing R] (rows : List (CanonicalSourceRow2D R)) : R := (rows.map (fun r => r.prime ^ r.sqB)).prod
def rehydrateC2D {R : Type*} [CommRing R] (rows : List (CanonicalSourceRow2D R)) : R := (rows.map (fun r => r.prime ^ r.cbC)).prod
def rehydrateASq2D {R : Type*} [CommRing R] (rows : List (CanonicalSourceRow2D R)) : R := (rows.map (fun r => r.prime ^ (r.linA + r.cbC))).prod
def rehydrateTRoot2D {R : Type*} [CommRing R] (rows : List (CanonicalSourceRow2D R)) : R := (rows.map (fun r => r.prime ^ (r.sqB + r.cbC))).prod

def dehydrate2D {R : Type*} [CommRing R] (u_carry : R) (fs : List (R × ℕ)) : CanonicalSource2D R :=
  let rows := dehydrateRows2D fs
  ⟨u_carry, rows, rehydrateR2D rows, rehydrateS2D rows, rehydrateC2D rows, rehydrateASq2D rows, rehydrateTRoot2D rows⟩
def rehydrate2D {R : Type*} [CommRing R] (D : CanonicalSource2D R) : R :=
  D.unitCarry * (rehydrateR2D D.rows * rehydrateS2D D.rows ^ 2 * rehydrateC2D D.rows ^ 3)
def rehydrate2DSquareAbsorber {R : Type*} [CommRing R] (D : CanonicalSource2D R) : R :=
  D.unitCarry * (rehydrateASq2D D.rows * rehydrateTRoot2D D.rows ^ 2)

abbrev dehydrateGauss (u_carry : GaussInt) (fs : List (GaussInt × ℕ)) : CanonicalSource2D GaussInt := dehydrate2D u_carry fs
abbrev rehydrateGauss (D : CanonicalSource2D GaussInt) : GaussInt := rehydrate2D D
abbrev dehydrateEisen (u_carry : EisenInt) (fs : List (EisenInt × ℕ)) : CanonicalSource2D EisenInt := dehydrate2D u_carry fs
abbrev rehydrateEisen (D : CanonicalSource2D EisenInt) : EisenInt := rehydrate2D D

private lemma rehydrate_split_mul {R : Type*} [CommRing R] (rows : List (CanonicalSourceRow2D R)) (f g : CanonicalSourceRow2D R → ℕ) :
    (rows.map (fun r => r.prime ^ (f r + g r))).prod = (rows.map (fun r => r.prime ^ f r)).prod * (rows.map (fun r => r.prime ^ g r)).prod := by
  induction rows with
  | nil => simp
  | cons r rest ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [pow_add, ih]; ring

theorem rehydrate2D_dehydrate2D_eq {R : Type*} [CommRing R] (u_carry : R) (fs : List (R × ℕ)) :
    let D := dehydrate2D u_carry fs
    (∀ row ∈ D.rows, row.linA + 2 * row.sqB + 3 * row.cbC = row.exp) ∧
    D.aSq = D.rSpine * D.cPhase ∧ D.tRoot = D.sAmp * D.cPhase ∧
    rehydrate2D D = u_carry * listPrimePowProd2D fs ∧ rehydrate2DSquareAbsorber D = u_carry * listPrimePowProd2D fs ∧
    D.unitCarry * (D.rSpine * D.sAmp ^ 2 * D.cPhase ^ 3) = D.unitCarry * (D.aSq * D.tRoot ^ 2) := by
  intro D
  have hrows : ∀ row ∈ D.rows, row.linA + 2 * row.sqB + 3 * row.cbC = row.exp := fun row hm => by
    rcases List.mem_map.mp hm with ⟨pe, _, rfl⟩; exact (local_primeEx_reconstruct_and_exclusivity pe.2).1
  have hprod_aux : ∀ fs' : List (R × ℕ),
      rehydrateR2D (dehydrateRows2D fs') * rehydrateS2D (dehydrateRows2D fs') ^ 2 *
        rehydrateC2D (dehydrateRows2D fs') ^ 3 = listPrimePowProd2D fs' := fun fs' => by
    induction fs' with
    | nil => simp [dehydrateRows2D, rehydrateR2D, rehydrateS2D, rehydrateC2D, listPrimePowProd2D]
    | cons pe rest ih =>
      unfold dehydrateRows2D rehydrateR2D rehydrateS2D rehydrateC2D listPrimePowProd2D at ih ⊢
      simp only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def] at ih ⊢
      have hloc : pe.1 ^ linExp pe.2 * (pe.1 ^ sqExp pe.2) ^ 2 * (pe.1 ^ cbExp pe.2) ^ 3 = pe.1 ^ pe.2 := by
        rw [← pow_mul, ← pow_mul, mul_comm (sqExp pe.2) 2, mul_comm (cbExp pe.2) 3, ← pow_add, ← pow_add,
          (local_primeEx_reconstruct_and_exclusivity pe.2).1]
      rw [show (pe.1 ^ linExp pe.2 * (rest.map (fun x => x.1 ^ linExp x.2)).prod) *
            (pe.1 ^ sqExp pe.2 * (rest.map (fun x => x.1 ^ sqExp x.2)).prod) ^ 2 *
            (pe.1 ^ cbExp pe.2 * (rest.map (fun x => x.1 ^ cbExp x.2)).prod) ^ 3 =
            (pe.1 ^ linExp pe.2 * (pe.1 ^ sqExp pe.2) ^ 2 * (pe.1 ^ cbExp pe.2) ^ 3) *
            ((rest.map (fun x => x.1 ^ linExp x.2)).prod * (rest.map (fun x => x.1 ^ sqExp x.2)).prod ^ 2 *
             (rest.map (fun x => x.1 ^ cbExp x.2)).prod ^ 3) by ring, hloc, ih]
  have hprod_rsc : rehydrateR2D D.rows * rehydrateS2D D.rows ^ 2 * rehydrateC2D D.rows ^ 3 = listPrimePowProd2D fs := hprod_aux fs
  have haSq : D.aSq = D.rSpine * D.cPhase := rehydrate_split_mul D.rows CanonicalSourceRow2D.linA CanonicalSourceRow2D.cbC
  have htRt : D.tRoot = D.sAmp * D.cPhase := rehydrate_split_mul D.rows CanonicalSourceRow2D.sqB CanonicalSourceRow2D.cbC
  have hsqabs : rehydrate2DSquareAbsorber D = rehydrate2D D := by
    unfold rehydrate2DSquareAbsorber rehydrate2D
    change D.unitCarry * (D.aSq * D.tRoot ^ 2) = D.unitCarry * (D.rSpine * D.sAmp ^ 2 * D.cPhase ^ 3)
    rw [haSq, htRt]; ring
  exact ⟨hrows, haSq, htRt, congrArg (u_carry * ·) hprod_rsc, by rw [hsqabs]; exact congrArg (u_carry * ·) hprod_rsc, by rw [haSq, htRt]; ring⟩

def gaussQ1ChiralCarry (a b : GaussInt) : GaussInt := if a.re * b.re ≤ a.im * b.im then -gaussI else 1
def eisenS6ChiralCarry (a b : EisenInt) : EisenInt := if a.re * b.re ≤ a.re * b.om + a.om * b.re then -eisenOmega else 1

private lemma chiralCarry_dehydrate_aux {R : Type*} [CommRing R] (carryFn : R → R → R) (partFn : R → R)
    (a b : R) (fs₁ fs₂ : List (R × ℕ)) (hfa : a = listPrimePowProd2D fs₁) (hfb : b = listPrimePowProd2D fs₂)
    (hpart : carryFn a b * (a * b) = partFn (a * b)) :
    let u := carryFn a b; let D := dehydrate2D u (fs₁ ++ fs₂)
    (∀ row ∈ D.rows, row.linA + 2 * row.sqB + 3 * row.cbC = row.exp) ∧
    rehydrate2D D = partFn (a * b) ∧ u * (D.rSpine * D.sAmp ^ 2 * D.cPhase ^ 3) = partFn (a * b) ∧
    u * (D.aSq * D.tRoot ^ 2) = partFn (a * b) := by
  dsimp only; have hD := rehydrate2D_dehydrate2D_eq (carryFn a b) (fs₁ ++ fs₂)
  have hre : rehydrate2D (dehydrate2D (carryFn a b) (fs₁ ++ fs₂)) = partFn (a * b) := by
    rw [hD.2.2.2.1]; unfold listPrimePowProd2D at hfa hfb ⊢; rw [List.map_append, List.prod_append, ← hfa, ← hfb, hpart]
  exact ⟨hD.1, hre, hre, (hD.2.2.2.2.2).symm.trans hre⟩

theorem dual2D_chiralCarry_dehydrate_reconstruction :
    (∀ a b : GaussInt, ∀ fs₁ fs₂ : List (GaussInt × ℕ), gaussInPrimaryQ1 a → gaussInPrimaryQ1 b →
      a = listPrimePowProd2D fs₁ → b = listPrimePowProd2D fs₂ →
      let u_carry := gaussQ1ChiralCarry a b; let D := dehydrateGauss u_carry (fs₁ ++ fs₂); let α := gaussPrimaryPart (a * b)
      (u_carry = 1 ∨ u_carry = -gaussI) ∧ (∀ row ∈ D.rows, row.linA + 2 * row.sqB + 3 * row.cbC = row.exp) ∧
      rehydrateGauss D = α ∧ u_carry * (D.rSpine * D.sAmp ^ 2 * D.cPhase ^ 3) = α ∧ u_carry * (D.aSq * D.tRoot ^ 2) = α) ∧
    (∀ a b : EisenInt, ∀ fs₁ fs₂ : List (EisenInt × ℕ), eisenInPrimaryS6 a → eisenInPrimaryS6 b →
      a = listPrimePowProd2D fs₁ → b = listPrimePowProd2D fs₂ →
      let u_carry := eisenS6ChiralCarry a b; let D := dehydrateEisen u_carry (fs₁ ++ fs₂); let α := eisenPrimaryPart (a * b)
      (u_carry = 1 ∨ u_carry = -eisenOmega) ∧ (∀ row ∈ D.rows, row.linA + 2 * row.sqB + 3 * row.cbC = row.exp) ∧
      rehydrateEisen D = α ∧ u_carry * (D.rSpine * D.sAmp ^ 2 * D.cPhase ^ 3) = α ∧ u_carry * (D.aSq * D.tRoot ^ 2) = α) := by
  refine ⟨fun a b fs₁ fs₂ ha hb hfa hfb => ?_, fun a b fs₁ fs₂ ha hb hfa hfb => ?_⟩
  · have hmem : gaussQ1ChiralCarry a b = 1 ∨ gaussQ1ChiralCarry a b = -gaussI := by
      unfold gaussQ1ChiralCarry; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hp : gaussQ1ChiralCarry a b * (a * b) = gaussPrimaryPart (a * b) := by
      unfold gaussQ1ChiralCarry; split_ifs with hle
      · rw [gaussPrimaryPart, (gaussPrimaryUnit_mul_Q1_iff ha hb).1.mpr hle, show gaussConj gaussI = -gaussI by ext <;> simp [gaussConj, gaussI]]
      · rw [gaussPrimaryPart, (gaussPrimaryUnit_mul_Q1_iff ha hb).2.mpr (lt_of_not_ge hle), show gaussConj (1 : GaussInt) = 1 by ext <;> simp [gaussConj]]
    exact ⟨hmem, chiralCarry_dehydrate_aux gaussQ1ChiralCarry gaussPrimaryPart a b fs₁ fs₂ hfa hfb hp⟩
  · have hmem : eisenS6ChiralCarry a b = 1 ∨ eisenS6ChiralCarry a b = -eisenOmega := by
      unfold eisenS6ChiralCarry; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hp : eisenS6ChiralCarry a b * (a * b) = eisenPrimaryPart (a * b) := by
      unfold eisenS6ChiralCarry; split_ifs with hle
      · rw [eisenPrimaryPart, (eisenPrimaryUnit_mul_S6_iff ha hb).1.mpr hle, show eisenConj eisenZeta6 = -eisenOmega by ext <;> simp [eisenConj, eisenZeta6, eisenOmega]]
      · rw [eisenPrimaryPart, (eisenPrimaryUnit_mul_S6_iff ha hb).2.mpr (lt_of_not_ge hle), show eisenConj (1 : EisenInt) = 1 by ext <;> simp [eisenConj]]
    exact ⟨hmem, chiralCarry_dehydrate_aux eisenS6ChiralCarry eisenPrimaryPart a b fs₁ fs₂ hfa hfb hp⟩

-- SECTION 2: 2D REVERSIBLE SQUARE-ABSORBER BIJECTION, ALL-`k` & TIMING OFFSETS
def toSqAbsRow (r s c : ℕ) : ℕ × ℕ := (r + c, s + c)
def fromSqAbsRow (a t : ℕ) : ℕ × ℕ × ℕ := let c := natMin a t; (a - c, t - c, c)
def toSquareAbsorber2D {R : Type*} [CommRing R] (u r s c : R) : R × R × R := (u, r * c, s * c)
def toSquareAbsorberGaussQ1 (u r s c : GaussInt) : GaussInt × GaussInt × GaussInt :=
  (u * gaussPrimaryUnit (r * c) * gaussPrimaryUnit (s * c) ^ 2, gaussPrimaryPart (r * c), gaussPrimaryPart (s * c))
def toSquareAbsorberEisenS6 (u r s c : EisenInt) : EisenInt × EisenInt × EisenInt :=
  (u * eisenPrimaryUnit (r * c) * eisenPrimaryUnit (s * c) ^ 2, eisenPrimaryPart (r * c), eisenPrimaryPart (s * c))

theorem reversible_squareAbsorber2D_bijection :
    (∀ a t : ℕ, toSqAbsRow (fromSqAbsRow a t).1 (fromSqAbsRow a t).2.1 (fromSqAbsRow a t).2.2 = (a, t)) ∧
    (∀ r s c : ℕ, r * c = 0 → r * s = 0 → fromSqAbsRow (toSqAbsRow r s c).1 (toSqAbsRow r s c).2 = (r, s, c)) ∧
    (∀ e : ℕ, fromSqAbsRow (linExp e + cbExp e) (sqExp e + cbExp e) = (linExp e, sqExp e, cbExp e)) ∧
    (∀ {R : Type*} [CommRing R] (u r s c : R), let p := toSquareAbsorber2D u r s c; p.1 * (p.2.1 * p.2.2 ^ 2) = u * (r * s ^ 2 * c ^ 3)) ∧
    (∀ u r s c : GaussInt, r * c ≠ 0 → s * c ≠ 0 → let p := toSquareAbsorberGaussQ1 u r s c
      gaussInPrimaryQ1 p.2.1 ∧ gaussInPrimaryQ1 p.2.2 ∧ p.1 * (p.2.1 * p.2.2 ^ 2) = u * (r * s ^ 2 * c ^ 3)) ∧
    (∀ u r s c : EisenInt, r * c ≠ 0 → s * c ≠ 0 → let p := toSquareAbsorberEisenS6 u r s c
      eisenInPrimaryS6 p.2.1 ∧ eisenInPrimaryS6 p.2.2 ∧ p.1 * (p.2.1 * p.2.2 ^ 2) = u * (r * s ^ 2 * c ^ 3)) := by
  have hat : ∀ a t : ℕ, toSqAbsRow (fromSqAbsRow a t).1 (fromSqAbsRow a t).2.1 (fromSqAbsRow a t).2.2 = (a, t) := fun a t => by
    dsimp only [toSqAbsRow, fromSqAbsRow, natMin]; rcases le_or_gt a t with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero, Nat.sub_self, zero_add, Nat.sub_add_cancel h]
    · have hle := le_of_lt h; rw [Nat.sub_sub_self hle, Nat.sub_self, zero_add, Nat.sub_add_cancel hle]
  have hrsc : ∀ r s c : ℕ, r * c = 0 → r * s = 0 → fromSqAbsRow (toSqAbsRow r s c).1 (toSqAbsRow r s c).2 = (r, s, c) := by
    intro r s c hrc hrs; dsimp only [toSqAbsRow, fromSqAbsRow, natMin]; rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [zero_add, Nat.sub_eq_zero_of_le (Nat.le_add_left c s), Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel]
    · rcases mul_eq_zero.mp hrc with h0 | rfl; · exact absurd h0 (Nat.ne_of_gt hr)
      rcases mul_eq_zero.mp hrs with h0 | rfl; · exact absurd h0 (Nat.ne_of_gt hr)
      simp [add_zero]
  refine ⟨hat, hrsc, fun e => ?_, fun u r s c => by unfold toSquareAbsorber2D; ring, fun u r s c hrc hsc => ?_, fun u r s c hrc hsc => ?_⟩
  · have hex := local_primeEx_reconstruct_and_exclusivity e; exact hrsc _ _ _ hex.2.2.2.1 hex.2.2.2.2.1
  · have h1 := gaussPrimaryDecompose hrc; have h2 := gaussPrimaryDecompose hsc; dsimp only [toSquareAbsorberGaussQ1]
    exact ⟨h1.2.1, h2.2.1, by
      rw [show u * gaussPrimaryUnit (r * c) * gaussPrimaryUnit (s * c) ^ 2 * (gaussPrimaryPart (r * c) * gaussPrimaryPart (s * c) ^ 2) =
        u * (gaussPrimaryUnit (r * c) * gaussPrimaryPart (r * c)) * (gaussPrimaryUnit (s * c) * gaussPrimaryPart (s * c)) ^ 2 by ring, h1.2.2, h2.2.2]; ring⟩
  · have h1 := eisenPrimaryDecompose hrc; have h2 := eisenPrimaryDecompose hsc; dsimp only [toSquareAbsorberEisenS6]
    exact ⟨h1.2.1, h2.2.1, by
      rw [show u * eisenPrimaryUnit (r * c) * eisenPrimaryUnit (s * c) ^ 2 * (eisenPrimaryPart (r * c) * eisenPrimaryPart (s * c) ^ 2) =
        u * (eisenPrimaryUnit (r * c) * eisenPrimaryPart (r * c)) * (eisenPrimaryUnit (s * c) * eisenPrimaryPart (s * c)) ^ 2 by ring, h1.2.2, h2.2.2]; ring⟩

def kFree2D {R : Type*} [CommRing R] (k : ℕ) (fs : List (R × ℕ)) : R := (fs.map (fun pe => pe.1 ^ (pe.2 % k))).prod
def kRoot2D {R : Type*} [CommRing R] (k : ℕ) (fs : List (R × ℕ)) : R := (fs.map (fun pe => pe.1 ^ (pe.2 / k))).prod

theorem allKPowerAbsorber2D_factorization {R : Type*} [CommRing R] (k : ℕ) (u_k : R) (fs : List (R × ℕ)) :
    u_k * (kFree2D k fs * kRoot2D k fs ^ k) = u_k * listPrimePowProd2D fs ∧
    (k = 2 → kFree2D 2 fs = rehydrateASq2D (dehydrateRows2D fs) ∧ kRoot2D 2 fs = rehydrateTRoot2D (dehydrateRows2D fs)) := by
  have hprod : kFree2D k fs * kRoot2D k fs ^ k = listPrimePowProd2D fs := by
    induction fs with
    | nil => simp [kFree2D, kRoot2D, listPrimePowProd2D]
    | cons pe rest ih =>
      unfold kFree2D kRoot2D listPrimePowProd2D at ih ⊢; simp only [List.map_cons, List.prod_cons] at ih ⊢
      have hloc : pe.1 ^ (pe.2 % k) * (pe.1 ^ (pe.2 / k)) ^ k = pe.1 ^ pe.2 := by rw [← pow_mul, mul_comm (pe.2 / k) k, ← pow_add, Nat.mod_add_div pe.2 k]
      rw [show (pe.1 ^ (pe.2 % k) * (rest.map (fun x => x.1 ^ (x.2 % k))).prod) * (pe.1 ^ (pe.2 / k) * (rest.map (fun x => x.1 ^ (x.2 / k))).prod) ^ k =
        (pe.1 ^ (pe.2 % k) * (pe.1 ^ (pe.2 / k)) ^ k) * ((rest.map (fun x => x.1 ^ (x.2 % k))).prod * (rest.map (fun x => x.1 ^ (x.2 / k))).prod ^ k) by ring, hloc, ih]
  refine ⟨congrArg (u_k * ·) hprod, fun hk => ?_⟩; subst hk
  unfold kFree2D kRoot2D rehydrateASq2D rehydrateTRoot2D dehydrateRows2D; simp only [List.map_map, Function.comp_def]
  exact ⟨congrArg List.prod (List.map_congr_left fun pe _ => by rw [(local_primeEx_reconstruct_and_exclusivity pe.2).2.2.2.2.2]),
    congrArg List.prod (List.map_congr_left fun pe _ => by
      have hex := local_primeEx_reconstruct_and_exclusivity pe.2
      rw [show sqExp pe.2 + cbExp pe.2 = pe.2 / 2 by linarith [hex.1, hex.2.2.2.2.2, Nat.div_add_mod pe.2 2]])⟩

def gaussPowClock (π : GaussInt) (e : ℕ) : ColumnLatticeClock := ofGaussFPSKClock (mkFPSKRowClock (π ^ e))
def eisenPowClock (π : EisenInt) (e : ℕ) : ColumnLatticeClock := mkEisenColumnLatticeClock (π ^ e)
private lemma int_toNat_pow {a : ℤ} (ha : 0 ≤ a) : ∀ e : ℕ, (a ^ e).toNat = a.toNat ^ e
  | 0 => by simp
  | e + 1 => by rw [pow_succ, Int.toNat_mul (pow_nonneg ha e) ha, int_toNat_pow ha e, pow_succ]
private lemma ring_normSq_pow {R : Type*} [CommRing R] (ns : R → ℤ) (h1 : ns 1 = 1) (hm : ∀ a b, ns (a * b) = ns a * ns b)
    (π : R) : ∀ e : ℕ, ns (π ^ e) = ns π ^ e
  | 0 => by simpa using h1
  | e + 1 => by rw [pow_succ, hm, ring_normSq_pow ns h1 hm π e, pow_succ]

private lemma clock_phase_alignment_helper {clk_e clk_prev : ColumnLatticeClock}
    (hr_e : 0 < clk_e.row_step) (hp_e : 0 < clk_e.period) (hr_p : 0 < clk_prev.row_step) (hp_p : 0 < clk_prev.period)
    (hstep : ∀ x y : ℤ, columnLatticePulse clk_e x y = 1 → columnLatticePulse clk_prev x y = 1) :
    (∀ x y : ℤ, columnLatticePulse clk_e x y = 1 → columnLatticePulse clk_prev x y = 1) ∧
    (∀ x y : ℤ, columnLatticeRowScan clk_e x y → columnLatticeRowScan clk_prev x y) ∧
    clk_prev.row_step ∣ clk_e.row_step ∧ clk_prev.period ∣ clk_e.period ∧
    (clk_prev.period : ℤ) ∣ (clk_e.advance : ℤ) - (clk_prev.advance : ℤ) * ((clk_e.row_step : ℤ) / (clk_prev.row_step : ℤ)) := by
  have hscan : ∀ x y : ℤ, columnLatticeRowScan clk_e x y → columnLatticeRowScan clk_prev x y := fun x y hs =>
    (columnLatticePulse_eq_one_iff hr_p hp_p x y).mp (hstep x y ((columnLatticePulse_eq_one_iff hr_e hp_e x y).mpr hs))
  have hper_prev := (hscan (clk_e.period : ℤ) 0 ⟨dvd_zero _, by simp⟩).2
  rw [Int.zero_ediv, mul_zero, sub_zero] at hper_prev
  have hadv_prev := hscan (clk_e.advance : ℤ) (clk_e.row_step : ℤ)
    ⟨dvd_refl _, by rw [Int.ediv_self (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hr_e)), mul_one, sub_self]; exact dvd_zero _⟩
  exact ⟨hstep, hscan, Int.ofNat_dvd.mp hadv_prev.1, Int.ofNat_dvd.mp hper_prev, hadv_prev.2⟩

theorem gaussPowClock_timing_offset {π : GaussInt} (hπ : π ≠ 0) (e : ℕ) :
    let clk_e := gaussPowClock π e
    0 < clk_e.row_step ∧ 0 < clk_e.period ∧ clk_e.advance < clk_e.period ∧
    clk_e.period * clk_e.row_step = (gaussNormSq π).toNat ^ e ∧
    (1 ≤ e → let clk_prev := gaussPowClock π (e - 1)
      (∀ x y : ℤ, columnLatticePulse clk_e x y = 1 → columnLatticePulse clk_prev x y = 1) ∧
      (∀ x y : ℤ, columnLatticeRowScan clk_e x y → columnLatticeRowScan clk_prev x y) ∧
      clk_prev.row_step ∣ clk_e.row_step ∧ clk_prev.period ∣ clk_e.period ∧
      (clk_prev.period : ℤ) ∣ (clk_e.advance : ℤ) - (clk_prev.advance : ℤ) * ((clk_e.row_step : ℤ) / (clk_prev.row_step : ℤ))) := by
  have hs_e := ofGaussFPSKClock_spec (pow_ne_zero e hπ) 0 0; dsimp only at hs_e ⊢
  refine ⟨hs_e.1, hs_e.2.1, hs_e.2.2.1, ?_, fun he => ?_⟩
  · rw [show (gaussPowClock π e).period * (gaussPowClock π e).row_step = (gaussNormSq (π ^ e)).toNat from hs_e.2.2.2.1,
      ring_normSq_pow gaussNormSq (by simp [gaussNormSq]) gaussNormSq_mul π e, int_toNat_pow (gaussNormSq_nonneg π) e]
  · have hs_p := ofGaussFPSKClock_spec (pow_ne_zero (e - 1) hπ) 0 0; dsimp only at hs_p
    refine clock_phase_alignment_helper hs_e.1 hs_e.2.1 hs_p.1 hs_p.2.1 fun x y hp =>
      (ofGaussFPSKClock_spec (pow_ne_zero (e - 1) hπ) x y).2.2.2.2.2.mpr ((bPulseGauss_eq_one_iff_dvd (pow_ne_zero (e - 1) hπ)).mpr
        (dvd_trans ⟨π, by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]⟩
          ((bPulseGauss_eq_one_iff_dvd (pow_ne_zero e hπ)).mp ((ofGaussFPSKClock_spec (pow_ne_zero e hπ) x y).2.2.2.2.2.mp hp))))

theorem eisenPowClock_timing_offset {π : EisenInt} (hπ : π ≠ 0) (e : ℕ) :
    let clk_e := eisenPowClock π e
    0 < clk_e.row_step ∧ 0 < clk_e.period ∧ clk_e.advance < clk_e.period ∧
    clk_e.period * clk_e.row_step = (eisenNormSq π).toNat ^ e ∧
    (1 ≤ e → let clk_prev := eisenPowClock π (e - 1)
      (∀ x y : ℤ, columnLatticePulse clk_e x y = 1 → columnLatticePulse clk_prev x y = 1) ∧
      (∀ x y : ℤ, columnLatticeRowScan clk_e x y → columnLatticeRowScan clk_prev x y) ∧
      clk_prev.row_step ∣ clk_e.row_step ∧ clk_prev.period ∣ clk_e.period ∧
      (clk_prev.period : ℤ) ∣ (clk_e.advance : ℤ) - (clk_prev.advance : ℤ) * ((clk_e.row_step : ℤ) / (clk_prev.row_step : ℤ))) := by
  have hs_e := mkEisenColumnLatticeClock_spec (pow_ne_zero e hπ) 0 0; dsimp only at hs_e ⊢
  refine ⟨hs_e.1, hs_e.2.1, hs_e.2.2.1, ?_, fun he => ?_⟩
  · rw [show (eisenPowClock π e).period * (eisenPowClock π e).row_step = (eisenNormSq (π ^ e)).toNat from hs_e.2.2.2.1,
      ring_normSq_pow eisenNormSq (by simp [eisenNormSq]) eisenNormSq_mul π e, int_toNat_pow (eisenNormSq_nonneg π) e]
  · have hs_p := mkEisenColumnLatticeClock_spec (pow_ne_zero (e - 1) hπ) 0 0; dsimp only at hs_p
    refine clock_phase_alignment_helper hs_e.1 hs_e.2.1 hs_p.1 hs_p.2.1 fun x y hp =>
      (mkEisenColumnLatticeClock_spec (pow_ne_zero (e - 1) hπ) x y).2.2.2.2.2.mpr ((bPulseEisen_eq_one_iff_dvd (pow_ne_zero (e - 1) hπ)).mpr
        (dvd_trans ⟨π, by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]⟩
          ((bPulseEisen_eq_one_iff_dvd (pow_ne_zero e hπ)).mp ((mkEisenColumnLatticeClock_spec (pow_ne_zero e hπ) x y).2.2.2.2.2.mp hp))))

private lemma gaussRatOfInt_pow (z : GaussInt) : ∀ k : ℕ, gaussRatOfInt (z ^ k) = gaussRatOfInt z ^ k
  | 0 => rfl | k + 1 => by rw [pow_succ, gaussRatOfInt_mul, gaussRatOfInt_pow z k, pow_succ]
private lemma eisenRatOfInt_pow (z : EisenInt) : ∀ k : ℕ, eisenRatOfInt (z ^ k) = eisenRatOfInt z ^ k
  | 0 => rfl | k + 1 => by rw [pow_succ, eisenRatOfInt_mul, eisenRatOfInt_pow z k, pow_succ]

theorem timing_angular_rotor_and_hecke_phase_offsets :
    (∀ a b : ℕ, omegaQuarterTurnRotor (a + b) = omegaQuarterTurnRotor a * omegaQuarterTurnRotor b) ∧
    (∀ (m k : ℕ) (u A_sq T : GaussInt), gaussNormSq u = 1 →
      gaussAngularRecipInt m (u * A_sq) = gaussAngularRecipInt m A_sq ∧
      gaussAngularRecipInt m (u * A_sq * T ^ k) = gaussAngularRecipInt m A_sq * (gaussAngularRecipInt m T) ^ k) ∧
    (∀ (m k : ℕ) (u A_sq T : EisenInt), eisenNormSq u = 1 →
      eisenAngularRecipInt m (u * A_sq) = eisenAngularRecipInt m A_sq ∧
      eisenAngularRecipInt m (u * A_sq * T ^ k) = eisenAngularRecipInt m A_sq * (eisenAngularRecipInt m T) ^ k) ∧
    (∀ (k : ℕ) (u : GaussInt) (A_sq T : GaussRat), gaussNormSq u = 1 →
      gaussAngularRecip k (gaussRatOfInt u * A_sq * T ^ k) = gaussAngularRecip k A_sq * (gaussAngularRecip k T) ^ k) ∧
    (∀ (k : ℕ) (u : EisenInt) (A_sq T : EisenRat), eisenNormSq u = 1 →
      eisenAngularRecip k (eisenRatOfInt u * A_sq * T ^ k) = eisenAngularRecip k A_sq * (eisenAngularRecip k T) ^ k) := by
  have hgp : ∀ (m k : ℕ) (A : GaussRat), gaussAngularRecip m (A ^ k) = (gaussAngularRecip m A) ^ k := fun m k A => by
    induction k with
    | zero => unfold gaussAngularRecip; ext <;> simp [gaussRatNormSq, gaussRatScaleQ]
    | succ j ih => rw [pow_succ, (gaussAngularRecip_normSq_and_unit_invariant m).2.2.1, ih, pow_succ]
  have hep : ∀ (m k : ℕ) (A : EisenRat), eisenAngularRecip m (A ^ k) = (eisenAngularRecip m A) ^ k := fun m k A => by
    induction k with
    | zero => unfold eisenAngularRecip; ext <;> simp [eisenRatNormSq, eisenRatScaleQ]
    | succ j ih => rw [pow_succ, (eisenAngularRecip_normSq_and_unit_invariant m).2.2.1, ih, pow_succ]
  refine ⟨omegaQuarterTurnRotor_add, fun m k u A_sq T hu => ?_, fun m k u A_sq T hu => ?_, fun k u A_sq T hu => ?_, fun k u A_sq T hu => ?_⟩
  · have hg := gaussAngularRecip_normSq_and_unit_invariant m
    exact ⟨by unfold gaussAngularRecipInt; rw [gaussRatOfInt_mul]; exact (hg.2.2.2 u hu).2 _,
      by unfold gaussAngularRecipInt; rw [gaussRatOfInt_mul, gaussRatOfInt_mul, gaussRatOfInt_pow, hg.2.2.1, (hg.2.2.2 u hu).2 _, hgp m k]⟩
  · have he := eisenAngularRecip_normSq_and_unit_invariant m
    exact ⟨by unfold eisenAngularRecipInt; rw [eisenRatOfInt_mul]; exact (he.2.2.2 u hu).2 _,
      by unfold eisenAngularRecipInt; rw [eisenRatOfInt_mul, eisenRatOfInt_mul, eisenRatOfInt_pow, he.2.2.1, (he.2.2.2 u hu).2 _, hep m k]⟩
  · have hg := gaussAngularRecip_normSq_and_unit_invariant k; rw [hg.2.2.1, (hg.2.2.2 u hu).2 _, hgp k k]
  · have he := eisenAngularRecip_normSq_and_unit_invariant k; rw [he.2.2.1, (he.2.2.2 u hu).2 _, hep k k]

-- SECTION 3: 2D `ComplexExactFlicker`, WALSH-HADAMARD & `π`-SMOOTH RECURRENCES
def depthPulse2D (clk : ColumnLatticeClock) (x y : ℤ) : ℤ := columnLatticePulse clk x y
def bandpass2D (N_π : ℤ) (clk_e clk_prev : ColumnLatticeClock) (x y : ℤ) : ℤ := N_π * depthPulse2D clk_e x y - depthPulse2D clk_prev x y

theorem depthPulse2D_eq_zero_or_one {clk : ColumnLatticeClock} (hr : 0 < clk.row_step) (hp : 0 < clk.period) (x y : ℤ) :
    depthPulse2D clk x y = 0 ∨ depthPulse2D clk x y = 1 := columnLatticePulse_eq_zero_or_one hr hp x y

private lemma bandpass2D_three_state_aux {R : Type*} [CommRing R] {π α : R} {e : ℕ} (he : 1 ≤ e) (N_π : ℤ)
    {clk_e clk_prev : ColumnLatticeClock} {x y : ℤ} (hr_e : 0 < clk_e.row_step) (hp_e : 0 < clk_e.period)
    (hr_p : 0 < clk_prev.row_step) (hp_p : 0 < clk_prev.period)
    (he_iff : depthPulse2D clk_e x y = 1 ↔ π ^ e ∣ α) (hp_iff : depthPulse2D clk_prev x y = 1 ↔ π ^ (e - 1) ∣ α) :
    (π ^ e ∣ α → bandpass2D N_π clk_e clk_prev x y = N_π - 1) ∧
    (π ^ (e - 1) ∣ α → ¬ (π ^ e ∣ α) → bandpass2D N_π clk_e clk_prev x y = -1) ∧
    (¬ (π ^ (e - 1) ∣ α) → bandpass2D N_π clk_e clk_prev x y = 0) := by
  have he01 := depthPulse2D_eq_zero_or_one hr_e hp_e x y; have hp01 := depthPulse2D_eq_zero_or_one hr_p hp_p x y
  have hstep : π ^ e ∣ α → π ^ (e - 1) ∣ α := dvd_trans ⟨π, by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]⟩
  refine ⟨fun hd => by unfold bandpass2D; rw [he_iff.mpr hd, hp_iff.mpr (hstep hd)]; ring,
    fun hdp hnde => by unfold bandpass2D; rw [he01.resolve_right fun h => hnde (he_iff.mp h), hp_iff.mpr hdp]; ring,
    fun hndp => by unfold bandpass2D; rw [he01.resolve_right fun h => hndp (hstep (he_iff.mp h)), hp01.resolve_right fun h => hndp (hp_iff.mp h)]; ring⟩

theorem bandpass2D_three_state_gauss {π : GaussInt} (hπ : π ≠ 0) {e : ℕ} (he : 1 ≤ e) (x y : ℤ) :
    let bp := bandpass2D (gaussNormSq π) (gaussPowClock π e) (gaussPowClock π (e - 1)) x y
    (π ^ e ∣ ⟨x, y⟩ → bp = gaussNormSq π - 1) ∧ (π ^ (e - 1) ∣ ⟨x, y⟩ → ¬ (π ^ e ∣ ⟨x, y⟩) → bp = -1) ∧
    (¬ (π ^ (e - 1) ∣ ⟨x, y⟩) → bp = 0) :=
  let hs_e := ofGaussFPSKClock_spec (pow_ne_zero e hπ) x y; let hs_p := ofGaussFPSKClock_spec (pow_ne_zero (e - 1) hπ) x y
  bandpass2D_three_state_aux he (gaussNormSq π) hs_e.1 hs_e.2.1 hs_p.1 hs_p.2.1
    (hs_e.2.2.2.2.2.trans (bPulseGauss_eq_one_iff_dvd (pow_ne_zero e hπ)))
    (hs_p.2.2.2.2.2.trans (bPulseGauss_eq_one_iff_dvd (pow_ne_zero (e - 1) hπ)))

theorem bandpass2D_three_state_eisen {π : EisenInt} (hπ : π ≠ 0) {e : ℕ} (he : 1 ≤ e) (x y : ℤ) :
    let bp := bandpass2D (eisenNormSq π) (eisenPowClock π e) (eisenPowClock π (e - 1)) x y
    (π ^ e ∣ ⟨x, y⟩ → bp = eisenNormSq π - 1) ∧ (π ^ (e - 1) ∣ ⟨x, y⟩ → ¬ (π ^ e ∣ ⟨x, y⟩) → bp = -1) ∧
    (¬ (π ^ (e - 1) ∣ ⟨x, y⟩) → bp = 0) :=
  let hs_e := mkEisenColumnLatticeClock_spec (pow_ne_zero e hπ) x y; let hs_p := mkEisenColumnLatticeClock_spec (pow_ne_zero (e - 1) hπ) x y
  bandpass2D_three_state_aux he (eisenNormSq π) hs_e.1 hs_e.2.1 hs_p.1 hs_p.2.1
    (hs_e.2.2.2.2.2.trans (bPulseEisen_eq_one_iff_dvd (pow_ne_zero e hπ)))
    (hs_p.2.2.2.2.2.trans (bPulseEisen_eq_one_iff_dvd (pow_ne_zero (e - 1) hπ)))

theorem depthPulse2D_bandpass_row_zero_dc {clk : ColumnLatticeClock} (hr : clk.row_step = 1) (hp : 0 < clk.period) (y : ℤ) :
    (∑ x ∈ Finset.range clk.period, depthPulse2D clk (x : ℤ) y) = 1 ∧
    (∑ x ∈ Finset.range clk.period, ((clk.period : ℤ) * depthPulse2D clk (x : ℤ) y - 1)) = 0 := by
  set P : ℤ := (clk.period : ℤ); have hP : 0 < P := Int.natCast_pos.mpr hp
  set k : ℤ := (clk.advance : ℤ) * y; set r₀ : ℤ := k % P
  have hr0_nn : 0 ≤ r₀ := Int.emod_nonneg k (ne_of_gt hP); have hr0_lt : r₀ < P := Int.emod_lt_of_pos k hP
  set x₀ : ℕ := r₀.toNat; have hx₀_cast : (x₀ : ℤ) = r₀ := Int.toNat_of_nonneg hr0_nn
  have hx₀_lt : x₀ < clk.period := Int.ofNat_lt.mp (hx₀_cast.symm ▸ hr0_lt)
  have hpulse_ite : ∀ x ∈ Finset.range clk.period, depthPulse2D clk (x : ℤ) y = if x = x₀ then 1 else 0 := fun x hx => by
    have hx_lt := Finset.mem_range.mp hx
    have h1_iff : depthPulse2D clk (x : ℤ) y = 1 ↔ P ∣ (x : ℤ) - k := by
      unfold depthPulse2D; rw [columnLatticePulse_eq_one_iff (by rw [hr]; exact one_pos) hp (x : ℤ) y]
      unfold columnLatticeRowScan; rw [hr, Nat.cast_one, Int.ediv_one]; exact ⟨fun h => h.2, fun h => ⟨one_dvd y, h⟩⟩
    have hdvd_iff : P ∣ (x : ℤ) - k ↔ x = x₀ := by
      have hdm := Int.mul_ediv_add_emod k P
      refine ⟨fun ⟨m, hm⟩ => ?_, fun h => ⟨-(k / P), by rw [h, hx₀_cast]; linarith⟩⟩
      have hdiff : (x : ℤ) - (x₀ : ℤ) = P * (m + (k / P)) := by rw [hx₀_cast]; linarith
      have hmc : m + (k / P) = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : m + (k / P) ≤ -1 := by linarith
          have : (x : ℤ) - (x₀ : ℤ) ≤ -P := by nlinarith
          linarith [Int.natCast_nonneg x, show (x₀ : ℤ) < P from hx₀_cast.symm ▸ hr0_lt]
        · have : 1 ≤ m + (k / P) := by linarith
          have : P ≤ (x : ℤ) - (x₀ : ℤ) := by nlinarith
          linarith [Int.natCast_nonneg x₀, show (x : ℤ) < P from Int.ofNat_lt.mpr hx_lt]
      rw [hmc, mul_zero] at hdiff; exact Int.ofNat_inj.mp (sub_eq_zero.mp hdiff)
    have h01 := depthPulse2D_eq_zero_or_one (by rw [hr]; exact one_pos) hp (x : ℤ) y
    by_cases heq : x = x₀
    · rw [ite_eq_left heq, h1_iff.mpr (hdvd_iff.mpr heq)]
    · rw [ite_eq_right heq]; exact h01.resolve_right fun h1 => heq (hdvd_iff.mp (h1_iff.mp h1))
  have hsum1 : (∑ x ∈ Finset.range clk.period, depthPulse2D clk (x : ℤ) y) = 1 := by
    rw [Finset.sum_congr rfl hpulse_ite, Finset.sum_ite_eq']
    simp only [Finset.mem_range.mpr hx₀_lt, ↓reduceIte]
  exact ⟨hsum1, by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring⟩

def bigOmega2D {R : Type*} (rows : List (CanonicalSourceRow2D R)) : ℕ := (rows.map CanonicalSourceRow2D.exp).sum
def indexedRSC2DOf {R : Type*} (rows : List (CanonicalSourceRow2D R)) : IndexedRSC5Tuple :=
  let k := (rows.map CanonicalSourceRow2D.linA).sum; let j := (rows.map (fun r => natMin 1 r.sqB)).sum
  let ell := (rows.map CanonicalSourceRow2D.cbC).sum; let s := (rows.map (fun r => natMin 1 r.sqB * r.cbC)).sum
  { k := k, j := j, j0 := j - s, ell := ell, c0 := ell - s, s := s, B := (rows.map CanonicalSourceRow2D.sqB).sum }
def pseudoRankModelA2D {R : Type*} (rows : List (CanonicalSourceRow2D R)) : ℕ := (rows.map (fun r => (r.exp + 1) / 2)).sum
def pseudoRankModelB2D {R : Type*} (rows : List (CanonicalSourceRow2D R)) : ℕ := pseudoRankModelB (indexedRSC2DOf rows)

private lemma local_ceil_half_eq_2d (e : ℕ) : linExp e + sqExp e + 2 * cbExp e = (e + 1) / 2 := by
  have hdm := Nat.div_add_mod e 2; have hlt : e % 2 < 2 := Nat.mod_lt e (by norm_num)
  unfold linExp sqExp cbExp natMin; rcases eq_or_lt_of_le (Nat.zero_le (e % 2)) with h0 | hpos
  · rw [← h0]; simp only [Nat.zero_sub, Nat.sub_zero, mul_zero, zero_add, add_zero]
    rw [show e + 1 = 1 + (e / 2) * 2 by linarith, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]; norm_num
  · rw [le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt hpos)]
    rcases eq_or_lt_of_le (Nat.zero_le (e / 2)) with hq0 | hq_pos
    · rw [← hq0, show e = 1 by linarith]
    · have hq1 : 1 ≤ e / 2 := Nat.succ_le_of_lt hq_pos
      rw [Nat.sub_eq_zero_of_le hq1, Nat.sub_zero, Nat.sub_self, zero_add,
        show e / 2 - 1 + 2 * 1 = e / 2 + 1 by linarith [Nat.sub_add_cancel hq1],
        show e + 1 = (e / 2 + 1) * 2 by linarith, Nat.mul_div_left _ (by norm_num : 0 < 2)]

theorem indexedRSC2D_conservation_and_ranks {R : Type*} (fs : List (R × ℕ)) :
    let rows := dehydrateRows2D fs; let I := indexedRSC2DOf rows
    I.k + 2 * I.B + 3 * I.ell = bigOmega2D rows ∧ I.s ≤ I.j ∧ I.s ≤ I.ell ∧ (I.j = 0 ↔ I.B = 0) ∧
    pseudoRankModelA I = pseudoRankModelA2D rows ∧ pseudoRankModelB I = pseudoRankModelB2D rows := by
  dsimp only; induction fs with
  | nil => simp [dehydrateRows2D, indexedRSC2DOf, bigOmega2D, pseudoRankModelA, pseudoRankModelA2D, pseudoRankModelB, pseudoRankModelB2D]
  | cons pe rest ih =>
    have hex := local_primeEx_reconstruct_and_exclusivity pe.2; have hceil := local_ceil_half_eq_2d pe.2
    have hmin_le : natMin 1 (sqExp pe.2) ≤ 1 := by
      unfold natMin; rcases le_or_gt 1 (sqExp pe.2) with h | h; · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero]
      · exact Nat.sub_le 1 _
    have hmin_zero : natMin 1 (sqExp pe.2) = 0 ↔ sqExp pe.2 = 0 := by
      unfold natMin; cases sqExp pe.2 with
      | zero => simp
      | succ k => rw [Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.zero_le k)), Nat.sub_zero]; simp
    unfold dehydrateRows2D indexedRSC2DOf bigOmega2D pseudoRankModelA pseudoRankModelA2D pseudoRankModelB2D at ih ⊢
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    refine ⟨by linarith [ih.1, hex.1], Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hex.2.2.1) (mul_one _).le) ih.2.1,
      Nat.add_le_add (le_trans (Nat.mul_le_mul_right _ hmin_le) (one_mul _).le) ih.2.2.1, ?_, by linarith [ih.2.2.2.2.1, hceil], rfl⟩
    exact ⟨fun h0 => by have ha := Nat.add_eq_zero_iff.mp h0; rw [hmin_zero.mp ha.1, ih.2.2.2.1.mp ha.2],
      fun h0 => by have ha := Nat.add_eq_zero_iff.mp h0; rw [hmin_zero.mpr ha.1, ih.2.2.2.1.mpr ha.2]⟩

def isGroup1PSSQ_2D (I : IndexedRSC5Tuple) : Prop := presenceCoarse9Of I = .PS_SQ
def isGroup2EvenPB_2D (I : IndexedRSC5Tuple) : Prop := presenceCoarse9Of I = .PS_PB ∧ (I.k + 2 * I.B + 3 * I.ell) % 2 = 0
def isGroup2MixedEven_2D (I : IndexedRSC5Tuple) : Prop := 1 ≤ I.B + I.ell ∧ 1 ≤ I.k + I.ell ∧ (I.k + 2 * I.B + 3 * I.ell) % 2 = 0
def isGroup2AllEvenOmega_2D (I : IndexedRSC5Tuple) : Prop := ¬ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 0) ∧ (I.k + 2 * I.B + 3 * I.ell) % 2 = 0

instance : DecidablePred isGroup1PSSQ_2D := fun I => inferInstanceAs (Decidable (presenceCoarse9Of I = .PS_SQ))
instance : DecidablePred isGroup2EvenPB_2D := fun I => inferInstanceAs (Decidable (presenceCoarse9Of I = .PS_PB ∧ (I.k + 2 * I.B + 3 * I.ell) % 2 = 0))
instance : DecidablePred isGroup2MixedEven_2D := fun I => inferInstanceAs (Decidable (1 ≤ I.B + I.ell ∧ 1 ≤ I.k + I.ell ∧ (I.k + 2 * I.B + 3 * I.ell) % 2 = 0))
instance : DecidablePred isGroup2AllEvenOmega_2D := fun I => inferInstanceAs (Decidable (¬ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 0) ∧ (I.k + 2 * I.B + 3 * I.ell) % 2 = 0))

def liouvilleParity2D (I : IndexedRSC5Tuple) : ℤ := (-1 : ℤ) ^ (I.k + 2 * I.B + 3 * I.ell)
def pseudoModelBParity2D (I : IndexedRSC5Tuple) : ℤ := (-1 : ℤ) ^ (pseudoRankModelB I)
noncomputable def flicker5MarkerPoly2D (I : IndexedRSC5Tuple) : MvPolynomial (Fin 5) ℤ :=
  (MvPolynomial.X 0) ^ I.k * (MvPolynomial.X 1) ^ I.j0 * (MvPolynomial.X 2) ^ I.ell * (MvPolynomial.X 3) ^ I.s * (MvPolynomial.X 4) ^ I.B

private lemma zero_pow_ite_int (m : ℕ) : (0 : ℤ) ^ m = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ k => simp [pow_succ]
private lemma presenceCoarse9Of_eq_PSPB_implies {I : IndexedRSC5Tuple} (h : presenceCoarse9Of I = .PS_PB) : I.j = 0 ∧ I.ell = 0 := by
  unfold presenceCoarse9Of at h
  by_cases ha : (I.k == 0 && I.j == 0 && I.ell == 0) = true; · simp [ha] at h
  · by_cases hb : (I.j == 0 && I.ell == 0) = true; · simpa [Bool.and_eq_true, beq_iff_eq] using hb
    · exfalso; simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at h; split_ifs at h

theorem flicker2D_walshHadamard_and_evenOmega_partition (I : IndexedRSC5Tuple)
    (hs_l : I.s ≤ I.ell) (hj0 : I.j0 = I.j - I.s) (hjB : I.j = 0 ↔ I.B = 0) (hne0 : ¬ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 0)) :
    let Φ := flicker5MarkerPoly2D I
    MvPolynomial.eval evOmegaParity Φ = liouvilleParity2D I ∧
    MvPolynomial.eval evPureSquareSpine Φ = (if isGroup1PSSQ_2D I then 1 else 0) ∧
    MvPolynomial.eval evSquarefreeSpine Φ = (if I.B + I.ell = 0 then 1 else 0) ∧
    MvPolynomial.eval evMobiusSpine Φ = (if I.B + I.ell = 0 then liouvilleParity2D I else 0) ∧
    liouvilleParity2D I * pseudoModelBParity2D I = (if I.B + I.ell = 0 then 1 else -1) ∧
    ((if isGroup2AllEvenOmega_2D I then (1 : ℤ) else 0) =
      (if isGroup1PSSQ_2D I then 1 else 0) + (if isGroup2EvenPB_2D I then 1 else 0) + (if isGroup2MixedEven_2D I then 1 else 0)) := by
  intro Φ
  have hLiou : (-1 : ℤ) ^ (I.k + I.ell) = liouvilleParity2D I := by
    unfold liouvilleParity2D
    rw [show I.k + 2 * I.B + 3 * I.ell = (I.k + I.ell) + 2 * (I.B + I.ell) by ring,
      pow_add (-1 : ℤ) (I.k + I.ell), pow_mul (-1 : ℤ) 2, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  have hsqf_iff : (I.j0 = 0 ∧ I.ell = 0) ↔ I.B + I.ell = 0 := ⟨fun ⟨hj0', hl0⟩ => by
    have hsl0 : I.s = 0 := Nat.eq_zero_of_le_zero (by rw [← hl0]; exact hs_l)
    rw [hj0, hsl0, Nat.sub_zero] at hj0'; rw [hjB.mp hj0', hl0], fun hBl =>
    have hB := (Nat.add_eq_zero_iff.mp hBl).1; have hl0 := (Nat.add_eq_zero_iff.mp hBl).2
    have hsl0 : I.s = 0 := Nat.eq_zero_of_le_zero (by rw [← hl0]; exact hs_l)
    ⟨by rw [hj0, hjB.mpr hB, hsl0], hl0⟩⟩
  have hPSSQ_iff : isGroup1PSSQ_2D I ↔ (I.k = 0 ∧ I.ell = 0) := by
    unfold isGroup1PSSQ_2D presenceCoarse9Of; simp only [Bool.and_eq_true, beq_iff_eq]; constructor
    · intro h
      by_cases h1 : (I.k = 0 ∧ I.j = 0) ∧ I.ell = 0; · simp [h1] at h
      · by_cases h2 : I.j = 0 ∧ I.ell = 0
        · by_cases hk0 : I.k = 0; · exact False.elim (h1 ⟨⟨hk0, h2.1⟩, h2.2⟩)
          · simp only [hk0, h2.1, h2.2, and_self, false_and, ↓reduceIte] at h; split_ifs at h
        · by_cases h3 : I.k = 0 ∧ I.ell = 0; · exact h3
          · exfalso; simp only [h1, h2, h3, ↓reduceIte] at h; split_ifs at h
    · rintro ⟨hk0, hl0⟩; have hj_ne : I.j ≠ 0 := fun hj => hne0 ⟨hk0, hj, hl0⟩; simp [hk0, hl0, hj_ne]
  have hev_vals : evOmegaParity 0 = -1 ∧ evOmegaParity 1 = 1 ∧ evOmegaParity 2 = -1 ∧ evOmegaParity 3 = 1 ∧ evOmegaParity 4 = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hp_vals : evPureSquareSpine 0 = 0 ∧ evPureSquareSpine 1 = 1 ∧ evPureSquareSpine 2 = 0 ∧ evPureSquareSpine 3 = 1 ∧ evPureSquareSpine 4 = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hs_vals : evSquarefreeSpine 0 = 1 ∧ evSquarefreeSpine 1 = 0 ∧ evSquarefreeSpine 2 = 0 ∧ evSquarefreeSpine 3 = 1 ∧ evSquarefreeSpine 4 = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hm_vals : evMobiusSpine 0 = -1 ∧ evMobiusSpine 1 = 0 ∧ evMobiusSpine 2 = 0 ∧ evMobiusSpine 3 = 1 ∧ evMobiusSpine 4 = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Φ, flicker5MarkerPoly2D, map_mul, map_pow, MvPolynomial.eval_X, hev_vals, one_pow, mul_one, ← pow_add]; exact hLiou
  · simp only [Φ, flicker5MarkerPoly2D, map_mul, map_pow, MvPolynomial.eval_X, hp_vals, one_pow, mul_one, zero_pow_ite_int, hPSSQ_iff]
    by_cases hk0 : I.k = 0 <;> by_cases hl0 : I.ell = 0 <;> simp [hk0, hl0]
  · simp only [Φ, flicker5MarkerPoly2D, map_mul, map_pow, MvPolynomial.eval_X, hs_vals, one_pow, mul_one, zero_pow_ite_int, ← hsqf_iff]
    by_cases hj0' : I.j0 = 0 <;> by_cases hl0 : I.ell = 0 <;> simp [hj0', hl0]
  · simp only [Φ, flicker5MarkerPoly2D, map_mul, map_pow, MvPolynomial.eval_X, hm_vals, one_pow, mul_one, zero_pow_ite_int, ← hsqf_iff]
    by_cases hj0' : I.j0 = 0 <;> by_cases hl0 : I.ell = 0 <;> simp [hj0', hl0]
    rw [← hLiou, hl0, Nat.add_zero]
  · rw [← hLiou]; unfold pseudoModelBParity2D pseudoRankModelB; rw [← pow_add]; by_cases hBl : I.B + I.ell = 0
    · simp only [hBl, ↓reduceIte]; rw [show natMin 1 0 = 0 from rfl, show I.k + I.ell + (I.k + I.ell + 0) = 2 * (I.k + I.ell) by ring, pow_mul]; norm_num
    · simp only [hBl, ↓reduceIte]; have hmin : natMin 1 (I.B + I.ell) = 1 := by unfold natMin; rw [Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero hBl), Nat.sub_zero]
      rw [hmin, show I.k + I.ell + (I.k + I.ell + 1) = 2 * (I.k + I.ell) + 1 by ring, pow_add, pow_mul, pow_one]; norm_num
  · by_cases hev : (I.k + 2 * I.B + 3 * I.ell) % 2 = 0
    · have hAll : isGroup2AllEvenOmega_2D I := ⟨hne0, hev⟩
      by_cases hkl : I.k + I.ell = 0
      · have hG1 : isGroup1PSSQ_2D I := hPSSQ_iff.mpr ⟨(Nat.add_eq_zero_iff.mp hkl).1, (Nat.add_eq_zero_iff.mp hkl).2⟩
        have hnotPB : ¬ isGroup2EvenPB_2D I := fun hPB => by have h1 := hPB.1; rw [show presenceCoarse9Of I = .PS_SQ from hG1] at h1; exact PseudoSpecies9.noConfusion h1
        have hnotMix : ¬ isGroup2MixedEven_2D I := fun hm => by have hm2 := hm.2.1; rw [hkl] at hm2; exact Nat.not_succ_le_zero 0 hm2
        simp [hAll, hG1, hnotPB, hnotMix]
      · have hnotG1 : ¬ isGroup1PSSQ_2D I := fun hG1 => by have ⟨hk0, hl0⟩ := hPSSQ_iff.mp hG1; exact hkl (by rw [hk0, hl0])
        by_cases hBl : I.B + I.ell = 0
        · have hB0 := (Nat.add_eq_zero_iff.mp hBl).1; have hl0 := (Nat.add_eq_zero_iff.mp hBl).2
          have hk0 : I.k ≠ 0 := fun hk => hkl (by rw [hk, hl0])
          have hk1 : I.k ≠ 1 := fun hk => by rw [hk, hB0, hl0] at hev; norm_num at hev
          have hPB : isGroup2EvenPB_2D I := ⟨by unfold presenceCoarse9Of; simp [hk0, hk1, hjB.mpr hB0, hl0], hev⟩
          have hnotMix : ¬ isGroup2MixedEven_2D I := fun hm => by have hm1 := hm.1; rw [hBl] at hm1; exact Nat.not_succ_le_zero 0 hm1
          simp [hAll, hnotG1, hPB, hnotMix]
        · have hMix : isGroup2MixedEven_2D I := ⟨Nat.pos_of_ne_zero hBl, Nat.pos_of_ne_zero hkl, hev⟩
          have hnotPB : ¬ isGroup2EvenPB_2D I := fun hPB => by have hI := presenceCoarse9Of_eq_PSPB_implies hPB.1; exact hBl (by rw [hjB.mp hI.1, hI.2])
          simp [hAll, hnotG1, hnotPB, hMix]
    · have hnotG1 : ¬ isGroup1PSSQ_2D I := fun hG1 => by
        have ⟨hk0, hl0⟩ := hPSSQ_iff.mp hG1; rw [hk0, hl0, zero_add, mul_zero, add_zero, Nat.mul_mod_right] at hev; exact hev rfl
      simp [show ¬ isGroup2AllEvenOmega_2D I from fun h => hev h.2, hnotG1,
        show ¬ isGroup2EvenPB_2D I from fun h => hev h.2, show ¬ isGroup2MixedEven_2D I from fun h => hev h.2.2]

def smoothWindowSum2D {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] (w : α → ℚ) : ℚ := ∑ a ∈ S, if P a then w a else 0
def modelBRankWeight2D {α : Type*} (I_of : α → IndexedRSC5Tuple) (r : ℚ) (w : α → ℚ) (a : α) : ℚ :=
  (r ^ (if (I_of a).B + (I_of a).ell = 0 then 0 else 1)) * w a

theorem smoothWindowSum2D_modelB_neg_one_isolates_two_evenPB {α : Type*} (S : Finset α) (I_of : α → IndexedRSC5Tuple) (w : α → ℚ)
    (hvalid : ∀ a ∈ S, ((I_of a).j = 0 ↔ (I_of a).B = 0) ∧ ¬ ((I_of a).k = 0 ∧ (I_of a).j = 0 ∧ (I_of a).ell = 0)) :
    smoothWindowSum2D S (fun a => isGroup2AllEvenOmega_2D (I_of a)) (modelBRankWeight2D I_of (-1) w) +
    smoothWindowSum2D S (fun a => isGroup2AllEvenOmega_2D (I_of a)) w =
      2 * smoothWindowSum2D S (fun a => isGroup2EvenPB_2D (I_of a)) w := by
  unfold smoothWindowSum2D modelBRankWeight2D; rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_; obtain ⟨hjB, hne0⟩ := hvalid a ha
  have hPB_iff : (isGroup2AllEvenOmega_2D (I_of a) ∧ (I_of a).B + (I_of a).ell = 0) ↔ isGroup2EvenPB_2D (I_of a) := by
    refine ⟨fun ⟨⟨hne, hev⟩, hBl⟩ => ?_, fun ⟨hPS, hev⟩ => ?_⟩
    · have hB0 := (Nat.add_eq_zero_iff.mp hBl).1; have hl0 := (Nat.add_eq_zero_iff.mp hBl).2; have hj0 := hjB.mpr hB0
      have hk0 : (I_of a).k ≠ 0 := fun hk => hne ⟨hk, hj0, hl0⟩; have hk1 : (I_of a).k ≠ 1 := fun hk => by rw [hk, hB0, hl0] at hev; norm_num at hev
      exact ⟨by unfold presenceCoarse9Of; simp [hk0, hk1, hj0, hl0], hev⟩
    · have hI := presenceCoarse9Of_eq_PSPB_implies hPS; exact ⟨⟨hne0, hev⟩, by rw [hjB.mp hI.1, hI.2]⟩
  by_cases hAll : isGroup2AllEvenOmega_2D (I_of a)
  · by_cases hBl : (I_of a).B + (I_of a).ell = 0; · simp [hAll, hBl, hPB_iff.mp ⟨hAll, hBl⟩]; ring
    · simp only [hAll, hBl, show ¬ isGroup2EvenPB_2D (I_of a) from fun h => hBl (hPB_iff.mpr h).2, ↓reduceIte, pow_one]; ring
  · simp [hAll, show ¬ isGroup2EvenPB_2D (I_of a) from fun h => hAll (hPB_iff.mpr h).1]

noncomputable def evalOne2D {R : Type*} (Φ : Finsupp R ℤ) : ℤ := Φ.sum (fun _ c => c)
noncomputable def piSmoothTruncShift2D {R : Type*} [CommRing R] [DecidableEq R] (U : ℕ) (normFn : R → ℤ) (Φ : Finsupp R ℤ) (δ : R) : Finsupp R ℤ :=
  Φ.sum (fun α c => if normFn (δ * α) ≤ (U : ℤ) then Finsupp.single (δ * α) c else 0)
noncomputable def piSmoothStepSQA {R : Type*} [CommRing R] [DecidableEq R] (U : ℕ) (normFn : R → ℤ) (Φ_SQA : Finsupp R ℤ) (π : R) : Finsupp R ℤ :=
  Φ_SQA + (if normFn (π ^ 2) ≤ (U : ℤ) then Finsupp.single (π ^ 2) 1 else 0)
noncomputable def piSmoothStepP2 {R : Type*} [CommRing R] [DecidableEq R] (U : ℕ) (normFn : R → ℤ) (Φ_P2 Φ_PA : Finsupp R ℤ) (π : R) : Finsupp R ℤ :=
  Φ_P2 + piSmoothTruncShift2D U normFn Φ_PA π
noncomputable def piSmoothStepPSSQ {R : Type*} [CommRing R] [DecidableEq R] (U B_max : ℕ) (normFn : R → ℤ) (Φ_PSSQ : Finsupp R ℤ) (π : R) : Finsupp R ℤ :=
  Φ_PSSQ + ∑ b ∈ Finset.Icc 1 B_max, piSmoothTruncShift2D U normFn Φ_PSSQ (π ^ (2 * b))
noncomputable def piSmoothStepCoupledPB {R : Type*} [CommRing R] [DecidableEq R] (U : ℕ) (normFn : R → ℤ) (Φ_EvenPB Φ_OddPB : Finsupp R ℤ) (π : R) : Finsupp R ℤ × Finsupp R ℤ :=
  (Φ_EvenPB + piSmoothTruncShift2D U normFn Φ_OddPB π, Φ_OddPB + piSmoothTruncShift2D U normFn Φ_EvenPB π)
noncomputable def piSmoothStepCoupledAll {R : Type*} [CommRing R] [DecidableEq R] (U M_max : ℕ) (normFn : R → ℤ) (Φ_Even Φ_Odd : Finsupp R ℤ) (π : R) : Finsupp R ℤ × Finsupp R ℤ :=
  let SE := (Finset.Icc 1 M_max).filter (fun m => m % 2 = 0); let SO := (Finset.Icc 1 M_max).filter (fun m => m % 2 = 1)
  (Φ_Even + (∑ m ∈ SE, piSmoothTruncShift2D U normFn Φ_Even (π ^ m)) + (∑ m ∈ SO, piSmoothTruncShift2D U normFn Φ_Odd (π ^ m)),
   Φ_Odd + (∑ m ∈ SE, piSmoothTruncShift2D U normFn Φ_Odd (π ^ m)) + (∑ m ∈ SO, piSmoothTruncShift2D U normFn Φ_Even (π ^ m)))

private lemma evalOne2D_add {R : Type*} [DecidableEq R] (Φ Ψ : Finsupp R ℤ) : evalOne2D (Φ + Ψ) = evalOne2D Φ + evalOne2D Ψ :=
  Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl)
private lemma evalOne2D_sum {R ι : Type*} [DecidableEq R] [DecidableEq ι] (s : Finset ι) (f : ι → Finsupp R ℤ) :
    evalOne2D (∑ i ∈ s, f i) = ∑ i ∈ s, evalOne2D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [evalOne2D, Finsupp.sum_zero_index]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalOne2D_add, ih]
private lemma evalOne2D_shift {R : Type*} [CommRing R] [DecidableEq R] (U : ℕ) (normFn : R → ℤ) (Φ : Finsupp R ℤ) (δ : R) :
    evalOne2D (piSmoothTruncShift2D U normFn Φ δ) = ∑ α ∈ Φ.support, if normFn (δ * α) ≤ (U : ℤ) then Φ α else 0 := by
  unfold piSmoothTruncShift2D Finsupp.sum; rw [evalOne2D_sum]; refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only; by_cases h : normFn (δ * α) ≤ (U : ℤ)
  · simp only [h, ↓reduceIte]; exact Finsupp.sum_single_index rfl
  · simp only [h, ↓reduceIte]; exact Finsupp.sum_zero_index

theorem piSmoothStep_SQA_P2_PSSQ_evalOne {R : Type*} [CommRing R] [DecidableEq R]
    (U B_max : ℕ) (normFn : R → ℤ) (Φ_SQA Φ_P2 Φ_PA Φ_PSSQ : Finsupp R ℤ) (π : R) :
    evalOne2D (piSmoothStepSQA U normFn Φ_SQA π) = evalOne2D Φ_SQA + (if normFn (π ^ 2) ≤ (U : ℤ) then 1 else 0) ∧
    evalOne2D (piSmoothStepP2 U normFn Φ_P2 Φ_PA π) = evalOne2D Φ_P2 + ∑ α ∈ Φ_PA.support, (if normFn (π * α) ≤ (U : ℤ) then Φ_PA α else 0) ∧
    evalOne2D (piSmoothStepPSSQ U B_max normFn Φ_PSSQ π) = evalOne2D Φ_PSSQ + ∑ b ∈ Finset.Icc 1 B_max, ∑ α ∈ Φ_PSSQ.support, (if normFn (π ^ (2 * b) * α) ≤ (U : ℤ) then Φ_PSSQ α else 0) := by
  refine ⟨?_, by unfold piSmoothStepP2; rw [evalOne2D_add, evalOne2D_shift], by unfold piSmoothStepPSSQ; rw [evalOne2D_add, evalOne2D_sum]; exact congrArg (evalOne2D Φ_PSSQ + ·) (Finset.sum_congr rfl fun b _ => evalOne2D_shift U normFn Φ_PSSQ (π ^ (2 * b)))⟩
  unfold piSmoothStepSQA; rw [evalOne2D_add]; by_cases h : normFn (π ^ 2) ≤ (U : ℤ)
  · simp only [h, ↓reduceIte]; exact congrArg (evalOne2D Φ_SQA + ·) (Finsupp.sum_single_index rfl)
  · simp only [h, ↓reduceIte]; exact congrArg (evalOne2D Φ_SQA + ·) Finsupp.sum_zero_index

theorem piSmoothStep_evalOne_conservation {R : Type*} [CommRing R] [DecidableEq R]
    (U M_max : ℕ) (normFn : R → ℤ) (Φ_EvenPB Φ_OddPB Φ_Even Φ_Odd : Finsupp R ℤ) (π : R) :
    (let pPB := piSmoothStepCoupledPB U normFn Φ_EvenPB Φ_OddPB π; evalOne2D pPB.1 + evalOne2D pPB.2 = evalOne2D Φ_EvenPB + evalOne2D Φ_OddPB +
       (∑ α ∈ Φ_OddPB.support, if normFn (π * α) ≤ (U : ℤ) then Φ_OddPB α else 0) + (∑ α ∈ Φ_EvenPB.support, if normFn (π * α) ≤ (U : ℤ) then Φ_EvenPB α else 0)) ∧
    ((∀ m ∈ Finset.Icc 1 M_max, ∀ α ∈ Φ_Even.support, normFn (π ^ m * α) ≤ (U : ℤ)) →
     (∀ m ∈ Finset.Icc 1 M_max, ∀ α ∈ Φ_Odd.support, normFn (π ^ m * α) ≤ (U : ℤ)) →
     let pAll := piSmoothStepCoupledAll U M_max normFn Φ_Even Φ_Odd π
     evalOne2D pAll.1 + evalOne2D pAll.2 = ((M_max : ℤ) + 1) * (evalOne2D Φ_Even + evalOne2D Φ_Odd) ∧
     evalOne2D pAll.1 - evalOne2D pAll.2 = (1 + ∑ m ∈ Finset.Icc 1 M_max, (-1 : ℤ) ^ m) * (evalOne2D Φ_Even - evalOne2D Φ_Odd)) := by
  refine ⟨by dsimp only [piSmoothStepCoupledPB]; rw [evalOne2D_add, evalOne2D_add, evalOne2D_shift, evalOne2D_shift]; ring, fun hE hO => ?_⟩
  dsimp only [piSmoothStepCoupledAll]; set SE := (Finset.Icc 1 M_max).filter (fun m => m % 2 = 0); set SO := (Finset.Icc 1 M_max).filter (fun m => m % 2 = 1)
  have hsh : ∀ Φ : Finsupp R ℤ, (∀ m ∈ Finset.Icc 1 M_max, ∀ α ∈ Φ.support, normFn (π ^ m * α) ≤ (U : ℤ)) →
      ∀ m ∈ Finset.Icc 1 M_max, evalOne2D (piSmoothTruncShift2D U normFn Φ (π ^ m)) = evalOne2D Φ := fun Φ h m hm => by
    rw [evalOne2D_shift]; exact Finset.sum_congr rfl fun α hα => ite_eq_left (h m hm α hα)
  have hdisj : Disjoint SE SO := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; norm_num at h1
  have huni : SE ∪ SO = Finset.Icc 1 M_max := by
    ext m; simp only [SE, SO, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hm => (Nat.mod_two_eq_zero_or_one m).elim (fun h0 => Or.inl ⟨hm, h0⟩) (fun h1 => Or.inr ⟨hm, h1⟩)⟩
  have hcard : (SE.card : ℤ) + (SO.card : ℤ) = (M_max : ℤ) := by
    have hc : SE.card + SO.card = (Finset.Icc 1 M_max).card := by rw [← Finset.card_union_of_disjoint hdisj, huni]
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc; exact_mod_cast hc
  have hpar_sum : (∑ m ∈ Finset.Icc 1 M_max, (-1 : ℤ) ^ m) = (SE.card : ℤ) - (SO.card : ℤ) := by
    rw [← huni, Finset.sum_union hdisj,
      show (∑ m ∈ SE, (-1 : ℤ) ^ m) = (SE.card : ℤ) from by
        calc (∑ m ∈ SE, (-1 : ℤ) ^ m) = ∑ _m ∈ SE, (1 : ℤ) := Finset.sum_congr rfl fun m hm => by rw [← Nat.div_add_mod m 2, (Finset.mem_filter.mp hm).2, add_zero, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
          _ = _ := by simp,
      show (∑ m ∈ SO, (-1 : ℤ) ^ m) = -(SO.card : ℤ) from by
        calc (∑ m ∈ SO, (-1 : ℤ) ^ m) = ∑ _m ∈ SO, (-1 : ℤ) := Finset.sum_congr rfl fun m hm => by rw [← Nat.div_add_mod m 2, (Finset.mem_filter.mp hm).2, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one]
          _ = _ := by simp]; ring
  rw [evalOne2D_add, evalOne2D_add, evalOne2D_add, evalOne2D_add, evalOne2D_sum, evalOne2D_sum, evalOne2D_sum, evalOne2D_sum,
    Finset.sum_congr rfl (fun m hm => hsh Φ_Even hE m (Finset.mem_filter.mp hm).1), Finset.sum_congr rfl (fun m hm => hsh Φ_Odd hO m (Finset.mem_filter.mp hm).1),
    Finset.sum_congr rfl (fun m hm => hsh Φ_Odd hO m (Finset.mem_filter.mp hm).1), Finset.sum_congr rfl (fun m hm => hsh Φ_Even hE m (Finset.mem_filter.mp hm).1),
    Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  exact ⟨by rw [← hcard]; ring, by rw [hpar_sum]; ring⟩

-- SECTION 4: MASTER SUMMARY THEOREM
theorem complex_exact_flicker_derehydrator_and_timing_offsets_summary :
    (∀ a b : GaussInt, ∀ fs₁ fs₂ : List (GaussInt × ℕ), gaussInPrimaryQ1 a → gaussInPrimaryQ1 b →
      a = listPrimePowProd2D fs₁ → b = listPrimePowProd2D fs₂ →
      let D := dehydrateGauss (gaussQ1ChiralCarry a b) (fs₁ ++ fs₂)
      (gaussQ1ChiralCarry a b = 1 ∨ gaussQ1ChiralCarry a b = -gaussI) ∧
      rehydrateGauss D = gaussPrimaryPart (a * b) ∧ gaussQ1ChiralCarry a b * (D.aSq * D.tRoot ^ 2) = gaussPrimaryPart (a * b)) ∧
    (∀ a b : EisenInt, ∀ fs₁ fs₂ : List (EisenInt × ℕ), eisenInPrimaryS6 a → eisenInPrimaryS6 b →
      a = listPrimePowProd2D fs₁ → b = listPrimePowProd2D fs₂ →
      let D := dehydrateEisen (eisenS6ChiralCarry a b) (fs₁ ++ fs₂)
      (eisenS6ChiralCarry a b = 1 ∨ eisenS6ChiralCarry a b = -eisenOmega) ∧
      rehydrateEisen D = eisenPrimaryPart (a * b) ∧ eisenS6ChiralCarry a b * (D.aSq * D.tRoot ^ 2) = eisenPrimaryPart (a * b)) ∧
    (∀ e : ℕ, fromSqAbsRow (linExp e + cbExp e) (sqExp e + cbExp e) = (linExp e, sqExp e, cbExp e)) ∧
    (∀ {R : Type*} [CommRing R] (k : ℕ) (u_k : R) (fs : List (R × ℕ)), u_k * (kFree2D k fs * kRoot2D k fs ^ k) = u_k * listPrimePowProd2D fs) ∧
    (∀ π : GaussInt, π ≠ 0 → ∀ e : ℕ, (gaussPowClock π e).period * (gaussPowClock π e).row_step = (gaussNormSq π).toNat ^ e ∧
      (1 ≤ e → ∀ x y : ℤ, columnLatticePulse (gaussPowClock π e) x y = 1 → columnLatticePulse (gaussPowClock π (e - 1)) x y = 1)) ∧
    (∀ π : EisenInt, π ≠ 0 → ∀ e : ℕ, (eisenPowClock π e).period * (eisenPowClock π e).row_step = (eisenNormSq π).toNat ^ e ∧
      (1 ≤ e → ∀ x y : ℤ, columnLatticePulse (eisenPowClock π e) x y = 1 → columnLatticePulse (eisenPowClock π (e - 1)) x y = 1)) ∧
    (∀ (k : ℕ) (u A_sq T : GaussInt), gaussNormSq u = 1 → gaussAngularRecipInt k (u * A_sq * T ^ k) = gaussAngularRecipInt k A_sq * (gaussAngularRecipInt k T) ^ k) ∧
    (∀ (k : ℕ) (u A_sq T : EisenInt), eisenNormSq u = 1 → eisenAngularRecipInt k (u * A_sq * T ^ k) = eisenAngularRecipInt k A_sq * (eisenAngularRecipInt k T) ^ k) ∧
    (∀ clk : ColumnLatticeClock, clk.row_step = 1 → 0 < clk.period → ∀ y : ℤ, (∑ x ∈ Finset.range clk.period, ((clk.period : ℤ) * depthPulse2D clk (x : ℤ) y - 1)) = 0) ∧
    (∀ I : IndexedRSC5Tuple, I.s ≤ I.ell → I.j0 = I.j - I.s → (I.j = 0 ↔ I.B = 0) → ¬ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 0) →
      liouvilleParity2D I * pseudoModelBParity2D I = (if I.B + I.ell = 0 then 1 else -1) ∧
      ((if isGroup2AllEvenOmega_2D I then (1 : ℤ) else 0) =
        (if isGroup1PSSQ_2D I then 1 else 0) + (if isGroup2EvenPB_2D I then 1 else 0) + (if isGroup2MixedEven_2D I then 1 else 0))) := by
  refine ⟨fun a b fs₁ fs₂ ha hb hfa hfb => ?_, fun a b fs₁ fs₂ ha hb hfa hfb => ?_,
    reversible_squareAbsorber2D_bijection.{0}.2.2.1, fun k u_k fs => (allKPowerAbsorber2D_factorization k u_k fs).1,
    fun π hπ e => ?_, fun π hπ e => ?_,
    fun k u A_sq T hu => (timing_angular_rotor_and_hecke_phase_offsets.2.1 k k u A_sq T hu).2,
    fun k u A_sq T hu => (timing_angular_rotor_and_hecke_phase_offsets.2.2.1 k k u A_sq T hu).2,
    fun clk hr hp y => (depthPulse2D_bandpass_row_zero_dc hr hp y).2, fun I hsl hj0 hjB hne0 => ?_⟩
  · have h := dual2D_chiralCarry_dehydrate_reconstruction.1 a b fs₁ fs₂ ha hb hfa hfb; exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩
  · have h := dual2D_chiralCarry_dehydrate_reconstruction.2 a b fs₁ fs₂ ha hb hfa hfb; exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩
  · have h := gaussPowClock_timing_offset hπ e; exact ⟨h.2.2.2.1, fun he x y hp => (h.2.2.2.2 he).1 x y hp⟩
  · have h := eisenPowClock_timing_offset hπ e; exact ⟨h.2.2.2.1, fun he x y hp => (h.2.2.2.2 he).1 x y hp⟩
  · have h := flicker2D_walshHadamard_and_evenOmega_partition I hsl hj0 hjB hne0; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge
