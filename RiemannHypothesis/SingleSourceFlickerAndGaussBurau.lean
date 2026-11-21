module

public import Topologies.ModularSignatures
public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau

@[expose] public section

open Topologies.Domains.NaturalNumbers
open Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.PrimeEX.PrimeExDefinitions
open ExactSpecies.PrimeEX.DehydratingPrimeEx
open ExactSpecies.PrimeEX.RehydratingPrimeEx
open ExactSpecies.RSC_canonicalDefinitions
open ExactSpecies.ExactSpecies_canonicalDefinitions
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

/-! ## 1. Pillar A & B — Single-Source Exact Flicker (`Λ(n)` Support), Liouville Parity & 5iBER Square Tiers -/

/-- **Pillar A (Single-Source Exact Flicker Channels = Exact Support of von Mangoldt `Λ(n)` & Riemann `J(x)`):**
    The `6` pure single-prime-source classes (`ω(n) = 1`, `n = p^e` with `e ≥ 1`) inside `ExactSpecies14`. -/
def isSingleSourceSpecies14 : ExactSpecies14 → Bool
  | .P_A | .SQ_A | .SQ_B | .C_A | .SQ_A_C_A | .SQ_B_C_A => true
  | _ => false

def isSingleSourceFlicker (n : ℕ) : Bool :=
  isSingleSourceSpecies14 (exactSpeciesOf n)

/-- **Pillar B (Canonical Liouville Parity on `N = R * S^2 * C^3`):**
    `λ(N) = (-1)^(Ω(N)) = (-1)^(k + ℓ)` where `k = ω(R)` and `ℓ = ω(C)` (independent of square blocks `B`). -/
def liouvilleParityZ (n : ℕ) : ℤ :=
  let I := indexedRSC5Of n
  if (I.k + I.ell) % 2 == 0 then 1 else -1

/-- **Typed 4-Tier `5iBER` Square-Power Hierarchy (Discrete Core for Both Stage 10 & Stage 11):** -/
inductive FiveiBERSquareTiers where
  | Tier1_SQA_PrimeSq
  | Tier2_SQB_FourthPower
  | Tier3_SQB_HigherEven
  | Tier4_SQ_MixedEvenCore
  deriving DecidableEq, Repr

/-- Pure-`ℕ` classifier assigning every pure even-exponent square (`exactSpeciesOf n ∈ {.SQ_A, .SQ_B, .SQ_SQ}`)
    to its canonical `5iBER` square tier (`none` for non-pure-square integers). -/
def classifySquareTier (n : ℕ) : Option FiveiBERSquareTiers :=
  let I := indexedRSC5Of n
  match exactSpeciesOf n with
  | .SQ_A => some .Tier1_SQA_PrimeSq
  | .SQ_B => if I.B == 2 then some .Tier2_SQB_FourthPower else some .Tier3_SQB_HigherEven
  | .SQ_SQ => some .Tier4_SQ_MixedEvenCore
  | _ => none

/-! ## 2. Pillar D & E — `SignedRootSquareFiber` & Native Gaussian Integers `GaussInt` (`0` `ℝ`/`ℂ`) -/

/-- **Pillar D (`SignedRootSquareFiber`):** 4-state signed square-root lifting `{±q} × {±q}` of `q^2`. -/
structure SignedRootSquareFiber where
  rootMag : ℕ
  q1Sign : ℤ
  q2Sign : ℤ
  hq1 : q1Sign = 1 ∨ q1Sign = -1
  hq2 : q2Sign = 1 ∨ q2Sign = -1
  deriving DecidableEq, Repr

def signedFiberProduct (f : SignedRootSquareFiber) : ℤ :=
  (f.q1Sign * (f.rootMag : ℤ)) * (f.q2Sign * (f.rootMag : ℤ))

def canonicalFourStateRootFibers (q : ℕ) : List SignedRootSquareFiber :=
  [ { rootMag := q, q1Sign :=  1, q2Sign :=  1, hq1 := Or.inl rfl, hq2 := Or.inl rfl },
    { rootMag := q, q1Sign :=  1, q2Sign := -1, hq1 := Or.inl rfl, hq2 := Or.inr rfl },
    { rootMag := q, q1Sign := -1, q2Sign :=  1, hq1 := Or.inr rfl, hq2 := Or.inl rfl },
    { rootMag := q, q1Sign := -1, q2Sign := -1, hq1 := Or.inr rfl, hq2 := Or.inr rfl } ]

/-- **Pillar E (Native Gaussian Integers `ℤ[i]` — Strictly Discrete, `0` `ℝ`/`ℂ` Imports):** -/
@[ext]
structure GaussInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

def gaussZero : GaussInt := ⟨0, 0⟩
def gaussOne  : GaussInt := ⟨1, 0⟩
def gaussI    : GaussInt := ⟨0, 1⟩
def gaussConj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def gaussNormSq (z : GaussInt) : ℤ := z.re * z.re + z.im * z.im

instance : Zero GaussInt := ⟨gaussZero⟩
instance : One GaussInt := ⟨gaussOne⟩
instance : Add GaussInt := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg GaussInt := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub GaussInt := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul GaussInt := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

@[simp] theorem gauss_zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] theorem gauss_zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] theorem gauss_one_re : (1 : GaussInt).re = 1 := rfl
@[simp] theorem gauss_one_im : (1 : GaussInt).im = 0 := rfl
@[simp] theorem gauss_add_re (a b : GaussInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem gauss_add_im (a b : GaussInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem gauss_neg_re (a : GaussInt) : (-a).re = -a.re := rfl
@[simp] theorem gauss_neg_im (a : GaussInt) : (-a).im = -a.im := rfl
@[simp] theorem gauss_sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem gauss_sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl
@[simp] theorem gauss_mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem gauss_mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl

instance : CommRing GaussInt where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Character-to-Burau quarter-turn parameter (`+1 ↦ 1`, `-1 ↦ i`, `0 ↦ 0`). -/
def chiBurauParam (chiVal : ℤ) : GaussInt :=
  if chiVal = 1 then gaussOne
  else if chiVal = -1 then gaussI
  else gaussZero

/-- 3-strand Gaussian Burau operator `B_t` (specializing `#049`'s `burauHead3` over `GaussInt`). -/
def burau3Gauss (t : GaussInt) (d : GaussInt × GaussInt × GaussInt) :
    GaussInt × GaussInt × GaussInt :=
  (d.1 + d.2.1, -t * d.2.1, t * d.2.1 + d.2.2)

def burau3GaussPow (t : GaussInt) :
    ℕ → GaussInt × GaussInt × GaussInt → GaussInt × GaussInt × GaussInt
  | 0, d => d
  | k + 1, d => burau3Gauss t (burau3GaussPow t k d)

/-! ## 3. Pure-`ℤ` Lighthouse Dipole/Quadrupole, Branch-02 Telescope, K-orials & Prime Splitting -/

def lighthouseCoprimeSlots (A : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 A).filter (fun u => Nat.Coprime u A)

def lighthouseCenteredDipoleZ (A u : ℕ) : ℤ :=
  2 * (u : ℤ) - (A : ℤ)

/-- Exact `12 ×` integer-scaled quadrupole kernel `3(2u - A)^2 - A^2`. -/
def lighthouseQuadrupoleNumeratorZ (A u : ℕ) : ℤ :=
  3 * (lighthouseCenteredDipoleZ A u) ^ 2 - (A : ℤ) ^ 2

/-- Sum of squared centered displacements `∑_{u ∈ U(A)} (2u - A)^2` (bound factor for `#121`). -/
def lighthouseDipoleSqSumZ (A : ℕ) : ℤ :=
  ∑ u ∈ lighthouseCoprimeSlots A, (lighthouseCenteredDipoleZ A u) ^ 2

def rPowDivisibleOffsets (B r e : ℕ) (WindowOffsets : Finset ℕ) : Finset ℕ :=
  WindowOffsets.filter (fun u => r ^ e ∣ B + u)

def b02DivisibleWeightSum {R : Type*} [CommRing R]
    (B r : ℕ) (w : ℕ → R) (WindowOffsets : Finset ℕ) (e : ℕ) : R :=
  ∑ u ∈ rPowDivisibleOffsets B r e WindowOffsets, w u

def b02ExactValuationWeight {R : Type*} [CommRing R]
    (B r : ℕ) (w : ℕ → R) (WindowOffsets : Finset ℕ) (e : ℕ) : R :=
  b02DivisibleWeightSum B r w WindowOffsets e -
    b02DivisibleWeightSum B r w WindowOffsets (e + 1)

/-- Windowed rising factorial (K-orial) `K(a, L) = ∏_{j < L} (a + j)`. -/
def korial (a L : ℕ) : ℕ :=
  ∏ j ∈ Finset.range L, (a + j)

/-- Discrete prime-splitting counters shared cleanly between `#123` (`RH-GUARD-04`) and Stage 11. -/
def primeCountUpTo (X : ℕ) : ℕ :=
  ((Finset.Icc 2 X).filter Nat.Prime).card

def splitPrimeCountUpTo (χ : ℕ → ℤ) (X : ℕ) : ℕ :=
  ((Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ χ p = 1)).card

def inertPrimeCountUpTo (χ : ℕ → ℤ) (X : ℕ) : ℕ :=
  ((Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ χ p = -1)).card

def ramifiedPrimeCountUpTo (χ : ℕ → ℤ) (X : ℕ) : ℕ :=
  ((Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ χ p = 0)).card

/-! ## 4. Private Arithmetic Helpers (Zero `omega`, Zero `decide`) -/

private theorem primeEx_local_identities (e : ℕ) :
    linExp e + 2 * sqExp e + 3 * cbExp e = e ∧
    sharedInd e ≤ sqInd e ∧
    (1 ≤ e → linExp e + (sqInd e - sharedInd e) + cbExp e = 1) := by
  have hmod : e % 2 = 0 ∨ e % 2 = 1 := Nat.mod_two_eq_zero_or_one e
  have hdiv : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
  rcases hmod with h0 | h1
  · have hcb : cbExp e = 0 := by unfold cbExp natMin; rw [h0, Nat.zero_sub]
    have hlin : linExp e = 0 := by unfold linExp; rw [h0, hcb]
    have hsq : sqExp e = e / 2 := by unfold sqExp; rw [hcb, Nat.sub_zero]
    have hsh : sharedInd e = 0 := by unfold sharedInd; rw [hcb, mul_zero]
    rcases Nat.eq_zero_or_pos (e / 2) with hq0 | hqpos
    · rw [h0, hq0] at hdiv
      refine ⟨by rw [hlin, hsq, hcb, hq0]; linarith, by rw [hsh]; exact Nat.zero_le _,
        fun he => by linarith⟩
    · have hsqi : sqInd e = 1 := by
        unfold sqInd natMin; rw [hsq, Nat.sub_eq_zero_of_le hqpos]
      refine ⟨by rw [hlin, hsq, hcb]; linarith, by rw [hsh]; exact Nat.zero_le _,
        fun _ => by rw [hlin, hsqi, hsh, hcb]⟩
  · rcases Nat.eq_zero_or_pos (e / 2) with hq0 | hqpos
    · have hcb : cbExp e = 0 := by unfold cbExp natMin; rw [h1, hq0]
      have hlin : linExp e = 1 := by unfold linExp; rw [h1, hcb]
      have hsq : sqExp e = 0 := by unfold sqExp; rw [hq0, hcb]
      have hsqi : sqInd e = 0 := by unfold sqInd natMin; rw [hsq]
      have hsh : sharedInd e = 0 := by unfold sharedInd; rw [hcb, mul_zero]
      rw [h1, hq0] at hdiv
      refine ⟨by rw [hlin, hsq, hcb]; linarith, by rw [hsh, hsqi],
        fun _ => by rw [hlin, hsqi, hsh, hcb]⟩
    · have hcb : cbExp e = 1 := by
        unfold cbExp natMin; rw [h1, Nat.sub_eq_zero_of_le hqpos]
      have hlin : linExp e = 0 := by unfold linExp; rw [h1, hcb]
      have hsq : sqExp e = e / 2 - 1 := by unfold sqExp; rw [hcb]
      have hsh : sharedInd e = sqInd e := by unfold sharedInd; rw [hcb, mul_one]
      have hsub : 2 * (e / 2 - 1) + 2 = 2 * (e / 2) := by
        have : e / 2 - 1 + 1 = e / 2 := Nat.sub_add_cancel hqpos
        linarith
      refine ⟨by rw [hlin, hsq, hcb]; linarith, by rw [hsh],
        fun _ => by rw [hlin, hsh, Nat.sub_self, hcb]⟩

private theorem prod_primePower_eq_self_local {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ primeDivisorSupport n, p ^ (eDepthExec n p) = n := by
  have hreh := rehydrateValue_dehydrateNat_eq hn
  unfold rehydrateValue rehydrateR rehydrateS rehydrateC dehydrateNat at hreh
  dsimp only [primeSupportFinset] at hreh
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib] at hreh
  calc
    ∏ p ∈ primeDivisorSupport n, p ^ (eDepthExec n p)
      = ∏ p ∈ primeDivisorSupport n,
          p ^ linExp (eDepthExec n p) * (p ^ sqExp (eDepthExec n p)) ^ 2 *
            (p ^ cbExp (eDepthExec n p)) ^ 3 := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
          mul_comm (sqExp _) 2, mul_comm (cbExp _) 3, (primeEx_local_identities _).1]
    _ = n := hreh

private theorem eDepthExec_pos_of_mem_support {n p : ℕ} (hn : 1 ≤ n)
    (hp : p ∈ primeDivisorSupport n) : 1 ≤ eDepthExec n p := by
  obtain ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hn).mp hp
  obtain ⟨_, hnot⟩ := eDepthExec_spec hn hpr.two_le
  by_contra h0
  have he0 : eDepthExec n p = 0 := Nat.eq_zero_of_not_pos h0
  rw [he0, zero_add, pow_one] at hnot
  exact hnot hdvd

private theorem eDepthExec_eq_zero_of_not_dvd {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    (hnd : ¬ p ∣ n) : eDepthExec n p = 0 := by
  obtain ⟨hd, _⟩ := eDepthExec_spec hn hp
  by_contra hne0
  have h1 : 1 ≤ eDepthExec n p := Nat.pos_of_ne_zero hne0
  exact hnd (dvd_trans (by simpa [pow_one] using Nat.pow_dvd_pow p h1) hd)

private theorem eDepthExec_primePow {p e : ℕ} (hp : Nat.Prime p) :
    eDepthExec (p ^ e) p = e := by
  have hn : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  obtain ⟨hd, hnot⟩ := eDepthExec_spec hn hp.two_le
  apply le_antisymm
  · by_contra hgt
    have hle : e + 1 ≤ eDepthExec (p ^ e) p := Nat.lt_of_not_ge hgt
    have hdiv : p ^ (e + 1) ∣ p ^ e := (Nat.pow_dvd_pow p hle).trans hd
    have hle2 : p ^ (e + 1) ≤ p ^ e := Nat.le_of_dvd hn hdiv
    have hlt2 : p ^ e < p ^ (e + 1) := by
      rw [pow_succ]; nlinarith [Nat.one_le_pow e p hp.pos, hp.two_le]
    linarith
  · by_contra hlt
    have hle : eDepthExec (p ^ e) p + 1 ≤ e := Nat.lt_of_not_ge hlt
    exact hnot (Nat.pow_dvd_pow p hle)

private theorem indexedRSC5_sum_eq_smallOmega {n : ℕ} (hn : 1 ≤ n) :
    let I := indexedRSC5Of n
    I.s ≤ I.j ∧ I.k + I.j0 + I.ell = smallOmega n ∧
    I.k + 2 * I.B + 3 * I.ell = bigOmega n := by
  dsimp only [indexedRSC5Of, primeSupportFinset, smallOmega, bigOmega]
  have hs_le_j :
      (∑ p ∈ primeDivisorSupport n, sharedInd (eDepthExec n p)) ≤
        (∑ p ∈ primeDivisorSupport n, sqInd (eDepthExec n p)) :=
    Finset.sum_le_sum fun p _ => (primeEx_local_identities _).2.1
  have hsum_sm :
      (∑ p ∈ primeDivisorSupport n, linExp (eDepthExec n p)) +
      ((∑ p ∈ primeDivisorSupport n, sqInd (eDepthExec n p)) -
        (∑ p ∈ primeDivisorSupport n, sharedInd (eDepthExec n p))) +
      (∑ p ∈ primeDivisorSupport n, cbExp (eDepthExec n p)) =
        (primeDivisorSupport n).card := by
    have hsub :
        (∑ p ∈ primeDivisorSupport n, sqInd (eDepthExec n p)) -
        (∑ p ∈ primeDivisorSupport n, sharedInd (eDepthExec n p)) =
          ∑ p ∈ primeDivisorSupport n,
            (sqInd (eDepthExec n p) - sharedInd (eDepthExec n p)) := by
      apply Nat.sub_eq_of_eq_add
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      exact (Nat.sub_add_cancel (primeEx_local_identities _).2.1).symm
    rw [hsub, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun p hp =>
      (primeEx_local_identities _).2.2 (eDepthExec_pos_of_mem_support hn hp)
  have hsum_big :
      (∑ p ∈ primeDivisorSupport n, linExp (eDepthExec n p)) +
      2 * (∑ p ∈ primeDivisorSupport n, sqExp (eDepthExec n p)) +
      3 * (∑ p ∈ primeDivisorSupport n, cbExp (eDepthExec n p)) =
        ∑ p ∈ primeDivisorSupport n, eDepthExec n p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => (primeEx_local_identities _).1
  exact ⟨hs_le_j, hsum_sm, hsum_big⟩

private theorem bigOmega_mul_local {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    bigOmega (m * n) = bigOmega m + bigOmega n := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  have hsupp : primeDivisorSupport (m * n) = primeDivisorSupport m ∪ primeDivisorSupport n := by
    ext p
    rw [mem_primeDivisorSupport_iff hmn, Finset.mem_union,
      mem_primeDivisorSupport_iff hm, mem_primeDivisorSupport_iff hn]
    constructor
    · rintro ⟨hp, hd⟩
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
    · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
      · exact ⟨hp, dvd_mul_of_dvd_left h1 n⟩
      · exact ⟨hp, dvd_mul_of_dvd_right h2 m⟩
  have hsum_m :
      (∑ p ∈ primeDivisorSupport m ∪ primeDivisorSupport n, eDepthExec m p) = bigOmega m := by
    unfold bigOmega
    symm
    refine Finset.sum_subset Finset.subset_union_left fun p hp_u hp_not => ?_
    have hpr : Nat.Prime p := by
      rcases Finset.mem_union.mp hp_u with h1 | h2
      · exact ((mem_primeDivisorSupport_iff hm).mp h1).1
      · exact ((mem_primeDivisorSupport_iff hn).mp h2).1
    have hnd : ¬ p ∣ m := fun hd => hp_not ((mem_primeDivisorSupport_iff hm).mpr ⟨hpr, hd⟩)
    exact eDepthExec_eq_zero_of_not_dvd hm hpr.two_le hnd
  have hsum_n :
      (∑ p ∈ primeDivisorSupport m ∪ primeDivisorSupport n, eDepthExec n p) = bigOmega n := by
    unfold bigOmega
    symm
    refine Finset.sum_subset Finset.subset_union_right fun p hp_u hp_not => ?_
    have hpr : Nat.Prime p := by
      rcases Finset.mem_union.mp hp_u with h1 | h2
      · exact ((mem_primeDivisorSupport_iff hm).mp h1).1
      · exact ((mem_primeDivisorSupport_iff hn).mp h2).1
    have hnd : ¬ p ∣ n := fun hd => hp_not ((mem_primeDivisorSupport_iff hn).mpr ⟨hpr, hd⟩)
    exact eDepthExec_eq_zero_of_not_dvd hn hpr.two_le hnd
  calc bigOmega (m * n)
      = ∑ p ∈ primeDivisorSupport (m * n), eDepthExec (m * n) p := rfl
    _ = ∑ p ∈ primeDivisorSupport m ∪ primeDivisorSupport n, eDepthExec (m * n) p := by rw [hsupp]
    _ = ∑ p ∈ primeDivisorSupport m ∪ primeDivisorSupport n, (eDepthExec m p + eDepthExec n p) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpr : Nat.Prime p := ((mem_primeDivisorSupport_iff hmn).mp (hsupp ▸ hp)).1
          exact eDepthExec_mul hm hn hpr
    _ = (∑ p ∈ primeDivisorSupport m ∪ primeDivisorSupport n, eDepthExec m p) +
          (∑ p ∈ primeDivisorSupport m ∪ primeDivisorSupport n, eDepthExec n p) :=
          Finset.sum_add_distrib
    _ = bigOmega m + bigOmega n := by rw [hsum_m, hsum_n]

private theorem isSingleSource_classify_iff_exact {I : IndexedRSC5Tuple}
    (hsj : I.s ≤ I.j) (hsell : I.s ≤ I.ell) (hj0 : I.j0 = I.j - I.s) :
    isSingleSourceSpecies14 (classify5Tuple I) = true ↔ I.k + I.j0 + I.ell = 1 := by
  unfold classify5Tuple
  by_cases h0 : (I.k == 0 && I.j == 0 && I.ell == 0) = true
  · simp only [h0, ↓reduceIte, isSingleSourceSpecies14, Bool.false_eq_true, false_iff]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨⟨hk, hj⟩, hell⟩
    have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero (hj ▸ hsj)
    rw [hk, hj0, hj, hs0, hell]; norm_num
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (I.j == 0 && I.ell == 0) = true
    · simp only [h1, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨hj, hell⟩
      have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero (hj ▸ hsj)
      by_cases hk1 : (I.k == 1) = true
      · simp only [hk1, ↓reduceIte, isSingleSourceSpecies14, true_iff]
        have hk : I.k = 1 := beq_iff_eq.mp hk1
        rw [hk, hj0, hj, hs0, hell]
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte, isSingleSourceSpecies14,
          Bool.false_eq_true, false_iff]
        have hk_ne : I.k ≠ 1 := fun e => hk1 (beq_iff_eq.mpr e)
        rw [hj0, hj, hs0, hell, Nat.sub_zero]; intro h; exact hk_ne (by linarith)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (I.k == 0 && I.ell == 0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        rcases h2 with ⟨hk, hell⟩
        have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero (hell ▸ hsell)
        by_cases hj1 : (I.j == 1) = true
        · have hj : I.j = 1 := beq_iff_eq.mp hj1
          simp only [hj1, ↓reduceIte]
          by_cases hB1 : (I.B == 1) = true <;>
            simp [hB1, isSingleSourceSpecies14, hk, hj0, hj, hs0, hell]
        · simp only [hj1, Bool.false_eq_true, ↓reduceIte, isSingleSourceSpecies14,
            Bool.false_eq_true, false_iff]
          have hj_ne : I.j ≠ 1 := fun e => hj1 (beq_iff_eq.mpr e)
          rw [hk, hj0, hs0, hell, Nat.sub_zero]; intro h; exact hj_ne (by linarith)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (I.k == 0 && I.j0 == 0) = true
        · simp only [h3, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h3
          rcases h3 with ⟨hk, hj0z⟩
          by_cases hell1 : (I.ell == 1) = true
          · have hell : I.ell = 1 := beq_iff_eq.mp hell1
            simp only [hell1, ↓reduceIte]
            by_cases hs0 : (I.s == 0) = true
            · simp [hs0, isSingleSourceSpecies14, hk, hj0z, hell]
            · by_cases hB1 : (I.B == 1) = true <;>
                simp [hs0, hB1, isSingleSourceSpecies14, hk, hj0z, hell]
          · simp only [hell1, Bool.false_eq_true, ↓reduceIte, isSingleSourceSpecies14,
              Bool.false_eq_true, false_iff]
            have hell_ne : I.ell ≠ 1 := fun e => hell1 (beq_iff_eq.mpr e)
            rw [hk, hj0z]; intro h; exact hell_ne (by linarith)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          have hnot_k0_j0 : ¬ (I.k = 0 ∧ I.j0 = 0) := by
            intro ⟨hk, hj0z⟩; exact h3 (by simp [hk, hj0z])
          have hnot_k0_ell0 : ¬ (I.k = 0 ∧ I.ell = 0) := by
            intro ⟨hk, hell⟩; exact h2 (by simp [hk, hell])
          have hnot_j0_ell0 : ¬ (I.j = 0 ∧ I.ell = 0) := by
            intro ⟨hj, hell⟩; exact h1 (by simp [hj, hell])
          have hge2 : 2 ≤ I.k + I.j0 + I.ell := by
            by_cases hk0 : I.k = 0
            · have hj0_pos : 1 ≤ I.j0 := Nat.pos_of_ne_zero (fun e => hnot_k0_j0 ⟨hk0, e⟩)
              have hell_pos : 1 ≤ I.ell := Nat.pos_of_ne_zero (fun e => hnot_k0_ell0 ⟨hk0, e⟩)
              linarith
            · have hk_pos : 1 ≤ I.k := Nat.pos_of_ne_zero hk0
              by_cases hell0 : I.ell = 0
              · have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero (hell0 ▸ hsell)
                have hj_pos : 1 ≤ I.j := Nat.pos_of_ne_zero (fun e => hnot_j0_ell0 ⟨e, hell0⟩)
                have hj0_pos : 1 ≤ I.j0 := by rw [hj0, hs0, Nat.sub_zero]; exact hj_pos
                linarith
              · have hell_pos : 1 ≤ I.ell := Nat.pos_of_ne_zero hell0
                linarith
          by_cases h4 : (I.ell == 0) = true
          · simp only [h4, ↓reduceIte, isSingleSourceSpecies14, Bool.false_eq_true, false_iff]
            linarith
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : (I.j0 == 0) = true
            · simp only [h5, ↓reduceIte, isSingleSourceSpecies14, Bool.false_eq_true, false_iff]
              linarith
            · simp only [h5, Bool.false_eq_true, ↓reduceIte]
              by_cases h6 : (I.k == 0) = true <;>
                simp only [h6, Bool.false_eq_true, ↓reduceIte, isSingleSourceSpecies14,
                  Bool.false_eq_true, false_iff] <;> linarith

/-! ## 5. Exported Theorems (`#119`) -/

/-- **Pillar A Exact Support Theorem (`Λ(n)` / Riemann `J(x)` support = single-source prime powers `p^e`):** -/
theorem isSingleSourceFlicker_iff_primePow {n : ℕ} (hn : 1 ≤ n) :
    isSingleSourceFlicker n = true ↔ ∃ p e : ℕ, Nat.Prime p ∧ 1 ≤ e ∧ n = p ^ e := by
  have hI := indexedRSC5_sum_eq_smallOmega hn
  have hsell : (indexedRSC5Of n).s ≤ (indexedRSC5Of n).ell := by
    dsimp only [indexedRSC5Of]
    refine Finset.sum_le_sum fun p _ => ?_
    unfold sharedInd sqInd natMin
    have h1 : 1 - (1 - sqExp (eDepthExec n p)) ≤ 1 := Nat.sub_le 1 _
    calc (1 - (1 - sqExp (eDepthExec n p))) * cbExp (eDepthExec n p)
        ≤ 1 * cbExp (eDepthExec n p) := Nat.mul_le_mul_right _ h1
      _ = cbExp (eDepthExec n p) := one_mul _
  have hiff : isSingleSourceFlicker n = true ↔ smallOmega n = 1 := by
    unfold isSingleSourceFlicker exactSpeciesOf
    rw [isSingleSource_classify_iff_exact hI.1 hsell rfl, hI.2.1]
  rw [hiff]
  unfold smallOmega
  constructor
  · intro hcard1
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ primeDivisorSupport n := hp_eq ▸ Finset.mem_singleton_self p
    have hpr : Nat.Prime p := ((mem_primeDivisorSupport_iff hn).mp hp_mem).1
    have he1 : 1 ≤ eDepthExec n p := eDepthExec_pos_of_mem_support hn hp_mem
    have hprod := prod_primePower_eq_self_local hn
    rw [hp_eq, Finset.prod_singleton] at hprod
    exact ⟨p, eDepthExec n p, hpr, he1, hprod.symm⟩
  · rintro ⟨p, e, hpr, he1, rfl⟩
    have hsupp : primeDivisorSupport (p ^ e) = {p} := by
      ext q
      rw [mem_primeDivisorSupport_iff (Nat.one_le_pow e p hpr.pos), Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hd⟩
        exact (Nat.prime_dvd_prime_iff_eq hq hpr).mp (hq.dvd_of_dvd_pow hd)
      · intro hqp
        rw [hqp]
        exact ⟨hpr, by simpa [pow_one] using Nat.pow_dvd_pow p he1⟩
    rw [hsupp, Finset.card_singleton]

/-- **Pillar B Closed-Form Liouville Identity & Multiplicativity:** -/
theorem liouvilleParityZ_eq_neg_one_pow_bigOmega_and_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    liouvilleParityZ n = (-1 : ℤ) ^ (bigOmega n) ∧
    liouvilleParityZ (m * n) = liouvilleParityZ m * liouvilleParityZ n ∧
    liouvilleParityZ (n * n) = 1 := by
  have h_one : ∀ x : ℕ, 1 ≤ x → liouvilleParityZ x = (-1 : ℤ) ^ (bigOmega x) := by
    intro x hx
    have hI := indexedRSC5_sum_eq_smallOmega hx
    have hmod_eq : bigOmega x % 2 = ((indexedRSC5Of x).k + (indexedRSC5Of x).ell) % 2 := by
      rw [← hI.2.2]
      have hrew : (indexedRSC5Of x).k + 2 * (indexedRSC5Of x).B + 3 * (indexedRSC5Of x).ell =
          ((indexedRSC5Of x).k + (indexedRSC5Of x).ell) +
            2 * ((indexedRSC5Of x).B + (indexedRSC5Of x).ell) := by ring
      rw [hrew, Nat.add_mul_mod_self_left]
    unfold liouvilleParityZ
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one ((indexedRSC5Of x).k + (indexedRSC5Of x).ell) with h0 | h1
    · have hb0 : bigOmega x % 2 = 0 := hmod_eq.trans h0
      have hev : Even (bigOmega x) := Nat.even_iff.mpr hb0
      simp [h0, hev.neg_one_pow]
    · have hb1 : bigOmega x % 2 = 1 := hmod_eq.trans h1
      have hodd : Odd (bigOmega x) := Nat.odd_iff.mpr hb1
      simp [h1, hodd.neg_one_pow]
  have hn_eq := h_one n hn
  have hm_eq := h_one m hm
  have hmn_eq := h_one (m * n) (Nat.mul_pos hm hn)
  have hnn_eq := h_one (n * n) (Nat.mul_pos hn hn)
  refine ⟨hn_eq, ?_, ?_⟩
  · rw [hmn_eq, hm_eq, hn_eq, bigOmega_mul_local hm hn, pow_add]
  · rw [hnn_eq, bigOmega_mul_local hn hn, ← two_mul, pow_mul]
    norm_num

/-- **Discrete `5iBER` Square-Tier Classifier Spec (Zero `ℝ`/`ℂ` Dependency):** -/
theorem classifySquareTier_spec {n : ℕ} (_hn : 2 ≤ n) :
    (classifySquareTier n = some .Tier1_SQA_PrimeSq ↔ exactSpeciesOf n = .SQ_A) ∧
    (classifySquareTier n = some .Tier4_SQ_MixedEvenCore ↔ exactSpeciesOf n = .SQ_SQ) := by
  unfold classifySquareTier
  cases exactSpeciesOf n with
  | SQ_B =>
    by_cases hB : (indexedRSC5Of n).B == 2 <;> simp [hB]
  | _ =>
    simp

/-- **Pillar D 4-State Signed Root-Square Cancellation & Norm Invariance:** -/
theorem canonicalFourStateRootFibers_signed_sum_zero (q : ℕ) :
    ((canonicalFourStateRootFibers q).map signedFiberProduct).sum = 0 ∧
    ((canonicalFourStateRootFibers q).map (fun f => (signedFiberProduct f) ^ 2)).sum =
      4 * ((q : ℤ) ^ 4) := by
  unfold canonicalFourStateRootFibers signedFiberProduct
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  constructor <;> ring

/-- **Pillar E Universal 4-Beat Gaussian Burau Supercycle, Step-2 Inversion & Conjugate Reversal:** -/
theorem burau3Gauss_universal_supercycle_and_conjugate_sheet (t : GaussInt)
    (d : GaussInt × GaussInt × GaussInt) :
    ((burau3Gauss t d).1 + (burau3Gauss t d).2.1 + (burau3Gauss t d).2.2 =
      d.1 + d.2.1 + d.2.2) ∧
    (burau3GaussPow gaussOne 2 d = d) ∧
    (burau3GaussPow gaussI 4 d = d ∧ (burau3GaussPow gaussI 2 d).2.1 = -d.2.1) ∧
    (burau3GaussPow gaussZero 2 d = burau3Gauss gaussZero d) ∧
    (let c := fun x : GaussInt × GaussInt × GaussInt =>
        (gaussConj x.1, gaussConj x.2.1, gaussConj x.2.2)
     c (burau3Gauss t d) = burau3Gauss (gaussConj t) (c d)) := by
  rcases d with ⟨d₁, d₂, d₃⟩
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext <;> simp [burau3Gauss]
  · refine Prod.ext (by ext <;> simp [burau3GaussPow, burau3Gauss, gaussOne])
      (Prod.ext (by ext <;> simp [burau3GaussPow, burau3Gauss, gaussOne])
        (by ext <;> simp [burau3GaussPow, burau3Gauss, gaussOne]))
  · refine Prod.ext (by ext <;> (simp [burau3GaussPow, burau3Gauss, gaussI]; ring))
      (Prod.ext (by ext <;> simp [burau3GaussPow, burau3Gauss, gaussI])
        (by ext <;> (simp [burau3GaussPow, burau3Gauss, gaussI]; ring)))
  · ext <;> simp [burau3GaussPow, burau3Gauss, gaussI]
  · refine Prod.ext (by ext <;> simp [burau3GaussPow, burau3Gauss, gaussZero])
      (Prod.ext (by ext <;> simp [burau3GaussPow, burau3Gauss, gaussZero])
        (by ext <;> simp [burau3GaussPow, burau3Gauss, gaussZero]))
  · dsimp only
    refine Prod.ext (by ext; simp [burau3Gauss, gaussConj]; simp [burau3Gauss, gaussConj]; ring)
      (Prod.ext (by ext; simp [burau3Gauss, gaussConj]; simp [burau3Gauss, gaussConj]; ring)
        (by ext; simp [burau3Gauss, gaussConj]; simp [burau3Gauss, gaussConj]; ring))

/-- Link between `#119`'s `burau3Gauss` and Stage 5 `#049`'s ring-generic `burauHead3`. -/
theorem burau3Gauss_eq_burauHead3 (t : GaussInt) (d₁ d₂ d₃ : GaussInt) :
    let r := burau3Gauss t (d₁, d₂, d₃)
    burauHead3 t [d₁, d₂, d₃] = [r.1, r.2.1, r.2.2] := rfl

private theorem mem_lighthouseCoprimeSlots_mirror {A u : ℕ}
    (hu : u ∈ lighthouseCoprimeSlots A) : (A - u) ∈ lighthouseCoprimeSlots A := by
  obtain ⟨hioo, hcop⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu0, huA⟩ := Finset.mem_Ioo.mp hioo
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt huA, Nat.sub_lt (by linarith) hu0⟩, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  have h1 : Nat.gcd (A - u) A = Nat.gcd u A := by
    have hsum : (A - u) + u = A := Nat.sub_add_cancel huA.le
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (A - u) A)
      have hd1 : Nat.gcd (A - u) A ∣ A - u := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (A - u) A ∣ (A - u) + u := by
        rw [hsum]; exact Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right hd1).mp hd2
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right u A)
      have hd1 : Nat.gcd u A ∣ u := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd u A ∣ (A - u) + u := by
        rw [hsum]; exact Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_left hd1).mp hd2
  rw [h1, hcop]

private theorem lighthouse_mirror_sum_eq {A : ℕ} (f : ℕ → ℤ) :
    (∑ u ∈ lighthouseCoprimeSlots A, f (A - u)) = ∑ u ∈ lighthouseCoprimeSlots A, f u := by
  refine Finset.sum_bij (fun u _ => A - u) ?_ ?_ ?_ ?_
  · intro u hu; exact mem_lighthouseCoprimeSlots_mirror hu
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₁).1).2
    have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₂).1).2
    have s1 : (A - u₁) + u₁ = A := Nat.sub_add_cancel h1.le
    have s2 : (A - u₂) + u₂ = A := Nat.sub_add_cancel h2.le
    linarith
  · intro v hv
    refine ⟨A - v, mem_lighthouseCoprimeSlots_mirror hv, ?_⟩
    have hvA := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2
    exact Nat.sub_sub_self hvA.le
  · intro _ _; rfl

/-- **Pure-`ℤ` Lighthouse Mirror Dipole, Odd-Moment & Anti-Symmetric Even-Moment Cancellation:** -/
theorem lighthouse_pure_int_odd_and_antisymmetric_moment_cancellation
    {A : ℕ} (_hA : 3 ≤ A) (m : ℕ) (χ : ℕ → ℤ)
    (h_anti : ∀ u ∈ lighthouseCoprimeSlots A, χ (A - u) = -χ u) :
    (∑ u ∈ lighthouseCoprimeSlots A, (lighthouseCenteredDipoleZ A u) ^ (2 * m + 1)) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots A, χ u * (lighthouseCenteredDipoleZ A u) ^ (2 * m)) = 0 := by
  have hdip_neg : ∀ u ∈ lighthouseCoprimeSlots A,
      lighthouseCenteredDipoleZ A (A - u) = -lighthouseCenteredDipoleZ A u := by
    intro u hu
    have huA : u ≤ A := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
    unfold lighthouseCenteredDipoleZ
    rw [Nat.cast_sub huA]; ring
  constructor
  · set S := ∑ u ∈ lighthouseCoprimeSlots A, (lighthouseCenteredDipoleZ A u) ^ (2 * m + 1)
    have hS : S = -S := by
      calc S = ∑ u ∈ lighthouseCoprimeSlots A, (lighthouseCenteredDipoleZ A (A - u)) ^ (2 * m + 1) :=
            (lighthouse_mirror_sum_eq (fun u => (lighthouseCenteredDipoleZ A u) ^ (2 * m + 1))).symm
        _ = ∑ u ∈ lighthouseCoprimeSlots A, -((lighthouseCenteredDipoleZ A u) ^ (2 * m + 1)) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [hdip_neg u hu, Odd.neg_pow ⟨m, rfl⟩]
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith
  · set T := ∑ u ∈ lighthouseCoprimeSlots A, χ u * (lighthouseCenteredDipoleZ A u) ^ (2 * m)
    have hT : T = -T := by
      calc T = ∑ u ∈ lighthouseCoprimeSlots A,
            χ (A - u) * (lighthouseCenteredDipoleZ A (A - u)) ^ (2 * m) :=
            (lighthouse_mirror_sum_eq (fun u => χ u * (lighthouseCenteredDipoleZ A u) ^ (2 * m))).symm
        _ = ∑ u ∈ lighthouseCoprimeSlots A, -(χ u * (lighthouseCenteredDipoleZ A u) ^ (2 * m)) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [h_anti u hu, hdip_neg u hu, Even.neg_pow ⟨m, by ring⟩]; ring
        _ = -T := by rw [Finset.sum_neg_distrib]
    linarith

/-- Mirror symmetry of `#119`'s `12 ×` integer-scaled quadrupole numerator `3(2u - A)^2 - A^2`. -/
theorem lighthouseQuadrupoleNumeratorZ_mirror_symm {A u : ℕ} (hu : u ≤ A) :
    lighthouseQuadrupoleNumeratorZ A (A - u) = lighthouseQuadrupoleNumeratorZ A u := by
  unfold lighthouseQuadrupoleNumeratorZ lighthouseCenteredDipoleZ
  rw [Nat.cast_sub hu]; ring

/-- **Ring-Generic Branch-02 Valuation Telescoping (`Step30` Part 1, Pure Algebraic):** -/
theorem b02_window_power_termination_and_telescoping {R : Type*} [CommRing R]
    (B r E : ℕ) (w : ℕ → R) (WindowOffsets : Finset ℕ)
    (h_term : rPowDivisibleOffsets B r (E + 1) WindowOffsets = ∅) :
    (∑ e ∈ Finset.Icc 1 E, b02ExactValuationWeight B r w WindowOffsets e) =
      b02DivisibleWeightSum B r w WindowOffsets 1 := by
  have htel : ∀ k : ℕ,
      (∑ e ∈ Finset.Icc 1 k, b02ExactValuationWeight B r w WindowOffsets e) =
        b02DivisibleWeightSum B r w WindowOffsets 1 -
          b02DivisibleWeightSum B r w WindowOffsets (k + 1) := by
    intro k
    induction k with
    | zero =>
      have hemp : Finset.Icc 1 0 = ∅ := by simp
      rw [hemp, Finset.sum_empty, sub_self]
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih]
      unfold b02ExactValuationWeight
      ring
  rw [htel E]
  have hz : b02DivisibleWeightSum B r w WindowOffsets (E + 1) = 0 := by
    unfold b02DivisibleWeightSum; rw [h_term, Finset.sum_empty]
  rw [hz, sub_zero]

/-- **Direct Addition 1A — `k`-Root Reciprocal Horizon Bound & Exact Liouville Parity Flip:** -/
theorem kRoot_reciprocal_liouville_flip {n : ℕ} (hn : 4 ≤ n) (hcomp : ¬ Nat.Prime n) :
    let k := bigOmega n
    let p₁ := n.minFac
    let C₁ := n / p₁
    2 ≤ k ∧ p₁ ^ k ≤ n ∧ p₁ ^ (k - 1) ≤ C₁ ∧
    bigOmega C₁ = k - 1 ∧
    liouvilleParityZ n = -liouvilleParityZ C₁ := by
  dsimp only
  have hn1 : 1 ≤ n := by linarith
  have hp1_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hC1_mul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
  have hC1_ge2 : 2 ≤ n / n.minFac := by
    by_contra hlt
    have hle1 : n / n.minFac ≤ 1 := Nat.le_of_not_lt hlt
    rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | hpos
    · rw [h0, mul_zero] at hC1_mul; linarith
    · have h1 : n / n.minFac = 1 := le_antisymm hle1 hpos
      rw [h1, mul_one] at hC1_mul
      exact hcomp (hC1_mul ▸ hp1_pr)
  have hC1_1 : 1 ≤ n / n.minFac := by linarith
  have hmin_le : ∀ q ∈ primeDivisorSupport n, n.minFac ≤ q := by
    intro q hq
    obtain ⟨hq_pr, hq_d⟩ := (mem_primeDivisorSupport_iff hn1).mp hq
    exact Nat.minFac_le_of_dvd hq_pr.two_le hq_d
  have hpow_le : n.minFac ^ bigOmega n ≤ n := by
    calc n.minFac ^ bigOmega n
        = ∏ q ∈ primeDivisorSupport n, n.minFac ^ eDepthExec n q := by
            unfold bigOmega; rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ q ∈ primeDivisorSupport n, q ^ eDepthExec n q :=
            Finset.prod_le_prod fun q hq => Nat.pow_le_pow_left (hmin_le q hq) _
      _ = n := prod_primePower_eq_self_local hn1
  have hbo_p1 : bigOmega n.minFac = 1 := by
    have hsupp : primeDivisorSupport n.minFac = {n.minFac} := by
      ext q
      rw [mem_primeDivisorSupport_iff hp1_pr.pos, Finset.mem_singleton]
      exact ⟨fun ⟨hqp, hd⟩ => (Nat.prime_dvd_prime_iff_eq hqp hp1_pr).mp hd,
        fun e => by rw [e]; exact ⟨hp1_pr, dvd_refl _⟩⟩
    unfold bigOmega
    rw [hsupp, Finset.sum_singleton]
    have h1 := eDepthExec_primePow (e := 1) hp1_pr
    simpa [pow_one] using h1
  have hbo_split : bigOmega n = 1 + bigOmega (n / n.minFac) := by
    conv_lhs => rw [← hC1_mul]
    rw [bigOmega_mul_local hp1_pr.pos hC1_1, hbo_p1]
  have hbo_C1_pos : 1 ≤ bigOmega (n / n.minFac) := by
    have hq_pr : Nat.Prime (n / n.minFac).minFac := Nat.minFac_prime (by linarith)
    have hq_in : (n / n.minFac).minFac ∈ primeDivisorSupport (n / n.minFac) :=
      (mem_primeDivisorSupport_iff hC1_1).mpr ⟨hq_pr, Nat.minFac_dvd _⟩
    unfold bigOmega
    exact (eDepthExec_pos_of_mem_support hC1_1 hq_in).trans
      (Finset.single_le_sum (f := fun q => eDepthExec (n / n.minFac) q)
        (fun _ _ => Nat.zero_le _) hq_in)
  have hk2 : 2 ≤ bigOmega n := by linarith
  have hbo_C1 : bigOmega (n / n.minFac) = bigOmega n - 1 := by
    rw [hbo_split, Nat.add_sub_cancel_left]
  have hpow_C1 : n.minFac ^ (bigOmega n - 1) ≤ n / n.minFac := by
    have hmul : n.minFac * n.minFac ^ (bigOmega n - 1) ≤ n.minFac * (n / n.minFac) := by
      rw [hC1_mul, ← pow_succ', Nat.sub_add_cancel (by linarith : 1 ≤ bigOmega n)]
      exact hpow_le
    exact Nat.le_of_mul_le_mul_left hmul hp1_pr.pos
  have hflip : liouvilleParityZ n = -liouvilleParityZ (n / n.minFac) := by
    have h1 := (liouvilleParityZ_eq_neg_one_pow_bigOmega_and_mul hp1_pr.pos hn1).1
    have h2 := (liouvilleParityZ_eq_neg_one_pow_bigOmega_and_mul hp1_pr.pos hC1_1).1
    rw [h1, h2, hbo_split, pow_add, pow_one]; ring
  exact ⟨hk2, hpow_le, hpow_C1, hbo_C1, hflip⟩

private theorem list_prod_pos_local : ∀ ps : List ℕ, (∀ p ∈ ps, 1 ≤ p) → 0 < ps.prod
  | [], _ => by simp
  | a :: tl, h => by
      simp only [List.prod_cons]
      exact Nat.mul_pos (h a (List.mem_cons_self ..))
        (list_prod_pos_local tl (fun p hp => h p (List.mem_cons_of_mem a hp)))

/-- **Direct Addition 1B — Universal `k`-Like Dual Reciprocal Product Conservation `∏ (N / p_j) = N^(k - 1)`:** -/
theorem kLike_dual_reciprocal_prod (ps : List ℕ) (hne : ps ≠ []) (hpos : ∀ p ∈ ps, 1 ≤ p) :
    (ps.map (fun p => ps.prod / p)).prod = ps.prod ^ (ps.length - 1) := by
  have hN_pos : 0 < ps.prod := list_prod_pos_local ps hpos
  have hmul : (ps.map (fun p => ps.prod / p)).prod * ps.prod = ps.prod ^ ps.length := by
    have hgen : ∀ (qs : List ℕ), (∀ q ∈ qs, q ∣ ps.prod) →
        (qs.map (fun q => ps.prod / q)).prod * qs.prod = ps.prod ^ qs.length := by
      intro qs
      induction qs with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hd
        have ha : a ∣ ps.prod := hd a (List.mem_cons_self ..)
        have htl : ∀ q ∈ tl, q ∣ ps.prod := fun q hq => hd q (List.mem_cons_of_mem a hq)
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        calc (ps.prod / a * (tl.map (fun q => ps.prod / q)).prod) * (a * tl.prod)
            = (ps.prod / a * a) * ((tl.map (fun q => ps.prod / q)).prod * tl.prod) := by ring
          _ = ps.prod * ps.prod ^ tl.length := by rw [Nat.div_mul_cancel ha, ih htl]
    exact hgen ps (fun q hq => List.dvd_prod hq)
  have hlen : 1 ≤ ps.length := List.length_pos_of_ne_nil hne
  have hpow : ps.prod ^ ps.length = ps.prod ^ (ps.length - 1) * ps.prod := by
    rw [← pow_succ, Nat.sub_add_cancel hlen]
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_right hN_pos hmul

/-- **Direct Addition 2A — Universal K-orial Factorial Ownership (`L! ∣ K(a, L)`):** -/
theorem factorial_dvd_korial (a L : ℕ) :
    Nat.factorial L ∣ korial a L := by
  induction L generalizing a with
  | zero => simp [korial]
  | succ L ih =>
    induction a with
    | zero =>
      have h0 : korial 0 (L + 1) = 0 := by
        unfold korial
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos L)) (by simp)
      rw [h0]; exact dvd_zero _
    | succ a iha =>
      have hstep1 : korial a (L + 1) = a * korial (a + 1) L := by
        unfold korial
        rw [Finset.prod_range_succ', add_zero, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun k _ => by ring
      have hstep2 : korial (a + 1) (L + 1) = (a + 1 + L) * korial (a + 1) L := by
        unfold korial
        rw [Finset.prod_range_succ]
        ring
      have hpascal : korial (a + 1) (L + 1) = korial a (L + 1) + (L + 1) * korial (a + 1) L := by
        rw [hstep1, hstep2]; ring
      rw [hpascal]
      refine Nat.dvd_add iha ?_
      rw [Nat.factorial_succ]
      exact Nat.mul_dvd_mul_left (L + 1) (ih (a + 1))

/-- **Direct Addition 2B — Band-Selective K-orial Lighthouse Mirror Cancellation:** -/
theorem korial_lighthouse_mirror_cancellation {a L R : ℕ} (hR : 3 ≤ R) (_hRdvd : R ∣ korial a L)
    (m : ℕ) (χ : ℕ → ℤ)
    (h_anti : ∀ u ∈ lighthouseCoprimeSlots R, χ (R - u) = -χ u) :
    (∑ u ∈ lighthouseCoprimeSlots R, (lighthouseCenteredDipoleZ R u) ^ (2 * m + 1)) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots R, χ u * (lighthouseCenteredDipoleZ R u) ^ (2 * m)) = 0 :=
  lighthouse_pure_int_odd_and_antisymmetric_moment_cancellation hR m χ h_anti

/-- **Direct Addition 3 — Discrete Prime Split/Inert/Ramified Partition (Shared by `#123` & Stage 11):** -/
theorem prime_split_inert_ramified_partition (χ : ℕ → ℤ) (X : ℕ)
    (hχ : ∀ p : ℕ, Nat.Prime p → χ p = 1 ∨ χ p = -1 ∨ χ p = 0) :
    splitPrimeCountUpTo χ X + inertPrimeCountUpTo χ X + ramifiedPrimeCountUpTo χ X =
      primeCountUpTo X := by
  unfold splitPrimeCountUpTo inertPrimeCountUpTo ramifiedPrimeCountUpTo primeCountUpTo
  set S1 := (Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ χ p = 1)
  set S2 := (Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ χ p = -1)
  set S3 := (Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ χ p = 0)
  have hd12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith [h1.2, h2.2]
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h3 => by linarith [h1.2, h3.2],
      Finset.disjoint_filter.mpr fun _ _ h2 h3 => by linarith [h2.2, h3.2]⟩
  have huni : (S1 ∪ S2) ∪ S3 = (Finset.Icc 2 X).filter Nat.Prime := by
    ext p
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hI, hp, _⟩ | ⟨hI, hp, _⟩) | ⟨hI, hp, _⟩) <;> exact ⟨hI, hp⟩
    · rintro ⟨hI, hp⟩
      rcases hχ p hp with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hI, hp, h1⟩)
      · exact Or.inl (Or.inr ⟨hI, hp, h2⟩)
      · exact Or.inr ⟨hI, hp, h3⟩
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd12_3, huni]

/-- **Exact Discrete Prime Character Sum Identity `∑_{p ≤ X} χ(p) = split - inert` (`HYP-RH-04a` Algebraic Half):** -/
theorem split_minus_inert_eq_prime_char_sum (χ : ℕ → ℤ) (X : ℕ)
    (hχ : ∀ p : ℕ, Nat.Prime p → χ p = 1 ∨ χ p = -1 ∨ χ p = 0) :
    (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, χ p) =
      (splitPrimeCountUpTo χ X : ℤ) - (inertPrimeCountUpTo χ X : ℤ) := by
  set P := (Finset.Icc 2 X).filter Nat.Prime
  set S1 := (Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ χ p = 1)
  set S2 := (Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ χ p = -1)
  set S3 := (Finset.Icc 2 X).filter (fun p => Nat.Prime p ∧ χ p = 0)
  have hd12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith [h1.2, h2.2]
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h3 => by linarith [h1.2, h3.2],
      Finset.disjoint_filter.mpr fun _ _ h2 h3 => by linarith [h2.2, h3.2]⟩
  have huni : P = (S1 ∪ S2) ∪ S3 := by
    ext p; simp only [P, S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hI, hp⟩ => ?_, fun h => by rcases h with ((⟨hI, hp, _⟩ | ⟨hI, hp, _⟩) | ⟨hI, hp, _⟩) <;> exact ⟨hI, hp⟩⟩
    rcases hχ p hp with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hI, hp, h1⟩)
    · exact Or.inl (Or.inr ⟨hI, hp, h2⟩)
    · exact Or.inr ⟨hI, hp, h3⟩
  rw [huni, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hs1 : (∑ p ∈ S1, χ p) = (S1.card : ℤ) := by
    rw [Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2.2), Finset.sum_const, nsmul_one]
  have hs2 : (∑ p ∈ S2, χ p) = -(S2.card : ℤ) := by
    rw [Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2.2), Finset.sum_const, nsmul_eq_mul]; ring
  have hs3 : (∑ p ∈ S3, χ p) = 0 := Finset.sum_eq_zero fun p hp => (Finset.mem_filter.mp hp).2.2
  rw [hs1, hs2, hs3]; unfold splitPrimeCountUpTo inertPrimeCountUpTo; dsimp only [S1, S2]; ring

/-- **Exact Algebraic Reduction of Inert-Prime Bias to Split-Prime Deficit (`2 * split = ∑ χ(p) + π(X) - ramified`):** -/
theorem inert_prime_bias_forces_split_deficit {χ : ℕ → ℤ} {X minSplit : ℕ}
    (hχ : ∀ p : ℕ, Nat.Prime p → χ p = 1 ∨ χ p = -1 ∨ χ p = 0)
    (h_bias : (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, χ p) +
        (primeCountUpTo X : ℤ) - (ramifiedPrimeCountUpTo χ X : ℤ) < 2 * (minSplit : ℤ)) :
    splitPrimeCountUpTo χ X < minSplit := by
  have hpartZ : (splitPrimeCountUpTo χ X : ℤ) + (inertPrimeCountUpTo χ X : ℤ) +
      (ramifiedPrimeCountUpTo χ X : ℤ) = (primeCountUpTo X : ℤ) :=
    by exact_mod_cast prime_split_inert_ramified_partition χ X hχ
  have hdiff := split_minus_inert_eq_prime_char_sum χ X hχ
  have hltZ : (splitPrimeCountUpTo χ X : ℤ) < (minSplit : ℤ) := by linarith
  exact_mod_cast hltZ

end

end ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
