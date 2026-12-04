module

public import Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HigherDegreeTwoBandPolynomialBypassBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge (sHat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge
  (halfSumB halfSumZ two_mul_halfSumB_add_self halfSumZ_two_mul_add_self)

/-!
# `19-M2` — Degree-4, Degree-5 & General All-Degree `HalfSum` Polynomial-Bypass Bridge
Pure discrete `ℕ / ℤ / ℚ` + `[CommRing R]` constructive bridge (`LAW-4` & `LAW-5` clean):
universal `halfSumRing` slide-and-peel absorption (`∀ d ≥ 1`), Run 19C Degree-4 two-band `F + H`
quartic collapse, Run 21 `A3` Degree-5 two-band `B_4 + B_2` quintic collapse (division-free master,
`c ≠ 0`, and `c = 0` Bring-Jerrard), constructive all-degree (`∀ d ≥ 2`) recursive multi-band
decomposition in at most `d / 2 ≤ (d + 1) / 2` bands, Run 21 quintic root witness, and
`SAT-GUARD-3` `X^3 - 1` `sHat` band identity.
-/

-- Private Constructive Helpers

private theorem two_mul_half_rat : (2 : ℚ) * (1 / 2 : ℚ) = 1 := by norm_num

private theorem eq_zero_iff_add_eq_sub {R : Type*} [CommRing R] (P K e : R) :
    P + e = 0 ↔ P + K = K - e :=
  ⟨fun h => by
      calc P + K = (P + e) + (K - e) := by ring
        _ = K - e := by rw [h, zero_add],
   fun h => by
      calc P + e = (P + K) - (K - e) := by ring
        _ = 0 := by rw [h, sub_self]⟩

private theorem sHat_sq_peel_ring {R : Type*} [CommRing R] (X y₂ : R) :
    sHat y₂ (X - y₂) + (2 * y₂ - 1) * X = X ^ 2 := by
  unfold sHat; ring

-- Section 1: Universal `halfSumRing` & All-Degree Slide-and-Peel Absorption

/-- Universal ring-level half-power sum `B_d(X) = (X^d - X) * half` (where `2 * half = 1`). -/
def halfSumRing {R : Type*} [CommRing R] (half : R) (d : ℕ) (X : R) : R :=
  (X ^ d - X) * half

/-- Exact half-sum conservation in any commutative ring with `2 * half = 1`. -/
theorem two_mul_halfSumRing_add_self {R : Type*} [CommRing R] {half : R} (hhalf : 2 * half = 1)
    (d : ℕ) (X : R) :
    2 * halfSumRing half d X + X = X ^ d := by
  unfold halfSumRing
  calc 2 * ((X ^ d - X) * half) + X = (X ^ d - X) * (2 * half) + X := by ring
    _ = X ^ d := by rw [hhalf]; ring

/-- Exact `ℕ ↪ ℚ` compatibility of `halfSumB d X` with `halfSumRing (1 / 2) d X`. -/
theorem halfSumB_cast_eq_halfSumRing {d X : ℕ} (hd : 1 ≤ d) (hX : 1 ≤ X) :
    (halfSumB d X : ℚ) = halfSumRing (1 / 2 : ℚ) d (X : ℚ) := by
  have hnat : ((2 * halfSumB d X + X : ℕ) : ℚ) = ((X ^ d : ℕ) : ℚ) :=
    congrArg (Nat.cast (R := ℚ)) (two_mul_halfSumB_add_self hd hX)
  push_cast at hnat
  unfold halfSumRing
  calc (halfSumB d X : ℚ) = ((2 * (halfSumB d X : ℚ) + (X : ℚ)) - (X : ℚ)) * (1 / 2 : ℚ) := by ring
    _ = ((X : ℚ) ^ d - (X : ℚ)) * (1 / 2 : ℚ) := by rw [hnat]

/-- Exact `ℤ ↪ ℚ` compatibility of `halfSumZ X` with `halfSumRing (1 / 2) 2 X`. -/
theorem halfSumZ_cast_eq_halfSumRing (X : ℤ) :
    (halfSumZ X : ℚ) = halfSumRing (1 / 2 : ℚ) 2 (X : ℚ) := by
  have hint : ((2 * halfSumZ X + X : ℤ) : ℚ) = ((X ^ 2 : ℤ) : ℚ) :=
    congrArg (Int.cast (R := ℚ)) (halfSumZ_two_mul_add_self X)
  push_cast at hint
  unfold halfSumRing
  calc (halfSumZ X : ℚ) = ((2 * (halfSumZ X : ℚ) + (X : ℚ)) - (X : ℚ)) * (1 / 2 : ℚ) := by ring
    _ = ((X : ℚ) ^ 2 - (X : ℚ)) * (1 / 2 : ℚ) := by rw [hint]

/-- Universal slide-and-peel band law for any `2 * H + X = X ^ d` in `[CommRing R]`. -/
theorem sHat_slide_peel_ring {R : Type*} [CommRing R] {d : ℕ} {X H : R}
    (hH : 2 * H + X = X ^ d) (y k : R) :
    sHat (H + y + k) (H + X - y + k) = (X - 2 * y + 1) * (X ^ d + 2 * k) := by
  unfold sHat
  calc ((H + X - y + k) - (H + y + k) + 1) * ((H + y + k) + (H + X - y + k))
      = (X - 2 * y + 1) * ((2 * H + X) + 2 * k) := by ring
    _ = (X - 2 * y + 1) * (X ^ d + 2 * k) := by rw [hH]

/-- Single-band two-term absorption of `X^(d+1) + b * X^d + e * X + b * e` in `[CommRing R]`. -/
theorem sHat_twoTerm_absorb_ring {R : Type*} [CommRing R] {d : ℕ} {half X H : R}
    (hhalf : 2 * half = 1) (hH : 2 * H + X = X ^ d) (b e : R) :
    sHat (H + (1 - b) * half + e * half) (H + X - (1 - b) * half + e * half) =
      (X + b) * (X ^ d + e) ∧
    sHat (H + (1 - b) * half + e * half) (H + X - (1 - b) * half + e * half) =
      X ^ (d + 1) + b * X ^ d + e * X + b * e := by
  have hfac :
      sHat (H + (1 - b) * half + e * half) (H + X - (1 - b) * half + e * half) =
        (X + b) * (X ^ d + e) := by
    rw [sHat_slide_peel_ring hH ((1 - b) * half) (e * half)]
    calc (X - 2 * ((1 - b) * half) + 1) * (X ^ d + 2 * (e * half))
        = (X - (1 - b) * (2 * half) + 1) * (X ^ d + e * (2 * half)) := by ring
      _ = (X + b) * (X ^ d + e) := by rw [hhalf]; ring
  exact ⟨hfac, hfac.trans (by rw [pow_succ]; ring)⟩

private theorem sHat_twoTerm_absorb_rat (d : ℕ) (X b e : ℚ) :
    let B := halfSumRing (1 / 2 : ℚ) d X
    sHat (B + (1 - b) / 2 + e / 2) (B + X - (1 - b) / 2 + e / 2) =
      X ^ (d + 1) + b * X ^ d + e * X + b * e := by
  dsimp only
  have h := (sHat_twoTerm_absorb_ring two_mul_half_rat
    (two_mul_halfSumRing_add_self two_mul_half_rat d X) b e).2
  have hu : halfSumRing (1 / 2 : ℚ) d X + (1 - b) / 2 + e / 2 =
      halfSumRing (1 / 2 : ℚ) d X + (1 - b) * (1 / 2 : ℚ) + e * (1 / 2 : ℚ) := by ring
  have hv : halfSumRing (1 / 2 : ℚ) d X + X - (1 - b) / 2 + e / 2 =
      halfSumRing (1 / 2 : ℚ) d X + X - (1 - b) * (1 / 2 : ℚ) + e * (1 / 2 : ℚ) := by ring
  rw [hu, hv]; exact h

-- Section 2: Degree-4 Two-Band `F + H` Quartic Collapse (`Run 19C`)

/-- Run 19C two-band `F + H` quartic identity in any `[CommRing R]` with `2 * half = 1`. -/
theorem quartic_twoBand_collapse_ring {R : Type*} [CommRing R] {half : R} (hhalf : 2 * half = 1)
    (X b c d y₂ : R) :
    let F := halfSumRing half 3 X
    sHat (F + (1 - b) * half + d * half) (F + X - (1 - b) * half + d * half) +
      c * (sHat y₂ (X - y₂) + (2 * y₂ - 1) * X) =
      X ^ 4 + b * X ^ 3 + c * X ^ 2 + d * X + b * d := by
  dsimp only
  have h1 := (sHat_twoTerm_absorb_ring hhalf (two_mul_halfSumRing_add_self hhalf 3 X) b d).2
  rw [h1, sHat_sq_peel_ring X y₂]; ring

/-- Run 19C two-band quartic root equivalence in any `[CommRing R]` with `2 * half = 1`. -/
theorem quartic_twoBand_collapse_ring_iff {R : Type*} [CommRing R] {half : R}
    (hhalf : 2 * half = 1) (X b c d e y₂ : R) :
    let F := halfSumRing half 3 X
    X ^ 4 + b * X ^ 3 + c * X ^ 2 + d * X + e = 0 ↔
      sHat (F + (1 - b) * half + d * half) (F + X - (1 - b) * half + d * half) +
        c * (sHat y₂ (X - y₂) + (2 * y₂ - 1) * X) = b * d - e := by
  dsimp only
  rw [quartic_twoBand_collapse_ring hhalf X b c d y₂]
  exact eq_zero_iff_add_eq_sub (X ^ 4 + b * X ^ 3 + c * X ^ 2 + d * X) (b * d) e

/-- Run 19C rational two-band quartic root equivalence over `ℚ`. -/
theorem quartic_twoBand_collapse_rat_iff (X b c d e y₂ : ℚ) :
    let F := halfSumRing (1 / 2 : ℚ) 3 X
    X ^ 4 + b * X ^ 3 + c * X ^ 2 + d * X + e = 0 ↔
      sHat (F + (1 - b) / 2 + d / 2) (F + X - (1 - b) / 2 + d / 2) +
        c * (sHat y₂ (X - y₂) + (2 * y₂ - 1) * X) = b * d - e := by
  dsimp only
  have h := quartic_twoBand_collapse_ring_iff two_mul_half_rat X b c d e y₂
  dsimp only at h
  have hu : halfSumRing (1 / 2 : ℚ) 3 X + (1 - b) / 2 + d / 2 =
      halfSumRing (1 / 2 : ℚ) 3 X + (1 - b) * (1 / 2 : ℚ) + d * (1 / 2 : ℚ) := by ring
  have hv : halfSumRing (1 / 2 : ℚ) 3 X + X - (1 - b) / 2 + d / 2 =
      halfSumRing (1 / 2 : ℚ) 3 X + X - (1 - b) * (1 / 2 : ℚ) + d * (1 / 2 : ℚ) := by ring
  rw [hu, hv]; exact h

/-- Pure two-band quartic corollary (`y₂ = 1 / 2`): Band 2 collapses to `c * sHat (1 / 2) (X - 1 / 2)`. -/
theorem quartic_pureTwoBand_rat_iff (X b c d e : ℚ) :
    let F := halfSumRing (1 / 2 : ℚ) 3 X
    X ^ 4 + b * X ^ 3 + c * X ^ 2 + d * X + e = 0 ↔
      sHat (F + (1 - b) / 2 + d / 2) (F + X - (1 - b) / 2 + d / 2) +
        c * sHat (1 / 2 : ℚ) (X - 1 / 2) = b * d - e := by
  dsimp only
  have h := quartic_twoBand_collapse_rat_iff X b c d e (1 / 2 : ℚ)
  dsimp only at h
  have hzero : (2 * (1 / 2 : ℚ) - 1) * X = 0 := by ring
  rwa [hzero, add_zero] at h

-- Section 3: Degree-5 Two-Band `B_4 + B_2` Quintic Collapse (`Run 21 A3`)

/-- Division-free `[CommRing R]` master quintic two-band identity handling `c = 0` and `c ≠ 0` uniformly. -/
theorem quintic_twoBand_master_ring {R : Type*} [CommRing R] {half : R} (hhalf : 2 * half = 1)
    (X b c d e : R) :
    let B4 := halfSumRing half 4 X
    let B2 := halfSumRing half 2 X
    sHat (B4 + (1 - b) * half + e * half) (B4 + X - (1 - b) * half + e * half) +
      (c * X + d) * (2 * B2 + X) =
      X ^ 5 + b * X ^ 4 + c * X ^ 3 + d * X ^ 2 + e * X + b * e := by
  dsimp only
  have h1 := (sHat_twoTerm_absorb_ring hhalf (two_mul_halfSumRing_add_self hhalf 4 X) b e).2
  have h2 := two_mul_halfSumRing_add_self hhalf 2 X
  rw [h1, h2]; ring

/-- Run 21 `A3` general quintic two-band `B_4 + B_2` root equivalence over `ℚ` (`c ≠ 0`). -/
theorem quintic_twoBand_rat_iff_of_ne_zero (X b c d e f : ℚ) (hc : c ≠ 0) :
    let B4 := halfSumRing (1 / 2 : ℚ) 4 X
    let B2 := halfSumRing (1 / 2 : ℚ) 2 X
    X ^ 5 + b * X ^ 4 + c * X ^ 3 + d * X ^ 2 + e * X + f = 0 ↔
      sHat (B4 + (1 - b) / 2 + e / 2) (B4 + X - (1 - b) / 2 + e / 2) +
        c * sHat (B2 + (1 - d / c) / 2) (B2 + X - (1 - d / c) / 2) = b * e - f := by
  dsimp only
  have hB2 : 2 * halfSumRing (1 / 2 : ℚ) 2 X + X = X ^ 2 :=
    two_mul_halfSumRing_add_self two_mul_half_rat 2 X
  have hband1 := sHat_twoTerm_absorb_rat 4 X b e
  dsimp only at hband1
  have hband2 : c * sHat (halfSumRing (1 / 2 : ℚ) 2 X + (1 - d / c) / 2)
      (halfSumRing (1 / 2 : ℚ) 2 X + X - (1 - d / c) / 2) = c * X ^ 3 + d * X ^ 2 := by
    have hs := sHat_slide_peel_ring hB2 ((1 - d / c) / 2) 0
    simp only [mul_zero, add_zero] at hs
    rw [hs]
    calc c * ((X - 2 * ((1 - d / c) / 2) + 1) * X ^ 2)
        = (c * X + c * (d / c)) * X ^ 2 := by ring
      _ = (c * X + d) * X ^ 2 := by rw [mul_div_cancel₀ d hc]
      _ = c * X ^ 3 + d * X ^ 2 := by ring
  rw [hband1, hband2]
  have hsum : (X ^ 5 + b * X ^ 4 + e * X + b * e) + (c * X ^ 3 + d * X ^ 2) =
      (X ^ 5 + b * X ^ 4 + c * X ^ 3 + d * X ^ 2 + e * X) + b * e := by ring
  rw [hsum]
  exact eq_zero_iff_add_eq_sub (X ^ 5 + b * X ^ 4 + c * X ^ 3 + d * X ^ 2 + e * X) (b * e) f

/-- Bring-Jerrard (`c = 0`) quintic two-band root equivalence over `ℚ`. -/
theorem quintic_bringJerrard_twoBand_rat_iff (X b d e f y₂ : ℚ) :
    let B4 := halfSumRing (1 / 2 : ℚ) 4 X
    X ^ 5 + b * X ^ 4 + d * X ^ 2 + e * X + f = 0 ↔
      sHat (B4 + (1 - b) / 2 + e / 2) (B4 + X - (1 - b) / 2 + e / 2) +
        d * (sHat y₂ (X - y₂) + (2 * y₂ - 1) * X) = b * e - f := by
  dsimp only
  have hband1 := sHat_twoTerm_absorb_rat 4 X b e
  dsimp only at hband1
  rw [hband1, sHat_sq_peel_ring X y₂]
  have hsum : (X ^ 5 + b * X ^ 4 + e * X + b * e) + d * X ^ 2 =
      (X ^ 5 + b * X ^ 4 + d * X ^ 2 + e * X) + b * e := by ring
  rw [hsum]
  exact eq_zero_iff_add_eq_sub (X ^ 5 + b * X ^ 4 + d * X ^ 2 + e * X) (b * e) f

/-- Canonical Bring-Jerrard quintic `X^5 - X - 1 = 0` collapses to a single `sHat` band `= 1`. -/
theorem quintic_bringJerrard_canonical_iff (X : ℚ) :
    X ^ 5 - X - 1 = 0 ↔
      sHat (halfSumRing (1 / 2 : ℚ) 4 X) (halfSumRing (1 / 2 : ℚ) 4 X + X - 1) = 1 := by
  have h := quintic_bringJerrard_twoBand_rat_iff X 0 0 (-1) (-1) (1 / 2 : ℚ)
  dsimp only at h
  have hlhs : X ^ 5 - X - 1 = X ^ 5 + 0 * X ^ 4 + 0 * X ^ 2 + -1 * X + -1 := by ring
  have hu : halfSumRing (1 / 2 : ℚ) 4 X + (1 - (0 : ℚ)) / 2 + (-1 : ℚ) / 2 =
      halfSumRing (1 / 2 : ℚ) 4 X := by ring
  have hv : halfSumRing (1 / 2 : ℚ) 4 X + X - (1 - (0 : ℚ)) / 2 + (-1 : ℚ) / 2 =
      halfSumRing (1 / 2 : ℚ) 4 X + X - 1 := by ring
  have hconst : (0 : ℚ) * (-1) - (-1) = 1 := by norm_num
  rw [hlhs, h, hu, hv, zero_mul, add_zero, hconst]

-- Section 4: Constructive All-Degree Multi-Band Representation (`∀ d ≥ 2`, `ℚ`)

/-- Single weighted `sHat` band evaluation `w * sHat a b`. -/
def sHatBandEval (w a b : ℚ) : ℚ := w * sHat a b

/-- Evaluation of a finite list of weighted `sHat` bands. -/
def evalBandList (L : List (ℚ × ℚ × ℚ)) : ℚ :=
  (L.map (fun t => sHatBandEval t.1 t.2.1 t.2.2)).sum

private theorem evalBandList_cons (t : ℚ × ℚ × ℚ) (L : List (ℚ × ℚ × ℚ)) :
    evalBandList (t :: L) = sHatBandEval t.1 t.2.1 t.2.2 + evalBandList L := by
  simp [evalBandList]

private theorem evalBandList_singleton (t : ℚ × ℚ × ℚ) :
    evalBandList [t] = sHatBandEval t.1 t.2.1 t.2.2 := by
  simp [evalBandList]

/-- Explicit purely constructive single band encoding `cHi * X ^ (k + 2) + cLo * X ^ (k + 1)`. -/
def pairBand (k : ℕ) (cHi cLo X : ℚ) : ℚ × ℚ × ℚ :=
  if cHi = 0 then
    let B := halfSumRing (1 / 2 : ℚ) k X
    (cLo, B + 1 / 2, B + X - 1 / 2)
  else
    let B := halfSumRing (1 / 2 : ℚ) (k + 1) X
    let y := (1 - cLo / cHi) / 2
    (cHi, B + y, B + X - y)

/-- Exact evaluation of `pairBand k cHi cLo X` for every `k : ℕ`. -/
theorem pairBand_eval_eq (k : ℕ) (cHi cLo X : ℚ) :
    let t := pairBand k cHi cLo X
    sHatBandEval t.1 t.2.1 t.2.2 = cHi * X ^ (k + 2) + cLo * X ^ (k + 1) := by
  dsimp only [pairBand]
  split_ifs with h0
  · subst h0
    dsimp only [sHatBandEval]
    have hB : 2 * halfSumRing (1 / 2 : ℚ) k X + X = X ^ k :=
      two_mul_halfSumRing_add_self two_mul_half_rat k X
    have hs := sHat_slide_peel_ring hB (1 / 2 : ℚ) 0
    simp only [add_zero] at hs
    rw [hs, pow_succ]; ring
  · dsimp only [sHatBandEval]
    have hB : 2 * halfSumRing (1 / 2 : ℚ) (k + 1) X + X = X ^ (k + 1) :=
      two_mul_halfSumRing_add_self two_mul_half_rat (k + 1) X
    have hs := sHat_slide_peel_ring hB ((1 - cLo / cHi) / 2) 0
    simp only [mul_zero, add_zero] at hs
    rw [hs]
    calc cHi * ((X - 2 * ((1 - cLo / cHi) / 2) + 1) * X ^ (k + 1))
        = (cHi * X + cHi * (cLo / cHi)) * X ^ (k + 1) := by ring
      _ = (cHi * X + cLo) * X ^ (k + 1) := by rw [mul_div_cancel₀ cLo h0]
      _ = cHi * X ^ (k + 2) + cLo * X ^ (k + 1) := by rw [pow_succ]; ring

/-- Structurally recursive band list for the interior terms `∑ k ∈ range m, a (k + 2) * X ^ (k + 2)`. -/
def middleBandList (a : ℕ → ℚ) (X : ℚ) : ℕ → List (ℚ × ℚ × ℚ)
  | 0 => []
  | 1 => [pairBand 1 0 (a 2) X]
  | r + 2 => pairBand (r + 1) (a (r + 3)) (a (r + 2)) X :: middleBandList a X r

/-- Exact band count of `middleBandList a X m`: always `(m + 1) / 2`. -/
theorem middleBandList_length (a : ℕ → ℚ) (X : ℚ) :
    ∀ m : ℕ, (middleBandList a X m).length = (m + 1) / 2
  | 0 => rfl
  | 1 => rfl
  | r + 2 => by
      simp only [middleBandList, List.length_cons, middleBandList_length a X r]
      have hdiv : (r + 1 + 2) / 2 = (r + 1) / 2 + 1 := Nat.add_div_right (r + 1) (Nat.succ_pos 1)
      simpa [Nat.add_assoc] using hdiv.symm

/-- Exact evaluation of `middleBandList a X m` matching the interior polynomial sum. -/
theorem middleBandList_eval_eq (a : ℕ → ℚ) (X : ℚ) :
    ∀ m : ℕ, evalBandList (middleBandList a X m) =
      ∑ k ∈ Finset.range m, a (k + 2) * X ^ (k + 2)
  | 0 => by simp [middleBandList, evalBandList]
  | 1 => by
      rw [middleBandList, evalBandList_singleton, Finset.sum_range_one]
      have hp := pairBand_eval_eq 1 0 (a 2) X
      dsimp only at hp
      rw [hp]; ring
  | r + 2 => by
      rw [middleBandList, evalBandList_cons, middleBandList_eval_eq a X r]
      have hp := pairBand_eval_eq (r + 1) (a (r + 3)) (a (r + 2)) X
      dsimp only at hp
      rw [hp, Finset.sum_range_succ, Finset.sum_range_succ]; ring

/-- Constructive explicit band list for any monic degree-`d` polynomial (`d ≥ 2`). -/
def monicBandList (d : ℕ) (a : ℕ → ℚ) (X : ℚ) : List (ℚ × ℚ × ℚ) :=
  match d with
  | 0 => []
  | 1 => []
  | 2 => [(1, (1 - a 1) / 2, X - (1 - a 1) / 2)]
  | m + 3 =>
      let B := halfSumRing (1 / 2 : ℚ) (m + 2) X
      let u := B + (1 - a (m + 2)) / 2 + a 1 / 2
      let v := B + X - (1 - a (m + 2)) / 2 + a 1 / 2
      (1, u, v) :: middleBandList a X m

/-- Explicit `X`-independent constant offset for the constructive monic band decomposition. -/
def monicBandConst (d : ℕ) (a : ℕ → ℚ) : ℚ :=
  match d with
  | 0 => 0
  | 1 => 0
  | 2 => a 0
  | m + 3 => a 0 - a (m + 2) * a 1

/-- Exact band-count bound: `(monicBandList d a X).length = d / 2` for every `d ≥ 2`. -/
theorem monicBandList_length_eq {d : ℕ} (hd : 2 ≤ d) (a : ℕ → ℚ) (X : ℚ) :
    (monicBandList d a X).length = d / 2 := by
  match d, hd with
  | 0, h => exact False.elim (Nat.not_succ_le_zero 1 h)
  | 1, h => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h))
  | 2, _ => rfl
  | m + 3, _ =>
      simp only [monicBandList, List.length_cons, middleBandList_length a X m]
      have hdiv : (m + 1 + 2) / 2 = (m + 1) / 2 + 1 := Nat.add_div_right (m + 1) (Nat.succ_pos 1)
      simpa [Nat.add_assoc] using hdiv.symm

private theorem sum_range_split_low_high (a : ℕ → ℚ) (X : ℚ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 3), a j * X ^ j =
      a 0 + a 1 * X + (∑ k ∈ Finset.range m, a (k + 2) * X ^ (k + 2)) +
        a (m + 2) * X ^ (m + 2) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']; ring

/-- Exact constructive identity for `monicBandList` + `monicBandConst` (`∀ d ≥ 2`). -/
theorem monicBandList_eval_eq {d : ℕ} (hd : 2 ≤ d) (a : ℕ → ℚ) (X : ℚ) :
    X ^ d + ∑ j ∈ Finset.range d, a j * X ^ j =
      evalBandList (monicBandList d a X) + monicBandConst d a := by
  match d, hd with
  | 0, h => exact False.elim (Nat.not_succ_le_zero 1 h)
  | 1, h => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h))
  | 2, _ =>
      rw [monicBandList, monicBandConst, evalBandList_singleton,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      dsimp only [sHatBandEval]; unfold sHat; ring
  | m + 3, _ =>
      simp only [monicBandList, monicBandConst, evalBandList_cons, sHatBandEval]
      rw [middleBandList_eval_eq a X m, sum_range_split_low_high a X m]
      have htop := sHat_twoTerm_absorb_rat (m + 2) X (a (m + 2)) (a 1)
      dsimp only at htop
      rw [htop]; ring

/-- General all-degree (`∀ d ≥ 2`) constructive multi-band polynomial collapse over `ℚ`. -/
theorem monic_all_degree_multiBand_collapse_rat {d : ℕ} (hd : 2 ≤ d) (a : ℕ → ℚ) :
    ∃ C : ℚ, ∀ X : ℚ, ∃ L : List (ℚ × ℚ × ℚ),
      L.length ≤ (d + 1) / 2 ∧
      X ^ d + ∑ j ∈ Finset.range d, a j * X ^ j = evalBandList L + C :=
  ⟨monicBandConst d a, fun X =>
    ⟨monicBandList d a X,
      by rw [monicBandList_length_eq hd a X]; exact Nat.div_le_div_right (Nat.le_succ d),
      monicBandList_eval_eq hd a X⟩⟩

-- Section 5: Run 21 Quintic Witness & `SAT-GUARD-3` `X^3 - 1` Band Identity

/-- Exact verification of Run 21's 5-root quintic (`X ∈ {-2, -1, 1, 2, 3}`) on the `B_4 + B_2` bridge. -/
theorem run21_classical3_quintic_twoBand_roots {X : ℚ}
    (hX : X = -2 ∨ X = -1 ∨ X = 1 ∨ X = 2 ∨ X = 3) :
    let B4 := halfSumRing (1 / 2 : ℚ) 4 X
    let B2 := halfSumRing (1 / 2 : ℚ) 2 X
    X ^ 5 - 3 * X ^ 4 - 5 * X ^ 3 + 15 * X ^ 2 + 4 * X - 12 = 0 ∧
    sHat (B4 + (1 - (-3 : ℚ)) / 2 + 4 / 2) (B4 + X - (1 - (-3 : ℚ)) / 2 + 4 / 2) +
      (-5 : ℚ) * sHat (B2 + (1 - (15 : ℚ) / (-5)) / 2) (B2 + X - (1 - (15 : ℚ) / (-5)) / 2) = 0 := by
  dsimp only
  have hpoly : X ^ 5 - 3 * X ^ 4 - 5 * X ^ 3 + 15 * X ^ 2 + 4 * X - 12 = 0 := by
    rcases hX with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hiff := quintic_twoBand_rat_iff_of_ne_zero X (-3) (-5) 15 4 (-12) (by norm_num)
  dsimp only at hiff
  have hpoly' : X ^ 5 + -3 * X ^ 4 + -5 * X ^ 3 + 15 * X ^ 2 + 4 * X + -12 = 0 := by
    calc X ^ 5 + -3 * X ^ 4 + -5 * X ^ 3 + 15 * X ^ 2 + 4 * X + -12
        = X ^ 5 - 3 * X ^ 4 - 5 * X ^ 3 + 15 * X ^ 2 + 4 * X - 12 := by ring
      _ = 0 := hpoly
  have hband := hiff.mp hpoly'
  have hrhs : (-3 : ℚ) * 4 - (-12) = 0 := by norm_num
  rw [hrhs] at hband
  exact ⟨hpoly, hband⟩

/-- `SAT-GUARD-3` integer band identity: `X^3 - X = sHat (halfSumZ X) (halfSumZ X + X - 1)`. -/
theorem satGuard3_cube_sub_self_sHat (X : ℤ) :
    X ^ 3 - X = sHat (halfSumZ X) (halfSumZ X + X - 1) := by
  unfold sHat
  calc X ^ 3 - X = X * (X ^ 2 - 1) := by ring
    _ = X * ((2 * halfSumZ X + X) - 1) := by rw [halfSumZ_two_mul_add_self X]
    _ = ((halfSumZ X + X - 1) - halfSumZ X + 1) * (halfSumZ X + (halfSumZ X + X - 1)) := by ring

/-- `SAT-GUARD-3` 3-COL cubic band equivalence: `X^3 - 1 = 0 ↔ sHat (halfSumZ X) (halfSumZ X + X - 1) + X = 1`. -/
theorem satGuard3_cube_sub_one_sHat_iff (X : ℤ) :
    X ^ 3 - 1 = 0 ↔ sHat (halfSumZ X) (halfSumZ X + X - 1) + X = 1 := by
  rw [← satGuard3_cube_sub_self_sHat X]
  exact ⟨fun h => by
      calc (X ^ 3 - X) + X = (X ^ 3 - 1) + 1 := by ring
        _ = 1 := by rw [h, zero_add],
    fun h => by
      calc X ^ 3 - 1 = ((X ^ 3 - X) + X) - 1 := by ring
        _ = 0 := by rw [h, sub_self]⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HigherDegreeTwoBandPolynomialBypassBridge
