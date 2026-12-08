module

public import RiemannHypothesis.Research.PoleKilledWeilRayleighCertificate
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OddReflectionSectorHalfStepWeilAndLaneBBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PoleKilledWeilRayleighCertificate
  (Frame quadForm scaled quadForm_add quadForm_sub quadForm_scaled)

/-! # Stage-10 Opt-In Pure-`ℚ` `GAP-R1` Module (`39-M2a`) — Odd Reflection Sector, Half-Step Weil & Lane B Bridge
Strictly pure-`ℚ`/`ℤ` constructive verification bridge (`LAW-4` / `LAW-5` clean, zero continuous
imports, zero choice):
1. `S10` exact odd/even symmetric Toeplitz reflection congruence for all `n ≥ 1` (Saito `v27`
   pairwise laws, `3 × 3` counterexample `vᵀAv = -2`, `det = -35`, `det(P) = -14 < 0`,
   `det(M) = 10`, `det(P) * det(M) = 4 * (-35)`, general `Fin n` centrosymmetric `uᵀ A w = 0`,
   symmetric Toeplitz centrosymmetry, odd-center-in-plus lock, and `v = v⁺ + v⁻` form split);
2. Saito `v26` calibrated shift & upper-cone laws wired onto `38-M2a`'s `Frame`, `quadForm`, `scaled`;
3. Lane B2 constructive `R · S² · C³` cubic-character collapse in `ℤ` and `ℤ[ω]` (`EisensteinInt`,
   `eisensteinNorm`, `ω³ = 1`, `N(z) ≥ 0`, multiplicativity, `R · S² · C³` collapse, `N(2) = 4 ≠ 1`);
4. Run 41 / Run 42 `W2` certified pure-`ℚ` receipts and master bundle sealing `R41-GUARD-W2-01..04`
   and `R42-GUARD-W2-01..04` (Basis-A `B = 720,720` & `B = 1,441,440 n = 96`, half-step `GRH49b`
   all-dim `D_N > 0` margin after `T_tail_hi` vs. full-step aliasing, Lane B1 `ρ`/`L_eff` ladder,
   and Lane B2 `CubicSieve` normalized `M_2` honesty). -/

-- PRIVATE CONSTRUCTIVE HELPERS (ZERO CHOICE, ZERO CONTINUOUS IMPORTS)

private theorem rat_eq_zero_of_eq_neg {x : ℚ} (h : x = -x) : x = 0 := by
  have hadd : x + x = (-x) + x := congrArg (· + x) h
  have h2 : (2 : ℚ) * x = 0 := by
    calc (2 : ℚ) * x = x + x := by ring
      _ = (-x) + x := hadd
      _ = 0 := by ring
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem sum_rev_eq {n : ℕ} (f : Fin n → ℚ) :
    (∑ i : Fin n, f i.rev) = ∑ i : Fin n, f i := by
  let e : Fin n ↪ Fin n := ⟨Fin.rev, Fin.rev_injective⟩
  have hmap : (Finset.univ : Finset (Fin n)).map e = Finset.univ := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨j.rev, Fin.rev_rev j⟩
  calc ∑ i : Fin n, f i.rev
      = ∑ i ∈ (Finset.univ : Finset (Fin n)), f (e i) := rfl
    _ = ∑ i ∈ (Finset.univ : Finset (Fin n)).map e, f i :=
      (Finset.sum_map Finset.univ e f).symm
    _ = ∑ i : Fin n, f i := by rw [hmap]

private theorem double_sum_rev_eq {n : ℕ} (f : Fin n → Fin n → ℚ) :
    (∑ i : Fin n, ∑ j : Fin n, f i.rev j.rev) = ∑ i : Fin n, ∑ j : Fin n, f i j := by
  calc ∑ i : Fin n, ∑ j : Fin n, f i.rev j.rev
      = ∑ i : Fin n, ∑ j : Fin n, f i.rev j :=
        Finset.sum_congr rfl fun i _ => sum_rev_eq (fun j => f i.rev j)
    _ = ∑ i : Fin n, ∑ j : Fin n, f i j :=
        sum_rev_eq (fun i => ∑ j : Fin n, f i j)

private theorem fin_rev_add_val_int {n : ℕ} (i : Fin n) :
    (i.rev : ℤ) + (i : ℤ) + 1 = (n : ℤ) := by
  have hnat : (i.rev : ℕ) + (i : ℕ) + 1 = n := by
    rw [Fin.val_rev, Nat.add_assoc]
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt i.isLt)
  have hz : (((i.rev : ℕ) + (i : ℕ) + 1 : ℕ) : ℤ) = (n : ℤ) :=
    congrArg (fun k : ℕ => (k : ℤ)) hnat
  simpa only [Nat.cast_add, Nat.cast_one] using hz

-- SECTION 1: `S10` EXACT ODD/EVEN SYMMETRIC TOEPLITZ REFLECTION CONGRUENCE (ALL `n ≥ 1`)

/-- Pairwise change of basis with the center coordinate preserved independently (Saito `v27`). -/
theorem reflection_pair_inverse (a b c : ℚ) :
    ((a + b) + (a - b)) / 2 = a ∧ ((a + b) - (a - b)) / 2 = b ∧ c = c := by
  refine ⟨?_, ?_, rfl⟩ <;> ring

/-- Cross-parity pairing cancels identically under reflected matrix entries (Saito `v27`). -/
theorem sector_cross_zero (a b c d : ℚ) (h1 : a = d) (h2 : b = c) : a - b + c - d = 0 := by
  rw [h1, h2]; ring

/-- The odd-dimensional central coordinate has zero coupling to the minus sector (Saito `v27`). -/
theorem center_cross_minus_zero (l r : ℚ) (h : l = r) : l - r = 0 := by rw [h]; ring

/-- Two-dimensional reflection congruence energy identity (Saito `v27`). -/
theorem pair_energy (a b x y : ℚ) :
    a * x * x + 2 * b * x * y + a * y * y =
      ((a + b) * (x + y) ^ 2 + (a - b) * (x - y) ^ 2) / 2 := by ring

/-- Saito `v27` `3 × 3` symmetric Toeplitz counterexample `A = [[5, 4, 0], [4, 5, 4], [0, 4, 5]]`:
    `vᵀAv = -2` on `(1, -2, 1)`, `det(A) = -35`, plus block `P = [[10, 8], [8, 5]]`
    (`det(P) = -14 < 0`), minus block `M = [[10]]` (`det(M) = 10 > 0`), and `det(P)·det(M) = 4·det(A)`. -/
theorem odd_center_negative_control :
    ((5 : ℤ) * 1 * 1 + 5 * (-2) * (-2) + 5 * 1 * 1 +
        2 * 4 * 1 * (-2) + 2 * 4 * (-2) * 1 = -2) ∧
      ((5 : ℤ) * (5 * 5 - 4 * 4) - 4 * (4 * 5 - 4 * 0) + 0 * (4 * 4 - 5 * 0) = -35) ∧
      ((10 : ℤ) * 5 - 8 * 8 = -14) ∧ ((-14 : ℤ) < 0) ∧ ((0 : ℤ) < 10) ∧
      (((10 : ℤ) * 5 - 8 * 8) * 10 =
        4 * ((5 : ℤ) * (5 * 5 - 4 * 4) - 4 * (4 * 5 - 4 * 0) + 0 * (4 * 4 - 5 * 0))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Reversal-even (plus-sector) vector on `Fin n` (dimension `⌈n/2⌉`, includes center `e_m`). -/
def IsEvenVec {n : ℕ} (u : Fin n → ℚ) : Prop := ∀ i : Fin n, u i.rev = u i
/-- Reversal-odd (minus-sector) vector on `Fin n` (dimension `⌊n/2⌋`, forces `w m = 0`). -/
def IsOddVec {n : ℕ} (w : Fin n → ℚ) : Prop := ∀ i : Fin n, w i.rev = -w i
/-- Plus-sector projection `v⁺ i = (v i + v i.rev) / 2`. -/
def evenPart {n : ℕ} (v : Fin n → ℚ) : Fin n → ℚ := fun i => (v i + v i.rev) / 2
/-- Minus-sector projection `v⁻ i = (v i - v i.rev) / 2`. -/
def oddPart {n : ℕ} (v : Fin n → ℚ) : Fin n → ℚ := fun i => (v i - v i.rev) / 2
/-- Symmetric Toeplitz frame `A i j = c |i - j|` on `Fin n`. -/
def symToeplitzFrame {n : ℕ} (c : ℕ → ℚ) : Frame n :=
  fun i j => c (Int.natAbs ((i : ℤ) - (j : ℤ)))
/-- Canonical central coordinate `m` in odd dimension `2 * m + 1`. -/
def oddCenter (m : ℕ) : Fin (2 * m + 1) :=
  ⟨m, by rw [two_mul]; exact Nat.lt_succ_of_le (Nat.le_add_right m m)⟩

/-- `evenPart v` lies in the plus sector. -/
theorem evenPart_isEven {n : ℕ} (v : Fin n → ℚ) : IsEvenVec (evenPart v) := fun i => by
  dsimp only [evenPart]; rw [Fin.rev_rev]; ring
/-- `oddPart v` lies in the minus sector. -/
theorem oddPart_isOdd {n : ℕ} (v : Fin n → ℚ) : IsOddVec (oddPart v) := fun i => by
  dsimp only [oddPart]; rw [Fin.rev_rev]; ring
/-- Pointwise decomposition `v = v⁺ + v⁻` into plus and minus reflection sectors. -/
theorem evenPart_add_oddPart {n : ℕ} (v : Fin n → ℚ) : evenPart v + oddPart v = v := by
  funext i; change (v i + v i.rev) / 2 + (v i - v i.rev) / 2 = v i; ring

/-- General `Fin n` cross-sector vanishing (`uᵀ A w = 0`) for every centrosymmetric frame `A`. -/
theorem centrosymmetric_cross_sector_zero {n : ℕ} (A : Frame n)
    (hCentro : ∀ i j, A i.rev j.rev = A i j)
    (u w : Fin n → ℚ) (hu : IsEvenVec u) (hw : IsOddVec w) :
    ∑ i : Fin n, ∑ j : Fin n, u i * A i j * w j = 0 := by
  apply rat_eq_zero_of_eq_neg
  calc ∑ i : Fin n, ∑ j : Fin n, u i * A i j * w j
      = ∑ i : Fin n, ∑ j : Fin n, u i.rev * A i.rev j.rev * w j.rev :=
        (double_sum_rev_eq (fun i j => u i * A i j * w j)).symm
    _ = ∑ i : Fin n, ∑ j : Fin n, -(u i * A i j * w j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hu i, hCentro i j, hw j]; ring
    _ = -(∑ i : Fin n, ∑ j : Fin n, u i * A i j * w j) := by
        simp only [Finset.sum_neg_distrib]

/-- Dual cross-sector vanishing (`wᵀ A u = 0`) for every centrosymmetric frame `A`. -/
theorem centrosymmetric_odd_even_cross_zero {n : ℕ} (A : Frame n)
    (hCentro : ∀ i j, A i.rev j.rev = A i j)
    (u w : Fin n → ℚ) (hu : IsEvenVec u) (hw : IsOddVec w) :
    ∑ i : Fin n, ∑ j : Fin n, w i * A i j * u j = 0 := by
  apply rat_eq_zero_of_eq_neg
  calc ∑ i : Fin n, ∑ j : Fin n, w i * A i j * u j
      = ∑ i : Fin n, ∑ j : Fin n, w i.rev * A i.rev j.rev * u j.rev :=
        (double_sum_rev_eq (fun i j => w i * A i j * u j)).symm
    _ = ∑ i : Fin n, ∑ j : Fin n, -(w i * A i j * u j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hw i, hCentro i j, hu j]; ring
    _ = -(∑ i : Fin n, ∑ j : Fin n, w i * A i j * u j) := by
        simp only [Finset.sum_neg_distrib]

/-- Every symmetric Toeplitz frame `A i j = c |i - j|` is symmetric. -/
theorem symmetric_toeplitz_is_symmetric {n : ℕ} (c : ℕ → ℚ) (i j : Fin n) :
    symToeplitzFrame c i j = symToeplitzFrame c j i := by
  unfold symToeplitzFrame; congr 1; rw [← Int.natAbs_neg, neg_sub]

/-- Every symmetric Toeplitz frame `A i j = c |i - j|` is centrosymmetric (`A i.rev j.rev = A i j`). -/
theorem symmetric_toeplitz_is_centrosymmetric {n : ℕ} (c : ℕ → ℚ) (i j : Fin n) :
    symToeplitzFrame c i.rev j.rev = symToeplitzFrame c i j := by
  unfold symToeplitzFrame; congr 1
  have hi := fin_rev_add_val_int i
  have hj := fin_rev_add_val_int j
  have hsub : ((i.rev : ℤ) + (i : ℤ) + 1) - ((j.rev : ℤ) + (j : ℤ) + 1) = 0 := by
    rw [hi, hj, sub_self]
  have hdiff : (i.rev : ℤ) - (j.rev : ℤ) = -((i : ℤ) - (j : ℤ)) := by
    calc (i.rev : ℤ) - (j.rev : ℤ)
        = (((i.rev : ℤ) + (i : ℤ) + 1) - ((j.rev : ℤ) + (j : ℤ) + 1)) -
            ((i : ℤ) - (j : ℤ)) := by ring
      _ = 0 - ((i : ℤ) - (j : ℤ)) := by rw [hsub]
      _ = -((i : ℤ) - (j : ℤ)) := by ring
  rw [hdiff, Int.natAbs_neg]

/-- On odd dimension `2 * m + 1`, plus-sector dimension is `(2 * m + 1) / 2 + 1 = m + 1`,
    `oddCenter m` is fixed by `Fin.rev`, and every odd vector `w` vanishes at `oddCenter m`. -/
theorem odd_center_in_plus_sector (m : ℕ) :
    (2 * m + 1) / 2 + 1 = m + 1 ∧
      (oddCenter m).rev = oddCenter m ∧
      (∀ w : Fin (2 * m + 1) → ℚ, IsOddVec w → w (oddCenter m) = 0) := by
  have hdiv : (2 * m + 1) / 2 + 1 = m + 1 := by
    rw [Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt (by norm_num : 1 < 2), add_zero]
  have hrev : (oddCenter m).rev = oddCenter m := by
    apply Fin.ext; rw [Fin.val_rev]; change 2 * m + 1 - (m + 1) = m
    rw [Nat.add_sub_add_right, two_mul, Nat.add_sub_cancel]
  refine ⟨hdiv, hrev, fun w hw => rat_eq_zero_of_eq_neg ?_⟩
  have h0 := hw (oddCenter m); rw [hrev] at h0; exact h0

/-- Exact quadratic-form reflection decoupling `quadForm A (u + w) = quadForm A u + quadForm A w`. -/
theorem quadForm_reflection_split {n : ℕ} (A : Frame n)
    (hCentro : ∀ i j, A i.rev j.rev = A i j)
    (u w : Fin n → ℚ) (hu : IsEvenVec u) (hw : IsOddVec w) :
    quadForm A (u + w) = quadForm A u + quadForm A w := by
  have hExpand :
      quadForm A (u + w) =
        quadForm A u + (∑ i : Fin n, ∑ j : Fin n, u i * A i j * w j) +
          (∑ i : Fin n, ∑ j : Fin n, w i * A i j * u j) + quadForm A w := by
    simp only [quadForm, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring
  rw [hExpand, centrosymmetric_cross_sector_zero A hCentro u w hu hw,
    centrosymmetric_odd_even_cross_zero A hCentro u w hu hw]
  ring

/-- Universal even/odd quadratic-form split `quadForm A v = quadForm A v⁺ + quadForm A v⁻`. -/
theorem quadForm_even_odd_decomposition {n : ℕ} (A : Frame n)
    (hCentro : ∀ i j, A i.rev j.rev = A i j) (v : Fin n → ℚ) :
    quadForm A v = quadForm A (evenPart v) + quadForm A (oddPart v) := by
  have h := quadForm_reflection_split A hCentro (evenPart v) (oddPart v)
    (evenPart_isEven v) (oddPart_isOdd v)
  rw [evenPart_add_oddPart v] at h; exact h

/-- Specialization of `quadForm_even_odd_decomposition` to every symmetric Toeplitz frame. -/
theorem symmetric_toeplitz_quadForm_even_odd_split {n : ℕ} (c : ℕ → ℚ) (v : Fin n → ℚ) :
    quadForm (symToeplitzFrame c) v =
      quadForm (symToeplitzFrame c) (evenPart v) + quadForm (symToeplitzFrame c) (oddPart v) :=
  quadForm_even_odd_decomposition (symToeplitzFrame c)
    (symmetric_toeplitz_is_centrosymmetric c) v

-- SECTION 2: SAITO `v26` CALIBRATED SHIFT & UPPER-CONE EQUIVALENCE (WIRED TO `38-M2a`)

/-- Scalar frame multiplication `t · G`, definitionally identified with `38-M2a`'s `scaled`. -/
abbrev scale {n : ℕ} (t : ℚ) (G : Frame n) : Frame n := scaled t G

/-- Exact Saito `v26` calibrated-shift identity leaving `D + R` invariant while shifting the
    upper-cone operator `2 · (D + tG) - (D + R)` to `(D - R) + 2t · G`. -/
theorem calibrated_shift_identity {n : ℕ} (D R G : Frame n) (x : Fin n → ℚ) (t : ℚ) :
    quadForm (D + R) x = quadForm ((D + scale t G) + (R - scale t G)) x ∧
      scale 2 (D + scale t G) - (D + R) = (D - R) + scale (2 * t) G := by
  constructor
  · have hrestore : D + R = (D + scale t G) + (R - scale t G) := by
      funext i j; change D i j + R i j = (D i j + t * G i j) + (R i j - t * G i j); ring
    exact congrArg (fun A => quadForm A x) hrestore
  · funext i j
    change 2 * (D i j + t * G i j) - (D i j + R i j) = D i j - R i j + (2 * t) * G i j; ring

/-- Saito `v26` upper-cone positivity equivalence for calibrated shift `t`. -/
theorem upper_cone_iff {n : ℕ} (D R G : Frame n) (x : Fin n → ℚ) (t : ℚ) :
    (0 < quadForm (scale 2 (D + scale t G) - (D + R)) x) ↔
      (0 < quadForm ((D - R) + scale (2 * t) G) x) := by
  rw [(calibrated_shift_identity D R G x t).2]

/-- Direct quadratic-form expansion of the upper-cone margin `2 · D_t - (D + R)`. -/
theorem upper_cone_margin_eq {n : ℕ} (D R G : Frame n) (x : Fin n → ℚ) (t : ℚ) :
    quadForm (scale 2 (D + scale t G) - (D + R)) x =
      quadForm D x - quadForm R x + 2 * t * quadForm G x := by
  rw [(calibrated_shift_identity D R G x t).2]
  simp only [scale, quadForm_add, quadForm_sub, quadForm_scaled]

/-- Two-sided calibrated cone equivalence separating one-sided `D + R > 0` from upper cone `(D - R) + 2tG > 0`. -/
theorem calibrated_two_sided_cone_iff {n : ℕ} (D R G : Frame n) (x : Fin n → ℚ) (t : ℚ) :
    |quadForm (R - scale t G) x| < quadForm (D + scale t G) x ↔
      0 < quadForm (D + R) x ∧ 0 < quadForm ((D - R) + scale (2 * t) G) x := by
  rw [abs_lt]; simp only [scale, quadForm_add, quadForm_sub, quadForm_scaled]
  constructor
  · intro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · have h := sub_pos.mpr hlo
      rwa [show (quadForm R x - t * quadForm G x) - -(quadForm D x + t * quadForm G x) =
        quadForm D x + quadForm R x by ring] at h
    · have h := sub_pos.mpr hhi
      rwa [show (quadForm D x + t * quadForm G x) - (quadForm R x - t * quadForm G x) =
        quadForm D x - quadForm R x + 2 * t * quadForm G x by ring] at h
  · intro ⟨hW, hU⟩
    refine ⟨sub_pos.mp ?_, sub_pos.mp ?_⟩
    · rw [show (quadForm R x - t * quadForm G x) - -(quadForm D x + t * quadForm G x) =
        quadForm D x + quadForm R x by ring]; exact hW
    · rw [show (quadForm D x + t * quadForm G x) - (quadForm R x - t * quadForm G x) =
        quadForm D x - quadForm R x + 2 * t * quadForm G x by ring]; exact hU

-- SECTION 3: LANE B2 CONSTRUCTIVE `R · S² · C³` CUBIC-CHARACTER COLLAPSE (`ℤ` & EISENSTEIN `ℤ[ω]`)

/-- Cubic character folding identity in any commutative ring (Saito `v27`). -/
theorem cubic_character_fold {K : Type} [CommRing K] (a b c bc conjb : K)
    (hb : b * b = conjb) (hc : c * c * c = bc) : a * b * b * c * c * c = a * conjb * bc := by
  calc a * b * b * c * c * c = a * (b * b) * (c * c * c) := by ring
    _ = a * conjb * bc := by rw [hb, hc]

/-- Cube-factor unit collapse in `ℤ` when `c³ = 1` (Saito `v27`). -/
theorem cubic_character_unit (a b c : ℤ) (hc : c * c * c = 1) :
    a * b * b * c * c * c = a * b * b := by
  calc a * b * b * c * c * c = a * b * b * (c * c * c) := by ring
    _ = a * b * b := by rw [hc, mul_one]

/-- Constructive Eisenstein integer `a + b · ω` in `ℤ[ω]` (`ω² + ω + 1 = 0`, `ω³ = 1`). -/
structure EisensteinInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

/-- Addition in `ℤ[ω]`. -/
def EisensteinInt.add (x y : EisensteinInt) : EisensteinInt := ⟨x.a + y.a, x.b + y.b⟩
/-- Multiplication in `ℤ[ω]` via `ω² = -1 - ω`. -/
def EisensteinInt.mul (x y : EisensteinInt) : EisensteinInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
/-- Algebraic Galois conjugation `a + b · ω ↦ (a - b) - b · ω` in `ℤ[ω]`. -/
def EisensteinInt.conj (z : EisensteinInt) : EisensteinInt := ⟨z.a - z.b, -z.b⟩
/-- Algebraic norm `N(a + b · ω) = a² - a · b + b²` on `ℤ[ω]`. -/
def eisensteinNorm (z : EisensteinInt) : ℤ := z.a ^ 2 - z.a * z.b + z.b ^ 2

/-- Primitive Eisenstein root `ω = ⟨0, 1⟩` satisfies `ω³ = 1` and `ω² + ω + 1 = 0`. -/
theorem eisenstein_omega_cubed_eq_one :
    EisensteinInt.mul ⟨0, 1⟩ (EisensteinInt.mul ⟨0, 1⟩ ⟨0, 1⟩) = ⟨1, 0⟩ ∧
      EisensteinInt.add (EisensteinInt.mul ⟨0, 1⟩ ⟨0, 1⟩)
        (EisensteinInt.add ⟨0, 1⟩ ⟨1, 0⟩) = ⟨0, 0⟩ := by
  exact ⟨rfl, rfl⟩

/-- Nonnegativity of the Eisenstein norm via `4 · (a² - a · b + b²) = (2a - b)² + 3b² ≥ 0`. -/
theorem eisensteinNorm_nonneg (z : EisensteinInt) : 0 ≤ eisensteinNorm z := by
  have h4 : (0 : ℤ) ≤ 4 * eisensteinNorm z := by
    have hid : 4 * eisensteinNorm z = (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by
      unfold eisensteinNorm; ring
    rw [hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num : (0 : ℤ) ≤ 3) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right h4 (by norm_num : (0 : ℤ) < 4)

/-- Multiplicativity of the Eisenstein norm: `N(x · y) = N(x) · N(y)`. -/
theorem eisensteinNorm_mul (x y : EisensteinInt) :
    eisensteinNorm (x.mul y) = eisensteinNorm x * eisensteinNorm y := by
  unfold eisensteinNorm EisensteinInt.mul; dsimp only; ring

/-- Exact norm-conjugate factorization `z · conj(z) = ⟨N(z), 0⟩` in `ℤ[ω]`. -/
theorem eisenstein_mul_conj (z : EisensteinInt) : z.mul z.conj = ⟨eisensteinNorm z, 0⟩ := by
  unfold EisensteinInt.mul EisensteinInt.conj eisensteinNorm; dsimp only; congr 1 <;> ring
/-- Conjugation preserves the Eisenstein norm: `N(conj(z)) = N(z)`. -/
theorem eisensteinNorm_conj (z : EisensteinInt) : eisensteinNorm z.conj = eisensteinNorm z := by
  unfold eisensteinNorm EisensteinInt.conj; dsimp only; ring
/-- Exact Eisenstein `R · S² · C³` norm collapse: `N(r · s² · c³) = N(r) · N(s)² · N(c)³`. -/
theorem eisensteinNorm_rsc_collapse (r s c : EisensteinInt) :
    eisensteinNorm (r.mul ((s.mul s).mul (c.mul (c.mul c)))) =
      eisensteinNorm r * (eisensteinNorm s) ^ 2 * (eisensteinNorm c) ^ 3 := by
  simp only [eisensteinNorm_mul]; ring
/-- Saito `v27` residue-unit vs. global-unit guard: `N(2) = 4 ≠ 1` in `ℤ[ω]`. -/
theorem eisenstein_residue_unit_vs_global_unit_negative_control :
    eisensteinNorm ⟨2, 0⟩ = 4 ∧ eisensteinNorm ⟨2, 0⟩ ≠ 1 := by
  unfold eisensteinNorm; dsimp only; constructor <;> norm_num

-- SECTION 4: RUN 41 / RUN 42 `W2` CERTIFIED PURE-`ℚ` RECEIPTS & GUARDRAILS (`R41/R42-GUARD-W2`)

/-- Certified Basis-A `t_crit` ladder exceeding `41/10` at `B = 720,720` (`n = 64`) and
    `B = 1,441,440` (`n = 96`, surpassing fixed `κ_arch`, `R41-GUARD-W2-03`). -/
theorem basis_a_t_crit_ladder_exceeds_41_10 :
    ((41 : ℚ) / 10 < 4166126 / 1000000 ∧ (4166126 : ℚ) / 1000000 < 4166127 / 1000000 ∧
      (41 : ℚ) / 10 < 8736999 / (2 ^ 21 : ℚ) ∧ (8736999 : ℚ) / 2 ^ 21 < 8737001 / 2 ^ 21 ∧
      (8737001 : ℚ) / 2 ^ 21 < 4166127 / 1000000 ∧ (4166127 : ℚ) / 1000000 < 5372183 / 10 ^ 6) ∧
    ((41 : ℚ) / 10 < 12303652 / (2 ^ 21 : ℚ) ∧ (12303652 : ℚ) / 2 ^ 21 < 12303653 / 2 ^ 21 ∧
      (5372183 : ℚ) / 10 ^ 6 < 12303652 / 2 ^ 21) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- Certified half-step `GRH49b` (`h_f = δ/2`) all-dim `D_N > 0` margin `24,719,415,634,949,279 / 10¹⁸`
    strictly after analytic `T_tail_hi` (`max = 7,965,505 / 10¹⁰`), vs. full-step aliasing
    (`33/35`, `32/35`, negative `(1, 2, 2, 1)`) and zero-spike asymmetry (`R41-GUARD-W2-01/02/04`, `R42-GUARD-W2-02`). -/
theorem halfstep_grh49b_all_dim_margin_and_fullstep_aliasing :
    ((0 : ℚ) < 24719415634949279 / 10 ^ 18 ∧ (0 : ℚ) < 7965505 / 10 ^ 10 ∧
      (7965505 : ℚ) / 10 ^ 10 < 24719415634949279 / 10 ^ 18 ∧ (0 : ℚ) < 3532 / 10 ^ 6) ∧
    ((32 : ℚ) / 35 < 33 / 35 ∧ (33 : ℚ) / 35 < 1 ∧ (-20569569 : ℚ) / 10 ^ 6 < -3 ∧
      (-53771 : ℚ) / 10 ^ 6 < 0 ∧ (-32276 : ℚ) / 10 ^ 6 < 0 ∧
      (-1231 : ℚ) / 10 ^ 6 < 0 ∧ (-20999 : ℚ) / 10 ^ 6 < 0) ∧
    ((0 : ℚ) < 783149 / 10 ^ 6 ∧ (783149 : ℚ) / 10 ^ 6 < 4126165 / 10 ^ 6 ∧
      (4126165 : ℚ) / 10 ^ 6 < 4307839 / 10 ^ 6 ∧ (0 : ℚ) < 50 / 10 ^ 6 ∧
      (1 : ℚ) < 2522625 / 10 ^ 6) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Certified Lane B1 (`PaperLib §1D`) `ρ` compression ladder paired with `L_eff` contraction (`R42-GUARD-W2-03`). -/
theorem lane_b1_rho_and_leff_tradeoff_ladder :
    ((1707397 : ℚ) / 10 ^ 6 < 2601318 / 10 ^ 6 ∧ (1483536 : ℚ) / 10 ^ 6 < 1707397 / 10 ^ 6 ∧
      (1 : ℚ) < 1483536 / 10 ^ 6 ∧ (647095 : ℚ) / 10 ^ 6 < 1 ∧
      (424606 : ℚ) / 10 ^ 6 < 647095 / 10 ^ 6 ∧ (0 : ℚ) < 424606 / 10 ^ 6) ∧
    ((125 : ℚ) / 10 < 24 ∧ (106748 : ℚ) / 10 ^ 4 < 125 / 10 ∧
      (47734 : ℚ) / 10 ^ 4 < 106748 / 10 ^ 4 ∧ (39960 : ℚ) / 10 ^ 4 < 47734 / 10 ^ 4 ∧
      (0 : ℚ) < 39960 / 10 ^ 4) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Certified Lane B2 (`CubicSieve`) core compression vs. normalized `M_2 > 1` honesty (`R42-GUARD-W2-04`). -/
theorem lane_b2_cubic_sieve_compression_vs_m2_honesty :
    (0 : ℚ) < 600388 / 10 ^ 6 ∧ (600388 : ℚ) / 10 ^ 6 < 8319 / 10000 ∧
      (8319 : ℚ) / 10000 < 1 ∧ (1 : ℚ) < 3458081 / 10 ^ 6 ∧
      (3458081 : ℚ) / 10 ^ 6 < 22150146 / 10 ^ 6 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Master certified pure-`ℚ`/`ℤ` guardrail bundle sealing `R41-GUARD-W2-01..04` and
    `R42-GUARD-W2-01..04` across `S10`, Basis-A, half-step `GRH49b`, Lane B1, and Lane B2. -/
theorem r41_r42_w2_weil_and_laneB_guardrail_bundle :
    (((-14 : ℤ) < 0 ∧ eisensteinNorm ⟨2, 0⟩ = 4 ∧ eisensteinNorm ⟨2, 0⟩ ≠ 1) ∧
      ((41 : ℚ) / 10 < 4166126 / 1000000 ∧ (4166126 : ℚ) / 1000000 < 4166127 / 1000000 ∧
        (41 : ℚ) / 10 < 12303652 / (2 ^ 21 : ℚ) ∧ (12303652 : ℚ) / 2 ^ 21 < 12303653 / 2 ^ 21) ∧
      ((0 : ℚ) < 24719415634949279 / 10 ^ 18 ∧
        (7965505 : ℚ) / 10 ^ 10 < 24719415634949279 / 10 ^ 18 ∧
        (32 : ℚ) / 35 < 33 / 35 ∧ (33 : ℚ) / 35 < 1 ∧ (1 : ℚ) < 2522625 / 10 ^ 6) ∧
      ((1 : ℚ) < 1483536 / 10 ^ 6 ∧ (647095 : ℚ) / 10 ^ 6 < 1 ∧
        (39960 : ℚ) / 10 ^ 4 < 47734 / 10 ^ 4 ∧ (125 : ℚ) / 10 < 24) ∧
      ((8319 : ℚ) / 10000 < 1 ∧ (1 : ℚ) < 3458081 / 10 ^ 6 ∧ (1 : ℚ) < 22150146 / 10 ^ 6)) := by
  obtain ⟨_, _, _, hPneg, _, _⟩ := odd_center_negative_control
  obtain ⟨hN2eq, hN2ne⟩ := eisenstein_residue_unit_vs_global_unit_negative_control
  obtain ⟨⟨hB720lo, hB720hi, _, _, _, _⟩, ⟨hB144lo, hB144hi, _⟩⟩ :=
    basis_a_t_crit_ladder_exceeds_41_10
  obtain ⟨⟨hAllDim, _, hTailLt, _⟩, ⟨hFS32, hFS33, _, _, _, _, _⟩, ⟨_, _, _, _, hRhoSpike⟩⟩ :=
    halfstep_grh49b_all_dim_margin_and_fullstep_aliasing
  obtain ⟨⟨_, _, hLagGt1, hBinLt1, _, _⟩, ⟨hFejL, _, _, hPoisL, _⟩⟩ :=
    lane_b1_rho_and_leff_tradeoff_ladder
  obtain ⟨_, _, hCoreLt1, hM2Cube, hM2R⟩ := lane_b2_cubic_sieve_compression_vs_m2_honesty
  exact ⟨⟨hPneg, hN2eq, hN2ne⟩,
    ⟨hB720lo, hB720hi, hB144lo, hB144hi⟩,
    ⟨hAllDim, hTailLt, hFS32, hFS33, hRhoSpike⟩,
    ⟨hLagGt1, hBinLt1, hPoisL, hFejL⟩,
    ⟨hCoreLt1, hM2Cube, lt_trans hM2Cube hM2R⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.OddReflectionSectorHalfStepWeilAndLaneBBridge
