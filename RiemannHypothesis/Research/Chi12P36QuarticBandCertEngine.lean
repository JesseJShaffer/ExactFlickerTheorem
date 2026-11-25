module

public import RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
public import RiemannHypothesis.Research.Chi12P36BandCertEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36QuarticBandCertEngine

open MeasureTheory Filter Set Topology Polynomial
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36WindowNodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge

@[expose] public section

-- ============================================================================
-- `GRH17b.3`: PURE-`ℕ` `P36` QUARTIC 3-POINT BAND CERTIFIER (`L(s, χ_{+12})`)
-- ============================================================================

/-- Pure-`ℕ` cleared-denominator strict sign check for `J^{4,n}(-(p/q)/c^2)` given `P36`
    scaled moment brackets `(m0L..m4H)`. If `wantPos = true`, checks `oddHi < evenLo` (`> 0`);
    if `wantPos = false`, checks `evenHi < oddLo` (`< 0`). -/
def checkQuarticNode36 (n p q : ℕ) (wantPos : Bool)
    (m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H : ℕ) : Bool :=
  let a1 := 2 * n + 1
  let a3 := 2 * n + 3
  let a5 := 2 * n + 5
  let a7 := 2 * n + 7
  let p2 := p * p; let p3 := p2 * p; let p4 := p2 * p2
  let q2 := q * q; let q3 := q2 * q; let q4 := q2 * q2
  let w0 := 16 * a1 * a3 * a5 * a7 * q4
  let w1 := 32 * a3 * a5 * a7 * p * q3
  let w2 := 24 * a5 * a7 * p2 * q2
  let w3 := 8 * a7 * p3 * q
  let w4 := p4
  let eL := w0 * m0L + w2 * m2L + w4 * m4L
  let eH := w0 * m0H + w2 * m2H + w4 * m4H
  let oL := w1 * m1L + w3 * m3L
  let oH := w1 * m1H + w3 * m3H
  if wantPos then Nat.blt oH eL else Nat.blt eH oL

/-- Pure-`ℕ` 3-point quartic hyperbolicity check for row `n` at sample triple `(p1, p2, p3, q)`
    with `p1 > p2 > p3` and `q > 0` (so `-(p1/q)/c^2 < -(p2/q)/c^2 < -(p3/q)/c^2`). -/
def checkQuarticRow36 (n : ℕ) (nd : ℕ × ℕ × ℕ × ℕ)
    (m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H : ℕ) : Bool :=
  let (p1, p2, p3, q) := nd
  Nat.blt 0 m4L && Nat.blt 0 q && Nat.blt p2 p1 && Nat.blt p3 p2 &&
    checkQuarticNode36 n p1 q false m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H &&
    checkQuarticNode36 n p2 q true  m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H &&
    checkQuarticNode36 n p3 q false m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H

/-- Recursive pure-`ℕ` quartic band moment-list checker (checks every `ok` flag and every 5-tuple row). -/
def checkQuarticMomList (k : ℕ) : List (Bool × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | xs, [] => checkMomFlags xs
  | (ok0, b0) :: (ok1, b1) :: (ok2, b2) :: (ok3, b3) :: (ok4, b4) :: rest, nd :: ndRest =>
      ok0 && checkQuarticRow36 k nd b0.1 b0.2 b1.1 b1.2 b2.1 b2.2 b3.1 b3.2 b4.1 b4.2 &&
        checkQuarticMomList (k + 1) ((ok1, b1) :: (ok2, b2) :: (ok3, b3) :: (ok4, b4) :: rest) ndRest
  | _, _ => false

/-- Top-level pure-`ℕ` `P36` quartic band certificate checker for `L(s, χ_{+12})`. -/
def chi12CheckQuarticBandCert36 (kStart m N aN bN half_hN cNum cDen : ℕ) (u0s uts : List ℕ)
    (moms : List (Bool × ℕ × ℕ)) (nodes : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let hN := 2 * half_hN
  let hdr := Nat.blt 0 N && Nat.blt (8 * N) (2 ^ 13) && Nat.blt 0 cNum && Nat.blt 0 cDen &&
    Nat.blt aN bN && Nat.ble bN (3 * P36) && Nat.ble half_hN (P36 / 16) &&
    Nat.blt (2 * kStart) 256 && (bN - aN == 2 * N * hN) &&
    (u0s.length == m) && (uts.length == m) && (nodes.length + 4 == m)
  hdr && checkQuarticMomList kStart moms nodes

private theorem checkQuarticNode36_sound {n p q m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H : ℕ}
    {c : ℝ} {wantPos : Bool} (hc : 0 < c) (hq : 0 < q)
    (hchk : checkQuarticNode36 n p q wantPos m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H = true)
    (hb0 : (m0L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * n) * chi12Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * n) * chi12Phi u) ≤ (m0H : ℝ) / (P36 : ℝ))
    (hb1 : (m1L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 1)) * chi12Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 1)) * chi12Phi u) ≤ (m1H : ℝ) / (P36 : ℝ))
    (hb2 : (m2L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 2)) * chi12Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 2)) * chi12Phi u) ≤ (m2H : ℝ) / (P36 : ℝ))
    (hb3 : (m3L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 3)) * chi12Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 3)) * chi12Phi u) ≤ (m3H : ℝ) / (P36 : ℝ))
    (hb4 : (m4L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi12Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi12Phi u) ≤ (m4H : ℝ) / (P36 : ℝ)) :
    let x : ℝ := -(((p : ℝ) / (q : ℝ)) / c ^ 2)
    (wantPos = true → 0 < Polynomial.eval x (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n)) ∧
    (wantPos = false → Polynomial.eval x (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) < 0) := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  let S : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * k) * chi12Phi u
  have hS_eq : ∀ k : ℕ, M k = c ^ (2 * k) * S k := fun k => by
    have hfun : (fun u : ℝ => (u / c) ^ (2 * k) * chi12Phi u) = fun u => (1 / c ^ (2 * k)) * (u ^ (2 * k) * chi12Phi u) := by
      ext u; rw [div_pow]; ring
    dsimp only [M, S]; rw [hfun, integral_const_mul]
    have hc2k : c ^ (2 * k) ≠ 0 := (pow_pos hc _).ne'
    field_simp [hc2k]
  have hfac_pos : ∀ k : ℕ, (0 : ℝ) < (Nat.factorial k : ℝ) := fun k => Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hratio_step : ∀ k : ℕ,
      ((Nat.factorial (k + 1) : ℝ) / (Nat.factorial (2 * (k + 1)) : ℝ)) =
      ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) / (2 * ((2 * k + 1 : ℕ) : ℝ)) := fun k => by
    have hf1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hf2 : (Nat.factorial (2 * (k + 1)) : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hf1, hf2, show ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp [(hfac_pos k).ne', (hfac_pos (2 * k)).ne', (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity).ne',
      (show (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) by positivity).ne']
  set a1 : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set a3 : ℝ := ((2 * n + 3 : ℕ) : ℝ)
  set a5 : ℝ := ((2 * n + 5 : ℕ) : ℝ)
  set a7 : ℝ := ((2 * n + 7 : ℕ) : ℝ)
  have ha1 : 0 < a1 := by dsimp only [a1]; positivity
  have ha3 : 0 < a3 := by dsimp only [a3]; positivity
  have ha5 : 0 < a5 := by dsimp only [a5]; positivity
  have ha7 : 0 < a7 := by dsimp only [a7]; positivity
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set fn0 : ℝ := (Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)
  have hfn0_pos : 0 < fn0 := div_pos (hfac_pos n) (hfac_pos (2 * n))
  set scale : ℝ := 16 * a1 * a3 * a5 * a7 * (q : ℝ) ^ 4 * (P36 : ℝ) / (fn0 * c ^ (2 * n))
  have hP36_pos : (0 : ℝ) < (P36 : ℝ) := P36_posR
  have hscale_pos : 0 < scale := div_pos (by positivity) (mul_pos hfn0_pos (pow_pos hc _))
  set x : ℝ := -(((p : ℝ) / (q : ℝ)) / c ^ 2)
  set w0R : ℝ := 16 * a1 * a3 * a5 * a7 * (q : ℝ) ^ 4
  set w1R : ℝ := 32 * a3 * a5 * a7 * (p : ℝ) * (q : ℝ) ^ 3
  set w2R : ℝ := 24 * a5 * a7 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2
  set w3R : ℝ := 8 * a7 * (p : ℝ) ^ 3 * (q : ℝ)
  set w4R : ℝ := (p : ℝ) ^ 4
  have heval_eq : scale * Polynomial.eval x (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) =
      w0R * ((P36 : ℝ) * S n) - w1R * ((P36 : ℝ) * S (n + 1)) + w2R * ((P36 : ℝ) * S (n + 2)) -
      w3R * ((P36 : ℝ) * S (n + 3)) + w4R * ((P36 : ℝ) * S (n + 4)) := by
    rw [jensenPoly_eval_eq]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : (Nat.choose 4 0 : ℝ) = 1 := by rw [show Nat.choose 4 0 = 1 from rfl]; norm_num
    have hc1 : (Nat.choose 4 1 : ℝ) = 4 := by rw [show Nat.choose 4 1 = 4 from rfl]; norm_num
    have hc2 : (Nat.choose 4 2 : ℝ) = 6 := by rw [show Nat.choose 4 2 = 6 from rfl]; norm_num
    have hc3 : (Nat.choose 4 3 : ℝ) = 4 := by rw [show Nat.choose 4 3 = 4 from rfl]; norm_num
    have hc4 : (Nat.choose 4 4 : ℝ) = 1 := by rw [show Nat.choose 4 4 = 1 from rfl]; norm_num
    rw [hc0, hc1, hc2, hc3, hc4, Nat.add_zero]
    have hγ : ∀ k : ℕ, charPolyaJensenGamma 12 chi12Z .even0 k =
        ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * M k := fun _ => rfl
    rw [hγ n, hγ (n + 1), hγ (n + 2), hγ (n + 3), hγ (n + 4)]
    have h1 := hratio_step n
    have h2 := hratio_step (n + 1); rw [h1] at h2
    have h3 := hratio_step (n + 2); rw [h2] at h3
    have h4 := hratio_step (n + 3); rw [h3] at h4
    have h21 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = a3 := by dsimp only [a3]; push_cast; ring
    have h22 : ((2 * (n + 2) + 1 : ℕ) : ℝ) = a5 := by dsimp only [a5]; push_cast; ring
    have h23 : ((2 * (n + 3) + 1 : ℕ) : ℝ) = a7 := by dsimp only [a7]; push_cast; ring
    rw [h21] at h2 h3 h4; rw [h22] at h3 h4; rw [h23] at h4
    rw [h1, h2, h3, h4, hS_eq n, hS_eq (n + 1), hS_eq (n + 2), hS_eq (n + 3), hS_eq (n + 4)]
    have hc21 : c ^ (2 * (n + 1)) = c ^ (2 * n) * c ^ 2 := by rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    have hc22 : c ^ (2 * (n + 2)) = c ^ (2 * n) * c ^ 4 := by rw [show 2 * (n + 2) = 2 * n + 4 by ring, pow_add]
    have hc23 : c ^ (2 * (n + 3)) = c ^ (2 * n) * c ^ 6 := by rw [show 2 * (n + 3) = 2 * n + 6 by ring, pow_add]
    have hc24 : c ^ (2 * (n + 4)) = c ^ (2 * n) * c ^ 8 := by rw [show 2 * (n + 4) = 2 * n + 8 by ring, pow_add]
    rw [hc21, hc22, hc23, hc24]
    dsimp only [scale, fn0, x, w0R, w1R, w2R, w3R, w4R, a1]
    field_simp [hfn0_pos.ne', (pow_pos hc (2 * n)).ne', hc.ne', hqR.ne', ha1.ne', ha3.ne', ha5.ne', ha7.ne']
    ring
  have hPS0 : (m0L : ℝ) ≤ (P36 : ℝ) * S n ∧ (P36 : ℝ) * S n ≤ (m0H : ℝ) :=
    ⟨by have := (div_le_iff₀ P36_posR).mp hb0.1; linarith, by have := (le_div_iff₀ P36_posR).mp hb0.2; linarith⟩
  have hPS1 : (m1L : ℝ) ≤ (P36 : ℝ) * S (n + 1) ∧ (P36 : ℝ) * S (n + 1) ≤ (m1H : ℝ) :=
    ⟨by have := (div_le_iff₀ P36_posR).mp hb1.1; linarith, by have := (le_div_iff₀ P36_posR).mp hb1.2; linarith⟩
  have hPS2 : (m2L : ℝ) ≤ (P36 : ℝ) * S (n + 2) ∧ (P36 : ℝ) * S (n + 2) ≤ (m2H : ℝ) :=
    ⟨by have := (div_le_iff₀ P36_posR).mp hb2.1; linarith, by have := (le_div_iff₀ P36_posR).mp hb2.2; linarith⟩
  have hPS3 : (m3L : ℝ) ≤ (P36 : ℝ) * S (n + 3) ∧ (P36 : ℝ) * S (n + 3) ≤ (m3H : ℝ) :=
    ⟨by have := (div_le_iff₀ P36_posR).mp hb3.1; linarith, by have := (le_div_iff₀ P36_posR).mp hb3.2; linarith⟩
  have hPS4 : (m4L : ℝ) ≤ (P36 : ℝ) * S (n + 4) ∧ (P36 : ℝ) * S (n + 4) ≤ (m4H : ℝ) :=
    ⟨by have := (div_le_iff₀ P36_posR).mp hb4.1; linarith, by have := (le_div_iff₀ P36_posR).mp hb4.2; linarith⟩
  have hw0 : 0 ≤ w0R := by dsimp only [w0R]; positivity
  have hw1 : 0 ≤ w1R := by dsimp only [w1R]; positivity
  have hw2 : 0 ≤ w2R := by dsimp only [w2R]; positivity
  have hw3 : 0 ≤ w3R := by dsimp only [w3R]; positivity
  have hw4 : 0 ≤ w4R := by dsimp only [w4R]; positivity
  have hw0_eq : ((16 * (2 * n + 1) * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * (q * q * (q * q)) : ℕ) : ℝ) = w0R := by
    dsimp only [w0R, a1, a3, a5, a7]; push_cast; ring
  have hw1_eq : ((32 * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * p * (q * q * q) : ℕ) : ℝ) = w1R := by
    dsimp only [w1R, a3, a5, a7]; push_cast; ring
  have hw2_eq : ((24 * (2 * n + 5) * (2 * n + 7) * (p * p) * (q * q) : ℕ) : ℝ) = w2R := by
    dsimp only [w2R, a5, a7]; push_cast; ring
  have hw3_eq : ((8 * (2 * n + 7) * (p * p * p) * q : ℕ) : ℝ) = w3R := by
    dsimp only [w3R, a7]; push_cast; ring
  have hw4_eq : ((p * p * (p * p) : ℕ) : ℝ) = w4R := by
    dsimp only [w4R]; push_cast; ring
  have hmulC : ∀ a b : ℕ, ((a * b : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := Nat.cast_mul
  unfold checkQuarticNode36 at hchk; dsimp only at hchk
  constructor
  · intro hwp; rw [hwp] at hchk; simp only [↓reduceIte] at hchk
    have hlt : w1R * (m1H : ℝ) + w3R * (m3H : ℝ) < w0R * (m0L : ℝ) + w2R * (m2L : ℝ) + w4R * (m4L : ℝ) := by
      have hN : ((32 * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * p * (q * q * q) * m1H +
          8 * (2 * n + 7) * (p * p * p) * q * m3H : ℕ) : ℝ) <
        ((16 * (2 * n + 1) * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * (q * q * (q * q)) * m0L +
          24 * (2 * n + 5) * (2 * n + 7) * (p * p) * (q * q) * m2L + (p * p * (p * p)) * m4L : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_ble_eq_true hchk
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add,
        hmulC _ m1H, hmulC _ m3H, hmulC _ m0L, hmulC _ m2L, hmulC _ m4L,
        hw0_eq, hw1_eq, hw2_eq, hw3_eq, hw4_eq] at hN
      exact hN
    have hpos : 0 < scale * Polynomial.eval x (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
      rw [heval_eq]
      have h0' := mul_le_mul_of_nonneg_left hPS0.1 hw0
      have h1' := mul_le_mul_of_nonneg_left hPS1.2 hw1
      have h2' := mul_le_mul_of_nonneg_left hPS2.1 hw2
      have h3' := mul_le_mul_of_nonneg_left hPS3.2 hw3
      have h4' := mul_le_mul_of_nonneg_left hPS4.1 hw4
      linarith
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hscale_pos.le hle]
  · intro hwp; rw [hwp] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hlt : w0R * (m0H : ℝ) + w2R * (m2H : ℝ) + w4R * (m4H : ℝ) < w1R * (m1L : ℝ) + w3R * (m3L : ℝ) := by
      have hN : ((16 * (2 * n + 1) * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * (q * q * (q * q)) * m0H +
          24 * (2 * n + 5) * (2 * n + 7) * (p * p) * (q * q) * m2H + (p * p * (p * p)) * m4H : ℕ) : ℝ) <
        ((32 * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * p * (q * q * q) * m1L +
          8 * (2 * n + 7) * (p * p * p) * q * m3L : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_ble_eq_true hchk
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add,
        hmulC _ m0H, hmulC _ m2H, hmulC _ m4H, hmulC _ m1L, hmulC _ m3L,
        hw0_eq, hw1_eq, hw2_eq, hw3_eq, hw4_eq] at hN
      exact hN
    have hneg : scale * Polynomial.eval x (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) < 0 := by
      rw [heval_eq]
      have h0' := mul_le_mul_of_nonneg_left hPS0.2 hw0
      have h1' := mul_le_mul_of_nonneg_left hPS1.1 hw1
      have h2' := mul_le_mul_of_nonneg_left hPS2.2 hw2
      have h3' := mul_le_mul_of_nonneg_left hPS3.1 hw3
      have h4' := mul_le_mul_of_nonneg_left hPS4.2 hw4
      linarith
    by_contra hge; push Not at hge; linarith [mul_nonneg hscale_pos.le hge]

theorem chi12CheckQuarticRow36_sound {n m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H : ℕ}
    {nd : ℕ × ℕ × ℕ × ℕ} {c : ℝ} (hc : 0 < c)
    (hchk : checkQuarticRow36 n nd m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H = true)
    (hb0 : (m0L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * n) * chi12Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * n) * chi12Phi u) ≤ (m0H : ℝ) / (P36 : ℝ))
    (hb1 : (m1L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 1)) * chi12Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 1)) * chi12Phi u) ≤ (m1H : ℝ) / (P36 : ℝ))
    (hb2 : (m2L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 2)) * chi12Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 2)) * chi12Phi u) ≤ (m2H : ℝ) / (P36 : ℝ))
    (hb3 : (m3L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 3)) * chi12Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 3)) * chi12Phi u) ≤ (m3H : ℝ) / (P36 : ℝ))
    (hb4 : (m4L : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi12Phi u) ∧
           (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi12Phi u) ≤ (m4H : ℝ) / (P36 : ℝ)) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  rcases nd with ⟨p1, p2, p3, q⟩
  unfold checkQuarticRow36 at hchk; dsimp only at hchk
  obtain ⟨hchk, hn3⟩ := bool_and_split hchk
  obtain ⟨hchk, hn2⟩ := bool_and_split hchk
  obtain ⟨hchk, hn1⟩ := bool_and_split hchk
  obtain ⟨hchk, hp32⟩ := bool_and_split hchk
  obtain ⟨hchk, hp21⟩ := bool_and_split hchk
  obtain ⟨hm4_b, hq_b⟩ := bool_and_split hchk
  have hq : 0 < q := Nat.le_of_ble_eq_true hq_b
  have hm4 : 0 < m4L := Nat.le_of_ble_eq_true hm4_b
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hp12 : (p2 : ℝ) < (p1 : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hp21
  have hp23 : (p3 : ℝ) < (p2 : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hp32
  have hS4_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi12Phi u :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hm4) P36_posR) hb4.1
  have hM4_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 4)) * chi12Phi u := by
    have hfun : (fun u : ℝ => (u / c) ^ (2 * (n + 4)) * chi12Phi u) =
        fun u => (1 / c ^ (2 * (n + 4))) * (u ^ (2 * (n + 4)) * chi12Phi u) := by ext u; rw [div_pow]; ring
    rw [hfun, integral_const_mul] at hS4_pos
    have hinv : 0 < 1 / c ^ (2 * (n + 4)) := by positivity
    by_contra hle; push Not at hle; nlinarith [mul_nonpos_of_nonneg_of_nonpos hinv.le hle]
  have hγ4_pos : 0 < charPolyaJensenGamma 12 chi12Z .even0 (n + 4) :=
    mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))) hM4_pos
  have hdeg := (jensenPoly_ne_zero_and_natDegree (γ := charPolyaJensenGamma 12 chi12Z .even0) (d := 4) (n := n) hγ4_pos.ne').2
  have hlead : 0 < (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n).coeff 4 := by
    unfold jensenPoly
    change 0 < Polynomial.lcoeff ℝ 4 (∑ j ∈ Finset.range 5,
      Polynomial.C ((Nat.choose 4 j : ℝ) * charPolyaJensenGamma 12 chi12Z .even0 (n + j)) *
        (Polynomial.X : Polynomial ℝ) ^ j)
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single 4]
    · simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]; exact hγ4_pos
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by norm_num)) h
  have h1 := (checkQuarticNode36_sound hc hq hn1 hb0 hb1 hb2 hb3 hb4).2 rfl
  have h2 := (checkQuarticNode36_sound hc hq hn2 hb0 hb1 hb2 hb3 hb4).1 rfl
  have h3 := (checkQuarticNode36_sound hc hq hn3 hb0 hb1 hb2 hb3 hb4).2 rfl
  have hx12 : -(((p1 : ℝ) / (q : ℝ)) / c ^ 2) < -(((p2 : ℝ) / (q : ℝ)) / c ^ 2) :=
    neg_lt_neg (div_lt_div_of_pos_right (div_lt_div_of_pos_right hp12 hqR) (sq_pos_of_pos hc))
  have hx23 : -(((p2 : ℝ) / (q : ℝ)) / c ^ 2) < -(((p3 : ℝ) / (q : ℝ)) / c ^ 2) :=
    neg_lt_neg (div_lt_div_of_pos_right (div_lt_div_of_pos_right hp23 hqR) (sq_pos_of_pos hc))
  exact isHyperbolicRealPoly_quartic_of_three_points hdeg hlead hx12 hx23 h1 h2 h3

private theorem expPosList36_getD_q :
    ∀ (xs : List ℕ) (r : ℕ), r < xs.length →
      (expPosList36 xs).getD r (0, 0) =
        expPos36_any (2 * (xs.getD r 0 * (P36 / 100))) (2 * (xs.getD r 0 * (P36 / 100)))
  | [], _, hr => absurd hr (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, r + 1, hr => expPosList36_getD_q xs r (Nat.lt_of_succ_lt_succ hr)

private theorem buildMomFrom_length_q (f : ℕ → Bool × ℕ × ℕ) :
    ∀ i n : ℕ, (buildMomFrom f i n).length = n
  | _, 0 => rfl
  | i, n + 1 => by simp only [buildMomFrom, List.length_cons, buildMomFrom_length_q f (i + 1) n]

private theorem buildMomFrom_getD_q (f : ℕ → Bool × ℕ × ℕ) (d : Bool × ℕ × ℕ) :
    ∀ (i n r : ℕ), r < n → (buildMomFrom f i n).getD r d = f (i + r)
  | _, 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | i, _ + 1, 0, _ => by simp only [buildMomFrom, List.getD_cons_zero, Nat.add_zero]
  | i, n + 1, r + 1, hr => by
      simp only [buildMomFrom, List.getD_cons_succ]
      rw [buildMomFrom_getD_q f d (i + 1) n r (Nat.lt_of_succ_lt_succ hr)]; congr 1; ring

private theorem checkMomFlags_sound_q :
    ∀ (xs : List (Bool × ℕ × ℕ)) (r : ℕ),
      checkMomFlags xs = true → r < xs.length → (xs.getD r (false, 0, 0)).1 = true
  | [], _, _, hr => absurd hr (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => (bool_and_split h).1
  | _ :: xs, r + 1, h, hr => checkMomFlags_sound_q xs r (bool_and_split h).2 (Nat.lt_of_succ_lt_succ hr)

private theorem checkQuarticMomList_sound :
    ∀ (xs : List (Bool × ℕ × ℕ)) (nds : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ),
      checkQuarticMomList k xs nds = true →
      (∀ r : ℕ, r < xs.length → (xs.getD r (false, 0, 0)).1 = true) ∧
      (∀ r : ℕ, r < nds.length → r + 4 < xs.length →
        let b0 := (xs.getD r (false, 0, 0)).2; let b1 := (xs.getD (r + 1) (false, 0, 0)).2
        let b2 := (xs.getD (r + 2) (false, 0, 0)).2; let b3 := (xs.getD (r + 3) (false, 0, 0)).2
        let b4 := (xs.getD (r + 4) (false, 0, 0)).2
        checkQuarticRow36 (k + r) (nds.getD r (0, 0, 0, 0)) b0.1 b0.2 b1.1 b1.2 b2.1 b2.2 b3.1 b3.2 b4.1 b4.2 = true)
  | xs, [], _, h => by
      simp only [checkQuarticMomList] at h
      exact ⟨fun r hr => checkMomFlags_sound_q xs r h hr, fun _ hr _ => absurd hr (Nat.not_lt_zero _)⟩
  | (ok0, b0) :: (ok1, b1) :: (ok2, b2) :: (ok3, b3) :: (ok4, b4) :: rest, nd :: ndRest, k, h => by
      unfold checkQuarticMomList at h
      obtain ⟨hleft, hrec⟩ := bool_and_split h
      obtain ⟨hok0, hrow0⟩ := bool_and_split hleft
      have ih := checkQuarticMomList_sound ((ok1, b1) :: (ok2, b2) :: (ok3, b3) :: (ok4, b4) :: rest) ndRest (k + 1) hrec
      constructor
      · intro r hr; cases r with
        | zero => simpa only [List.getD_cons_zero] using hok0
        | succ r' => simpa only [List.getD_cons_succ] using ih.1 r' (Nat.lt_of_succ_lt_succ hr)
      · intro r hrnd hrxs; cases r with
        | zero => simpa only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] using hrow0
        | succ r' =>
            have hstep := ih.2 r' (Nat.lt_of_succ_lt_succ hrnd) (Nat.lt_of_succ_lt_succ hrxs)
            simpa only [List.getD_cons_succ, show k + 1 + r' = k + (r' + 1) by ring] using hstep
  | [], _ :: _, _, h => by simp [checkQuarticMomList] at h
  | [_], _ :: _, _, h => by simp [checkQuarticMomList] at h
  | [_, _], _ :: _, _, h => by simp [checkQuarticMomList] at h
  | [_, _, _], _ :: _, _, h => by simp [checkQuarticMomList] at h
  | [_, _, _, _], _ :: _, _, h => by simp [checkQuarticMomList] at h

/-- **MASTER `L(s, χ_{+12})` QUARTIC BAND CERTIFICATION THEOREM (`P36`):**
    Certifies EVERY degree-4 quartic Jensen row `n ∈ [kStart, kStart + m - 5]` from flat-depth
    kernel `rfl` evaluations! -/
theorem chi12_band_all_rows_deg4_hyperbolic
    {kStart m N fuel aN bN half_hN cNum cDen eA12L eA12H eA2L eA2H eL eH xBLoN e05BHiN eNegxBHiN : ℕ}
    {u0s uts sumVec : List ℕ} {e2s e2ts : List (ℕ × ℕ)} {moms : List (Bool × ℕ × ℕ)}
    {nodes : List (ℕ × ℕ × ℕ × ℕ)}
    (hfuel : 2 * N + 1 ≤ 2 ^ fuel)
    (heA12 : expPos36_any (aN / 2) ((aN + 1) / 2) = (eA12L, eA12H))
    (heA2 : expPos36_any (2 * aN) (2 * aN) = (eA2L, eA2H))
    (heH : expPos36_small half_hN half_hN = (eL, eH))
    (hsum : simpRangeVecSum N (chi12BandPacked36Win kStart m aN (2 * half_hN) cNum cDen eA12L eA12H eA2L eA2H eL eH) fuel 0 (2 * N + 1) = sumVec)
    (hbVals : (loMul36 PI12_LO36 (expPos36_any (2 * bN) (2 * bN)).1,
      (expPos36_any (bN / 2) ((bN + 1) / 2)).2) = (xBLoN, e05BHiN))
    (heNeg : (expNeg36_bracket xBLoN (xBLoN + 1)).2 = eNegxBHiN)
    (he2s : expPosList36 u0s = e2s)
    (he2ts : expPosList36 uts = e2ts)
    (hmoms : buildMomFrom
      (chi12BandMomentCert36 kStart m aN bN (2 * half_hN) cNum cDen xBLoN e05BHiN eNegxBHiN u0s uts e2s e2ts sumVec)
      0 m = moms)
    (hcert : chi12CheckQuarticBandCert36 kStart m N aN bN half_hN cNum cDen u0s uts moms nodes = true) :
    ∀ n : ℕ, kStart ≤ n → n + 4 < kStart + m →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  unfold chi12CheckQuarticBandCert36 at hcert; dsimp only at hcert
  obtain ⟨hhdr, hlistOk⟩ := bool_and_split hcert
  obtain ⟨hhdr, hnd_len_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hut_len_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hu0_len_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hBAh_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hk256_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hhh_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hb3_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hABn_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hcDen_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hcNum_b⟩ := bool_and_split hhdr; obtain ⟨hN1_b, h8N_b⟩ := bool_and_split hhdr
  have hN1 : 1 ≤ N := Nat.le_of_ble_eq_true hN1_b
  have h8N : 8 * N < 2 ^ 13 := Nat.le_of_ble_eq_true h8N_b
  have hcNum : 0 < cNum := Nat.le_of_ble_eq_true hcNum_b
  have hcDen : 0 < cDen := Nat.le_of_ble_eq_true hcDen_b
  have hABn : aN < bN := Nat.le_of_ble_eq_true hABn_b
  have hb3 : bN ≤ 3 * P36 := Nat.le_of_ble_eq_true hb3_b
  have hhh_le : half_hN ≤ P36 / 16 := Nat.le_of_ble_eq_true hhh_b
  have hk256 : 2 * kStart < 256 := Nat.le_of_ble_eq_true hk256_b
  have hBAh : bN - aN = 2 * N * (2 * half_hN) := eq_of_beq hBAh_b
  have hu0_len : u0s.length = m := eq_of_beq hu0_len_b
  have hut_len : uts.length = m := eq_of_beq hut_len_b
  have hnd_len : nodes.length + 4 = m := eq_of_beq hnd_len_b
  obtain ⟨hxB, he05⟩ := Prod.mk.inj hbVals
  set A : ℝ := (aN : ℝ) / (P36 : ℝ); set B : ℝ := (bN : ℝ) / (P36 : ℝ)
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hh : (B - A) / (2 * (N : ℝ)) = ((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ) := by
    dsimp only [A, B]; rw [← sub_div, ← Nat.cast_sub hABn.le, hBAh]; push_cast
    field_simp [(Nat.cast_pos.mpr hN1).ne', P36_posR.ne']
  have ha3 : aN ≤ 3 * P36 := hABn.le.trans hb3
  have ha12_lo : ((aN / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ A / 2 := by
    have h1 := floorDiv_le_real aN 2 (by norm_num)
    rw [div_le_iff₀ P36_posR]; dsimp only [A]; rw [div_mul_eq_mul_div, div_mul_cancel₀ _ P36_posR.ne']; exact h1
  have ha12_hi : A / 2 ≤ (((aN + 1) / 2 : ℕ) : ℝ) / (P36 : ℝ) := by
    have h1 := le_ceilDiv_real (a := aN) (b := 2) (by norm_num); unfold ceilDiv at h1
    rw [le_div_iff₀ P36_posR]; dsimp only [A]; rw [div_mul_eq_mul_div, div_mul_cancel₀ _ P36_posR.ne']; exact h1
  have heA12_s := expPos36_any_sound (x := A / 2) (Nat.div_le_of_le_mul (by unfold P36 at ha3 ⊢; linarith)) ha12_lo ha12_hi
  rw [heA12] at heA12_s
  have h2a_eq : ((2 * aN : ℕ) : ℝ) / (P36 : ℝ) = 2 * A := by dsimp only [A]; push_cast; ring
  have heA2_s := expPos36_any_sound (x := 2 * A) (by linarith : 2 * aN ≤ 128 * P36) h2a_eq.le h2a_eq.ge
  rw [heA2] at heA2_s
  have heH_s := expPos36_small_sound (wLo := half_hN) (wHi := half_hN) (w := (half_hN : ℝ) / (P36 : ℝ))
    hhh_le le_rfl le_rfl
  rw [heH] at heH_s
  set mCert := chi12BandMomentCert36 kStart m aN bN (2 * half_hN) cNum cDen xBLoN e05BHiN eNegxBHiN u0s uts e2s e2ts sumVec
  have hml := checkQuarticMomList_sound moms nodes kStart hlistOk
  rw [← hmoms] at hml
  have hlen : (buildMomFrom mCert 0 m).length = m := buildMomFrom_length_q mCert 0 m
  have hget : ∀ r : ℕ, r < m → (buildMomFrom mCert 0 m).getD r (false, 0, 0) = mCert r := fun r hr => by
    simpa only [Nat.zero_add] using buildMomFrom_getD_q mCert (false, 0, 0) 0 m r hr
  have hmom_bd : ∀ r : ℕ, r < m →
      (((mCert r).2.1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * chi12Phi u) ∧
      (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * chi12Phi u) ≤ (((mCert r).2.2 : ℕ) : ℝ) / (P36 : ℝ) := fun r hr => by
    have hok : (mCert r).1 = true := by have h1 := hml.1 r (by rw [hlen]; exact hr); rwa [hget r hr] at h1
    dsimp only [mCert, chi12BandMomentCert36] at hok ⊢
    obtain ⟨hok, hsLo_gt_b⟩ := bool_and_split hok; obtain ⟨hok, hrate_b⟩ := bool_and_split hok
    obtain ⟨hM4chk, hk255_b⟩ := bool_and_split hok
    have hsimp_br := chi12_band_packed_simpson_bracket36 hN1 hfuel h8N hcNum hcDen hk256 hr rfl hh
      heA12_s.2.1 heA12_s.2.2 heA2_s.2.1 heA2_s.2.2 heH_s.2.1 heH_s.2.2
    dsimp only at hsimp_br; rw [hsum] at hsimp_br
    have he2_r : expPos36_any (2 * (u0s.getD r 0 * (P36 / 100))) (2 * (u0s.getD r 0 * (P36 / 100))) =
        ((e2s.getD r (0, 0)).1, (e2s.getD r (0, 0)).2) := by
      rw [Prod.mk.eta, ← he2s, expPosList36_getD_q u0s r (by rw [hu0_len]; exact hr)]
    have he2t_r : expPos36_any (2 * (uts.getD r 0 * (P36 / 100))) (2 * (uts.getD r 0 * (P36 / 100))) =
        ((e2ts.getD r (0, 0)).1, (e2ts.getD r (0, 0)).2) := by
      rw [Prod.mk.eta, ← he2ts, expPosList36_getD_q uts r (by rw [hut_len]; exact hr)]
    have hM4_err := chi12_scaled_M4_simpson_err_sound hN1 hM4chk he2_r he2t_r rfl rfl hABn.le hh
    have htails := chi12_scaled_window_tails_nat36 hcNum hcDen hABn hb3 (Nat.le_of_ble_eq_true hk255_b) rfl rfl
      (by rw [hxB]; exact Nat.le_of_ble_eq_true hrate_b)
    dsimp only at htails; rw [hxB, he05, heNeg] at htails
    have hs_abs := abs_le.mp hM4_err
    have herr_lt : chi4ErrSimpHi36 (chi12ScaledM4Hi36 (kStart + r) cNum cDen
        (u0s.getD r 0 * (P36 / 100)) (uts.getD r 0 * (P36 / 100))
        (e2s.getD r (0, 0)).1 (e2s.getD r (0, 0)).2 (e2ts.getD r (0, 0)).1 (e2ts.getD r (0, 0)).2)
        (bN - aN) (2 * half_hN) <
        (sumVec.getD r 0 * (2 * half_hN)) / (3 * P36) := Nat.le_of_ble_eq_true hsLo_gt_b
    rw [htails.1]
    constructor
    · rw [Nat.cast_sub herr_lt.le, sub_div]
      linarith [hsimp_br.1, hs_abs.1, htails.2.1, htails.2.2.2.1]
    · push_cast; repeat rw [add_div]
      linarith [hsimp_br.2, hs_abs.2, htails.2.2.1, htails.2.2.2.2]
  intro n hlo hhi
  set r := n - kStart
  have hnr : kStart + r = n := Nat.add_sub_cancel' hlo
  have hr4_m : r + 4 < m := by linarith
  have hr_row := hml.2 r (by linarith) (by rw [hlen]; exact hr4_m)
  dsimp only at hr_row
  rw [hget r (by linarith), hget (r + 1) (by linarith), hget (r + 2) (by linarith),
    hget (r + 3) (by linarith), hget (r + 4) (by linarith), hnr] at hr_row
  have hb0 := hmom_bd r (by linarith); rw [hnr] at hb0
  have hb1 := hmom_bd (r + 1) (by linarith); rw [show kStart + (r + 1) = n + 1 by linarith] at hb1
  have hb2 := hmom_bd (r + 2) (by linarith); rw [show kStart + (r + 2) = n + 2 by linarith] at hb2
  have hb3 := hmom_bd (r + 3) (by linarith); rw [show kStart + (r + 3) = n + 3 by linarith] at hb3
  have hb4 := hmom_bd (r + 4) (by linarith); rw [show kStart + (r + 4) = n + 4 by linarith] at hb4
  exact chi12CheckQuarticRow36_sound hc_pos hr_row hb0 hb1 hb2 hb3 hb4

end

#print axioms chi12CheckQuarticRow36_sound
#print axioms chi12_band_all_rows_deg4_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36QuarticBandCertEngine
