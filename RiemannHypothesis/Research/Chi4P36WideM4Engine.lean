module

public import RiemannHypothesis.Research.Chi4P36ShiftedNodeEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36WideM4Engine

open MeasureTheory Filter Set Topology Polynomial
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36QuarticBandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36ShiftedNodeEngine

@[expose] public section

-- ============================================================================
-- `wide512` `e^{S0}`-SHIFTED `L(s, χ_{-4})` QUARTIC BAND CERTIFIER (`Q2..Q6`)
-- ============================================================================

def chi4BandMomentCert36Wide (S0 kStart m aN bN hN cNum cDen eS0Hi xBLoN e15BHiN eNegxBShiftHiN : ℕ)
    (u0s uts : List ℕ) (e2s e2ts : List (ℕ × ℕ)) (sumVec : List ℕ) (r : ℕ) : Bool × ℕ × ℕ :=
  let k := kStart + r
  let u0N := u0s.getD r 0 * (P36 / 100)
  let utN := uts.getD r 0 * (P36 / 100)
  let e2 := e2s.getD r (0, 0)
  let e2t := e2ts.getD r (0, 0)
  let sLo := (sumVec.getD r 0 * hN) / (3 * P36)
  let sHi := (sumVec.getD (m + r) 0 * hN + (3 * P36 - 1)) / (3 * P36)
  let M4Hi := chi4ScaledM4Hi36Wide S0 k cNum cDen u0N utN e2.1 e2.2 e2t.1 e2t.2
  let errS := chi4ErrSimpHi36 M4Hi (bN - aN) hN
  let errL := hiMul36 eS0Hi (chi4ErrLeftHi36 k aN cNum cDen)
  let errR := chi4ErrRightHi36 k bN cNum cDen xBLoN e15BHiN eNegxBShiftHiN
  let ok := chi4ScaledM4Check36Wide S0 k cNum cDen u0N utN e2.1 e2.2 e2t.1 e2t.2 &&
    Nat.blt (2 * k + 1) 256 &&
    Nat.blt ((3 * P36) / 2 + ceilDiv (2 * k * P36 * P36) bN) (2 * xBLoN) &&
    Nat.blt errS sLo
  (ok, sLo - errS, sHi + errS + errL + errR)

def chi4CheckQuarticBandCert36Wide (kStart m N aN bN half_hN cNum cDen : ℕ) (u0s uts : List ℕ)
    (moms : List (Bool × ℕ × ℕ)) (nodes : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let hdr := Nat.blt 0 N && Nat.blt (8 * N) (2 ^ 14) && Nat.blt 0 cNum && Nat.blt 0 cDen &&
    Nat.blt aN bN && Nat.ble bN (3 * P36) && Nat.ble half_hN (P36 / 16) &&
    Nat.blt (2 * kStart) 256 && (bN - aN == 2 * N * (2 * half_hN)) &&
    (u0s.length == m) && (uts.length == m) && (nodes.length + 4 == m)
  hdr && chi4CheckQuarticMomList kStart moms nodes

private theorem chi4CheckQuarticNode36_sound_scaled {n p q m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H : ℕ}
    {c K : ℝ} {wantPos : Bool} (hc : 0 < c) (hK : 0 < K) (hq : 0 < q)
    (hchk : chi4CheckQuarticNode36 n p q wantPos m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H = true)
    (hb0 : (m0L : ℝ) / (P36 : ℝ) ≤ K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * n) * chi4Phi u) ∧
           K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * n) * chi4Phi u) ≤ (m0H : ℝ) / (P36 : ℝ))
    (hb1 : (m1L : ℝ) / (P36 : ℝ) ≤ K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 1)) * chi4Phi u) ∧
           K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 1)) * chi4Phi u) ≤ (m1H : ℝ) / (P36 : ℝ))
    (hb2 : (m2L : ℝ) / (P36 : ℝ) ≤ K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 2)) * chi4Phi u) ∧
           K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 2)) * chi4Phi u) ≤ (m2H : ℝ) / (P36 : ℝ))
    (hb3 : (m3L : ℝ) / (P36 : ℝ) ≤ K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 3)) * chi4Phi u) ∧
           K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 3)) * chi4Phi u) ≤ (m3H : ℝ) / (P36 : ℝ))
    (hb4 : (m4L : ℝ) / (P36 : ℝ) ≤ K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi4Phi u) ∧
           K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi4Phi u) ≤ (m4H : ℝ) / (P36 : ℝ)) :
    let x : ℝ := -(((p : ℝ) / (q : ℝ)) / c ^ 2)
    (wantPos = true → 0 < Polynomial.eval x (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n)) ∧
    (wantPos = false → Polynomial.eval x (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) < 0) := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  let S : ℕ → ℝ := fun k => K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * k) * chi4Phi u)
  have hS_eq : ∀ k : ℕ, K * M k = c ^ (2 * k) * S k := fun k => by
    have hfun : (fun u : ℝ => (u / c) ^ (2 * k) * chi4Phi u) = fun u => (1 / c ^ (2 * k)) * (u ^ (2 * k) * chi4Phi u) := by
      ext u; rw [div_pow]; ring
    dsimp only [M, S]; rw [hfun, integral_const_mul]
    field_simp [(pow_pos hc (2 * k)).ne']
  have hfac_pos : ∀ k : ℕ, (0 : ℝ) < (Nat.factorial k : ℝ) := fun k => Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hratio_step : ∀ k : ℕ,
      ((Nat.factorial (k + 1) : ℝ) / (Nat.factorial (2 * (k + 1)) : ℝ)) =
      ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) / (2 * ((2 * k + 1 : ℕ) : ℝ)) := fun k => by
    have hf1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]
    have hf2 : (Nat.factorial (2 * (k + 1)) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hf1, hf2, show ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp [(hfac_pos k).ne', (hfac_pos (2 * k)).ne', (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity).ne',
      (show (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) by positivity).ne']
  set a1 : ℝ := ((2 * n + 1 : ℕ) : ℝ); set a3 : ℝ := ((2 * n + 3 : ℕ) : ℝ)
  set a5 : ℝ := ((2 * n + 5 : ℕ) : ℝ); set a7 : ℝ := ((2 * n + 7 : ℕ) : ℝ)
  have ha1 : 0 < a1 := by dsimp only [a1]; positivity
  have ha3 : 0 < a3 := by dsimp only [a3]; positivity
  have ha5 : 0 < a5 := by dsimp only [a5]; positivity
  have ha7 : 0 < a7 := by dsimp only [a7]; positivity
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set fn0 : ℝ := (Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)
  have hfn0_pos : 0 < fn0 := div_pos (hfac_pos n) (hfac_pos (2 * n))
  set scale : ℝ := 16 * a1 * a3 * a5 * a7 * (q : ℝ) ^ 4 * (P36 : ℝ) * K / (fn0 * c ^ (2 * n))
  have hscale_pos : 0 < scale := div_pos (by have := P36_posR; positivity) (mul_pos hfn0_pos (pow_pos hc _))
  set x : ℝ := -(((p : ℝ) / (q : ℝ)) / c ^ 2)
  set w0R : ℝ := 16 * a1 * a3 * a5 * a7 * (q : ℝ) ^ 4
  set w1R : ℝ := 32 * a3 * a5 * a7 * (p : ℝ) * (q : ℝ) ^ 3
  set w2R : ℝ := 24 * a5 * a7 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2
  set w3R : ℝ := 8 * a7 * (p : ℝ) ^ 3 * (q : ℝ)
  set w4R : ℝ := (p : ℝ) ^ 4
  have heval_eq : scale * Polynomial.eval x (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) =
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
    have hγ : ∀ k : ℕ, charPolyaJensenGamma 4 chi4Z .odd1 k = ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * M k := fun _ => rfl
    rw [hγ n, hγ (n + 1), hγ (n + 2), hγ (n + 3), hγ (n + 4)]
    have h1 := hratio_step n; have h2 := hratio_step (n + 1); rw [h1] at h2
    have h3 := hratio_step (n + 2); rw [h2] at h3; have h4 := hratio_step (n + 3); rw [h3] at h4
    have h21 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = a3 := by dsimp only [a3]; push_cast; ring
    have h22 : ((2 * (n + 2) + 1 : ℕ) : ℝ) = a5 := by dsimp only [a5]; push_cast; ring
    have h23 : ((2 * (n + 3) + 1 : ℕ) : ℝ) = a7 := by dsimp only [a7]; push_cast; ring
    rw [h21] at h2 h3 h4; rw [h22] at h3 h4; rw [h23] at h4
    have hMk : ∀ k : ℕ, M k = c ^ (2 * k) * S k / K := fun k => by rw [eq_div_iff hK.ne', mul_comm, hS_eq k]
    rw [h1, h2, h3, h4, hMk n, hMk (n + 1), hMk (n + 2), hMk (n + 3), hMk (n + 4)]
    have hc21 : c ^ (2 * (n + 1)) = c ^ (2 * n) * c ^ 2 := by rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    have hc22 : c ^ (2 * (n + 2)) = c ^ (2 * n) * c ^ 4 := by rw [show 2 * (n + 2) = 2 * n + 4 by ring, pow_add]
    have hc23 : c ^ (2 * (n + 3)) = c ^ (2 * n) * c ^ 6 := by rw [show 2 * (n + 3) = 2 * n + 6 by ring, pow_add]
    have hc24 : c ^ (2 * (n + 4)) = c ^ (2 * n) * c ^ 8 := by rw [show 2 * (n + 4) = 2 * n + 8 by ring, pow_add]
    rw [hc21, hc22, hc23, hc24]
    dsimp only [scale, fn0, x, w0R, w1R, w2R, w3R, w4R, a1]
    field_simp [hK.ne', hfn0_pos.ne', (pow_pos hc (2 * n)).ne', hc.ne', hqR.ne', ha1.ne', ha3.ne', ha5.ne', ha7.ne']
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
  have hw0_eq : ((16 * (2 * n + 1) * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * (q * q * (q * q)) : ℕ) : ℝ) = w0R := by dsimp only [w0R, a1, a3, a5, a7]; push_cast; ring
  have hw1_eq : ((32 * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * p * (q * q * q) : ℕ) : ℝ) = w1R := by dsimp only [w1R, a3, a5, a7]; push_cast; ring
  have hw2_eq : ((24 * (2 * n + 5) * (2 * n + 7) * (p * p) * (q * q) : ℕ) : ℝ) = w2R := by dsimp only [w2R, a5, a7]; push_cast; ring
  have hw3_eq : ((8 * (2 * n + 7) * (p * p * p) * q : ℕ) : ℝ) = w3R := by dsimp only [w3R, a7]; push_cast; ring
  have hw4_eq : ((p * p * (p * p) : ℕ) : ℝ) = w4R := by dsimp only [w4R]; push_cast; ring
  have hmulC : ∀ a b : ℕ, ((a * b : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := Nat.cast_mul
  unfold chi4CheckQuarticNode36 at hchk; dsimp only at hchk
  constructor
  · intro hwp; rw [hwp] at hchk; simp only [↓reduceIte] at hchk
    have hlt : w1R * (m1H : ℝ) + w3R * (m3H : ℝ) < w0R * (m0L : ℝ) + w2R * (m2L : ℝ) + w4R * (m4L : ℝ) := by
      have hN : ((32 * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * p * (q * q * q) * m1H +
          8 * (2 * n + 7) * (p * p * p) * q * m3H : ℕ) : ℝ) <
        ((16 * (2 * n + 1) * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * (q * q * (q * q)) * m0L +
          24 * (2 * n + 5) * (2 * n + 7) * (p * p) * (q * q) * m2L + (p * p * (p * p)) * m4L : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_ble_eq_true hchk
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, hmulC _ m1H, hmulC _ m3H, hmulC _ m0L, hmulC _ m2L, hmulC _ m4L,
        hw0_eq, hw1_eq, hw2_eq, hw3_eq, hw4_eq] at hN; exact hN
    have hpos : 0 < scale * Polynomial.eval x (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
      rw [heval_eq]
      linarith [mul_le_mul_of_nonneg_left hPS0.1 hw0, mul_le_mul_of_nonneg_left hPS1.2 hw1,
        mul_le_mul_of_nonneg_left hPS2.1 hw2, mul_le_mul_of_nonneg_left hPS3.2 hw3, mul_le_mul_of_nonneg_left hPS4.1 hw4]
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hscale_pos.le hle]
  · intro hwp; rw [hwp] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hlt : w0R * (m0H : ℝ) + w2R * (m2H : ℝ) + w4R * (m4H : ℝ) < w1R * (m1L : ℝ) + w3R * (m3L : ℝ) := by
      have hN : ((16 * (2 * n + 1) * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * (q * q * (q * q)) * m0H +
          24 * (2 * n + 5) * (2 * n + 7) * (p * p) * (q * q) * m2H + (p * p * (p * p)) * m4H : ℕ) : ℝ) <
        ((32 * (2 * n + 3) * (2 * n + 5) * (2 * n + 7) * p * (q * q * q) * m1L +
          8 * (2 * n + 7) * (p * p * p) * q * m3L : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_ble_eq_true hchk
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, hmulC _ m0H, hmulC _ m2H, hmulC _ m4H, hmulC _ m1L, hmulC _ m3L,
        hw0_eq, hw1_eq, hw2_eq, hw3_eq, hw4_eq] at hN; exact hN
    have hneg : scale * Polynomial.eval x (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) < 0 := by
      rw [heval_eq]
      linarith [mul_le_mul_of_nonneg_left hPS0.2 hw0, mul_le_mul_of_nonneg_left hPS1.1 hw1,
        mul_le_mul_of_nonneg_left hPS2.2 hw2, mul_le_mul_of_nonneg_left hPS3.1 hw3, mul_le_mul_of_nonneg_left hPS4.2 hw4]
    by_contra hge; push Not at hge; linarith [mul_nonneg hscale_pos.le hge]

theorem chi4CheckQuarticRow36_sound_scaled {n m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H : ℕ}
    {nd : ℕ × ℕ × ℕ × ℕ} {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hchk : chi4CheckQuarticRow36 n nd m0L m0H m1L m1H m2L m2H m3L m3H m4L m4H = true)
    (hb0 : (m0L : ℝ) / (P36 : ℝ) ≤ K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * n) * chi4Phi u) ∧
           K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * n) * chi4Phi u) ≤ (m0H : ℝ) / (P36 : ℝ))
    (hb1 : (m1L : ℝ) / (P36 : ℝ) ≤ K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 1)) * chi4Phi u) ∧
           K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 1)) * chi4Phi u) ≤ (m1H : ℝ) / (P36 : ℝ))
    (hb2 : (m2L : ℝ) / (P36 : ℝ) ≤ K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 2)) * chi4Phi u) ∧
           K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 2)) * chi4Phi u) ≤ (m2H : ℝ) / (P36 : ℝ))
    (hb3 : (m3L : ℝ) / (P36 : ℝ) ≤ K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 3)) * chi4Phi u) ∧
           K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 3)) * chi4Phi u) ≤ (m3H : ℝ) / (P36 : ℝ))
    (hb4 : (m4L : ℝ) / (P36 : ℝ) ≤ K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi4Phi u) ∧
           K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi4Phi u) ≤ (m4H : ℝ) / (P36 : ℝ)) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  rcases nd with ⟨p1, p2, p3, q⟩
  unfold chi4CheckQuarticRow36 at hchk; dsimp only at hchk
  obtain ⟨hchk, hn3⟩ := bool_and_split hchk; obtain ⟨hchk, hn2⟩ := bool_and_split hchk
  obtain ⟨hchk, hn1⟩ := bool_and_split hchk; obtain ⟨hchk, hp32⟩ := bool_and_split hchk
  obtain ⟨hchk, hp21⟩ := bool_and_split hchk; obtain ⟨hm4_b, hq_b⟩ := bool_and_split hchk
  have hq : 0 < q := Nat.le_of_ble_eq_true hq_b
  have hm4 : 0 < m4L := Nat.le_of_ble_eq_true hm4_b
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hp12 : (p2 : ℝ) < (p1 : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hp21
  have hp23 : (p3 : ℝ) < (p2 : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hp32
  have hKS4_pos : 0 < K * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi4Phi u) :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hm4) P36_posR) hb4.1
  have hS4_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (n + 4)) * chi4Phi u := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hK.le hle]
  have hM4_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 4)) * chi4Phi u := by
    have hfun : (fun u : ℝ => (u / c) ^ (2 * (n + 4)) * chi4Phi u) =
        fun u => (1 / c ^ (2 * (n + 4))) * (u ^ (2 * (n + 4)) * chi4Phi u) := by ext u; rw [div_pow]; ring
    rw [hfun, integral_const_mul] at hS4_pos
    have hinv : 0 < 1 / c ^ (2 * (n + 4)) := by positivity
    by_contra hle; push Not at hle; nlinarith [mul_nonpos_of_nonneg_of_nonpos hinv.le hle]
  have hγ4_pos : 0 < charPolyaJensenGamma 4 chi4Z .odd1 (n + 4) :=
    mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))) hM4_pos
  have hdeg := (jensenPoly_ne_zero_and_natDegree (γ := charPolyaJensenGamma 4 chi4Z .odd1) (d := 4) (n := n) hγ4_pos.ne').2
  have hlead : 0 < (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n).coeff 4 := by
    unfold jensenPoly
    change 0 < Polynomial.lcoeff ℝ 4 (∑ j ∈ Finset.range 5,
      Polynomial.C ((Nat.choose 4 j : ℝ) * charPolyaJensenGamma 4 chi4Z .odd1 (n + j)) *
        (Polynomial.X : Polynomial ℝ) ^ j)
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single 4]
    · simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]; exact hγ4_pos
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.mpr (by norm_num)) h
  have h1 := (chi4CheckQuarticNode36_sound_scaled hc hK hq hn1 hb0 hb1 hb2 hb3 hb4).2 rfl
  have h2 := (chi4CheckQuarticNode36_sound_scaled hc hK hq hn2 hb0 hb1 hb2 hb3 hb4).1 rfl
  have h3 := (chi4CheckQuarticNode36_sound_scaled hc hK hq hn3 hb0 hb1 hb2 hb3 hb4).2 rfl
  have hx12 : -(((p1 : ℝ) / (q : ℝ)) / c ^ 2) < -(((p2 : ℝ) / (q : ℝ)) / c ^ 2) :=
    neg_lt_neg (div_lt_div_of_pos_right (div_lt_div_of_pos_right hp12 hqR) (sq_pos_of_pos hc))
  have hx23 : -(((p2 : ℝ) / (q : ℝ)) / c ^ 2) < -(((p3 : ℝ) / (q : ℝ)) / c ^ 2) :=
    neg_lt_neg (div_lt_div_of_pos_right (div_lt_div_of_pos_right hp23 hqR) (sq_pos_of_pos hc))
  exact isHyperbolicRealPoly_quartic_of_three_points hdeg hlead hx12 hx23 h1 h2 h3

private theorem expPosList36_getD_c4w :
    ∀ (xs : List ℕ) (r : ℕ), r < xs.length →
      (expPosList36 xs).getD r (0, 0) =
        expPos36_any (2 * (xs.getD r 0 * (P36 / 100))) (2 * (xs.getD r 0 * (P36 / 100)))
  | [], _, hr => absurd hr (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, r + 1, hr => expPosList36_getD_c4w xs r (Nat.lt_of_succ_lt_succ hr)

private theorem buildMomFrom_length_c4w (f : ℕ → Bool × ℕ × ℕ) :
    ∀ i n : ℕ, (buildMomFrom f i n).length = n
  | _, 0 => rfl
  | i, n + 1 => by simp only [buildMomFrom, List.length_cons, buildMomFrom_length_c4w f (i + 1) n]

private theorem buildMomFrom_getD_c4w (f : ℕ → Bool × ℕ × ℕ) (d : Bool × ℕ × ℕ) :
    ∀ (i n r : ℕ), r < n → (buildMomFrom f i n).getD r d = f (i + r)
  | _, 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | i, _ + 1, 0, _ => by simp only [buildMomFrom, List.getD_cons_zero, Nat.add_zero]
  | i, n + 1, r + 1, hr => by
      simp only [buildMomFrom, List.getD_cons_succ]
      rw [buildMomFrom_getD_c4w f d (i + 1) n r (Nat.lt_of_succ_lt_succ hr)]; congr 1; ring

private theorem checkMomFlags_sound_c4w :
    ∀ (xs : List (Bool × ℕ × ℕ)) (r : ℕ),
      checkMomFlags xs = true → r < xs.length → (xs.getD r (false, 0, 0)).1 = true
  | [], _, _, hr => absurd hr (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => (bool_and_split h).1
  | _ :: xs, r + 1, h, hr => checkMomFlags_sound_c4w xs r (bool_and_split h).2 (Nat.lt_of_succ_lt_succ hr)

private theorem chi4CheckQuarticMomList_sound_w :
    ∀ (xs : List (Bool × ℕ × ℕ)) (nds : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ),
      chi4CheckQuarticMomList k xs nds = true →
      (∀ r : ℕ, r < xs.length → (xs.getD r (false, 0, 0)).1 = true) ∧
      (∀ r : ℕ, r < nds.length → r + 4 < xs.length →
        let b0 := (xs.getD r (false, 0, 0)).2; let b1 := (xs.getD (r + 1) (false, 0, 0)).2
        let b2 := (xs.getD (r + 2) (false, 0, 0)).2; let b3 := (xs.getD (r + 3) (false, 0, 0)).2
        let b4 := (xs.getD (r + 4) (false, 0, 0)).2
        chi4CheckQuarticRow36 (k + r) (nds.getD r (0, 0, 0, 0)) b0.1 b0.2 b1.1 b1.2 b2.1 b2.2 b3.1 b3.2 b4.1 b4.2 = true)
  | xs, [], _, h => by
      simp only [chi4CheckQuarticMomList] at h
      exact ⟨fun r hr => checkMomFlags_sound_c4w xs r h hr, fun _ hr _ => absurd hr (Nat.not_lt_zero _)⟩
  | (ok0, b0) :: (ok1, b1) :: (ok2, b2) :: (ok3, b3) :: (ok4, b4) :: rest, nd :: ndRest, k, h => by
      unfold chi4CheckQuarticMomList at h
      obtain ⟨hleft, hrec⟩ := bool_and_split h; obtain ⟨hok0, hrow0⟩ := bool_and_split hleft
      have ih := chi4CheckQuarticMomList_sound_w ((ok1, b1) :: (ok2, b2) :: (ok3, b3) :: (ok4, b4) :: rest) ndRest (k + 1) hrec
      constructor
      · intro r hr; cases r with
        | zero => simpa only [List.getD_cons_zero] using hok0
        | succ r' => simpa only [List.getD_cons_succ] using ih.1 r' (Nat.lt_of_succ_lt_succ hr)
      · intro r hrnd hrxs; cases r with
        | zero => simpa only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] using hrow0
        | succ r' =>
            have hstep := ih.2 r' (Nat.lt_of_succ_lt_succ hrnd) (Nat.lt_of_succ_lt_succ hrxs)
            simpa only [List.getD_cons_succ, show k + 1 + r' = k + (r' + 1) by ring] using hstep
  | [], _ :: _, _, h => by simp [chi4CheckQuarticMomList] at h
  | [_], _ :: _, _, h => by simp [chi4CheckQuarticMomList] at h
  | [_, _], _ :: _, _, h => by simp [chi4CheckQuarticMomList] at h
  | [_, _, _], _ :: _, _, h => by simp [chi4CheckQuarticMomList] at h
  | [_, _, _, _], _ :: _, _, h => by simp [chi4CheckQuarticMomList] at h

private theorem chi4_scaled_right_tail_shift_nat36
    {S0 k aN bN cNum cDen xBLoN e15BHiN eNegxBShiftHiN : ℕ}
    (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hABn : aN < bN) (hb3 : bN ≤ 3 * P36)
    (hk255 : 2 * k + 1 < 256) (hS0_b : S0 * P36 ≤ xBLoN)
    (hrate_ok : (3 * P36) / 2 + ceilDiv (2 * k * P36 * P36) bN < 2 * xBLoN)
    (hxB : loMul36 PI4_LO36 (expPos36_any (2 * bN) (2 * bN)).1 = xBLoN)
    (he15 : (expPos36_any ((3 * bN) / 2) ((3 * bN + 1) / 2)).2 = e15BHiN)
    (heNegShift : (expNeg36_bracket (xBLoN - S0 * P36) (xBLoN - S0 * P36 + 1)).2 = eNegxBShiftHiN) :
    let B : ℝ := (bN : ℝ) / (P36 : ℝ)
    let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    Real.exp (S0 : ℝ) * (∫ u in Set.Ioi B, (u / c) ^ (2 * k) * chi4Phi u) ≤
      ((chi4ErrRightHi36 k bN cNum cDen xBLoN e15BHiN eNegxBShiftHiN : ℕ) : ℝ) / (P36 : ℝ) := by
  dsimp only
  set A : ℝ := (aN : ℝ) / (P36 : ℝ); set B : ℝ := (bN : ℝ) / (P36 : ℝ)
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hAB : A < B := by dsimp only [A, B]; exact div_lt_div_of_pos_right (by exact_mod_cast hABn) P36_posR
  have hb_pos : 0 < bN := lt_of_le_of_lt (Nat.zero_le _) hABn
  have hB_pos : 0 < B := by dsimp only [B]; exact div_pos (Nat.cast_pos.mpr hb_pos) P36_posR
  have h2B_eq : ((2 * bN : ℕ) : ℝ) / (P36 : ℝ) = 2 * B := by dsimp only [B]; push_cast; ring
  have he2B := expPos36_any_sound (by linarith : 2 * bN ≤ 128 * P36) h2B_eq.le h2B_eq.ge
  have hxB_le : (xBLoN : ℝ) / (P36 : ℝ) ≤ (Real.pi / 4) * Real.exp (2 * B) := by
    rw [← hxB]; exact loMul36_mono pi_div_four_bracket36.1 he2B.2.1
  have h32_hi_le : (3 * bN + 1) / 2 ≤ 128 * P36 := Nat.div_le_of_le_mul (by unfold P36 at hb3 ⊢; linarith)
  have h32_lo : (((3 * bN) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ (3 / 2 : ℝ) * B := by
    have h1 := floorDiv_le_real (3 * bN) 2 (by norm_num)
    have hcan : (3 / 2 : ℝ) * B * (P36 : ℝ) = 3 * (bN : ℝ) / 2 := by dsimp only [B]; field_simp [P36_posR.ne']
    rw [div_le_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have h32_hi : (3 / 2 : ℝ) * B ≤ (((3 * bN + 1) / 2 : ℕ) : ℝ) / (P36 : ℝ) := by
    have h1 := le_ceilDiv_real (a := 3 * bN) (b := 2) (by norm_num); unfold ceilDiv at h1
    have hcan : (3 / 2 : ℝ) * B * (P36 : ℝ) = 3 * (bN : ℝ) / 2 := by dsimp only [B]; field_simp [P36_posR.ne']
    rw [le_div_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have he15B_ge : Real.exp ((3 / 2 : ℝ) * B) ≤ (e15BHiN : ℝ) / (P36 : ℝ) := by
    rw [← he15]; exact (expPos36_any_sound h32_hi_le h32_lo h32_hi).2.2
  have henShift : Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ))) ≤ (eNegxBShiftHiN : ℝ) / (P36 : ℝ) := by
    have heq : Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ))) =
        Real.exp (-(((xBLoN - S0 * P36 : ℕ) : ℝ) / (P36 : ℝ))) := by
      rw [← Real.exp_add, Nat.cast_sub hS0_b, sub_div, Nat.cast_mul, mul_div_cancel_right₀ _ P36_posR.ne']; congr 1; ring
    rw [heq, ← heNegShift]
    exact (expNeg36_bracket_sound (x := ((xBLoN - S0 * P36 : ℕ) : ℝ) / (P36 : ℝ)) le_rfl
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (xBLoN - S0 * P36)) P36_posR.le)).2
  set subN := (3 * P36) / 2 + ceilDiv (2 * k * P36 * P36) bN
  set rateLoN := 2 * xBLoN - subN
  have hrate_pos : 0 < rateLoN := Nat.sub_pos_of_lt hrate_ok
  have hP36_2 : 2 * (P36 / 2) = P36 := by unfold P36; norm_num
  have hrate_le : (rateLoN : ℝ) / (P36 : ℝ) ≤ 2 * ((xBLoN : ℝ) / (P36 : ℝ)) - 3 / 2 - ((2 * k : ℕ) : ℝ) / B := by
    have h32_eq : (((3 * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) = 3 / 2 := by
      have hq : (3 * P36) / 2 = 3 * (P36 / 2) := by unfold P36; norm_num
      rw [hq]; push_cast
      have hP2 : ((P36 / 2 : ℕ) : ℝ) * 2 = (P36 : ℝ) := by exact_mod_cast (show (P36 / 2) * 2 = P36 by linarith [hP36_2])
      rw [div_eq_iff P36_posR.ne']; linarith
    have h2k_le : ((2 * k : ℕ) : ℝ) / B ≤ ((ceilDiv (2 * k * P36 * P36) bN : ℕ) : ℝ) / (P36 : ℝ) := by
      have hc := le_ceilDiv_real (a := 2 * k * P36 * P36) (b := bN) hb_pos
      have heq : ((2 * k : ℕ) : ℝ) / B = ((2 * k * P36 * P36 : ℕ) : ℝ) / (bN : ℝ) / (P36 : ℝ) := by
        dsimp only [B]; push_cast; field_simp [(Nat.cast_pos.mpr hb_pos).ne', P36_posR.ne']
      rw [heq]; exact div_le_div_of_nonneg_right hc P36_posR.le
    dsimp only [rateLoN]; rw [Nat.cast_sub hrate_ok.le, sub_div]; dsimp only [subN]
    rw [Nat.cast_add, add_div, h32_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; linarith only [h2k_le]
  have htR := (chi4_scaled_window_tails (k := k) hc_pos hA0 hAB hxB_le he15B_ge
    (div_pos (Nat.cast_pos.mpr hrate_pos) P36_posR) hrate_le).2.2.2.2.2
  have hmulR := mul_le_mul_of_nonneg_left htR (Real.exp_pos (S0 : ℝ)).le
  have hbc_eq : B / c = ((cDen * bN : ℕ) : ℝ) / ((cNum : ℝ) * (P36 : ℝ)) := by
    dsimp only [B, c]; push_cast; field_simp [(Nat.cast_pos.mpr hcNum).ne', (Nat.cast_pos.mpr hcDen).ne', P36_posR.ne']
  have hbc_le : B / c ≤ ((ceilDiv (cDen * bN) cNum : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hbc_eq, le_div_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact le_ceilDiv_real hcNum
  have hbc_pow := hiPow36_ge 8 (ceilDiv (cDen * bN) cNum) (2 * k) (by norm_num; linarith) (div_nonneg hB_pos.le hc_pos.le) hbc_le
  have hprod1 := hiMul36_mono (pow_nonneg (div_nonneg hB_pos.le hc_pos.le) _)
    (div_nonneg (Nat.cast_nonneg e15BHiN) P36_posR.le) hbc_pow le_rfl
  have hprod2 := hiMul36_mono (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hprod1 henShift
  unfold chi4ErrRightHi36; dsimp only
  set num := 8 * hiMul36 (hiMul36 (hiPow36 8 (ceilDiv (cDen * bN) cNum) (2 * k)) e15BHiN) eNegxBShiftHiN
  have hnum_le : 8 * (B / c) ^ (2 * k) * ((e15BHiN : ℝ) / (P36 : ℝ)) * (Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ)))) ≤ (num : ℝ) / (P36 : ℝ) := by
    dsimp only [num]; push_cast; rw [mul_div_assoc, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hprod2) (by norm_num)
  have hcd := le_ceilDiv_real (a := num * P36) (b := rateLoN) hrate_pos
  have hrearr : Real.exp (S0 : ℝ) * (8 * (B / c) ^ (2 * k) * ((e15BHiN : ℝ) / (P36 : ℝ)) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ))) / ((rateLoN : ℝ) / (P36 : ℝ))) =
      8 * (B / c) ^ (2 * k) * ((e15BHiN : ℝ) / (P36 : ℝ)) * (Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ)))) / ((rateLoN : ℝ) / (P36 : ℝ)) := by ring
  rw [hrearr] at hmulR
  refine hmulR.trans ?_
  calc 8 * (B / c) ^ (2 * k) * ((e15BHiN : ℝ) / (P36 : ℝ)) * (Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ)))) / ((rateLoN : ℝ) / (P36 : ℝ))
      ≤ ((num : ℝ) / (P36 : ℝ)) / ((rateLoN : ℝ) / (P36 : ℝ)) := div_le_div_of_nonneg_right hnum_le (div_pos (Nat.cast_pos.mpr hrate_pos) P36_posR).le
    _ = ((num * P36 : ℕ) : ℝ) / (rateLoN : ℝ) / (P36 : ℝ) := by push_cast; field_simp [(Nat.cast_pos.mpr hrate_pos).ne', P36_posR.ne']
    _ ≤ ((ceilDiv (num * P36) rateLoN : ℕ) : ℝ) / (P36 : ℝ) := div_le_div_of_nonneg_right hcd P36_posR.le

/-- **MASTER `wide512` `e^{S0}`-SHIFTED `L(s, χ_{-4})` QUARTIC BAND CERTIFICATION THEOREM (`P36`):**
    Certifies high-`k` degree-4 quartic bands (`Q2..Q6`, `20 ≤ n ≤ 119`) with `expoHi, tailExpoHi ≤ 512 * P36`
    and optional `e^{S0}` exponential shift. -/
theorem chi4_band_all_rows_deg4_hyperbolic_wide
    {S0 kStart m N fuel aN bN half_hN cNum cDen eA32L eA32H eA2L eA2H eL eH e128L e128H eS0Hi xBLoN e15BHiN eNegxBShiftHiN : ℕ}
    {u0s uts sumVec : List ℕ} {e2s e2ts : List (ℕ × ℕ)} {moms : List (Bool × ℕ × ℕ)}
    {nodes : List (ℕ × ℕ × ℕ × ℕ)}
    (hfuel : 2 * N + 1 ≤ 2 ^ fuel)
    (hS0_cap : S0 ≤ 128) (heL_ge : P36 ≤ eL)
    (hS0_a : S0 * P36 ≤ loMul36 PI4_LO36 eA2L) (hS0_b : S0 * P36 ≤ xBLoN)
    (heS0 : (expPos36_any 0 (S0 * P36)).2 = eS0Hi)
    (heA32 : expPos36_any ((3 * aN) / 2) ((3 * aN + 1) / 2) = (eA32L, eA32H))
    (heA2 : expPos36_any (2 * aN) (2 * aN) = (eA2L, eA2H))
    (heH : expPos36_small half_hN half_hN = (eL, eH))
    (he128 : (loPow36 8 eL 128, hiPow36 8 eH 128) = (e128L, e128H))
    (hsum : simpRangeVecSum N (chi4BandPacked36Shift S0 kStart m aN (2 * half_hN) cNum cDen eA32L eA32H eA2L eA2H eL eH e128L e128H) fuel 0 (2 * N + 1) = sumVec)
    (hbVals : (loMul36 PI4_LO36 (expPos36_any (2 * bN) (2 * bN)).1,
      (expPos36_any ((3 * bN) / 2) ((3 * bN + 1) / 2)).2) = (xBLoN, e15BHiN))
    (heNegShift : (expNeg36_bracket (xBLoN - S0 * P36) (xBLoN - S0 * P36 + 1)).2 = eNegxBShiftHiN)
    (he2s : expPosList36 u0s = e2s)
    (he2ts : expPosList36 uts = e2ts)
    (hmoms : buildMomFrom
      (chi4BandMomentCert36Wide S0 kStart m aN bN (2 * half_hN) cNum cDen eS0Hi xBLoN e15BHiN eNegxBShiftHiN u0s uts e2s e2ts sumVec)
      0 m = moms)
    (hcert : chi4CheckQuarticBandCert36Wide kStart m N aN bN half_hN cNum cDen u0s uts moms nodes = true) :
    ∀ n : ℕ, kStart ≤ n → n + 4 < kStart + m →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  unfold chi4CheckQuarticBandCert36Wide at hcert; dsimp only at hcert
  obtain ⟨hhdr, hlistOk⟩ := bool_and_split hcert
  obtain ⟨hhdr, hnd_len_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hut_len_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hu0_len_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hBAh_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hk256_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hhh_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hb3_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hABn_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hcDen_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hcNum_b⟩ := bool_and_split hhdr; obtain ⟨hN1_b, h8N_b⟩ := bool_and_split hhdr
  have hN1 : 1 ≤ N := Nat.le_of_ble_eq_true hN1_b
  have h8N : 8 * N < 2 ^ 14 := Nat.le_of_ble_eq_true h8N_b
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
  obtain ⟨hxB, he15⟩ := Prod.mk.inj hbVals
  set A : ℝ := (aN : ℝ) / (P36 : ℝ); set B : ℝ := (bN : ℝ) / (P36 : ℝ)
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hh : (B - A) / (2 * (N : ℝ)) = ((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ) := by
    dsimp only [A, B]; rw [← sub_div, ← Nat.cast_sub hABn.le, hBAh]; push_cast
    field_simp [(Nat.cast_pos.mpr hN1).ne', P36_posR.ne']
  have ha3 : aN ≤ 3 * P36 := hABn.le.trans hb3
  have ha32_lo : (((3 * aN) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ (3 / 2 : ℝ) * A := by
    have h1 := floorDiv_le_real (3 * aN) 2 (by norm_num)
    have hcan : (3 / 2 : ℝ) * A * (P36 : ℝ) = 3 * (aN : ℝ) / 2 := by dsimp only [A]; field_simp [P36_posR.ne']
    rw [div_le_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have ha32_hi : (3 / 2 : ℝ) * A ≤ (((3 * aN + 1) / 2 : ℕ) : ℝ) / (P36 : ℝ) := by
    have h1 := le_ceilDiv_real (a := 3 * aN) (b := 2) (by norm_num); unfold ceilDiv at h1
    have hcan : (3 / 2 : ℝ) * A * (P36 : ℝ) = 3 * (aN : ℝ) / 2 := by dsimp only [A]; field_simp [P36_posR.ne']
    rw [le_div_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have heA32_s := expPos36_any_sound (x := (3 / 2 : ℝ) * A) (Nat.div_le_of_le_mul (by unfold P36 at ha3 ⊢; linarith)) ha32_lo ha32_hi
  rw [heA32] at heA32_s
  have h2a_eq : ((2 * aN : ℕ) : ℝ) / (P36 : ℝ) = 2 * A := by dsimp only [A]; push_cast; ring
  have heA2_s := expPos36_any_sound (x := 2 * A) (by linarith : 2 * aN ≤ 128 * P36) h2a_eq.le h2a_eq.ge
  rw [heA2] at heA2_s
  have heH_s := expPos36_small_sound (wLo := half_hN) (wHi := half_hN) (w := (half_hN : ℝ) / (P36 : ℝ)) hhh_le le_rfl le_rfl
  rw [heH] at heH_s
  obtain ⟨he128L_eq, he128H_eq⟩ := Prod.mk.inj he128
  have he128L_ge : P36 ≤ e128L := he128L_eq ▸ loPow36_ge_P36_all heL_ge 8 128
  have he128L_s : (e128L : ℝ) / (P36 : ℝ) ≤ (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128 :=
    he128L_eq ▸ loPow36_le 8 eL 128 (by norm_num) heH_s.2.1
  have he128H_s : (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128 ≤ (e128H : ℝ) / (P36 : ℝ) :=
    he128H_eq ▸ hiPow36_ge 8 eH 128 (by norm_num) (Real.exp_pos _).le heH_s.2.2
  have heS0_ge : Real.exp (S0 : ℝ) ≤ (eS0Hi : ℝ) / (P36 : ℝ) := by
    have h1 := (expPos36_any_sound (x := (S0 : ℝ)) (Nat.mul_le_mul_right P36 hS0_cap)
      (by rw [Nat.cast_zero, zero_div]; exact Nat.cast_nonneg S0)
      (by rw [Nat.cast_mul, mul_div_cancel_right₀ _ P36_posR.ne'])).2.2
    rwa [heS0] at h1
  set mCert := chi4BandMomentCert36Wide S0 kStart m aN bN (2 * half_hN) cNum cDen eS0Hi xBLoN e15BHiN eNegxBShiftHiN u0s uts e2s e2ts sumVec
  have hml := chi4CheckQuarticMomList_sound_w moms nodes kStart hlistOk
  rw [← hmoms] at hml
  have hlen : (buildMomFrom mCert 0 m).length = m := buildMomFrom_length_c4w mCert 0 m
  have hget : ∀ r : ℕ, r < m → (buildMomFrom mCert 0 m).getD r (false, 0, 0) = mCert r := fun r hr => by
    simpa only [Nat.zero_add] using buildMomFrom_getD_c4w mCert (false, 0, 0) 0 m r hr
  have hmom_bd : ∀ r : ℕ, r < m →
      (((mCert r).2.1 : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * chi4Phi u) ∧
      Real.exp (S0 : ℝ) * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * chi4Phi u) ≤ (((mCert r).2.2 : ℕ) : ℝ) / (P36 : ℝ) := fun r hr => by
    have hok : (mCert r).1 = true := by have h1 := hml.1 r (by rw [hlen]; exact hr); rwa [hget r hr] at h1
    dsimp only [mCert, chi4BandMomentCert36Wide] at hok ⊢
    obtain ⟨hok, hsLo_gt_b⟩ := bool_and_split hok; obtain ⟨hok, hrate_b⟩ := bool_and_split hok
    obtain ⟨hM4chk, hk255_b⟩ := bool_and_split hok
    have hk255 : 2 * (kStart + r) + 1 < 256 := Nat.le_of_ble_eq_true hk255_b
    have hrate_ok : (3 * P36) / 2 + ceilDiv (2 * (kStart + r) * P36 * P36) bN < 2 * xBLoN := Nat.le_of_ble_eq_true hrate_b
    have hsimp_br := chi4_band_packed_simpson_bracket36_shift hN1 hfuel h8N hcNum hcDen hk256 hr heL_ge he128L_ge hS0_a rfl hh
      heA32_s.2.1 heA32_s.2.2 heA2_s.2.1 heA2_s.2.2 heH_s.2.1 heH_s.2.2 he128L_s he128H_s
    dsimp only at hsimp_br; rw [hsum] at hsimp_br
    have he2_r : expPos36_any (2 * (u0s.getD r 0 * (P36 / 100))) (2 * (u0s.getD r 0 * (P36 / 100))) =
        ((e2s.getD r (0, 0)).1, (e2s.getD r (0, 0)).2) := by
      rw [Prod.mk.eta, ← he2s, expPosList36_getD_c4w u0s r (by rw [hu0_len]; exact hr)]
    have he2t_r : expPos36_any (2 * (uts.getD r 0 * (P36 / 100))) (2 * (uts.getD r 0 * (P36 / 100))) =
        ((e2ts.getD r (0, 0)).1, (e2ts.getD r (0, 0)).2) := by
      rw [Prod.mk.eta, ← he2ts, expPosList36_getD_c4w uts r (by rw [hut_len]; exact hr)]
    set errSN := chi4ErrSimpHi36 (chi4ScaledM4Hi36Wide S0 (kStart + r) cNum cDen
        (u0s.getD r 0 * (P36 / 100)) (uts.getD r 0 * (P36 / 100))
        (e2s.getD r (0, 0)).1 (e2s.getD r (0, 0)).2 (e2ts.getD r (0, 0)).1 (e2ts.getD r (0, 0)).2)
        (bN - aN) (2 * half_hN)
    have hM4_err := chi4_scaled_M4_simpson_err_sound_wide hN1 hM4chk he2_r he2t_r rfl rfl hABn.le hh
    dsimp only at hM4_err
    have htails := chi4_scaled_window_tails_nat36 hcNum hcDen hABn hb3 hk255 rfl rfl (by rw [hxB]; exact hrate_ok)
    dsimp only at htails
    have hs_abs : -((errSN : ℝ) / (P36 : ℝ)) ≤
        Real.exp (S0 : ℝ) * (∫ u in A..B, (u / c) ^ (2 * (kStart + r)) * chi4Phi u) -
        Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * chi4Phi u) A B N ∧
        Real.exp (S0 : ℝ) * (∫ u in A..B, (u / c) ^ (2 * (kStart + r)) * chi4Phi u) -
        Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * chi4Phi u) A B N ≤
        (errSN : ℝ) / (P36 : ℝ) := by
      have hab : |Real.exp (S0 : ℝ) * ((∫ u in A..B, (u / c) ^ (2 * (kStart + r)) * chi4Phi u) -
          compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * chi4Phi u) A B N)| ≤
          (errSN : ℝ) / (P36 : ℝ) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact hM4_err
      have h1 := abs_le.mp hab
      exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    have herr_lt : errSN < (sumVec.getD r 0 * (2 * half_hN)) / (3 * P36) := Nat.le_of_ble_eq_true hsLo_gt_b
    have hL_hi : Real.exp (S0 : ℝ) * (∫ u in (0 : ℝ)..A, (u / c) ^ (2 * (kStart + r)) * chi4Phi u) ≤
        ((hiMul36 eS0Hi (chi4ErrLeftHi36 (kStart + r) aN cNum cDen) : ℕ) : ℝ) / (P36 : ℝ) :=
      hiMul36_mono (Real.exp_pos _).le htails.2.1 heS0_ge htails.2.2.1
    have hR_hi : Real.exp (S0 : ℝ) * (∫ u in Set.Ioi B, (u / c) ^ (2 * (kStart + r)) * chi4Phi u) ≤
        ((chi4ErrRightHi36 (kStart + r) bN cNum cDen xBLoN e15BHiN eNegxBShiftHiN : ℕ) : ℝ) / (P36 : ℝ) :=
      chi4_scaled_right_tail_shift_nat36 hcNum hcDen hABn hb3 hk255 hS0_b hrate_ok hxB he15 heNegShift
    have hsplit : (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * chi4Phi u) =
        (∫ u in (0 : ℝ)..A, (u / c) ^ (2 * (kStart + r)) * chi4Phi u) +
        (∫ u in A..B, (u / c) ^ (2 * (kStart + r)) * chi4Phi u) +
        (∫ u in Set.Ioi B, (u / c) ^ (2 * (kStart + r)) * chi4Phi u) := htails.1
    have hL_nn : 0 ≤ Real.exp (S0 : ℝ) * (∫ u in (0 : ℝ)..A, (u / c) ^ (2 * (kStart + r)) * chi4Phi u) := mul_nonneg (Real.exp_pos _).le htails.2.1
    have hR_nn : 0 ≤ Real.exp (S0 : ℝ) * (∫ u in Set.Ioi B, (u / c) ^ (2 * (kStart + r)) * chi4Phi u) := mul_nonneg (Real.exp_pos _).le htails.2.2.2.1
    have hsimp_lo : (((sumVec.getD r 0 * (2 * half_hN)) / (3 * P36) : ℕ) : ℝ) / (P36 : ℝ) ≤
        Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * chi4Phi u) A B N := hsimp_br.1
    have hsimp_hi : Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * chi4Phi u) A B N ≤
        (((sumVec.getD (m + r) 0 * (2 * half_hN) + (3 * P36 - 1)) / (3 * P36) : ℕ) : ℝ) / (P36 : ℝ) := hsimp_br.2
    rw [hsplit, mul_add, mul_add]
    constructor
    · rw [Nat.cast_sub herr_lt.le, sub_div]
      linarith only [hsimp_lo, hs_abs.1, hL_nn, hR_nn]
    · push_cast; repeat rw [add_div]
      linarith only [hsimp_hi, hs_abs.2, hL_hi, hR_hi]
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
  exact chi4CheckQuarticRow36_sound_scaled hc_pos (Real.exp_pos (S0 : ℝ)) hr_row hb0 hb1 hb2 hb3 hb4

end

#print axioms chi4CheckQuarticRow36_sound_scaled
#print axioms chi4_band_all_rows_deg4_hyperbolic_wide

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36WideM4Engine
