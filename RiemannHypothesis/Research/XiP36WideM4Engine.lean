module

public import RiemannHypothesis.Research.XiP36ShiftedNodeEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiP36WideM4Engine

open MeasureTheory Filter Set Topology Polynomial
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36ShiftedNodeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36WindowNodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36QuarticBandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36ShiftedNodeEngine

@[expose] public section

-- ============================================================================
-- FUSED `e^{S0}`-SHIFTED RIEMANN `ξ(s)` QUARTIC BAND CERTIFIER (`Q2..Q7`)
-- ============================================================================

/-- Pure-`ℕ` left saddle tail bound on `[0, A]` when `2 π e^{2A} ≤ 2k/A + 9/2`. -/
def xiErrLeftSaddleHi36 (k aN cNum cDen e45AHiN eShiftAHiN : ℕ) : ℕ :=
  if aN == 0 then 0
  else
    let acPow := hiPow36 9 (ceilDiv (cDen * aN) cNum) (2 * k)
    125 * hiMul36 (hiMul36 (hiMul36 aN acPow) e45AHiN) eShiftAHiN

/-- Pure-`ℕ` half-split right tail bound on `(B, ∞)` (`2 * k < 512`). -/
def xiErrRightHi36Half (k bN cNum cDen xBLoN e45BHiN eHalfHiN : ℕ) : ℕ :=
  let rateLoN := 2 * xBLoN - ((9 * P36) / 2 + ceilDiv (P36 * P36 * (2 * k)) bN)
  let bcPow := hiPow36 9 (ceilDiv (cDen * bN) cNum) (2 * k)
  let num := 125 * hiMul36 (hiMul36 (hiMul36 bcPow e45BHiN) eHalfHiN) eHalfHiN
  ceilDiv (P36 * num) rateLoN

def xiBandMomentCert36Wide (S0 kStart m aN bN hN cNum cDen xAHiN e45AHiN eShiftAHiN xBLoN e45BHiN eHalfHiN : ℕ)
    (u0s uts : List ℕ) (e2s e2ts : List (ℕ × ℕ)) (sumVec : List ℕ) (r : ℕ) : Bool × ℕ × ℕ :=
  let k := kStart + r
  let u0N := u0s.getD r 0 * (P36 / 100)
  let utN := uts.getD r 0 * (P36 / 100)
  let e2 := e2s.getD r (0, 0)
  let e2t := e2ts.getD r (0, 0)
  let sLo := (sumVec.getD r 0 * hN) / (3 * P36)
  let sHi := (sumVec.getD (m + r) 0 * hN + (3 * P36 - 1)) / (3 * P36)
  let M4Hi := xiScaledM4Hi36Fused S0 k cNum cDen u0N utN e2.1 e2.2 e2t.1 e2t.2
  let errS := chi4ErrSimpHi36 M4Hi (bN - aN) hN
  let errL := xiErrLeftSaddleHi36 k aN cNum cDen e45AHiN eShiftAHiN
  let errR := xiErrRightHi36Half k bN cNum cDen xBLoN e45BHiN eHalfHiN
  let ok := xiScaledM4Check36Fused S0 k cNum cDen u0N utN e2.1 e2.2 e2t.1 e2t.2 &&
    Nat.ble (2 * xAHiN) ((P36 * P36 * (2 * k)) / aN + (9 * P36) / 2) &&
    Nat.blt ((9 * P36) / 2 + ceilDiv (P36 * P36 * (2 * k)) bN) (2 * xBLoN) &&
    Nat.blt errS sLo
  (ok, sLo - errS, sHi + errS + errL + errR)

def xiCheckQuarticBandCert36Wide (kStart m N aN bN half_hN cNum cDen : ℕ) (u0s uts : List ℕ)
    (moms : List (Bool × ℕ × ℕ)) (nodes : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let hdr := Nat.blt 0 N && Nat.blt (8 * N) (2 ^ 14) && Nat.blt 0 cNum && Nat.blt 0 cDen &&
    Nat.blt 0 aN && Nat.blt aN bN && Nat.ble bN (3 * P36) && Nat.ble half_hN (P36 / 16) &&
    Nat.blt (2 * kStart) 512 && (bN - aN == 2 * N * (2 * half_hN)) &&
    (u0s.length == m) && (uts.length == m) && (nodes.length + 4 == m)
  hdr && xiCheckQuarticMomList kStart moms nodes

private theorem xi_phi_le_125_exp {u : ℝ} (hu : 0 ≤ u) :
    polyaKernelPhi u ≤ 125 * Real.exp ((9 / 2 : ℝ) * u) * Real.exp (-(Real.pi * Real.exp (2 * u))) := by
  have hphi_pos : 0 ≤ polyaKernelPhi u := (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le
  have he0 := xi_deriv4_exp_envelope.2.2.2.2.1 u hu; rw [abs_of_nonneg hphi_pos] at he0
  have hsp : Real.exp ((9 / 2 : ℝ) * u) * Real.exp (-(Real.pi * Real.exp (2 * u))) =
      Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) := by rw [← Real.exp_add, sub_eq_add_neg]
  rw [mul_assoc, hsp]
  have h1 : Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) ≤ Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) :=
    Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (-2 : ℝ) ≤ 1 / 7 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs; norm_num at hs
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) (by linarith : (7 : ℝ) ≤ Real.exp 2)).trans (by norm_num)
  have h3 : Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) ≤ (1 / 7 : ℝ) * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) := by
    have hsp3 : Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) =
        Real.exp (-(3 / 4 * Real.pi * Real.exp (2 * u))) * Real.exp (-(Real.pi * Real.exp (2 * u))) := by rw [← Real.exp_add]; congr 1; ring
    rw [hsp3]
    exact mul_le_mul ((Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, Real.one_le_exp (show 0 ≤ 2 * u by linarith)])).trans he2)
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)
  have hpi_le : Real.pi ≤ 315 / 100 := by linarith [Real.pi_lt_d4]
  have hpi2_le : Real.pi ^ 2 ≤ (315 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
  have h12 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 12 * Real.pi)
  nlinarith [Real.exp_pos ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u))]

private theorem xi_scaled_left_tail_saddle_nat36
    {S0 k aN cNum cDen eA2L eA2H xALoN xAHiN e45AHiN eShiftAHiN : ℕ}
    (hS0 : S0 ≤ 128) (hk1 : 1 ≤ k) (hk512 : 2 * k < 512)
    (hcNum : 0 < cNum) (hcDen : 0 < cDen) (ha_pos : 0 < aN) (ha3 : aN ≤ 3 * P36)
    (hsaddle : 2 * xAHiN ≤ (P36 * P36 * (2 * k)) / aN + (9 * P36) / 2)
    (heA2L : (eA2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * ((aN : ℝ) / (P36 : ℝ))))
    (heA2H : Real.exp (2 * ((aN : ℝ) / (P36 : ℝ))) ≤ (eA2H : ℝ) / (P36 : ℝ))
    (hxAL : loMul36 PI_LO36 eA2L = xALoN) (hxAH : hiMul36 PI_HI36 eA2H = xAHiN)
    (he45A : (expPos36_any ((9 * aN) / 2) ((9 * aN + 1) / 2)).2 = e45AHiN)
    (heShiftA : (expSigned36 S0 xALoN xAHiN).2 = eShiftAHiN) :
    let A : ℝ := (aN : ℝ) / (P36 : ℝ); let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    Real.exp (S0 : ℝ) * (∫ u in (0 : ℝ)..A, (u / c) ^ (2 * k) * polyaKernelPhi u) ≤
      ((xiErrLeftSaddleHi36 k aN cNum cDen e45AHiN eShiftAHiN : ℕ) : ℝ) / (P36 : ℝ) := by
  dsimp only
  set A : ℝ := (aN : ℝ) / (P36 : ℝ); set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA_pos : 0 < A := div_pos (Nat.cast_pos.mpr ha_pos) P36_posR
  have hxAL_le : (xALoN : ℝ) / (P36 : ℝ) ≤ Real.pi * Real.exp (2 * A) := by rw [← hxAL]; exact loMul36_mono pi_bracket36.1 heA2L
  have hxAH_ge : Real.pi * Real.exp (2 * A) ≤ (xAHiN : ℝ) / (P36 : ℝ) := by
    rw [← hxAH]; exact hiMul36_mono Real.pi_pos.le (Real.exp_pos _).le pi_bracket36.2 heA2H
  have hP36_2 : 2 * (P36 / 2) = P36 := by unfold P36; norm_num
  have h92_eq : (((9 * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) = 9 / 2 := by
    have hq : (9 * P36) / 2 = 9 * (P36 / 2) := by unfold P36; norm_num
    rw [hq]; push_cast
    have hP2 : ((P36 / 2 : ℕ) : ℝ) * 2 = (P36 : ℝ) := by exact_mod_cast (show (P36 / 2) * 2 = P36 by linarith [hP36_2])
    rw [div_eq_iff P36_posR.ne']; linarith
  have hsad_R : 2 * Real.pi * Real.exp (2 * A) ≤ ((2 * k : ℕ) : ℝ) / A + 9 / 2 := by
    have hfl := floorDiv_le_real (P36 * P36 * (2 * k)) aN ha_pos
    have hdiv_eq : ((P36 * P36 * (2 * k) : ℕ) : ℝ) / (aN : ℝ) / (P36 : ℝ) = ((2 * k : ℕ) : ℝ) / A := by
      dsimp only [A]; push_cast; field_simp [(Nat.cast_pos.mpr ha_pos).ne', P36_posR.ne']
    have hleN : ((2 * xAHiN : ℕ) : ℝ) / (P36 : ℝ) ≤ (((P36 * P36 * (2 * k)) / aN + (9 * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hsaddle) P36_posR.le
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, Nat.cast_add, add_div, h92_eq] at hleN
    have h1 := (div_le_div_of_nonneg_right hfl P36_posR.le).trans_eq hdiv_eq
    linarith only [hxAH_ge, hleN, h1]
  let g : ℝ → ℝ := fun u => u ^ (2 * k) * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u))
  have hg_d : ∀ u : ℝ, HasDerivAt g
      (u ^ (2 * k - 1) * (((2 * k : ℕ) : ℝ) + ((9 / 2 : ℝ) - 2 * Real.pi * Real.exp (2 * u)) * u) *
        Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u))) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ (2 * k)) (((2 * k : ℕ) : ℝ) * u ^ (2 * k - 1)) u := by simpa using hasDerivAt_pow (2 * k) u
    have h2 : HasDerivAt (fun t : ℝ => (9 / 2 : ℝ) * t - Real.pi * Real.exp (2 * t))
        ((9 / 2 : ℝ) - 2 * Real.pi * Real.exp (2 * u)) u := by
      have ha : HasDerivAt (fun t : ℝ => (9 / 2 : ℝ) * t) (9 / 2) u := by simpa using (hasDerivAt_id u).const_mul (9 / 2 : ℝ)
      have hb : HasDerivAt (fun t : ℝ => Real.pi * Real.exp (2 * t)) (2 * Real.pi * Real.exp (2 * u)) u := by
        have he : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * u) * 2) u := by
          simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).exp
        refine (he.const_mul Real.pi).congr_deriv ?_; ring
      exact ha.sub hb
    refine (h1.mul h2.exp).congr_deriv ?_
    have hpow : u ^ (2 * k) = u ^ (2 * k - 1) * u := by
      have hne : 2 * k = (2 * k - 1) + 1 := (Nat.sub_add_cancel (by linarith : 1 ≤ 2 * k)).symm
      conv_lhs => rw [hne, pow_succ]
    rw [hpow]; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 A) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 A)
      (continuousOn_of_forall_continuousAt fun u _ => (hg_d u).continuousAt)
      (fun u _ => (hg_d u).differentiableAt.differentiableWithinAt) fun u hu => by
        have hmem := interior_subset hu
        have hu0 : 0 ≤ u := hmem.1; have huA : u ≤ A := hmem.2
        rw [(hg_d u).deriv]
        have heu : 2 * Real.pi * Real.exp (2 * u) ≤ 2 * Real.pi * Real.exp (2 * A) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        have hfac : 0 ≤ ((2 * k : ℕ) : ℝ) + ((9 / 2 : ℝ) - 2 * Real.pi * Real.exp (2 * u)) * u := by
          rcases le_or_gt (2 * Real.pi * Real.exp (2 * u)) (9 / 2) with hle | hgt
          · have : 0 ≤ ((9 / 2 : ℝ) - 2 * Real.pi * Real.exp (2 * u)) * u := mul_nonneg (by linarith) hu0
            positivity
          · have h1 : (2 * Real.pi * Real.exp (2 * u) - 9 / 2) * u ≤ (((2 * k : ℕ) : ℝ) / A) * A :=
              mul_le_mul (by linarith only [heu, hsad_R]) huA hu0 (by positivity)
            rw [div_mul_cancel₀ _ hA_pos.ne'] at h1; linarith only [h1]
        exact mul_nonneg (mul_nonneg (pow_nonneg hu0 _) hfac) (Real.exp_pos _).le
  have hphi_cont : Continuous polyaKernelPhi :=
    continuous_iff_continuousAt.mpr fun u => (xi_deriv4_exp_envelope.1 u).continuousAt
  have hf_int : IntervalIntegrable (fun u : ℝ => (u / c) ^ (2 * k) * polyaKernelPhi u) volume 0 A :=
    (((continuous_id.div_const c).pow (2 * k)).mul hphi_cont).intervalIntegrable 0 A
  set M_top : ℝ := 125 * (A / c) ^ (2 * k) * Real.exp ((9 / 2 : ℝ) * A) * Real.exp (-(Real.pi * Real.exp (2 * A)))
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) A, (u / c) ^ (2 * k) * polyaKernelPhi u ≤ M_top := fun u hu => by
    have hg_le : g u ≤ g A := hg_mono hu ⟨hA_pos.le, le_rfl⟩ hu.2
    have hsp : ∀ t : ℝ, Real.exp ((9 / 2 : ℝ) * t) * Real.exp (-(Real.pi * Real.exp (2 * t))) =
        Real.exp ((9 / 2 : ℝ) * t - Real.pi * Real.exp (2 * t)) := fun t => by rw [← Real.exp_add, sub_eq_add_neg]
    calc (u / c) ^ (2 * k) * polyaKernelPhi u
        ≤ (u / c) ^ (2 * k) * (125 * Real.exp ((9 / 2 : ℝ) * u) * Real.exp (-(Real.pi * Real.exp (2 * u)))) :=
          mul_le_mul_of_nonneg_left (xi_phi_le_125_exp hu.1) (pow_nonneg (div_nonneg hu.1 hc_pos.le) _)
      _ = (125 / c ^ (2 * k)) * g u := by dsimp only [g]; rw [div_pow, mul_assoc (125 : ℝ), hsp]; ring
      _ ≤ (125 / c ^ (2 * k)) * g A := mul_le_mul_of_nonneg_left hg_le (by positivity)
      _ = M_top := by dsimp only [g, M_top]; rw [div_pow, mul_assoc (125 * _), hsp]; ring
  have hint_le : (∫ u in (0 : ℝ)..A, (u / c) ^ (2 * k) * polyaKernelPhi u) ≤ A * M_top := by
    have h1 := intervalIntegral.integral_mono_on hA_pos.le hf_int intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1; exact h1
  have hmulS : Real.exp (S0 : ℝ) * (∫ u in (0 : ℝ)..A, (u / c) ^ (2 * k) * polyaKernelPhi u) ≤
      125 * (A * (A / c) ^ (2 * k) * Real.exp ((9 / 2 : ℝ) * A) * (Real.exp (S0 : ℝ) * Real.exp (-(Real.pi * Real.exp (2 * A))))) := by
    have h1 := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (S0 : ℝ)).le
    exact h1.trans_eq (by dsimp only [M_top]; ring)
  have hac_eq : A / c = ((cDen * aN : ℕ) : ℝ) / ((cNum : ℝ) * (P36 : ℝ)) := by
    dsimp only [A, c]; push_cast; field_simp [(Nat.cast_pos.mpr hcNum).ne', (Nat.cast_pos.mpr hcDen).ne', P36_posR.ne']
  have hac_le : A / c ≤ ((ceilDiv (cDen * aN) cNum : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hac_eq, le_div_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact le_ceilDiv_real hcNum
  have hac_pow := hiPow36_ge 9 (ceilDiv (cDen * aN) cNum) (2 * k) (by norm_num; linarith) (div_nonneg hA_pos.le hc_pos.le) hac_le
  have he45_hi_le : (9 * aN + 1) / 2 ≤ 128 * P36 := Nat.div_le_of_le_mul (by unfold P36 at ha3 ⊢; linarith)
  have h92_lo : (((9 * aN) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ (9 / 2 : ℝ) * A := by
    have h1 := floorDiv_le_real (9 * aN) 2 (by norm_num)
    have hcan : (9 / 2 : ℝ) * A * (P36 : ℝ) = 9 * (aN : ℝ) / 2 := by dsimp only [A]; field_simp [P36_posR.ne']
    rw [div_le_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have h92_hi : (9 / 2 : ℝ) * A ≤ (((9 * aN + 1) / 2 : ℕ) : ℝ) / (P36 : ℝ) := by
    have h1 := le_ceilDiv_real (a := 9 * aN) (b := 2) (by norm_num); unfold ceilDiv at h1
    have hcan : (9 / 2 : ℝ) * A * (P36 : ℝ) = 9 * (aN : ℝ) / 2 := by dsimp only [A]; field_simp [P36_posR.ne']
    rw [le_div_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have he45_ge : Real.exp ((9 / 2 : ℝ) * A) ≤ (e45AHiN : ℝ) / (P36 : ℝ) := by
    rw [← he45A]; exact (expPos36_any_sound (x := (9 / 2 : ℝ) * A) he45_hi_le h92_lo h92_hi).2.2
  have heShift_ge : Real.exp (S0 : ℝ) * Real.exp (-(Real.pi * Real.exp (2 * A))) ≤ (eShiftAHiN : ℝ) / (P36 : ℝ) := by
    rw [← heShiftA]; exact (expSigned36_sound (x := Real.pi * Real.exp (2 * A)) hS0 hxAL_le hxAH_ge).2
  have hp1 := hiMul36_mono hA_pos.le (pow_nonneg (div_nonneg hA_pos.le hc_pos.le) _) (le_rfl : A ≤ (aN : ℝ) / (P36 : ℝ)) hac_pow
  have hp2 := hiMul36_mono (by positivity) (Real.exp_pos _).le hp1 he45_ge
  have hp3 := hiMul36_mono (by positivity) (by positivity) hp2 heShift_ge
  have ha0b : (aN == 0) = false := beq_false_of_ne ha_pos.ne'
  unfold xiErrLeftSaddleHi36; simp only [ha0b, Bool.false_eq_true, ↓reduceIte]
  refine hmulS.trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hp3 (by norm_num)

private theorem xi_scaled_right_tail_half_nat36
    {S0 k aN bN cNum cDen xBLoN e45BHiN eHalfHiN : ℕ}
    (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hABn : aN < bN) (hb3 : bN ≤ 3 * P36)
    (hk512 : 2 * k < 512) (hS0_b : P36 * S0 ≤ xBLoN)
    (hrate_ok : (9 * P36) / 2 + ceilDiv (P36 * P36 * (2 * k)) bN < 2 * xBLoN)
    (hxB : loMul36 PI_LO36 (expPos36_any (2 * bN) (2 * bN)).1 = xBLoN)
    (he45 : (expPos36_any ((9 * bN) / 2) ((9 * bN + 1) / 2)).2 = e45BHiN)
    (heHalf : (expNeg36_bracket ((xBLoN - P36 * S0) / 2) ((xBLoN - P36 * S0) / 2 + 1)).2 = eHalfHiN) :
    let A : ℝ := (aN : ℝ) / (P36 : ℝ); let B : ℝ := (bN : ℝ) / (P36 : ℝ); let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * k) * polyaKernelPhi u) =
      (∫ u in (0 : ℝ)..A, (u / c) ^ (2 * k) * polyaKernelPhi u) +
      (∫ u in A..B, (u / c) ^ (2 * k) * polyaKernelPhi u) +
      (∫ u in Set.Ioi B, (u / c) ^ (2 * k) * polyaKernelPhi u) ∧
    Real.exp (S0 : ℝ) * (∫ u in Set.Ioi B, (u / c) ^ (2 * k) * polyaKernelPhi u) ≤
      ((xiErrRightHi36Half k bN cNum cDen xBLoN e45BHiN eHalfHiN : ℕ) : ℝ) / (P36 : ℝ) := by
  dsimp only
  set A : ℝ := (aN : ℝ) / (P36 : ℝ); set B : ℝ := (bN : ℝ) / (P36 : ℝ); set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hAB : A < B := by dsimp only [A, B]; exact div_lt_div_of_pos_right (by exact_mod_cast hABn) P36_posR
  have hb_pos : 0 < bN := lt_of_le_of_lt (Nat.zero_le _) hABn
  have hB_pos : 0 < B := by dsimp only [B]; exact div_pos (Nat.cast_pos.mpr hb_pos) P36_posR
  have h2B_eq : ((2 * bN : ℕ) : ℝ) / (P36 : ℝ) = 2 * B := by dsimp only [B]; push_cast; ring
  have he2B := expPos36_any_sound (x := 2 * B) (by linarith only [hb3] : 2 * bN ≤ 128 * P36) h2B_eq.le h2B_eq.ge
  have hxB_le : (xBLoN : ℝ) / (P36 : ℝ) ≤ Real.pi * Real.exp (2 * B) := by
    rw [← hxB]; exact loMul36_mono pi_bracket36.1 he2B.2.1
  have h92_hi_le : (9 * bN + 1) / 2 ≤ 128 * P36 := Nat.div_le_of_le_mul (by unfold P36 at hb3 ⊢; linarith)
  have h92_lo : (((9 * bN) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ (9 / 2 : ℝ) * B := by
    have h1 := floorDiv_le_real (9 * bN) 2 (by norm_num)
    have hcan : (9 / 2 : ℝ) * B * (P36 : ℝ) = 9 * (bN : ℝ) / 2 := by dsimp only [B]; field_simp [P36_posR.ne']
    rw [div_le_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have h92_hi : (9 / 2 : ℝ) * B ≤ (((9 * bN + 1) / 2 : ℕ) : ℝ) / (P36 : ℝ) := by
    have h1 := le_ceilDiv_real (a := 9 * bN) (b := 2) (by norm_num); unfold ceilDiv at h1
    have hcan : (9 / 2 : ℝ) * B * (P36 : ℝ) = 9 * (bN : ℝ) / 2 := by dsimp only [B]; field_simp [P36_posR.ne']
    rw [le_div_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have he45B_ge : Real.exp ((9 / 2 : ℝ) * B) ≤ (e45BHiN : ℝ) / (P36 : ℝ) := by
    rw [← he45]; exact (expPos36_any_sound (x := (9 / 2 : ℝ) * B) h92_hi_le h92_lo h92_hi).2.2
  set d := xBLoN - P36 * S0
  set yH : ℝ := ((d / 2 : ℕ) : ℝ) / (P36 : ℝ)
  have heHalf_ge : Real.exp (-yH) ≤ (eHalfHiN : ℝ) / (P36 : ℝ) := by
    rw [← heHalf]
    exact (expNeg36_bracket_sound (xLo := d / 2) (xHi := d / 2 + 1) (x := yH) le_rfl
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (d / 2)) P36_posR.le)).2
  have henHalf_sq : Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ))) ≤ Real.exp (-yH) * Real.exp (-yH) := by
    have h2d : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
    have h2y : 2 * yH ≤ (d : ℝ) / (P36 : ℝ) := by
      dsimp only [yH]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by exact_mod_cast h2d) P36_posR.le
    have hL : Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ))) = Real.exp (-((d : ℝ) / (P36 : ℝ))) := by
      rw [← Real.exp_add]; dsimp only [d]; rw [Nat.cast_sub hS0_b, sub_div, Nat.cast_mul, mul_div_cancel_left₀ _ P36_posR.ne']; congr 1; ring
    rw [hL, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [h2y])
  set subN := (9 * P36) / 2 + ceilDiv (P36 * P36 * (2 * k)) bN
  set rateLoN := 2 * xBLoN - subN
  have hrate_pos : 0 < rateLoN := Nat.sub_pos_of_lt hrate_ok
  have hP36_2 : 2 * (P36 / 2) = P36 := by unfold P36; norm_num
  have hrate_le : (rateLoN : ℝ) / (P36 : ℝ) ≤ 2 * ((xBLoN : ℝ) / (P36 : ℝ)) - 9 / 2 - ((2 * k : ℕ) : ℝ) / B := by
    have h92_eq : (((9 * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) = 9 / 2 := by
      have hq : (9 * P36) / 2 = 9 * (P36 / 2) := by unfold P36; norm_num
      rw [hq]; push_cast
      have hP2 : ((P36 / 2 : ℕ) : ℝ) * 2 = (P36 : ℝ) := by exact_mod_cast (show (P36 / 2) * 2 = P36 by linarith only [hP36_2])
      rw [div_eq_iff P36_posR.ne']; linarith only [hP2]
    have h2k_le : ((2 * k : ℕ) : ℝ) / B ≤ ((ceilDiv (P36 * P36 * (2 * k)) bN : ℕ) : ℝ) / (P36 : ℝ) := by
      have hc := le_ceilDiv_real (a := P36 * P36 * (2 * k)) (b := bN) hb_pos
      have heq : ((2 * k : ℕ) : ℝ) / B = ((P36 * P36 * (2 * k) : ℕ) : ℝ) / (bN : ℝ) / (P36 : ℝ) := by
        dsimp only [B]; push_cast; field_simp [(Nat.cast_pos.mpr hb_pos).ne', P36_posR.ne']
      rw [heq]; exact div_le_div_of_nonneg_right hc P36_posR.le
    dsimp only [rateLoN]; rw [Nat.cast_sub hrate_ok.le, sub_div]; dsimp only [subN]
    rw [Nat.cast_add, add_div, h92_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; linarith only [h2k_le]
  have htAll := xi_scaled_window_tails (k := k) hc_pos hA0 hAB hxB_le he45B_ge
    (div_pos (Nat.cast_pos.mpr hrate_pos) P36_posR) hrate_le
  have htR := htAll.2.2.2.2
  refine ⟨htAll.1, ?_⟩
  have hmulR := mul_le_mul_of_nonneg_left htR (Real.exp_pos (S0 : ℝ)).le
  have hbc_eq : B / c = ((cDen * bN : ℕ) : ℝ) / ((cNum : ℝ) * (P36 : ℝ)) := by
    dsimp only [B, c]; push_cast; field_simp [(Nat.cast_pos.mpr hcNum).ne', (Nat.cast_pos.mpr hcDen).ne', P36_posR.ne']
  have hbc_le : B / c ≤ ((ceilDiv (cDen * bN) cNum : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hbc_eq, le_div_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact le_ceilDiv_real hcNum
  have hbc_pow := hiPow36_ge 9 (ceilDiv (cDen * bN) cNum) (2 * k) ((show (2 : ℕ) ^ 9 = 512 from rfl) ▸ hk512) (div_nonneg hB_pos.le hc_pos.le) hbc_le
  have hprod1 := hiMul36_mono (pow_nonneg (div_nonneg hB_pos.le hc_pos.le) _)
    (div_nonneg (Nat.cast_nonneg e45BHiN) P36_posR.le) hbc_pow le_rfl
  have hprod2 := hiMul36_mono (by positivity) (Real.exp_pos _).le hprod1 heHalf_ge
  have hprod3 := hiMul36_mono (by positivity) (Real.exp_pos _).le hprod2 heHalf_ge
  unfold xiErrRightHi36Half; dsimp only
  set num := 125 * hiMul36 (hiMul36 (hiMul36 (hiPow36 9 (ceilDiv (cDen * bN) cNum) (2 * k)) e45BHiN) eHalfHiN) eHalfHiN
  have hnum_le : 125 * (B / c) ^ (2 * k) * ((e45BHiN : ℝ) / (P36 : ℝ)) * (Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ)))) ≤ (num : ℝ) / (P36 : ℝ) := by
    have hstep : 125 * (B / c) ^ (2 * k) * ((e45BHiN : ℝ) / (P36 : ℝ)) * (Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ)))) ≤
        125 * ((B / c) ^ (2 * k) * ((e45BHiN : ℝ) / (P36 : ℝ)) * Real.exp (-yH) * Real.exp (-yH)) := by
      have h1 := mul_le_mul_of_nonneg_left henHalf_sq (show 0 ≤ 125 * (B / c) ^ (2 * k) * ((e45BHiN : ℝ) / (P36 : ℝ)) by positivity)
      exact h1.trans_eq (by ring)
    refine hstep.trans ?_
    dsimp only [num]; rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hprod3 (by norm_num)
  have hcd := le_ceilDiv_real (a := P36 * num) (b := rateLoN) hrate_pos
  have hrearr : Real.exp (S0 : ℝ) * (125 * (B / c) ^ (2 * k) * ((e45BHiN : ℝ) / (P36 : ℝ)) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ))) / ((rateLoN : ℝ) / (P36 : ℝ))) =
      125 * (B / c) ^ (2 * k) * ((e45BHiN : ℝ) / (P36 : ℝ)) * (Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ)))) / ((rateLoN : ℝ) / (P36 : ℝ)) := by ring
  rw [hrearr] at hmulR
  refine hmulR.trans ?_
  calc 125 * (B / c) ^ (2 * k) * ((e45BHiN : ℝ) / (P36 : ℝ)) * (Real.exp (S0 : ℝ) * Real.exp (-((xBLoN : ℝ) / (P36 : ℝ)))) / ((rateLoN : ℝ) / (P36 : ℝ))
      ≤ ((num : ℝ) / (P36 : ℝ)) / ((rateLoN : ℝ) / (P36 : ℝ)) := div_le_div_of_nonneg_right hnum_le (div_pos (Nat.cast_pos.mpr hrate_pos) P36_posR).le
    _ = ((P36 * num : ℕ) : ℝ) / (rateLoN : ℝ) / (P36 : ℝ) := by push_cast; field_simp [(Nat.cast_pos.mpr hrate_pos).ne', P36_posR.ne']
    _ ≤ ((ceilDiv (P36 * num) rateLoN : ℕ) : ℝ) / (P36 : ℝ) := div_le_div_of_nonneg_right hcd P36_posR.le

/-- **MASTER FUSED `e^{S0}`-SHIFTED RIEMANN `ξ(s)` QUARTIC BAND CERTIFICATION THEOREM (`Q2..Q7`):** -/
theorem xi_band_all_rows_deg4_hyperbolic_wide
    {S0 kStart m N fuel aN bN half_hN cNum cDen eA12L eA12H eA2L eA2H eL eH e128L e128H xALoN xAHiN e45AHiN eShiftAHiN xBLoN e45BHiN eHalfHiN : ℕ}
    {u0s uts sumVec : List ℕ} {e2s e2ts : List (ℕ × ℕ)} {moms : List (Bool × ℕ × ℕ)}
    {nodes : List (ℕ × ℕ × ℕ × ℕ)}
    (hfuel : 2 * N + 1 ≤ 2 ^ fuel)
    (hS0_cap : S0 ≤ 128) (hS0_b : P36 * S0 ≤ xBLoN)
    (heA12 : expPos36_any (aN / 2) ((aN + 1) / 2) = (eA12L, eA12H))
    (heA2 : expPos36_any (2 * aN) (2 * aN) = (eA2L, eA2H))
    (heH : expPos36_small half_hN half_hN = (eL, eH))
    (he128 : (loPow36 8 eL 128, hiPow36 8 eH 128) = (e128L, e128H))
    (haVals : (loMul36 PI_LO36 eA2L, hiMul36 PI_HI36 eA2H,
      (expPos36_any ((9 * aN) / 2) ((9 * aN + 1) / 2)).2,
      (expSigned36 S0 xALoN xAHiN).2) = (xALoN, xAHiN, e45AHiN, eShiftAHiN))
    (hsum : simpRangeVecSum N (xiBandPacked36Shift S0 kStart m aN (2 * half_hN) cNum cDen eA12L eA12H eA2L eA2H eL eH e128L e128H) fuel 0 (2 * N + 1) = sumVec)
    (hbVals : (loMul36 PI_LO36 (expPos36_any (2 * bN) (2 * bN)).1,
      (expPos36_any ((9 * bN) / 2) ((9 * bN + 1) / 2)).2) = (xBLoN, e45BHiN))
    (heHalf : (expNeg36_bracket ((xBLoN - P36 * S0) / 2) ((xBLoN - P36 * S0) / 2 + 1)).2 = eHalfHiN)
    (he2s : expPosList36 u0s = e2s)
    (he2ts : expPosList36 uts = e2ts)
    (hmoms : buildMomFrom
      (xiBandMomentCert36Wide S0 kStart m aN bN (2 * half_hN) cNum cDen xAHiN e45AHiN eShiftAHiN xBLoN e45BHiN eHalfHiN u0s uts e2s e2ts sumVec)
      0 m = moms)
    (hcert : xiCheckQuarticBandCert36Wide kStart m N aN bN half_hN cNum cDen u0s uts moms nodes = true) :
    ∀ n : ℕ, kStart ≤ n → n + 4 < kStart + m →
      IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  unfold xiCheckQuarticBandCert36Wide at hcert; dsimp only at hcert
  obtain ⟨hhdr, hlistOk⟩ := bool_and_split hcert
  obtain ⟨hhdr, hnd_len_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hut_len_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hu0_len_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hBAh_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hk512_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hhh_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hb3_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hABn_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, ha_pos_b⟩ := bool_and_split hhdr
  obtain ⟨hhdr, hcDen_b⟩ := bool_and_split hhdr; obtain ⟨hhdr, hcNum_b⟩ := bool_and_split hhdr
  obtain ⟨hN1_b, h8N_b⟩ := bool_and_split hhdr
  have hN1 : 1 ≤ N := Nat.le_of_ble_eq_true hN1_b
  have h8N : 8 * N < 2 ^ 14 := Nat.le_of_ble_eq_true h8N_b
  have hcNum : 0 < cNum := Nat.le_of_ble_eq_true hcNum_b
  have hcDen : 0 < cDen := Nat.le_of_ble_eq_true hcDen_b
  have ha_pos : 0 < aN := Nat.le_of_ble_eq_true ha_pos_b
  have hABn : aN < bN := Nat.le_of_ble_eq_true hABn_b
  have hb3 : bN ≤ 3 * P36 := Nat.le_of_ble_eq_true hb3_b
  have hhh_le : half_hN ≤ P36 / 16 := Nat.le_of_ble_eq_true hhh_b
  have hk512 : 2 * kStart < 512 := Nat.le_of_ble_eq_true hk512_b
  have hBAh : bN - aN = 2 * N * (2 * half_hN) := eq_of_beq hBAh_b
  have hu0_len : u0s.length = m := eq_of_beq hu0_len_b
  have hut_len : uts.length = m := eq_of_beq hut_len_b
  have hnd_len : nodes.length + 4 = m := eq_of_beq hnd_len_b
  obtain ⟨hxAL, hxAH_r⟩ := Prod.mk.inj haVals
  obtain ⟨hxAH, he45A_r⟩ := Prod.mk.inj hxAH_r
  obtain ⟨he45A, heShiftA⟩ := Prod.mk.inj he45A_r
  obtain ⟨hxB, he45B⟩ := Prod.mk.inj hbVals
  set A : ℝ := (aN : ℝ) / (P36 : ℝ); set B : ℝ := (bN : ℝ) / (P36 : ℝ); set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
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
  have heH_s := expPos36_small_sound (wLo := half_hN) (wHi := half_hN) (w := (half_hN : ℝ) / (P36 : ℝ)) hhh_le le_rfl le_rfl
  rw [heH] at heH_s
  obtain ⟨he128L_eq, he128H_eq⟩ := Prod.mk.inj he128
  have he128L_s : (e128L : ℝ) / (P36 : ℝ) ≤ (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128 :=
    he128L_eq ▸ loPow36_le 8 eL 128 (by norm_num) heH_s.2.1
  have he128H_s : (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ 128 ≤ (e128H : ℝ) / (P36 : ℝ) :=
    he128H_eq ▸ hiPow36_ge 8 eH 128 (by norm_num) (Real.exp_pos _).le heH_s.2.2
  set mCert := xiBandMomentCert36Wide S0 kStart m aN bN (2 * half_hN) cNum cDen xAHiN e45AHiN eShiftAHiN xBLoN e45BHiN eHalfHiN u0s uts e2s e2ts sumVec
  have hml := xiCheckQuarticMomList_sound moms nodes kStart hlistOk
  rw [← hmoms] at hml
  have hlen : (buildMomFrom mCert 0 m).length = m := buildMomFrom_length_xiq mCert 0 m
  have hget : ∀ r : ℕ, r < m → (buildMomFrom mCert 0 m).getD r (false, 0, 0) = mCert r := fun r hr => by
    simpa only [Nat.zero_add] using buildMomFrom_getD_xiq mCert (false, 0, 0) 0 m r hr
  have hmom_bd : ∀ r : ℕ, r < m →
      (((mCert r).2.1 : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp (S0 : ℝ) * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) ∧
      Real.exp (S0 : ℝ) * (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) ≤ (((mCert r).2.2 : ℕ) : ℝ) / (P36 : ℝ) := fun r hr => by
    have hok : (mCert r).1 = true := by have h1 := hml.1 r (by rw [hlen]; exact hr); rwa [hget r hr] at h1
    dsimp only [mCert, xiBandMomentCert36Wide] at hok ⊢
    obtain ⟨hok, hsLo_gt_b⟩ := bool_and_split hok; obtain ⟨hok, hrate_b⟩ := bool_and_split hok
    obtain ⟨hM4chk, hsad_b⟩ := bool_and_split hok
    have hsad_ok : 2 * xAHiN ≤ (P36 * P36 * (2 * (kStart + r))) / aN + (9 * P36) / 2 := Nat.le_of_ble_eq_true hsad_b
    have hrate_ok : (9 * P36) / 2 + ceilDiv (P36 * P36 * (2 * (kStart + r))) bN < 2 * xBLoN := Nat.le_of_ble_eq_true hrate_b
    have hM4_parts := hM4chk
    unfold xiScaledM4Check36Fused at hM4_parts; dsimp only at hM4_parts
    obtain ⟨hM4_parts, _⟩ := bool_and_split hM4_parts; obtain ⟨hM4_parts, _⟩ := bool_and_split hM4_parts
    obtain ⟨hM4_parts, _⟩ := bool_and_split hM4_parts; obtain ⟨hM4_parts, _⟩ := bool_and_split hM4_parts
    obtain ⟨hM4_parts, _⟩ := bool_and_split hM4_parts; obtain ⟨hM4_parts, _⟩ := bool_and_split hM4_parts
    obtain ⟨hM4_parts, _⟩ := bool_and_split hM4_parts; obtain ⟨hM4_parts, _⟩ := bool_and_split hM4_parts
    obtain ⟨hM4_parts, hk512_r_b⟩ := bool_and_split hM4_parts; obtain ⟨hM4_parts, _⟩ := bool_and_split hM4_parts
    obtain ⟨hk3_r_b, _⟩ := bool_and_split hM4_parts
    have hk3_r : 3 ≤ kStart + r := Nat.le_of_ble_eq_true hk3_r_b
    have hk512_r : 2 * (kStart + r) < 512 := Nat.le_of_ble_eq_true hk512_r_b
    have hsimp_br := xi_band_packed_simpson_bracket36_shift hN1 hfuel h8N hS0_cap hcNum hcDen hk512 hr rfl hh
      heA12_s.2.1 heA12_s.2.2 heA2_s.2.1 heA2_s.2.2 heH_s.2.1 heH_s.2.2 he128L_s he128H_s
    dsimp only at hsimp_br; rw [hsum] at hsimp_br
    have he2_r : expPos36_any (2 * (u0s.getD r 0 * (P36 / 100))) (2 * (u0s.getD r 0 * (P36 / 100))) =
        ((e2s.getD r (0, 0)).1, (e2s.getD r (0, 0)).2) := by
      rw [Prod.mk.eta, ← he2s, expPosList36_getD_xiq u0s r (by rw [hu0_len]; exact hr)]
    have he2t_r : expPos36_any (2 * (uts.getD r 0 * (P36 / 100))) (2 * (uts.getD r 0 * (P36 / 100))) =
        ((e2ts.getD r (0, 0)).1, (e2ts.getD r (0, 0)).2) := by
      rw [Prod.mk.eta, ← he2ts, expPosList36_getD_xiq uts r (by rw [hut_len]; exact hr)]
    set errSN := chi4ErrSimpHi36 (xiScaledM4Hi36Fused S0 (kStart + r) cNum cDen
        (u0s.getD r 0 * (P36 / 100)) (uts.getD r 0 * (P36 / 100))
        (e2s.getD r (0, 0)).1 (e2s.getD r (0, 0)).2 (e2ts.getD r (0, 0)).1 (e2ts.getD r (0, 0)).2)
        (bN - aN) (2 * half_hN)
    have hM4_err := xi_scaled_M4_simpson_err_sound_fused hN1 hM4chk he2_r he2t_r rfl rfl hABn.le hh
    dsimp only at hM4_err
    have hs_abs : -((errSN : ℝ) / (P36 : ℝ)) ≤
        Real.exp (S0 : ℝ) * (∫ u in A..B, (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) -
        Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) A B N ∧
        Real.exp (S0 : ℝ) * (∫ u in A..B, (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) -
        Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) A B N ≤
        (errSN : ℝ) / (P36 : ℝ) := by
      have hab : |Real.exp (S0 : ℝ) * ((∫ u in A..B, (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) -
          compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) A B N)| ≤
          (errSN : ℝ) / (P36 : ℝ) := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact hM4_err
      have h1 := abs_le.mp hab; exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    have herr_lt : errSN < (sumVec.getD r 0 * (2 * half_hN)) / (3 * P36) := Nat.le_of_ble_eq_true hsLo_gt_b
    have hL_hi : Real.exp (S0 : ℝ) * (∫ u in (0 : ℝ)..A, (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) ≤
        ((xiErrLeftSaddleHi36 (kStart + r) aN cNum cDen e45AHiN eShiftAHiN : ℕ) : ℝ) / (P36 : ℝ) :=
      xi_scaled_left_tail_saddle_nat36 hS0_cap (by linarith only [hk3_r] : 1 ≤ kStart + r) hk512_r
        hcNum hcDen ha_pos ha3 hsad_ok heA2_s.2.1 heA2_s.2.2 hxAL hxAH he45A heShiftA
    have hR_all := xi_scaled_right_tail_half_nat36 hcNum hcDen hABn hb3 hk512_r hS0_b hrate_ok hxB he45B heHalf
    have hsplit : (∫ u in Set.Ioi (0 : ℝ), (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) =
        (∫ u in (0 : ℝ)..A, (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) +
        (∫ u in A..B, (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) +
        (∫ u in Set.Ioi B, (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) := hR_all.1
    have hR_hi : Real.exp (S0 : ℝ) * (∫ u in Set.Ioi B, (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) ≤
        ((xiErrRightHi36Half (kStart + r) bN cNum cDen xBLoN e45BHiN eHalfHiN : ℕ) : ℝ) / (P36 : ℝ) := hR_all.2
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    have hAB : A < B := by dsimp only [A, B]; exact div_lt_div_of_pos_right (by exact_mod_cast hABn) P36_posR
    have hL_nn : 0 ≤ Real.exp (S0 : ℝ) * (∫ u in (0 : ℝ)..A, (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hA0 fun u hu =>
        mul_nonneg (pow_nonneg (div_nonneg hu.1 hc_pos.le) _) (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le)
    have hR_nn : 0 ≤ Real.exp (S0 : ℝ) * (∫ u in Set.Ioi B, (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) :=
      mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun u hu =>
        mul_nonneg (pow_nonneg (div_nonneg (by linarith [Set.mem_Ioi.mp hu]) hc_pos.le) _) (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le)
    have hsimp_lo : (((sumVec.getD r 0 * (2 * half_hN)) / (3 * P36) : ℕ) : ℝ) / (P36 : ℝ) ≤
        Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) A B N := hsimp_br.1
    have hsimp_hi : Real.exp (S0 : ℝ) * compositeSimpsonAB (fun u => (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u) A B N ≤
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
  have hr4_m : r + 4 < m := by linarith only [hnr, hhi]
  have hr_row := hml.2 r (by linarith only [hr4_m, hnd_len]) (by rw [hlen]; exact hr4_m)
  dsimp only at hr_row
  rw [hget r (by linarith only [hr4_m]), hget (r + 1) (by linarith only [hr4_m]),
    hget (r + 2) (by linarith only [hr4_m]), hget (r + 3) (by linarith only [hr4_m]),
    hget (r + 4) (by linarith only [hr4_m]), hnr] at hr_row
  have hb0 := hmom_bd r (by linarith only [hr4_m]); rw [hnr] at hb0
  have hb1 := hmom_bd (r + 1) (by linarith only [hr4_m]); rw [show kStart + (r + 1) = n + 1 by linarith only [hnr]] at hb1
  have hb2 := hmom_bd (r + 2) (by linarith only [hr4_m]); rw [show kStart + (r + 2) = n + 2 by linarith only [hnr]] at hb2
  have hb3 := hmom_bd (r + 3) (by linarith only [hr4_m]); rw [show kStart + (r + 3) = n + 3 by linarith only [hnr]] at hb3
  have hb4 := hmom_bd (r + 4) (by linarith only [hr4_m]); rw [show kStart + (r + 4) = n + 4 by linarith only [hnr]] at hb4
  exact xiCheckQuarticRow36_sound_scaled hc_pos (Real.exp_pos (S0 : ℝ)) hr_row hb0 hb1 hb2 hb3 hb4

end

#print axioms xi_band_all_rows_deg4_hyperbolic_wide

end ExactFlickerTheorem.RiemannHypothesis.Research.XiP36WideM4Engine
