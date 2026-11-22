module

public import RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds

@[expose] public section

-- ============================================================================
-- SECTION 1: `P36 = 10^{36}` CONSTANTS, CEILING DIVISION & `chi4PhiNode36`
-- ============================================================================

def PI4_LO36 : ℕ := 785398163397448309615000000000000000
def PI4_HI36 : ℕ := 785398163397448309618000000000000000

def ceilDiv (a b : ℕ) : ℕ := (a + (b - 1)) / b

theorem pi_div_four_bracket36 :
    (PI4_LO36 : ℝ) / (P36 : ℝ) ≤ Real.pi / 4 ∧ Real.pi / 4 ≤ (PI4_HI36 : ℝ) / (P36 : ℝ) := by
  unfold PI4_LO36 PI4_HI36 P36
  constructor
  · have h := Real.pi_gt_d20; norm_num at h ⊢; linarith
  · have h := Real.pi_lt_d20; norm_num at h ⊢; linarith

theorem le_ceilDiv_real {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + (b - 1)) b
  have hlt : (a + (b - 1)) % b ≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hb)
  have hnat : a ≤ ((a + (b - 1)) / b) * b := by linarith [mul_comm b ((a + (b - 1)) / b)]
  have hR : (a : ℝ) ≤ (((a + (b - 1)) / b : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  exact (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr hR

theorem floorDiv_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hR : ((a / b : ℕ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a b
  exact (le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr hR

private theorem nat_sub_le_real {a b : ℕ} {s : ℝ} (hs : 0 ≤ s) (h : (a : ℝ) - (b : ℝ) ≤ s) :
    ((a - b : ℕ) : ℝ) ≤ s := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero]; exact hs

private theorem real_le_nat_sub {a b : ℕ} {s : ℝ} (h : s ≤ (a : ℝ) - (b : ℝ)) :
    s ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero]; linarith

private theorem chi4Phi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ chi4Phi u := by
  have h4 := certified_all_nine_heegner_discriminants.2.1
  exact ((hasDerivAt_log_charPolyaKernel_chain (by norm_num) h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1
    (Or.inr ⟨rfl, char4_char8_primitive_and_lifts.1.2.2.1⟩) (show chi4Z 1 = 1 from rfl)
    (fun _ ht => chi4_one_add_R_pos_all ht)).1 u (by linarith)).1.le

/-- Pointwise `P36` enclosure for `chi4Phi (uN / P36)` using the 5-term exact split (`n = 1,3,5,7,9`). -/
def chi4PhiNode36 (uN : ℕ) : ℕ × ℕ :=
  let e2 := expPos36_any (2 * uN) (2 * uN)
  let e32 := expPos36_any ((3 * uN) / 2) ((3 * uN + 1) / 2)
  let xLo := loMul36 PI4_LO36 e2.1
  let xHi := hiMul36 PI4_HI36 e2.2
  let e1 := expNeg36_bracket xLo xHi
  let e9 := expNeg36_bracket (9 * xLo) (9 * xHi)
  let e25 := expNeg36_bracket (25 * xLo) (25 * xHi)
  let e49 := expNeg36_bracket (49 * xLo) (49 * xHi)
  let e81 := expNeg36_bracket (81 * xLo) (81 * xHi)
  let posLo := e1.1 + 5 * e25.1 + 9 * e81.1
  let negHi := 3 * e9.2 + 7 * e49.2 + 1
  let inLo := posLo - negHi
  let posHi := e1.2 + 5 * e25.2 + 9 * e81.2 + 1
  let negLo := 3 * e9.1 + 7 * e49.1
  let inHi := posHi - negLo
  (4 * loMul36 e32.1 inLo, 4 * hiMul36 e32.2 inHi)

theorem chi4PhiNode36_sound {uN : ℕ} (hu_le : uN ≤ 3 * P36) :
    let p := chi4PhiNode36 uN
    (p.1 : ℝ) / (P36 : ℝ) ≤ chi4Phi ((uN : ℝ) / (P36 : ℝ)) ∧
    chi4Phi ((uN : ℝ) / (P36 : ℝ)) ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  unfold chi4PhiNode36; dsimp only
  set u : ℝ := (uN : ℝ) / (P36 : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) P36_posR.le
  have h2u_le : 2 * uN ≤ 128 * P36 := by linarith
  have h2u_eq : ((2 * uN : ℕ) : ℝ) / (P36 : ℝ) = 2 * u := by dsimp only [u]; push_cast; ring
  have he2 := expPos36_any_sound h2u_le h2u_eq.le h2u_eq.ge
  have h32_hi_le : (3 * uN + 1) / 2 ≤ 128 * P36 :=
    Nat.div_le_of_le_mul (by unfold P36 at hu_le ⊢; linarith)
  have h32_lo : (((3 * uN) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ (3 / 2 : ℝ) * u := by
    have h1 := floorDiv_le_real (3 * uN) 2 (by norm_num)
    have hcan : (3 / 2 : ℝ) * u * (P36 : ℝ) = 3 * (uN : ℝ) / 2 := by dsimp only [u]; field_simp [P36_posR.ne']
    rw [div_le_iff₀ P36_posR, hcan]; push_cast at h1; linarith only [h1]
  have h32_hi : (3 / 2 : ℝ) * u ≤ (((3 * uN + 1) / 2 : ℕ) : ℝ) / (P36 : ℝ) := by
    have h1 : (3 * (uN : ℝ)) / 2 ≤ (((3 * uN + 1) / 2 : ℕ) : ℝ) := by
      have := le_ceilDiv_real (a := 3 * uN) (b := 2) (by norm_num); unfold ceilDiv at this; push_cast at this ⊢; exact this
    have hcan : (3 / 2 : ℝ) * u * (P36 : ℝ) = 3 * (uN : ℝ) / 2 := by dsimp only [u]; field_simp [P36_posR.ne']
    rw [le_div_iff₀ P36_posR, hcan]; linarith only [h1]
  have he32 := expPos36_any_sound h32_hi_le h32_lo h32_hi
  have hpi := pi_div_four_bracket36
  set x := charXVar 4 u
  have hx_eq : x = (Real.pi / 4) * Real.exp (2 * u) := by unfold x charXVar; norm_num
  have hxLo : ((loMul36 PI4_LO36 (expPos36_any (2 * uN) (2 * uN)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ x := by
    rw [hx_eq]; exact loMul36_mono hpi.1 he2.2.1
  have hxHi : x ≤ ((hiMul36 PI4_HI36 (expPos36_any (2 * uN) (2 * uN)).2 : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hx_eq]; exact hiMul36_mono (by positivity) (Real.exp_pos _).le hpi.2 he2.2.2
  set xLo := loMul36 PI4_LO36 (expPos36_any (2 * uN) (2 * uN)).1
  set xHi := hiMul36 PI4_HI36 (expPos36_any (2 * uN) (2 * uN)).2
  have hkx : ∀ k : ℕ, ((k * xLo : ℕ) : ℝ) / (P36 : ℝ) ≤ (k : ℝ) * x ∧ (k : ℝ) * x ≤ ((k * xHi : ℕ) : ℝ) / (P36 : ℝ) := fun k => by
    rw [Nat.cast_mul, mul_div_assoc, Nat.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hxLo (Nat.cast_nonneg _), mul_le_mul_of_nonneg_left hxHi (Nat.cast_nonneg _)⟩
  have he1 := expNeg36_bracket_sound hxLo hxHi
  have he9 := expNeg36_bracket_sound (x := 9 * x) (by simpa only [Nat.cast_ofNat] using (hkx 9).1) (by simpa only [Nat.cast_ofNat] using (hkx 9).2)
  have he25 := expNeg36_bracket_sound (x := 25 * x) (by simpa only [Nat.cast_ofNat] using (hkx 25).1) (by simpa only [Nat.cast_ofNat] using (hkx 25).2)
  have he49 := expNeg36_bracket_sound (x := 49 * x) (by simpa only [Nat.cast_ofNat] using (hkx 49).1) (by simpa only [Nat.cast_ofNat] using (hkx 49).2)
  have he81 := expNeg36_bracket_sound (x := 81 * x) (by simpa only [Nat.cast_ofNat] using (hkx 81).1) (by simpa only [Nat.cast_ofNat] using (hkx 81).2)
  obtain ⟨r, hr_abs, hphi_eq⟩ := chi4_inner_series_split36 hu0
  set S := Real.exp (-x) - 3 * Real.exp (-(9 * x)) + 5 * Real.exp (-(25 * x)) -
    7 * Real.exp (-(49 * x)) + 9 * Real.exp (-(81 * x)) + r
  have hS_nn : 0 ≤ S := by
    have hnn := chi4Phi_nonneg hu0
    rw [hphi_eq] at hnn
    have h4e : 0 < 4 * Real.exp ((3 / 2 : ℝ) * u) := by positivity
    exact nonneg_of_mul_nonneg_right hnn h4e
  have hr_bd := abs_le.mp hr_abs
  have hinLo : (((expNeg36_bracket xLo xHi).1 + 5 * (expNeg36_bracket (25 * xLo) (25 * xHi)).1 +
      9 * (expNeg36_bracket (81 * xLo) (81 * xHi)).1 -
      (3 * (expNeg36_bracket (9 * xLo) (9 * xHi)).2 + 7 * (expNeg36_bracket (49 * xLo) (49 * xHi)).2 + 1) : ℕ) : ℝ) /
      (P36 : ℝ) ≤ S := by
    rw [div_le_iff₀ P36_posR]
    refine nat_sub_le_real (mul_nonneg hS_nn P36_posR.le) ?_
    have h1 := (div_le_iff₀ P36_posR).mp he1.1; have h9 := (le_div_iff₀ P36_posR).mp he9.2
    have h25 := (div_le_iff₀ P36_posR).mp he25.1; have h49 := (le_div_iff₀ P36_posR).mp he49.2
    have h81 := (div_le_iff₀ P36_posR).mp he81.1
    have hrm : -(1 : ℝ) ≤ r * (P36 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hr_bd.1 P36_posR.le; rwa [neg_mul, one_div, inv_mul_cancel₀ P36_posR.ne'] at this
    dsimp only [S]; push_cast; linarith
  have hinHi : S ≤ (((expNeg36_bracket xLo xHi).2 + 5 * (expNeg36_bracket (25 * xLo) (25 * xHi)).2 +
      9 * (expNeg36_bracket (81 * xLo) (81 * xHi)).2 + 1 -
      (3 * (expNeg36_bracket (9 * xLo) (9 * xHi)).1 + 7 * (expNeg36_bracket (49 * xLo) (49 * xHi)).1) : ℕ) : ℝ) /
      (P36 : ℝ) := by
    rw [le_div_iff₀ P36_posR]
    refine real_le_nat_sub ?_
    have h1 := (le_div_iff₀ P36_posR).mp he1.2; have h9 := (div_le_iff₀ P36_posR).mp he9.1
    have h25 := (le_div_iff₀ P36_posR).mp he25.2; have h49 := (div_le_iff₀ P36_posR).mp he49.1
    have h81 := (le_div_iff₀ P36_posR).mp he81.2
    have hrp : r * (P36 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hr_bd.2 P36_posR.le; rwa [one_div, inv_mul_cancel₀ P36_posR.ne'] at this
    dsimp only [S]; push_cast; linarith
  rw [hphi_eq]; push_cast; rw [mul_div_assoc, mul_div_assoc]
  exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (loMul36_mono he32.2.1 hinLo) (by norm_num),
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hiMul36_mono (Real.exp_pos _).le hS_nn he32.2.2 hinHi) (by norm_num)⟩

-- ============================================================================
-- SECTION 2: SINGLE-PASS PACKED BAND SIMPSON VECTOR & SOUNDNESS
-- ============================================================================

def powMulListLo36 (w2Lo phiLo : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, pLo => loMul36 pLo phiLo :: powMulListLo36 w2Lo phiLo m (loMul36 pLo w2Lo)

def powMulListHi36 (w2Hi phiHi : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, pHi => hiMul36 pHi phiHi :: powMulListHi36 w2Hi phiHi m (hiMul36 pHi w2Hi)

/-- Single-pass packed node vector `[lo_0, ..., lo_{m-1}, hi_0, ..., hi_{m-1}]` for a band. -/
def chi4BandPacked36 (kStart m aN hN cNum cDen i : ℕ) : List ℕ :=
  let uN := aN + i * hN
  let phi := chi4PhiNode36 uN
  let wLo := (cDen * uN) / cNum
  let wHi := ceilDiv (cDen * uN) cNum
  let w2Lo := loSq36 wLo
  let w2Hi := hiSq36 wHi
  let p0Lo := loPow36 8 wLo (2 * kStart)
  let p0Hi := hiPow36 8 wHi (2 * kStart)
  powMulListLo36 w2Lo phi.1 m p0Lo ++ powMulListHi36 w2Hi phi.2 m p0Hi

private theorem powMulListLo36_len (w2Lo phiLo : ℕ) : ∀ (m pLo : ℕ), (powMulListLo36 w2Lo phiLo m pLo).length = m
  | 0, _ => rfl
  | m + 1, pLo => by simp [powMulListLo36, powMulListLo36_len w2Lo phiLo m]

private theorem powMulListLo36_sound {w2Lo phiLo : ℕ} {w2 phi : ℝ}
    (hw2 : (w2Lo : ℝ) / (P36 : ℝ) ≤ w2) (hphi : (phiLo : ℝ) / (P36 : ℝ) ≤ phi) :
    ∀ (m r pLo : ℕ) {p : ℝ}, r < m → (pLo : ℝ) / (P36 : ℝ) ≤ p →
      (((powMulListLo36 w2Lo phiLo m pLo).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤ p * w2 ^ r * phi
  | 0, _, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pLo, p, _, hp => by
    simp only [powMulListLo36, List.getD_cons_zero, pow_zero, mul_one]
    exact loMul36_mono hp hphi
  | m + 1, r + 1, pLo, p, hr, hp => by
    simp only [powMulListLo36, List.getD_cons_succ]
    have h1 := powMulListLo36_sound hw2 hphi m r (loMul36 pLo w2Lo) (Nat.lt_of_succ_lt_succ hr) (loMul36_mono hp hw2)
    exact h1.trans_eq (by rw [pow_succ']; ring)

private theorem powMulListHi36_sound {w2Hi phiHi : ℕ} {w2 phi : ℝ} (hw20 : 0 ≤ w2) (hphi0 : 0 ≤ phi)
    (hw2 : w2 ≤ (w2Hi : ℝ) / (P36 : ℝ)) (hphi : phi ≤ (phiHi : ℝ) / (P36 : ℝ)) :
    ∀ (m r pHi : ℕ) {p : ℝ}, r < m → 0 ≤ p → p ≤ (pHi : ℝ) / (P36 : ℝ) →
      p * w2 ^ r * phi ≤ (((powMulListHi36 w2Hi phiHi m pHi).getD r 0 : ℕ) : ℝ) / (P36 : ℝ)
  | 0, _, _, _, hr, _, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pHi, p, _, hp0, hp => by
    simp only [powMulListHi36, List.getD_cons_zero, pow_zero, mul_one]
    exact hiMul36_mono hp0 hphi0 hp hphi
  | m + 1, r + 1, pHi, p, hr, hp0, hp => by
    simp only [powMulListHi36, List.getD_cons_succ]
    have h1 := powMulListHi36_sound hw20 hphi0 hw2 hphi m r (hiMul36 pHi w2Hi) (Nat.lt_of_succ_lt_succ hr)
      (mul_nonneg hp0 hw20) (hiMul36_mono hp0 hw20 hp hw2)
    exact (show p * w2 ^ (r + 1) * phi = (p * w2) * w2 ^ r * phi by rw [pow_succ']; ring) ▸ h1

private theorem list_getD_append_left {xs ys : List ℕ} {r : ℕ} (hr : r < xs.length) :
    (xs ++ ys).getD r 0 = xs.getD r 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hr]

private theorem list_getD_append_right {xs ys : List ℕ} {r : ℕ} :
    (xs ++ ys).getD (xs.length + r) 0 = ys.getD r 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem list_getD_drop (xs : List ℕ) (m r : ℕ) : (xs.drop m).getD r 0 = xs.getD (m + r) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Packed single-pass Simpson enclosure: evaluates `simpRangeVecSum` ONCE for all `m` moments! -/
theorem chi4_band_packed_simpson_bracket36 {kStart m N fuel aN hN cNum cDen r : ℕ} {A B : ℝ}
    (hN1 : 1 ≤ N) (hfuel : 2 * N + 1 ≤ 2 ^ fuel) (hcNum : 0 < cNum) (hcDen : 0 < cDen)
    (hk256 : 2 * kStart < 256) (hr : r < m)
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hh : (B - A) / (2 * (N : ℝ)) = (hN : ℝ) / (P36 : ℝ))
    (hu_le : aN + 2 * N * hN ≤ 3 * P36) :
    let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    let k := kStart + r
    let sv := simpRangeVecSum N (chi4BandPacked36 kStart m aN hN cNum cDen) fuel 0 (2 * N + 1)
    let sLo := (sv.getD r 0 * hN) / (3 * P36)
    let sHi := (sv.getD (m + r) 0 * hN + (3 * P36 - 1)) / (3 * P36)
    (sLo : ℝ) / (P36 : ℝ) ≤ compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi4Phi u) A B N ∧
    compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi4Phi u) A B N ≤ (sHi : ℝ) / (P36 : ℝ) := by
  dsimp only
  set g := chi4BandPacked36 kStart m aN hN cNum cDen
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hpts : ∀ i ≤ 2 * N,
      (((g i).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤
        ((A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) / c) ^ (2 * (kStart + r)) * chi4Phi (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) ∧
      ((A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) / c) ^ (2 * (kStart + r)) * chi4Phi (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) ≤
        ((((g i).drop m).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) := fun i hi => by
    set uN := aN + i * hN
    have huN_le : uN ≤ 3 * P36 := (Nat.add_le_add_left (Nat.mul_le_mul_right hN hi) aN).trans hu_le
    have hu_eq : A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ)) = (uN : ℝ) / (P36 : ℝ) := by
      rw [hA]; dsimp only [uN]; push_cast; ring
    rw [hu_eq, list_getD_drop]
    set u : ℝ := (uN : ℝ) / (P36 : ℝ)
    have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) P36_posR.le
    have hphi := chi4PhiNode36_sound huN_le
    have hw_eq : u / c = ((cDen * uN : ℕ) : ℝ) / ((cNum : ℝ) * (P36 : ℝ)) := by
      dsimp only [u, c]; push_cast; field_simp [(Nat.cast_pos.mpr hcNum).ne', (Nat.cast_pos.mpr hcDen).ne', P36_posR.ne']
    have hwLo : (((cDen * uN) / cNum : ℕ) : ℝ) / (P36 : ℝ) ≤ u / c := by
      rw [hw_eq, div_le_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']
      exact floorDiv_le_real (cDen * uN) cNum hcNum
    have hwHi : u / c ≤ ((ceilDiv (cDen * uN) cNum : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hw_eq, le_div_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']
      exact le_ceilDiv_real hcNum
    have hw0 : 0 ≤ u / c := div_nonneg hu0 hc_pos.le
    have hw2Lo : ((loSq36 ((cDen * uN) / cNum) : ℕ) : ℝ) / (P36 : ℝ) ≤ (u / c) ^ 2 := by
      rw [loSq36_eq, sq]; exact loMul36_mono hwLo hwLo
    have hw2Hi : (u / c) ^ 2 ≤ ((hiSq36 (ceilDiv (cDen * uN) cNum) : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hiSq36_eq, sq]; exact hiMul36_mono hw0 hw0 hwHi hwHi
    have hp0Lo : ((loPow36 8 ((cDen * uN) / cNum) (2 * kStart) : ℕ) : ℝ) / (P36 : ℝ) ≤ (u / c) ^ (2 * kStart) :=
      loPow36_le 8 _ _ (by norm_num; linarith) hwLo
    have hp0Hi : (u / c) ^ (2 * kStart) ≤ ((hiPow36 8 (ceilDiv (cDen * uN) cNum) (2 * kStart) : ℕ) : ℝ) / (P36 : ℝ) :=
      hiPow36_ge 8 _ _ (by norm_num; linarith) hw0 hwHi
    have hpow_split : (u / c) ^ (2 * (kStart + r)) = (u / c) ^ (2 * kStart) * ((u / c) ^ 2) ^ r := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hlen : (powMulListLo36 (loSq36 ((cDen * uN) / cNum)) (chi4PhiNode36 uN).1 m
        (loPow36 8 ((cDen * uN) / cNum) (2 * kStart))).length = m := powMulListLo36_len _ _ m _
    dsimp only [g, chi4BandPacked36]; rw [hpow_split]
    constructor
    · rw [list_getD_append_left (hlen.symm ▸ hr)]
      exact powMulListLo36_sound hw2Lo hphi.1 m r _ hr hp0Lo
    · rw [show m + r = (powMulListLo36 (loSq36 ((cDen * uN) / cNum)) (chi4PhiNode36 uN).1 m
        (loPow36 8 ((cDen * uN) / cNum) (2 * kStart))).length + r by rw [hlen], list_getD_append_right]
      exact powMulListHi36_sound (sq_nonneg _) (chi4Phi_nonneg hu0) hw2Hi hphi.2 m r _ hr (pow_nonneg hw0 _) hp0Hi
  have hbr := compositeSimpsonAB_bracket36 (f := fun u => (u / c) ^ (2 * (kStart + r)) * chi4Phi u)
    hN1 hfuel hh g (fun i => (g i).drop m) hpts
  dsimp only at hbr
  have hdrop_eq : (simpRangeVecSum N (fun i => (g i).drop m) fuel 0 (2 * N + 1)).getD r 0 =
      (simpRangeVecSum N g fuel 0 (2 * N + 1)).getD (m + r) 0 := by
    rw [simpRangeVecSum_getD, simpRangeVecSum_getD]
    congr 1; ext i; exact list_getD_drop (g i) m r
  rwa [hdrop_eq] at hbr

-- ============================================================================
-- SECTION 3: PURE-`ℕ` `M4` SIMPSON ERROR & LEFT/RIGHT TAIL CERTIFIERS
-- ============================================================================

def tangentPow36 (pwr lamLo36 : ℕ) : ℕ :=
  if pwr == 0 then P36
  else hiPow36 8 (ceilDiv (1000 * pwr * P36 * P36) (2718 * lamLo36)) pwr

private theorem tangentPow36_sound {pwr lamLo36 : ℕ} {lam : ℝ}
    (hpwr : pwr < 256) (hlam_pos : 0 < lamLo36) (hlam : (lamLo36 : ℝ) / (P36 : ℝ) ≤ lam) :
    ((pwr : ℝ) / (lam * (2718 / 1000 : ℝ))) ^ pwr ≤ ((tangentPow36 pwr lamLo36 : ℕ) : ℝ) / (P36 : ℝ) := by
  unfold tangentPow36
  by_cases hp0 : pwr = 0
  · subst hp0; simp [div_self P36_posR.ne']
  · have hpb : (pwr == 0) = false := beq_false_of_ne hp0
    simp only [hpb, Bool.false_eq_true, ↓reduceIte]
    have hlamR : (0 : ℝ) < (lamLo36 : ℝ) := Nat.cast_pos.mpr hlam_pos
    have hlam_p : 0 < lam := lt_of_lt_of_le (div_pos hlamR P36_posR) hlam
    have hbase : (pwr : ℝ) / (lam * (2718 / 1000 : ℝ)) ≤
        ((ceilDiv (1000 * pwr * P36 * P36) (2718 * lamLo36) : ℕ) : ℝ) / (P36 : ℝ) := by
      have hc := le_ceilDiv_real (a := 1000 * pwr * P36 * P36) (b := 2718 * lamLo36) (Nat.mul_pos (by norm_num) hlam_pos)
      have h1 : (pwr : ℝ) / (lam * (2718 / 1000 : ℝ)) ≤ (pwr : ℝ) / (((lamLo36 : ℝ) / (P36 : ℝ)) * (2718 / 1000 : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (div_pos hlamR P36_posR) (by norm_num))
          (mul_le_mul_of_nonneg_right hlam (by norm_num))
      have h2 : (pwr : ℝ) / (((lamLo36 : ℝ) / (P36 : ℝ)) * (2718 / 1000 : ℝ)) =
          ((1000 * pwr * P36 * P36 : ℕ) : ℝ) / ((2718 * lamLo36 : ℕ) : ℝ) / (P36 : ℝ) := by
        push_cast; field_simp [hlamR.ne', P36_posR.ne']
      exact h1.trans (h2.trans_le (div_le_div_of_nonneg_right hc P36_posR.le))
    exact hiPow36_ge 8 _ _ ((show (2 : ℕ) ^ 8 = 256 from rfl) ▸ hpwr) (by positivity) hbase

def chi4M4Check36 (k cNum cDen u0N utN : ℕ) : Bool :=
  let e2 := expPos36_any (2 * u0N) (2 * u0N)
  let twoA := 2 * loMul36 PI4_LO36 e2.1
  let expoHi := hiMul36 PI4_HI36 (hiMul36 (2 * u0N - P36) e2.2)
  let e2t := expPos36_any (2 * utN) (2 * utN)
  let lamT := 10 * loMul36 PI4_LO36 e2t.1
  let tailExpoOk :=
    if Nat.ble (2 * utN) P36 then true
    else Nat.ble (5 * hiMul36 PI4_HI36 (hiMul36 (2 * utN - P36) e2t.2)) (128 * P36)
  Nat.blt 0 k && Nat.blt 0 cNum && Nat.blt 0 cDen && Nat.blt (2 * k) 256 &&
    Nat.ble (P36 / 2) u0N && Nat.ble u0N (3 * P36) && Nat.ble utN (3 * P36) &&
    Nat.blt ((19 * P36) / 2) twoA && Nat.ble expoHi (128 * P36) &&
    Nat.blt 0 lamT && tailExpoOk

def chi4M4Hi36 (k cNum cDen u0N utN : ℕ) : ℕ :=
  let e2 := expPos36_any (2 * u0N) (2 * u0N)
  let twoA := 2 * loMul36 PI4_LO36 e2.1
  let lam0 := twoA - (3 * P36) / 2
  let lam1 := twoA - (7 * P36) / 2
  let lam2 := twoA - (11 * P36) / 2
  let lam3 := twoA - (15 * P36) / 2
  let lam4 := twoA - (19 * P36) / 2
  let expoHi := hiMul36 PI4_HI36 (hiMul36 (2 * u0N - P36) e2.2)
  let prefMain := (expPos36_any 0 expoHi).2
  let e2t := expPos36_any (2 * utN) (2 * utN)
  let lamT := 10 * loMul36 PI4_LO36 e2t.1
  let prefTail :=
    if Nat.ble (2 * utN) P36 then
      let negExpoLo := 5 * loMul36 PI4_LO36 (loMul36 (P36 - 2 * utN) e2t.1)
      (expNeg36_bracket negExpoLo (negExpoLo + 1)).2
    else
      let posExpoHi := 5 * hiMul36 PI4_HI36 (hiMul36 (2 * utN - P36) e2t.2)
      (expPos36_any 0 posExpoHi).2
  let pi1 := PI4_HI36
  let pi2 := hiSq36 pi1
  let pi3 := hiMul36 pi2 pi1
  let pi4 := hiSq36 pi2
  let f0 := fun pwr => hiMul36 prefMain (4 * tangentPow36 pwr lam0) + hiMul36 prefTail (tangentPow36 pwr lamT)
  let f1 := fun pwr => hiMul36 prefMain (6 * tangentPow36 pwr lam0 + 8 * hiMul36 pi1 (tangentPow36 pwr lam1)) +
    hiMul36 prefTail (10 * tangentPow36 pwr lamT)
  let f2 := fun pwr => hiMul36 prefMain (9 * tangentPow36 pwr lam0 + 40 * hiMul36 pi1 (tangentPow36 pwr lam1) +
    16 * hiMul36 pi2 (tangentPow36 pwr lam2)) + hiMul36 prefTail (220 * tangentPow36 pwr lamT)
  let f3 := fun pwr => hiMul36 prefMain (ceilDiv (27 * tangentPow36 pwr lam0) 2 + 158 * hiMul36 pi1 (tangentPow36 pwr lam1) +
    168 * hiMul36 pi2 (tangentPow36 pwr lam2) + 32 * hiMul36 pi3 (tangentPow36 pwr lam3)) +
    hiMul36 prefTail (6500 * tangentPow36 pwr lamT)
  let f4 := fun pwr => hiMul36 prefMain (ceilDiv (81 * tangentPow36 pwr lam0) 4 + 580 * hiMul36 pi1 (tangentPow36 pwr lam1) +
    1240 * hiMul36 pi2 (tangentPow36 pwr lam2) + 576 * hiMul36 pi3 (tangentPow36 pwr lam3) +
    64 * hiMul36 pi4 (tangentPow36 pwr lam4)) + hiMul36 prefTail (260000 * tangentPow36 pwr lamT)
  let m := 2 * k
  let num :=
    if k == 1 then 12 * f2 0 + 8 * f3 1 + f4 2
    else m * (m - 1) * (m - 2) * (m - 3) * f0 (m - 4) +
      4 * m * (m - 1) * (m - 2) * f1 (m - 3) +
      6 * m * (m - 1) * f2 (m - 2) +
      4 * m * f3 (m - 1) + f4 m
  ceilDiv (num * cDen ^ m) (cNum ^ m)

def chi4ErrSimpHi36 (M4Hi36 bMinusA_N hN : ℕ) : ℕ :=
  let h2 := hiSq36 hN
  let h4 := hiSq36 h2
  ceilDiv (hiMul36 (hiMul36 M4Hi36 bMinusA_N) h4) 180

def chi4ErrLeftHi36 (k aN cNum cDen : ℕ) : ℕ :=
  if aN == 0 then 0
  else ceilDiv (21 * cNum * hiPow36 8 (ceilDiv (cDen * aN) cNum) (2 * k + 1)) (10 * cDen * (2 * k + 1))

def chi4ErrRightHi36 (k bN cNum cDen xBLoN e15BHiN eNegxBHiN : ℕ) : ℕ :=
  let rateLoN := 2 * xBLoN - ((3 * P36) / 2 + ceilDiv (2 * k * P36 * P36) bN)
  let bcPow := hiPow36 8 (ceilDiv (cDen * bN) cNum) (2 * k)
  let num := 8 * hiMul36 (hiMul36 bcPow e15BHiN) eNegxBHiN
  ceilDiv (num * P36) rateLoN

theorem bool_and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true_iff.mp h

/-- Soundness of pure-`ℕ` `chi4ErrSimpHi36 (chi4M4Hi36 ...)`: proves the full Simpson `C^4` error bound! -/
theorem chi4_scaled_M4_simpson_err_sound {k N aN bN hN cNum cDen u0N utN : ℕ} {A B : ℝ}
    (hN1 : 1 ≤ N) (hchk : chi4M4Check36 k cNum cDen u0N utN = true)
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hB : B = (bN : ℝ) / (P36 : ℝ)) (hABn : aN ≤ bN)
    (hh : (B - A) / (2 * (N : ℝ)) = (hN : ℝ) / (P36 : ℝ)) :
    let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    |(∫ u in A..B, (u / c) ^ (2 * k) * chi4Phi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi4Phi u) A B N| ≤
      (chi4ErrSimpHi36 (chi4M4Hi36 k cNum cDen u0N utN) (bN - aN) hN : ℝ) / (P36 : ℝ) := by
  dsimp only
  unfold chi4M4Check36 at hchk; dsimp only at hchk
  obtain ⟨hchk, htailExpoOk⟩ := bool_and_split hchk
  obtain ⟨hchk, hlamT_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hexpoHi_b⟩ := bool_and_split hchk
  obtain ⟨hchk, htwoA_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hutN_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hu0N_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hu0_lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hk256_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hcDen_b⟩ := bool_and_split hchk
  obtain ⟨hk_b, hcNum_b⟩ := bool_and_split hchk
  have hk1 : 1 ≤ k := Nat.le_of_ble_eq_true hk_b
  have hcNum : 0 < cNum := Nat.le_of_ble_eq_true hcNum_b
  have hcDen : 0 < cDen := Nat.le_of_ble_eq_true hcDen_b
  have hk256 : 2 * k < 256 := Nat.le_of_ble_eq_true hk256_b
  have hu0_half : P36 / 2 ≤ u0N := Nat.le_of_ble_eq_true hu0_lo_b
  have hu0_le3 : u0N ≤ 3 * P36 := Nat.le_of_ble_eq_true hu0N_b
  have hut_le3 : utN ≤ 3 * P36 := Nat.le_of_ble_eq_true hutN_b
  have htwoA_gt : (19 * P36) / 2 < 2 * loMul36 PI4_LO36 (expPos36_any (2 * u0N) (2 * u0N)).1 :=
    Nat.le_of_ble_eq_true htwoA_b
  have hexpoHi_le : hiMul36 PI4_HI36 (hiMul36 (2 * u0N - P36) (expPos36_any (2 * u0N) (2 * u0N)).2) ≤ 128 * P36 :=
    Nat.le_of_ble_eq_true hexpoHi_b
  have hlamT_pos : 0 < 10 * loMul36 PI4_LO36 (expPos36_any (2 * utN) (2 * utN)).1 :=
    Nat.le_of_ble_eq_true hlamT_b
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAB : A ≤ B := by rw [hA, hB]; exact div_le_div_of_nonneg_right (by exact_mod_cast hABn) P36_posR.le
  -- Set up main tangent-line parameters (`u0`, `e2`, `prefMain`) and tail parameters (`ut`, `e2t`, `prefTail`):
  set u0 : ℝ := (u0N : ℝ) / (P36 : ℝ)
  set ut : ℝ := (utN : ℝ) / (P36 : ℝ)
  have h2u0_eq : ((2 * u0N : ℕ) : ℝ) / (P36 : ℝ) = 2 * u0 := by dsimp only [u0]; push_cast; ring
  have he2 := expPos36_any_sound (by linarith : 2 * u0N ≤ 128 * P36) h2u0_eq.le h2u0_eq.ge
  have h2ut_eq : ((2 * utN : ℕ) : ℝ) / (P36 : ℝ) = 2 * ut := by dsimp only [ut]; push_cast; ring
  have he2t := expPos36_any_sound (by linarith : 2 * utN ≤ 128 * P36) h2ut_eq.le h2ut_eq.ge
  have hpi := pi_div_four_bracket36
  have hP36_2 : 2 * (P36 / 2) = P36 := by unfold P36; norm_num
  have hu0_ge_half : (1 / 2 : ℝ) ≤ u0 := by
    have : (P36 : ℝ) ≤ 2 * (u0N : ℝ) := by exact_mod_cast (show P36 ≤ 2 * u0N by linarith)
    dsimp only [u0]; rw [le_div_iff₀ P36_posR]; linarith
  set e2Lo := (expPos36_any (2 * u0N) (2 * u0N)).1
  set e2Hi := (expPos36_any (2 * u0N) (2 * u0N)).2
  set twoA := 2 * loMul36 PI4_LO36 e2Lo
  have htwoA_le : (twoA : ℝ) / (P36 : ℝ) ≤ 2 * (Real.pi / 4) * ((e2Lo : ℝ) / (P36 : ℝ)) := by
    dsimp only [twoA]; push_cast; rw [mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (loMul36_mono hpi.1 le_rfl) (by norm_num)
  set expoHi := hiMul36 PI4_HI36 (hiMul36 (2 * u0N - P36) e2Hi)
  set prefMain := (expPos36_any 0 expoHi).2
  have hprefMain_ge : Real.exp (-((Real.pi / 4) * Real.exp (2 * u0) * (1 - 2 * u0))) ≤ (prefMain : ℝ) / (P36 : ℝ) := by
    have hsub_eq : ((2 * u0N - P36 : ℕ) : ℝ) / (P36 : ℝ) = 2 * u0 - 1 := by
      have hle : P36 ≤ 2 * u0N := by linarith
      rw [Nat.cast_sub hle, sub_div, div_self P36_posR.ne']; dsimp only [u0]; push_cast; ring
    have hexpo_le : (Real.pi / 4) * Real.exp (2 * u0) * (2 * u0 - 1) ≤ (expoHi : ℝ) / (P36 : ℝ) := by
      have h1 : (2 * u0 - 1) * Real.exp (2 * u0) ≤ ((hiMul36 (2 * u0N - P36) e2Hi : ℕ) : ℝ) / (P36 : ℝ) :=
        hiMul36_mono (by linarith) (Real.exp_pos _).le hsub_eq.ge he2.2.2
      have h2 : (Real.pi / 4) * ((2 * u0 - 1) * Real.exp (2 * u0)) ≤ (expoHi : ℝ) / (P36 : ℝ) :=
        hiMul36_mono (by positivity) (mul_nonneg (by linarith) (Real.exp_pos _).le) hpi.2 h1
      linarith
    have h0le : ((0 : ℕ) : ℝ) / (P36 : ℝ) ≤ (Real.pi / 4) * Real.exp (2 * u0) * (2 * u0 - 1) := by
      rw [Nat.cast_zero, zero_div]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (by linarith only [hu0_ge_half])
    have hep := expPos36_any_sound (x := (Real.pi / 4) * Real.exp (2 * u0) * (2 * u0 - 1)) hexpoHi_le h0le hexpo_le
    refine (Real.exp_le_exp.mpr (by ring_nf; linarith)).trans hep.2.2
  -- Tail tangent bound:
  set e2tLo := (expPos36_any (2 * utN) (2 * utN)).1
  set e2tHi := (expPos36_any (2 * utN) (2 * utN)).2
  set lamT := 10 * loMul36 PI4_LO36 e2tLo
  have hlamT_le : (lamT : ℝ) / (P36 : ℝ) ≤ 2 * (5 * (Real.pi / 4)) * ((e2tLo : ℝ) / (P36 : ℝ)) - 0 := by
    dsimp only [lamT]; push_cast; rw [mul_div_assoc, sub_zero]
    have hm := loMul36_mono hpi.1 (le_rfl : (e2tLo : ℝ) / (P36 : ℝ) ≤ (e2tLo : ℝ) / (P36 : ℝ))
    linarith
  set prefTail :=
    if Nat.ble (2 * utN) P36 then
      (expNeg36_bracket (5 * loMul36 PI4_LO36 (loMul36 (P36 - 2 * utN) e2tLo))
        (5 * loMul36 PI4_LO36 (loMul36 (P36 - 2 * utN) e2tLo) + 1)).2
    else (expPos36_any 0 (5 * hiMul36 PI4_HI36 (hiMul36 (2 * utN - P36) e2tHi))).2
  have hprefTail_ge : Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * ut) * (1 - 2 * ut))) ≤ (prefTail : ℝ) / (P36 : ℝ) := by
    dsimp only [prefTail]
    split_ifs with hle1
    · have h2ut_le : 2 * utN ≤ P36 := Nat.le_of_ble_eq_true hle1
      have hsub : ((P36 - 2 * utN : ℕ) : ℝ) / (P36 : ℝ) = 1 - 2 * ut := by
        rw [Nat.cast_sub h2ut_le, sub_div, div_self P36_posR.ne']; dsimp only [ut]; push_cast; ring
      set negL := 5 * loMul36 PI4_LO36 (loMul36 (P36 - 2 * utN) e2tLo)
      have hneg_le : (negL : ℝ) / (P36 : ℝ) ≤ 5 * (Real.pi / 4) * Real.exp (2 * ut) * (1 - 2 * ut) := by
        have h1 := loMul36_mono hsub.le he2t.2.1
        have h2 := loMul36_mono hpi.1 h1
        dsimp only [negL]; push_cast; rw [mul_div_assoc]; linarith
      have hen := expNeg36_bracket_sound (x := (negL : ℝ) / (P36 : ℝ)) le_rfl
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ negL) P36_posR.le)
      exact (Real.exp_le_exp.mpr (by linarith)).trans hen.2
    · have hgt : P36 < 2 * utN := Nat.lt_of_not_ge fun h => hle1 (Nat.ble_eq_true_of_le h)
      simp only [hle1, Bool.false_eq_true, ↓reduceIte] at htailExpoOk
      have hpos_le : 5 * hiMul36 PI4_HI36 (hiMul36 (2 * utN - P36) e2tHi) ≤ 128 * P36 :=
        Nat.le_of_ble_eq_true htailExpoOk
      have hsub : ((2 * utN - P36 : ℕ) : ℝ) / (P36 : ℝ) = 2 * ut - 1 := by
        rw [Nat.cast_sub hgt.le, sub_div, div_self P36_posR.ne']; dsimp only [ut]; push_cast; ring
      have hut_ge : (1 / 2 : ℝ) ≤ ut := by
        have : (P36 : ℝ) ≤ 2 * (utN : ℝ) := by exact_mod_cast hgt.le
        dsimp only [ut]; rw [le_div_iff₀ P36_posR]; linarith
      have hexp_le : 5 * (Real.pi / 4) * Real.exp (2 * ut) * (2 * ut - 1) ≤
          ((5 * hiMul36 PI4_HI36 (hiMul36 (2 * utN - P36) e2tHi) : ℕ) : ℝ) / (P36 : ℝ) := by
        have h1 := hiMul36_mono (by linarith) (Real.exp_pos _).le hsub.ge he2t.2.2
        have h2 := hiMul36_mono (by positivity) (mul_nonneg (by linarith) (Real.exp_pos _).le) hpi.2 h1
        push_cast; rw [mul_div_assoc]; linarith
      have h0le : ((0 : ℕ) : ℝ) / (P36 : ℝ) ≤ 5 * (Real.pi / 4) * Real.exp (2 * ut) * (2 * ut - 1) := by
        rw [Nat.cast_zero, zero_div]
        exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (by linarith only [hut_ge])
      have hep := expPos36_any_sound (x := 5 * (Real.pi / 4) * Real.exp (2 * ut) * (2 * ut - 1)) hpos_le h0le hexp_le
      exact (Real.exp_le_exp.mpr (by ring_nf; linarith)).trans hep.2.2
  -- Helper: bound `u^p * exp((c_b / 2) u - (pi/4) e^{2u})` using `tangentPow36`:
  have hmain_term : ∀ (p cB : ℕ), p < 256 → cB ≤ 19 →
      ∀ u : ℝ, 0 ≤ u →
        u ^ p * Real.exp (((cB : ℝ) / 2) * u - (Real.pi / 4) * Real.exp (2 * u)) ≤
          ((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ)) := fun p cB hp hcB u hu => by
    have hcBP : (cB * P36) / 2 ≤ (19 * P36) / 2 := Nat.div_le_div_right (Nat.mul_le_mul_right P36 hcB)
    have hlam_pos : 0 < twoA - (cB * P36) / 2 := Nat.sub_pos_of_lt (lt_of_le_of_lt hcBP htwoA_gt)
    have hlam_le : ((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤
        2 * (Real.pi / 4) * ((e2Lo : ℝ) / (P36 : ℝ)) - (cB : ℝ) / 2 := by
      have hdiv2 : (((cB * P36) / 2 : ℕ) : ℝ) = (cB : ℝ) / 2 * (P36 : ℝ) := by
        have h2 : 2 * (cB * (P36 / 2)) = cB * P36 := by
          calc 2 * (cB * (P36 / 2)) = cB * (2 * (P36 / 2)) := by ring
            _ = cB * P36 := by rw [hP36_2]
        have hq : (cB * P36) / 2 = cB * (P36 / 2) := by rw [← h2, Nat.mul_div_cancel_left _ (by norm_num)]
        have hP2 : ((P36 / 2 : ℕ) : ℝ) = (P36 : ℝ) / 2 := by
          have : ((P36 / 2 : ℕ) : ℝ) * 2 = (P36 : ℝ) := by exact_mod_cast (show (P36 / 2) * 2 = P36 by linarith only [hP36_2])
          linarith only [this]
        rw [hq, Nat.cast_mul, hP2]; ring
      rw [Nat.cast_sub (hcBP.trans htwoA_gt.le), sub_div, hdiv2, mul_div_cancel_right₀ _ P36_posR.ne']
      linarith only [htwoA_le]
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := (cB : ℝ) / 2) (α := Real.pi / 4)
      (u0 := u0) (e2Lo := (e2Lo : ℝ) / (P36 : ℝ)) (lam := ((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ))
      (pref := (prefMain : ℝ) / (P36 : ℝ)) (by positivity) (div_pos (Nat.cast_pos.mpr hlam_pos) P36_posR)
      he2.2.1 hlam_le hprefMain_ge hu
    have htp := tangentPow36_sound hp hlam_pos le_rfl
    exact htb.trans (mul_le_mul_of_nonneg_left htp (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
  have htail_term : ∀ (p : ℕ), p < 256 →
      ∀ u : ℝ, 0 ≤ u →
        u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) ≤
          ((prefTail : ℝ) / (P36 : ℝ)) * (((tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := fun p hp u hu => by
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := 0) (α := 5 * (Real.pi / 4))
      (u0 := ut) (e2Lo := (e2tLo : ℝ) / (P36 : ℝ)) (lam := (lamT : ℝ) / (P36 : ℝ))
      (pref := (prefTail : ℝ) / (P36 : ℝ)) (by positivity) (div_pos (Nat.cast_pos.mpr hlamT_pos) P36_posR)
      he2t.2.1 hlamT_le hprefTail_ge hu
    simp only [zero_mul, zero_sub] at htb
    have htp := tangentPow36_sound hp hlamT_pos le_rfl
    exact htb.trans (mul_le_mul_of_nonneg_left htp (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
  -- Powers of `π/4`:
  set pi1 := PI4_HI36; set pi2 := hiSq36 pi1; set pi3 := hiMul36 pi2 pi1; set pi4 := hiSq36 pi2
  have hpi1 : Real.pi / 4 ≤ (pi1 : ℝ) / (P36 : ℝ) := hpi.2
  have hpi2 : (Real.pi / 4) ^ 2 ≤ (pi2 : ℝ) / (P36 : ℝ) := by
    dsimp only [pi2]; rw [hiSq36_eq, sq]; exact hiMul36_mono (by positivity) (by positivity) hpi1 hpi1
  have hpi3 : (Real.pi / 4) ^ 3 ≤ (pi3 : ℝ) / (P36 : ℝ) := by
    dsimp only [pi3]; rw [pow_succ]; exact hiMul36_mono (by positivity) (by positivity) hpi2 hpi1
  have hpi4 : (Real.pi / 4) ^ 4 ≤ (pi4 : ℝ) / (P36 : ℝ) := by
    dsimp only [pi4]; rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    exact hiMul36_mono (by positivity) (by positivity) hpi2 hpi2
  -- Helper: bound `u^p * |f_j(u)|` by `(f_j_nat p : ℝ) / P36`:
  set lam0 := twoA - (3 * P36) / 2; set lam1 := twoA - (7 * P36) / 2; set lam2 := twoA - (11 * P36) / 2
  set lam3 := twoA - (15 * P36) / 2; set lam4 := twoA - (19 * P36) / 2
  have hcomb : ∀ {a b : ℕ} {x y : ℝ}, 0 ≤ x → x ≤ ((prefMain : ℝ) / (P36 : ℝ)) * ((a : ℝ) / (P36 : ℝ)) →
      0 ≤ y → y ≤ ((prefTail : ℝ) / (P36 : ℝ)) * ((b : ℝ) / (P36 : ℝ)) →
      x + y ≤ ((hiMul36 prefMain a + hiMul36 prefTail b : ℕ) : ℝ) / (P36 : ℝ) := fun {a b x y} _ hx _ hy => by
    rw [Nat.cast_add, add_div]
    exact add_le_add (hx.trans (le_hiMul36 prefMain a)) (hy.trans (le_hiMul36 prefTail b))
  have hscale : ∀ (k : ℝ) {x A B : ℝ}, 0 ≤ k → x ≤ A * B → k * x ≤ A * (k * B) := fun k {_ A B} hk hx =>
    (mul_le_mul_of_nonneg_left hx hk).trans_eq (by ring)
  have hterm_pi : ∀ {p cB piN d : ℕ} {u : ℝ}, p < 256 → cB ≤ 19 → 0 ≤ u →
      (Real.pi / 4) ^ d ≤ (piN : ℝ) / (P36 : ℝ) →
      (Real.pi / 4) ^ d * (u ^ p * Real.exp (((cB : ℝ) / 2) * u - (Real.pi / 4) * Real.exp (2 * u))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((hiMul36 piN (tangentPow36 p (twoA - (cB * P36) / 2)) : ℕ) : ℝ) / (P36 : ℝ)) := by
    intro p cB piN d u hp hcB hu hpid
    have hm := hmain_term p cB hp hcB u hu
    have h1 := mul_le_mul hpid hm (by positivity) (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
    have h2 : ((piN : ℝ) / (P36 : ℝ)) * (((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ))) =
        ((prefMain : ℝ) / (P36 : ℝ)) * (((piN : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ))) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_hiMul36 _ _) (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
  have hdb := chi4_deriv4_exp_envelope
  have hf0_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |chi4Phi u| ≤ ((hiMul36 prefMain (4 * tangentPow36 p lam0) + hiMul36 prefTail (tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h0 := hdb.2.2.2.2.1 u hu
    have hm := (mul_le_mul_of_nonneg_left h0 (pow_nonneg hu p)).trans_eq
      (show u ^ p * (4 * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          1 * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) =
        4 * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))) +
          u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) by ring)
    have ht0 := hmain_term p 3 hp (by norm_num) u hu; norm_num at ht0
    have htt := htail_term p hp u hu
    refine hm.trans (hcomb (by positivity) ?_ (by positivity) htt)
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 4 (by norm_num) ht0
  have hf1_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |chi4WSeries chi4WP1 u| ≤
        ((hiMul36 prefMain (6 * tangentPow36 p lam0 + 8 * hiMul36 pi1 (tangentPow36 p lam1)) +
          hiMul36 prefTail (10 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h1 := hdb.2.2.2.2.2.1 u hu
    have hm := (mul_le_mul_of_nonneg_left h1 (pow_nonneg hu p)).trans_eq
      (show u ^ p * (6 * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          8 * (Real.pi / 4) * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          10 * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) =
        (6 * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))) +
          8 * ((Real.pi / 4) * (u ^ p * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) +
          10 * (u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) by ring)
    have ht0 := hmain_term p 3 hp (by norm_num) u hu; norm_num at ht0
    have ht1 := hterm_pi (d := 1) hp (cB := 7) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have htt := htail_term p hp u hu
    refine hm.trans (hcomb (by positivity) ?_ (by positivity) ?_)
    · rw [Nat.cast_add, add_div, mul_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, mul_div_assoc, mul_div_assoc]
      exact add_le_add (hscale 6 (by norm_num) ht0) (hscale 8 (by norm_num) ht1)
    · rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 10 (by norm_num) htt
  have hf2_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |chi4WSeries chi4WP2 u| ≤
        ((hiMul36 prefMain (9 * tangentPow36 p lam0 + 40 * hiMul36 pi1 (tangentPow36 p lam1) + 16 * hiMul36 pi2 (tangentPow36 p lam2)) +
          hiMul36 prefTail (220 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h2 := hdb.2.2.2.2.2.2.1 u hu
    have hm := (mul_le_mul_of_nonneg_left h2 (pow_nonneg hu p)).trans_eq
      (show u ^ p * (9 * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          40 * (Real.pi / 4) * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          16 * (Real.pi / 4) ^ 2 * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          220 * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) =
        (9 * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))) +
          40 * ((Real.pi / 4) * (u ^ p * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) +
          16 * ((Real.pi / 4) ^ 2 * (u ^ p * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) +
          220 * (u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) by ring)
    have ht0 := hmain_term p 3 hp (by norm_num) u hu; norm_num at ht0
    have ht1 := hterm_pi (d := 1) hp (cB := 7) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 11) (by norm_num) hu hpi2; norm_num at ht2
    have htt := htail_term p hp u hu
    refine hm.trans (hcomb (by positivity) ?_ (by positivity) ?_)
    · push_cast; rw [add_div, add_div, mul_add, mul_add, mul_div_assoc, mul_div_assoc, mul_div_assoc]
      exact add_le_add (add_le_add (hscale 9 (by norm_num) ht0) (hscale 40 (by norm_num) ht1)) (hscale 16 (by norm_num) ht2)
    · rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 220 (by norm_num) htt
  have hf3_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |chi4WSeries chi4WP3 u| ≤
        ((hiMul36 prefMain (ceilDiv (27 * tangentPow36 p lam0) 2 + 158 * hiMul36 pi1 (tangentPow36 p lam1) +
            168 * hiMul36 pi2 (tangentPow36 p lam2) + 32 * hiMul36 pi3 (tangentPow36 p lam3)) +
          hiMul36 prefTail (6500 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h3 := hdb.2.2.2.2.2.2.2.1 u hu
    have hm := (mul_le_mul_of_nonneg_left h3 (pow_nonneg hu p)).trans_eq
      (show u ^ p * ((27 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          158 * (Real.pi / 4) * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          168 * (Real.pi / 4) ^ 2 * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          32 * (Real.pi / 4) ^ 3 * Real.exp ((15 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          6500 * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) =
        ((27 / 2 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))) +
          158 * ((Real.pi / 4) * (u ^ p * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) +
          168 * ((Real.pi / 4) ^ 2 * (u ^ p * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) +
          32 * ((Real.pi / 4) ^ 3 * (u ^ p * Real.exp ((15 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) +
          6500 * (u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) by ring)
    have ht0 := hmain_term p 3 hp (by norm_num) u hu; norm_num at ht0
    have hcd0 : (27 / 2 : ℝ) * ((tangentPow36 p lam0 : ℕ) : ℝ) ≤ ((ceilDiv (27 * tangentPow36 p lam0) 2 : ℕ) : ℝ) := by
      have := le_ceilDiv_real (a := 27 * tangentPow36 p lam0) (b := 2) (by norm_num); push_cast at this; linarith only [this]
    have ht0' : (27 / 2 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((ceilDiv (27 * tangentPow36 p lam0) 2 : ℕ) : ℝ) / (P36 : ℝ)) := by
      have h1 := hscale (27 / 2 : ℝ) (by norm_num) ht0
      have h2 : (27 / 2 : ℝ) * (((tangentPow36 p lam0 : ℕ) : ℝ) / (P36 : ℝ)) ≤ ((ceilDiv (27 * tangentPow36 p lam0) 2 : ℕ) : ℝ) / (P36 : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hcd0 P36_posR.le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
    have ht1 := hterm_pi (d := 1) hp (cB := 7) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 11) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 15) (by norm_num) hu hpi3; norm_num at ht3
    have htt := htail_term p hp u hu
    refine hm.trans (hcomb (by positivity) ?_ (by positivity) ?_)
    · push_cast; rw [add_div, add_div, add_div, mul_add, mul_add, mul_add, mul_div_assoc, mul_div_assoc, mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add ht0' (hscale 158 (by norm_num) ht1)) (hscale 168 (by norm_num) ht2)) (hscale 32 (by norm_num) ht3)
    · rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 6500 (by norm_num) htt
  have hf4_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |chi4WSeries chi4WP4 u| ≤
        ((hiMul36 prefMain (ceilDiv (81 * tangentPow36 p lam0) 4 + 580 * hiMul36 pi1 (tangentPow36 p lam1) +
            1240 * hiMul36 pi2 (tangentPow36 p lam2) + 576 * hiMul36 pi3 (tangentPow36 p lam3) +
            64 * hiMul36 pi4 (tangentPow36 p lam4)) +
          hiMul36 prefTail (260000 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h4 := hdb.2.2.2.2.2.2.2.2 u hu
    have hm := (mul_le_mul_of_nonneg_left h4 (pow_nonneg hu p)).trans_eq
      (show u ^ p * ((81 / 4 : ℝ) * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          580 * (Real.pi / 4) * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          1240 * (Real.pi / 4) ^ 2 * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          576 * (Real.pi / 4) ^ 3 * Real.exp ((15 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          64 * (Real.pi / 4) ^ 4 * Real.exp ((19 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
          260000 * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) =
        ((81 / 4 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))) +
          580 * ((Real.pi / 4) * (u ^ p * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) +
          1240 * ((Real.pi / 4) ^ 2 * (u ^ p * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) +
          576 * ((Real.pi / 4) ^ 3 * (u ^ p * Real.exp ((15 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)))) +
          64 * ((Real.pi / 4) ^ 4 * (u ^ p * Real.exp ((19 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))))) +
          260000 * (u ^ p * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) by ring)
    have ht0 := hmain_term p 3 hp (by norm_num) u hu; norm_num at ht0
    have hcd0 : (81 / 4 : ℝ) * ((tangentPow36 p lam0 : ℕ) : ℝ) ≤ ((ceilDiv (81 * tangentPow36 p lam0) 4 : ℕ) : ℝ) := by
      have := le_ceilDiv_real (a := 81 * tangentPow36 p lam0) (b := 4) (by norm_num); push_cast at this; linarith only [this]
    have ht0' : (81 / 4 : ℝ) * (u ^ p * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((ceilDiv (81 * tangentPow36 p lam0) 4 : ℕ) : ℝ) / (P36 : ℝ)) := by
      have h1 := hscale (81 / 4 : ℝ) (by norm_num) ht0
      have h2 : (81 / 4 : ℝ) * (((tangentPow36 p lam0 : ℕ) : ℝ) / (P36 : ℝ)) ≤ ((ceilDiv (81 * tangentPow36 p lam0) 4 : ℕ) : ℝ) / (P36 : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hcd0 P36_posR.le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
    have ht1 := hterm_pi (d := 1) hp (cB := 7) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 11) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 15) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp (cB := 19) (by norm_num) hu hpi4; norm_num at ht4
    have htt := htail_term p hp u hu
    refine hm.trans (hcomb (by positivity) ?_ (by positivity) ?_)
    · push_cast; rw [add_div, add_div, add_div, add_div, mul_add, mul_add, mul_add, mul_add, mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add (add_le_add ht0' (hscale 580 (by norm_num) ht1)) (hscale 1240 (by norm_num) ht2)) (hscale 576 (by norm_num) ht3)) (hscale 64 (by norm_num) ht4)
    · rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 260000 (by norm_num) htt
  -- Connect to `scaled_uPow_simpsonAB_error_k1` / `_ge2` and `chi4ErrSimpHi36`:
  set M4N := chi4M4Hi36 k cNum cDen u0N utN
  have hM4_div : ∀ (num : ℕ), (num : ℝ) / (P36 : ℝ) ≤ c ^ (2 * k) * ((ceilDiv (num * cDen ^ (2 * k)) (cNum ^ (2 * k)) : ℕ) : ℝ) / (P36 : ℝ) := fun num => by
    have hcd := le_ceilDiv_real (a := num * cDen ^ (2 * k)) (b := cNum ^ (2 * k)) (pow_pos hcNum _)
    have h1 : (num : ℝ) ≤ c ^ (2 * k) * ((ceilDiv (num * cDen ^ (2 * k)) (cNum ^ (2 * k)) : ℕ) : ℝ) := by
      dsimp only [c]; rw [div_pow]; push_cast at hcd
      have hcN_pos : (0 : ℝ) < (cNum : ℝ) ^ (2 * k) := pow_pos (Nat.cast_pos.mpr hcNum) _
      have hcD_pos : (0 : ℝ) < (cDen : ℝ) ^ (2 * k) := pow_pos (Nat.cast_pos.mpr hcDen) _
      rw [div_le_iff₀ hcN_pos] at hcd
      rw [div_mul_eq_mul_div, le_div_iff₀ hcD_pos]; linarith
    exact div_le_div_of_nonneg_right h1 P36_posR.le
  have hsimp_err : |(∫ u in A..B, (u / c) ^ (2 * k) * chi4Phi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * chi4Phi u) A B N| ≤
      ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · refine scaled_uPow_simpsonAB_error_k1 hc_pos hA0 hAB hN1
        (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u) fun u hu => ?_
      have hu0 : 0 ≤ u := hA0.trans hu.1
      have h2 := hf2_bd 0 u (by norm_num) hu0; simp only [pow_zero, one_mul] at h2
      have h3 := hf3_bd 1 u (by norm_num) hu0; simp only [pow_one] at h3
      have h4 := hf4_bd 2 u (by norm_num) hu0
      have hle_num : 12 * |chi4WSeries chi4WP2 u| + 8 * u * |chi4WSeries chi4WP3 u| + u ^ 2 * |chi4WSeries chi4WP4 u| ≤
          ((12 * (hiMul36 prefMain (9 * tangentPow36 0 lam0 + 40 * hiMul36 pi1 (tangentPow36 0 lam1) + 16 * hiMul36 pi2 (tangentPow36 0 lam2)) +
              hiMul36 prefTail (220 * tangentPow36 0 lamT)) +
            8 * (hiMul36 prefMain (ceilDiv (27 * tangentPow36 1 lam0) 2 + 158 * hiMul36 pi1 (tangentPow36 1 lam1) +
              168 * hiMul36 pi2 (tangentPow36 1 lam2) + 32 * hiMul36 pi3 (tangentPow36 1 lam3)) +
              hiMul36 prefTail (6500 * tangentPow36 1 lamT)) +
            (hiMul36 prefMain (ceilDiv (81 * tangentPow36 2 lam0) 4 + 580 * hiMul36 pi1 (tangentPow36 2 lam1) +
              1240 * hiMul36 pi2 (tangentPow36 2 lam2) + 576 * hiMul36 pi3 (tangentPow36 2 lam3) +
              64 * hiMul36 pi4 (tangentPow36 2 lam4)) +
              hiMul36 prefTail (260000 * tangentPow36 2 lamT)) : ℕ) : ℝ) / (P36 : ℝ) := by
        rw [Nat.cast_add, Nat.cast_add, add_div, add_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, mul_div_assoc, mul_div_assoc, mul_assoc 8]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) (mul_le_mul_of_nonneg_left h3 (by norm_num))) h4
      have hM4_eq : M4N = ceilDiv ((12 * (hiMul36 prefMain (9 * tangentPow36 0 lam0 + 40 * hiMul36 pi1 (tangentPow36 0 lam1) + 16 * hiMul36 pi2 (tangentPow36 0 lam2)) +
              hiMul36 prefTail (220 * tangentPow36 0 lamT)) +
            8 * (hiMul36 prefMain (ceilDiv (27 * tangentPow36 1 lam0) 2 + 158 * hiMul36 pi1 (tangentPow36 1 lam1) +
              168 * hiMul36 pi2 (tangentPow36 1 lam2) + 32 * hiMul36 pi3 (tangentPow36 1 lam3)) +
              hiMul36 prefTail (6500 * tangentPow36 1 lamT)) +
            (hiMul36 prefMain (ceilDiv (81 * tangentPow36 2 lam0) 4 + 580 * hiMul36 pi1 (tangentPow36 2 lam1) +
              1240 * hiMul36 pi2 (tangentPow36 2 lam2) + 576 * hiMul36 pi3 (tangentPow36 2 lam3) +
              64 * hiMul36 pi4 (tangentPow36 2 lam4)) +
              hiMul36 prefTail (260000 * tangentPow36 2 lamT))) * cDen ^ 2) (cNum ^ 2) := rfl
      rw [hM4_eq]
      exact hle_num.trans (by rw [← mul_div_assoc]; exact hM4_div _)
    · refine scaled_uPow_simpsonAB_error_ge2 hc_pos hA0 hAB hN1 hk2
        (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u) fun u hu => ?_
      dsimp only
      have hu0 : 0 ≤ u := hA0.trans hu.1
      set m := 2 * k
      have h0 := hf0_bd (m - 4) u (lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
      have h1 := hf1_bd (m - 3) u (lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
      have h2 := hf2_bd (m - 2) u (lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
      have h3 := hf3_bd (m - 1) u (lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
      have h4 := hf4_bd m u hk256 hu0
      have hk1b : (k == 1) = false := beq_false_of_ne (by linarith)
      have hM4_eq : M4N = ceilDiv ((m * (m - 1) * (m - 2) * (m - 3) * (hiMul36 prefMain (4 * tangentPow36 (m - 4) lam0) + hiMul36 prefTail (tangentPow36 (m - 4) lamT)) +
            4 * m * (m - 1) * (m - 2) * (hiMul36 prefMain (6 * tangentPow36 (m - 3) lam0 + 8 * hiMul36 pi1 (tangentPow36 (m - 3) lam1)) + hiMul36 prefTail (10 * tangentPow36 (m - 3) lamT)) +
            6 * m * (m - 1) * (hiMul36 prefMain (9 * tangentPow36 (m - 2) lam0 + 40 * hiMul36 pi1 (tangentPow36 (m - 2) lam1) + 16 * hiMul36 pi2 (tangentPow36 (m - 2) lam2)) + hiMul36 prefTail (220 * tangentPow36 (m - 2) lamT)) +
            4 * m * (hiMul36 prefMain (ceilDiv (27 * tangentPow36 (m - 1) lam0) 2 + 158 * hiMul36 pi1 (tangentPow36 (m - 1) lam1) + 168 * hiMul36 pi2 (tangentPow36 (m - 1) lam2) + 32 * hiMul36 pi3 (tangentPow36 (m - 1) lam3)) + hiMul36 prefTail (6500 * tangentPow36 (m - 1) lamT)) +
            (hiMul36 prefMain (ceilDiv (81 * tangentPow36 m lam0) 4 + 580 * hiMul36 pi1 (tangentPow36 m lam1) + 1240 * hiMul36 pi2 (tangentPow36 m lam2) + 576 * hiMul36 pi3 (tangentPow36 m lam3) + 64 * hiMul36 pi4 (tangentPow36 m lam4)) + hiMul36 prefTail (260000 * tangentPow36 m lamT))) * cDen ^ m) (cNum ^ m) := by
        dsimp only [M4N]; unfold chi4M4Hi36; simp only [hk1b, Bool.false_eq_true, ↓reduceIte]; rfl
      have hle_num : ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |chi4Phi u| +
          4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |chi4WSeries chi4WP1 u| +
          6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |chi4WSeries chi4WP2 u| +
          4 * (m : ℝ) * u ^ (m - 1) * |chi4WSeries chi4WP3 u| + u ^ m * |chi4WSeries chi4WP4 u| ≤
          ((m * (m - 1) * (m - 2) * (m - 3) * (hiMul36 prefMain (4 * tangentPow36 (m - 4) lam0) + hiMul36 prefTail (tangentPow36 (m - 4) lamT)) +
            4 * m * (m - 1) * (m - 2) * (hiMul36 prefMain (6 * tangentPow36 (m - 3) lam0 + 8 * hiMul36 pi1 (tangentPow36 (m - 3) lam1)) + hiMul36 prefTail (10 * tangentPow36 (m - 3) lamT)) +
            6 * m * (m - 1) * (hiMul36 prefMain (9 * tangentPow36 (m - 2) lam0 + 40 * hiMul36 pi1 (tangentPow36 (m - 2) lam1) + 16 * hiMul36 pi2 (tangentPow36 (m - 2) lam2)) + hiMul36 prefTail (220 * tangentPow36 (m - 2) lamT)) +
            4 * m * (hiMul36 prefMain (ceilDiv (27 * tangentPow36 (m - 1) lam0) 2 + 158 * hiMul36 pi1 (tangentPow36 (m - 1) lam1) + 168 * hiMul36 pi2 (tangentPow36 (m - 1) lam2) + 32 * hiMul36 pi3 (tangentPow36 (m - 1) lam3)) + hiMul36 prefTail (6500 * tangentPow36 (m - 1) lamT)) +
            (hiMul36 prefMain (ceilDiv (81 * tangentPow36 m lam0) 4 + 580 * hiMul36 pi1 (tangentPow36 m lam1) + 1240 * hiMul36 pi2 (tangentPow36 m lam2) + 576 * hiMul36 pi3 (tangentPow36 m lam3) + 64 * hiMul36 pi4 (tangentPow36 m lam4)) + hiMul36 prefTail (260000 * tangentPow36 m lamT)) : ℕ) : ℝ) / (P36 : ℝ) := by
        have hm0 := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) (m * (m - 1) * (m - 2) * (m - 3)))
        have hm1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) by positivity)
        have hm2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 6 * ((m * (m - 1) : ℕ) : ℝ) by positivity)
        have hm3 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 4 * (m : ℝ) by positivity)
        have hsum5 : ∀ (c0 a0 c1 a1 c2 a2 c3 a3 a4 : ℕ),
            ((c0 * a0 + c1 * a1 + c2 * a2 + c3 * a3 + a4 : ℕ) : ℝ) / (P36 : ℝ) =
              (c0 : ℝ) * ((a0 : ℝ) / (P36 : ℝ)) + (c1 : ℝ) * ((a1 : ℝ) / (P36 : ℝ)) +
              (c2 : ℝ) * ((a2 : ℝ) / (P36 : ℝ)) + (c3 : ℝ) * ((a3 : ℝ) / (P36 : ℝ)) + (a4 : ℝ) / (P36 : ℝ) := by
          intro c0 a0 c1 a1 c2 a2 c3 a3 a4; push_cast; ring
        have h41 : ((4 * m * (m - 1) * (m - 2) : ℕ) : ℝ) = 4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) := by push_cast; ring
        have h62 : ((6 * m * (m - 1) : ℕ) : ℝ) = 6 * ((m * (m - 1) : ℕ) : ℝ) := by push_cast; ring
        have h43 : ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; ring
        rw [hsum5, h41, h62, h43]
        exact add_le_add (add_le_add (add_le_add (add_le_add
          (by rw [mul_assoc]; exact hm0) (by rw [mul_assoc]; exact hm1))
          (by rw [mul_assoc]; exact hm2)) (by rw [mul_assoc]; exact hm3)) h4
      rw [hM4_eq]
      exact hle_num.trans (by rw [← mul_div_assoc]; exact hM4_div _)
  refine hsimp_err.trans ?_
  rw [hh]
  have hBA : B - A = ((bN - aN : ℕ) : ℝ) / (P36 : ℝ) := by rw [hA, hB, Nat.cast_sub hABn, sub_div]
  rw [hBA]
  have hh2 : ((hN : ℝ) / (P36 : ℝ)) ^ 2 ≤ ((hiSq36 hN : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hiSq36_eq, sq]; exact le_hiMul36 hN hN
  have hh4 : ((hN : ℝ) / (P36 : ℝ)) ^ 4 ≤ ((hiSq36 (hiSq36 hN) : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hiSq36_eq]
    exact hiMul36_mono (sq_nonneg _) (sq_nonneg _) hh2 hh2
  have hp1 := le_hiMul36 M4N (bN - aN)
  have hp2 := hiMul36_mono (by positivity) (by positivity) hp1 hh4
  have h180 := le_ceilDiv_real (a := hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN))) (b := 180) (by norm_num)
  unfold chi4ErrSimpHi36; dsimp only
  calc ((M4N : ℝ) / (P36 : ℝ)) * (((bN - aN : ℕ) : ℝ) / (P36 : ℝ)) * ((hN : ℝ) / (P36 : ℝ)) ^ 4 / 180
      ≤ (((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / (P36 : ℝ)) / 180 :=
        div_le_div_of_nonneg_right hp2 (by norm_num)
    _ = (((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / 180) / (P36 : ℝ) := div_right_comm _ _ _
    _ ≤ ((ceilDiv (hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN))) 180 : ℕ) : ℝ) / (P36 : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h180) P36_posR.le


end

#print axioms chi4PhiNode36_sound
#print axioms chi4_band_packed_simpson_bracket36
#print axioms chi4_scaled_M4_simpson_err_sound

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
