module

public import RiemannHypothesis.Research.FixedPoint36SimpsonEngine
public import RiemannHypothesis.Research.XiP36WindowNodeAndM4Engine
public import RiemannHypothesis.Research.XiP36BandCertEngine
public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
public import RiemannHypothesis.Research.JensenDegreeDescentAndExhaustingDisksEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiDegree13SimpsonAdapterEngine

open MeasureTheory
open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open PolyaKernelAndXiMomentsBridge HigherDegJensenHyperbolicityBridge FixedPoint36SimpsonEngine
open Chi4P36NodeAndM4Engine XiP36Deriv4AndTailBounds XiP36NodeAndM4Engine
open XiP36WindowNodeAndM4Engine XiP36BandCertEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: SIMPSON WINDOW ASSEMBLY
-- ============================================================================

private theorem append_panels (f : ℝ → ℝ) (a m b : ℝ) (n₁ n₂ : ℕ)
    (hn : 0 < n₁)
    (left_step : (m - a) / (2 * (n₁ : ℝ)) = (b - a) / (2 * ((n₁ + n₂ : ℕ) : ℝ)))
    (right_step : (b - m) / (2 * (n₂ : ℝ)) = (b - a) / (2 * ((n₁ + n₂ : ℕ) : ℝ))) :
    compositeSimpsonAB f a m n₁ + compositeSimpsonAB f m b n₂ =
      compositeSimpsonAB f a b (n₁ + n₂) := by
  unfold compositeSimpsonAB CubicTuranBrascampLiebEngine.compositeSimpson
  dsimp only
  set h := (b - a) / (2 * ((n₁ + n₂ : ℕ) : ℝ))
  have hm : m = a + 2 * (n₁ : ℝ) * h := by
    have hnR : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn
    have heq : m - a = h * (2 * (n₁ : ℝ)) := (div_eq_iff (by positivity)).mp left_step
    linarith
  rw [left_step, right_step, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpt (c : ℝ) : m + (2 * (j : ℝ) + c) * h =
      a + (2 * ((n₁ + j : ℕ) : ℝ) + c) * h := by rw [hm]; push_cast; ring
  have hpt0 : m + 2 * (j : ℝ) * h = a + 2 * ((n₁ + j : ℕ) : ℝ) * h := by
    rw [hm]; push_cast; ring
  rw [hpt0, hpt 1, hpt 2]

/-- Exact concatenation of equal-width windows with the same panel count. -/
theorem simpson_windows (f : ℝ → ℝ) (W N : ℕ) (width : ℝ) (hN : 0 < N) :
    compositeSimpsonAB f 0 (W * width) (W * N) =
      ∑ w ∈ Finset.range W, compositeSimpsonAB f (w * width) (((w : ℝ) + 1) * width) N := by
  induction W with
  | zero => simp [compositeSimpsonAB, CubicTuranBrascampLiebEngine.compositeSimpson]
  | succ w ih =>
    rw [Finset.sum_range_succ, ← ih]
    cases w with
    | zero => simp [compositeSimpsonAB, CubicTuranBrascampLiebEngine.compositeSimpson]
    | succ j =>
      rw [Nat.succ_mul]
      simp only [Nat.cast_succ]
      symm
      apply append_panels
      · exact Nat.mul_pos (Nat.succ_pos j) hN
      all_goals
        push_cast
        field_simp
        ring

/-- The sum with physical half-step h and N panels per window. -/
theorem sum_equal_windows (f : ℝ → ℝ) (W N : ℕ) (h : ℝ) (hN : 0 < N) :
    (∑ w ∈ Finset.range W, compositeSimpsonAB f (2 * (w : ℝ) * N * h)
        (2 * ((w + 1 : ℕ) : ℝ) * N * h) N) =
      compositeSimpsonAB f 0 (2 * (W : ℝ) * N * h) (W * N) := by
  simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using
    (simpson_windows f W N (2 * (N : ℝ) * h) hN).symm

/-- Transfer window bounds, a global quadrature error, and a one-sided tail to a moment. -/
theorem moment_of_simpson_windows (f : ℝ → ℝ) (W N : ℕ) (width : ℝ) (hN : 0 < N)
    (lo hi : ℕ → ℝ) {main moment err tail : ℝ}
    (bounds : ∀ w < W, lo w ≤ compositeSimpsonAB f (w * width) (((w : ℝ) + 1) * width) N ∧
      compositeSimpsonAB f (w * width) (((w : ℝ) + 1) * width) N ≤ hi w)
    (quadrature : |main - compositeSimpsonAB f 0 (W * width) (W * N)| ≤ err)
    (remainder : main ≤ moment ∧ moment ≤ main + tail) :
    (∑ w ∈ Finset.range W, lo w) - err ≤ moment ∧
      moment ≤ (∑ w ∈ Finset.range W, hi w) + err + tail := by
  rw [simpson_windows f W N width hN] at quadrature
  obtain ⟨hm, hp⟩ := abs_le.mp quadrature
  have hl := Finset.sum_le_sum (s := Finset.range W) fun w hw =>
    (bounds w (Finset.mem_range.mp hw)).1
  have hh := Finset.sum_le_sum (s := Finset.range W) fun w hw =>
    (bounds w (Finset.mem_range.mp hw)).2
  constructor <;> linarith only [hm, hp, hl, hh, remainder.1, remainder.2]

-- ============================================================================
-- SECTION 2: GRID WINDOW BOUNDS
-- ============================================================================

def windowLo (v : List ℕ) (step r : ℕ) : ℕ := v.getD r 0 * step / (3 * P36)

def windowHi (v : List ℕ) (step r : ℕ) : ℕ := (v.getD r 0 * step + (3*P36-1)) / (3*P36)

/-- Exponential seeds and a checked vector sum enclose one physical window. -/
theorem checked_window {ks m N fuel a half eA12L eA12H eA2L eA2H eL eH : ℕ}
    {A B : ℝ} {v : List ℕ} (hN : 1 ≤ N) (hfuel : 2*N+1 ≤ 2^fuel)
    (h8 : 8*N < 2^13) (hks : 2*ks < 256)
    (ha : A = (a : ℝ)/P36) (hh : (B-A)/(2*(N:ℝ)) = ((2*half:ℕ):ℝ)/P36)
    (ha12 : ((a/2:ℕ):ℝ)/P36 = A/2) (haEv : (a+1)/2 = a/2)
    (haLim : a/2 ≤ 128*P36) (ha2Lim : 2*a ≤ 128*P36) (hhLim : half ≤ P36/16)
    (seed12 : expPos36_any (a/2) ((a+1)/2) = (eA12L,eA12H))
    (seed2 : expPos36_any (2*a) (2*a) = (eA2L,eA2H))
    (seedh : expPos36_small half half = (eL,eH))
    (verified : simpRangeVecSum N (xiBandPacked36Win ks m a (2*half) 1 1 eA12L eA12H eA2L eA2H eL eH)
      fuel 0 (2*N+1) = v)
    (r : ℕ) (hr : r < m) :
    (windowLo v (2*half) r : ℝ)/P36 ≤
      compositeSimpsonAB (fun u => u^(2*(ks+r))*polyaKernelPhi u) A B N ∧
      compositeSimpsonAB (fun u => u^(2*(ks+r))*polyaKernelPhi u) A B N ≤
        (windowHi v (2*half) (m+r) : ℝ)/P36 := by
  rw [haEv] at seed12
  have ea := expPos36_any_sound haLim ha12.le ha12.ge
  have twice : ((2*a:ℕ):ℝ)/P36 = 2*A := by rw [ha]; push_cast; ring
  have eb := expPos36_any_sound ha2Lim twice.le twice.ge
  have eh := expPos36_small_sound (wLo := half) (wHi := half)
    (w := (half : ℝ)/P36) hhLim le_rfl le_rfl
  rw [seed12] at ea
  rw [seed2] at eb
  rw [seedh] at eh
  have win := xi_band_packed_simpson_bracket36 (cNum := 1) (cDen := 1)
    hN hfuel h8 (by norm_num) (by norm_num) hks hr ha hh
    ea.2.1 ea.2.2 eb.2.1 eb.2.2 eh.2.1 eh.2.2
  dsimp only at win
  rw [verified] at win
  simpa only [windowLo, windowHi, Nat.cast_one, div_one] using win

/-- Summing the rounded window bounds retains the two endpoint roundings at every seam. -/
theorem join_bounds (f : ℝ → ℝ) (W N : ℕ) (h : ℝ) (hN : 0 < N) (lo hi : ℕ → ℕ)
    {l u : ℕ} (sumLo : ∑ w ∈ Finset.range W, lo w = l) (sumHi : ∑ w ∈ Finset.range W, hi w = u)
    (windows : ∀ w < W, (lo w : ℝ)/P36 ≤
      compositeSimpsonAB f (2*(w:ℝ)*N*h) (2*((w+1:ℕ):ℝ)*N*h) N ∧
      compositeSimpsonAB f (2*(w:ℝ)*N*h) (2*((w+1:ℕ):ℝ)*N*h) N ≤ (hi w : ℝ)/P36) :
    (l:ℝ)/P36 ≤ compositeSimpsonAB f 0 (2*(W:ℝ)*N*h) (W*N) ∧
    compositeSimpsonAB f 0 (2*(W:ℝ)*N*h) (W*N) ≤ (u:ℝ)/P36 := by
  rw [← sum_equal_windows f W N h hN, ← sumLo, ← sumHi]
  push_cast
  simp only [Nat.cast_add, Nat.cast_one] at windows
  rw [Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun w hw => (windows w (Finset.mem_range.mp hw)).1,
    Finset.sum_le_sum fun w hw => (windows w (Finset.mem_range.mp hw)).2⟩

-- ============================================================================
-- SECTION 3: MOMENT SEAL & ERROR ROWS
-- ============================================================================

def tangentReady (k u : ℕ) : Bool :=
  let e := expPos36_any (2*u) (2*u)
  xiM4Check36 k u e.1 e.2 (expPos36_any P36 P36).1

def simpsonError (k b step u : ℕ) : ℕ :=
  let e := expPos36_any (2*u) (2*u)
  chi4ErrSimpHi36 (xiM4Hi36 k u e.1 e.2 (expPos36_any P36 P36).1) b step

def tailStart (b : ℕ) : ℕ :=
  loMul36 PI_LO36 (expPos36_any (2*b) (2*b)).1

def tailReady (k b : ℕ) : Bool :=
  Nat.blt (9 * P36 / 2 + ceilDiv (2*k*P36*P36) b) (2 * tailStart b)

def tailError (k b : ℕ) : ℕ :=
  let x := tailStart b
  xiErrRightHi36 k b 1 1 x (expPos36_any (9*b/2) ((9*b+1)/2)).2
    (expNeg36_bracket x (x+1)).2

/-- Turn a checked physical Simpson sum into a raw ξ moment interval. -/
theorem moment_seal {k N b step u l hi lower upper : ℕ} {B : ℝ}
    (hN : 1 ≤ N) (hb : 0 < b) (hb3 : b ≤ 3 * P36) (hk : 2*k+1 < 256)
    (hB : B = (b : ℝ) / P36) (hh : (B-0)/(2*(N:ℝ)) = (step : ℝ)/P36)
    (hm : tangentReady k u = true) (hr : tailReady k b = true)
    (hlo : lower + simpsonError k b step u ≤ l)
    (hhi : hi + simpsonError k b step u + tailError k b ≤ upper)
    (whole : (l : ℝ)/P36 ≤ compositeSimpsonAB (fun v => v^(2*k)*polyaKernelPhi v) 0 B N ∧
      compositeSimpsonAB (fun v => v^(2*k)*polyaKernelPhi v) 0 B N ≤ (hi : ℝ)/P36) :
    (lower : ℝ)/P36 ≤ xiPolyaMoments k ∧ xiPolyaMoments k ≤ (upper : ℝ)/P36 := by
  have quad := xi_M4_simpson_err_sound (k := k) (N := N) (u0N := u) hN hm rfl rfl hB hh
  change |_ - _| ≤ (simpsonError k b step u : ℝ)/P36 at quad
  have parts := xi_scaled_window_tails_nat36 (k := k) (aN := 0) (bN := b)
    (cNum := 1) (cDen := 1) (A := 0) (B := B)
    (by norm_num) (by norm_num) hb hb3 hk (by norm_num) hB (Nat.le_of_ble_eq_true hr)
  dsimp only at parts
  simp only [Nat.cast_one, div_one, intervalIntegral.integral_same, zero_add] at parts
  have split : xiPolyaMoments k =
      (∫ v in (0 : ℝ)..B, v^(2*k)*polyaKernelPhi v) +
      ∫ v in Set.Ioi B, v^(2*k)*polyaKernelPhi v := parts.1
  have tbound : (∫ v in Set.Ioi B, v^(2*k)*polyaKernelPhi v) ≤
      (tailError k b : ℝ)/P36 := parts.2.2.2.2
  have hl : (lower : ℝ)/P36 + (simpsonError k b step u : ℝ)/P36 ≤ (l : ℝ)/P36 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) P36_posR.le
  have hu : (hi : ℝ)/P36 + (simpsonError k b step u : ℝ)/P36 +
      (tailError k b : ℝ)/P36 ≤ (upper : ℝ)/P36 := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) P36_posR.le
  obtain ⟨em, ep⟩ := abs_le.mp quad
  rw [split]
  constructor <;> linarith only [em, ep, parts.2.2.2.1, tbound, hl, hu, whole.1, whole.2]

private theorem evaluated_error (k b step u e₁ e₂ t m4 value : ℕ)
    (h₁ : expPos36_any (2*u) (2*u) = (e₁,e₂))
    (h₂ : (expPos36_any P36 P36).1 = t)
    (h₃ : xiM4Hi36 k u e₁ e₂ t = m4)
    (h₄ : chi4ErrSimpHi36 m4 b step = value) :
    simpsonError k b step u = value := by
  simp only [simpsonError, h₁, h₂, h₃, h₄]

private theorem evaluated_tail (k b x y z value : ℕ) (h₁ : tailStart b = x)
    (h₂ : (expPos36_any (9*b/2) ((9*b+1)/2)).2 = y)
    (h₃ : (expNeg36_bracket x (x+1)).2 = z)
    (h₄ : xiErrRightHi36 k b 1 1 x y z = value) : tailError k b = value := by
  simp only [tailError, h₁, h₂, h₃, h₄]

private theorem old_tail (k v : ℕ)
    (h : xiErrRightHi36 k 1360000000000000000000000000000000000 1 1
      47690388843872877313856344415036750386 454864694499524970241978827953456334431 1942349084767344 = v) :
    tailError k 1360000000000000000000000000000000000 = v :=
  evaluated_tail k 1360000000000000000000000000000000000 47690388843872877313856344415036750386
    454864694499524970241978827953456334431 1942349084767344 v rfl rfl rfl h

private theorem fresh_tail (k v : ℕ)
    (h : xiErrRightHi36 k 1500000000000000000000000000000000000 1 1
      63100575241292916183240934984182690551 854058762526151552780537563024834265806 394246974 = v) :
    tailError k 1500000000000000000000000000000000000 = v :=
  evaluated_tail k 1500000000000000000000000000000000000 63100575241292916183240934984182690551
    854058762526151552780537563024834265806 394246974 v rfl rfl rfl h

theorem margins0 :
    497120778078531582124762041107817487 + simpsonError 0 1360000000000000000000000000000000000 200000000000000000000000000000000 500000000000000000000000000000000000 ≤ 497120778188314109149238046526593544 ∧
      497120778188314109204652733249128212 + simpsonError 0 1360000000000000000000000000000000000 200000000000000000000000000000000 500000000000000000000000000000000000 + tailError 0 1360000000000000000000000000000000000 ≤ 497120778298096637444327988626100679 := by
  have he := evaluated_error 0 1360000000000000000000000000000000000 200000000000000000000000000000000 500000000000000000000000000000000000
    2718281828459045235360287471352642865 2718281828459045235360287471352742792 2718281828459045235360287471352642865
    9081275213421728389420813521571848426432006 109782527024476005418776057 rfl rfl rfl rfl
  rw [he, old_tail 0 1215199249958196410 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins1 :
    22971944310291839866802099273549018 + simpsonError 1 1360000000000000000000000000000000000 200000000000000000000000000000000 500000000000000000000000000000000000 ≤ 22971944315145436168224637336458707 ∧
      22971944315145436168872688504915539 + simpsonError 1 1360000000000000000000000000000000000 200000000000000000000000000000000 500000000000000000000000000000000000 + tailError 1 1360000000000000000000000000000000000 ≤ 22971944319999034754896050937444227 := by
  have he := evaluated_error 1 1360000000000000000000000000000000000 200000000000000000000000000000000 500000000000000000000000000000000000
    2718281828459045235360287471352642865 2718281828459045235360287471352742792 2718281828459045235360287471352642865
    401492341110320244174514673691082627849599 4853596301422538062909689 rfl rfl rfl rfl
  rw [he, old_tail 1 2284600824369618999 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins2 :
    2962848433406174755951664539021576 + simpsonError 2 1360000000000000000000000000000000000 200000000000000000000000000000000 500000000000000000000000000000000000 ≤ 2962848433687629597519551078228097 ∧
      2962848433687629597613513766322229 + simpsonError 2 1360000000000000000000000000000000000 200000000000000000000000000000000 500000000000000000000000000000000000 + tailError 2 1360000000000000000000000000000000000 ≤ 2962848433969088735442519465427716 := by
  have he := evaluated_error 2 1360000000000000000000000000000000000 200000000000000000000000000000000 500000000000000000000000000000000000
    2718281828459045235360287471352642865 2718281828459045235360287471352742792 2718281828459045235360287471352642865
    23282110056167085044656997605286146105727 281454841567886539206521 rfl rfl rfl rfl
  rw [he, old_tail 2 4296261119159898966 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins3 :
    599295946529906274996199943145724 + simpsonError 3 1360000000000000000000000000000000000 200000000000000000000000000000000 550000000000000000000000000000000000 ≤ 599295946597574666022800325123065 ∧
      599295946597574666043952563570614 + simpsonError 3 1360000000000000000000000000000000000 200000000000000000000000000000000 550000000000000000000000000000000000 + tailError 3 1360000000000000000000000000000000000 ≤ 599295946665251138579835428040328 := by
  have he := evaluated_error 3 1360000000000000000000000000000000000 200000000000000000000000000000000 550000000000000000000000000000000000
    3004166023946433112058407953588655622 3004166023946433112058407953588766544 2718281828459045235360287471352642865
    5597569110656281597390259325772050554224 67668391026600381977341 rfl rfl rfl rfl
  rw [he, old_tail 3 8081509282482492373 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins4 :
    160966574523010987611444220830897 + simpsonError 4 1360000000000000000000000000000000000 200000000000000000000000000000000 600000000000000000000000000000000000 ≤ 160966574550186539232848744557252 ∧
      160966574550186539239063909222995 + simpsonError 4 1360000000000000000000000000000000000 200000000000000000000000000000000 600000000000000000000000000000000000 + tailError 4 1360000000000000000000000000000000000 ≤ 160966574577377297033127071499597 := by
  have he := evaluated_error 4 1360000000000000000000000000000000000 200000000000000000000000000000000 600000000000000000000000000000000000
    3320116922736547489530767429601620536 3320116922736547489530767429601735629 2718281828459045235360287471352642865
    2247977615741183028834459382144640783621 27175551621404523726355 rfl rfl rfl rfl
  rw [he, old_tail 4 15206172658638550247 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins5 :
    53038634265227872448636926889937 + simpsonError 5 1360000000000000000000000000000000000 200000000000000000000000000000000 650000000000000000000000000000000000 ≤ 53038634278273597438399306291551 ∧
      53038634278273597440612884071385 + simpsonError 5 1360000000000000000000000000000000000 200000000000000000000000000000000 650000000000000000000000000000000000 + tailError 5 1360000000000000000000000000000000000 ≤ 53038634291347942941045910349895 := by
  have he := evaluated_error 5 1360000000000000000000000000000000000 200000000000000000000000000000000 650000000000000000000000000000000000
    3669296667619244220457489916011465756 3669296667619244220457489916011600990 2718281828459045235360287471352642865
    1079150045109020354912917845911542656868 13045724989762379401614 rfl rfl rfl rfl
  rw [he, old_tail 5 28620510670646876896 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins6 :
    20475115210749520321955927556882 + simpsonError 6 1500000000000000000000000000000000000 40000000000000000000000000000000 700000000000000000000000000000000000 ≤ 20475115210762215907115125695602 ∧
      20475115210762215908030666712709 + simpsonError 6 1500000000000000000000000000000000000 40000000000000000000000000000000 700000000000000000000000000000000000 + tailError 6 1500000000000000000000000000000000000 ≤ 20475115210774911541218072989031 := by
  have he := evaluated_error 6 1500000000000000000000000000000000000 40000000000000000000000000000000 700000000000000000000000000000000000
    4055199966844674587224108895228577524 4055199966844674587224108895228727565 2718281828459045235360287471352642865
    595105554337412752480217256077948856032 12695585159198138720 rfl rfl rfl rfl
  rw [he, fresh_tail 6 48028208137602 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins7 :
    8987755888939521965740436362570 + simpsonError 7 1360000000000000000000000000000000000 200000000000000000000000000000000 700000000000000000000000000000000000 ≤ 8987755893208236495824429311642 ∧
      8987755893208236496252000739945 + simpsonError 7 1360000000000000000000000000000000000 200000000000000000000000000000000 700000000000000000000000000000000000 + tailError 7 1360000000000000000000000000000000000 ≤ 8987755897578435846895406547008 := by
  have he := evaluated_error 7 1360000000000000000000000000000000000 200000000000000000000000000000000 700000000000000000000000000000000000
    4055199966844674587224108895228577524 4055199966844674587224108895228727565 2718281828459045235360287471352642865
    353110576937095004978381743300502714324 4268714530083992949072 rfl rfl rfl rfl
  rw [he, old_tail 7 101484820559412857991 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins8 :
    4393304250903237314856886918935 + simpsonError 8 1500000000000000000000000000000000000 40000000000000000000000000000000 750000000000000000000000000000000000 ≤ 4393304250907865863501195689588 ∧
      4393304250907865863722601433272 + simpsonError 8 1500000000000000000000000000000000000 40000000000000000000000000000000 750000000000000000000000000000000000 + tailError 8 1500000000000000000000000000000000000 ≤ 4393304250912494661349168343646 := by
  have he := evaluated_error 8 1500000000000000000000000000000000000 40000000000000000000000000000000 750000000000000000000000000000000000
    4481689070338064822602055460119241870 4481689070338064822602055460119405604 2718281828459045235360287471352642865
    216963217701973624333078984620006243175 4628548644308770653 rfl rfl rfl rfl
  rw [he, fresh_tail 8 248982258139721 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins9 :
    2354883383575856516120933840517 + simpsonError 9 1500000000000000000000000000000000000 40000000000000000000000000000000 800000000000000000000000000000000000 ≤ 2354883383579170808386814214593 ∧
      2354883383579170808512228909031 + simpsonError 9 1500000000000000000000000000000000000 40000000000000000000000000000000 800000000000000000000000000000000000 + tailError 9 1500000000000000000000000000000000000 ≤ 2354883383582485667797113897576 := by
  have he := evaluated_error 9 1500000000000000000000000000000000000 40000000000000000000000000000000 800000000000000000000000000000000000
    4953032424395114803654286356423915320 4953032424395114803654286356424100442 2718281828459045235360287471352642865
    155357449963142534797513549704367609212 3314292265880374076 rfl rfl rfl rfl
  rw [he, fresh_tail 9 567019004614469 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins10 :
    1367986151586535657709907345666 + simpsonError 10 1500000000000000000000000000000000000 40000000000000000000000000000000 800000000000000000000000000000000000 ≤ 1367986151588875369378304123181 ∧
      1367986151588875369455591828623 + simpsonError 10 1500000000000000000000000000000000000 40000000000000000000000000000000 800000000000000000000000000000000000 + tailError 10 1500000000000000000000000000000000000 ≤ 1367986151591216372613817164391 := by
  have he := evaluated_error 10 1500000000000000000000000000000000000 40000000000000000000000000000000 800000000000000000000000000000000000
    4953032424395114803654286356423915320 4953032424395114803654286356424100442 2718281828459045235360287471352642865
    109673984456098945992501433595805238856 2339711668396777515 rfl rfl rfl rfl
  rw [he, fresh_tail 10 1291489828558253 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins11 :
    853314389365086871120461659819 + simpsonError 11 1360000000000000000000000000000000000 200000000000000000000000000000000 850000000000000000000000000000000000 ≤ 853314390410964009278705620336 ∧
      853314390410964009328489417588 + simpsonError 11 1360000000000000000000000000000000000 200000000000000000000000000000000 850000000000000000000000000000000000 + tailError 11 1360000000000000000000000000000000000 ≤ 853314392738079321329753734896 := by
  have he := evaluated_error 11 1360000000000000000000000000000000000 200000000000000000000000000000000 850000000000000000000000000000000000
    5473947391727199760790862663009056987 5473947391727199760790862663009267074 2718281828459045235360287471352642865
    86515572090295915851527509564166400339 1045877138158243960517 rfl rfl rfl rfl
  rw [he, old_tail 11 1281238173843020356791 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins12 :
    567297245323995479555485073028 + simpsonError 12 1360000000000000000000000000000000000 200000000000000000000000000000000 850000000000000000000000000000000000 ≤ 567297246150416586306282338671 ∧
      567297246150416586340946962567 + simpsonError 12 1360000000000000000000000000000000000 200000000000000000000000000000000 850000000000000000000000000000000000 + tailError 12 1360000000000000000000000000000000000 ≤ 567297249394202749153533142163 := by
  have he := evaluated_error 12 1360000000000000000000000000000000000 200000000000000000000000000000000 850000000000000000000000000000000000
    5473947391727199760790862663009056987 5473947391727199760790862663009267074 2718281828459045235360287471352642865
    68362040080488744400603209249615557344 826421106750797265643 rfl rfl rfl rfl
  rw [he, old_tail 12 2417365056061788913953 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

theorem margins13 :
    399504821818332279161996502230 + simpsonError 13 1500000000000000000000000000000000000 40000000000000000000000000000000 900000000000000000000000000000000000 ≤ 399504821819633493898756988079 ∧
      399504821819633493935120744578 + simpsonError 13 1500000000000000000000000000000000000 40000000000000000000000000000000 900000000000000000000000000000000000 + tailError 13 1500000000000000000000000000000000000 ≤ 399504821820949983357120491927 := by
  have he := evaluated_error 13 1500000000000000000000000000000000000 40000000000000000000000000000000 900000000000000000000000000000000000
    6049647464412946083731023953027690916 6049647464412946083731023953027900008 2718281828459045235360287471352642865
    60994440785647774144215389360393069093 1301214736760485849 rfl rfl rfl rfl
  rw [he, fresh_tail 13 15274685239261500 rfl]
  exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

-- ============================================================================
-- SECTION 4: SIGN ALTERNATION & ROW-13 / TRIANGLE-13 DISPATCH
-- ============================================================================

/-- P36 integration bounds in ascending raw moment order. -/
def rawBands : List (ℕ × ℕ) :=
  [(497120778078531582124762041107817487, 497120778298096637444327988626100679),
   (22971944310291839866802099273549018, 22971944319999034754896050937444227),
   (2962848433406174755951664539021576, 2962848433969088735442519465427716),
   (599295946529906274996199943145724, 599295946665251138579835428040328),
   (160966574523010987611444220830897, 160966574577377297033127071499597),
   (53038634265227872448636926889937, 53038634291347942941045910349895),
   (20475115210749520321955927556882, 20475115210774911541218072989031),
   (8987755888939521965740436362570, 8987755897578435846895406547008),
   (4393304250903237314856886918935, 4393304250912494661349168343646),
   (2354883383575856516120933840517, 2354883383582485667797113897576),
   (1367986151586535657709907345666, 1367986151591216372613817164391),
   (853314389365086871120461659819, 853314392738079321329753734896),
   (567297245323995479555485073028, 567297249394202749153533142163),
   (399504821818332279161996502230, 399504821820949983357120491927)]

/-- Magnitudes of the rational nodes, from left to right on the real axis. -/
def nodeMagnitudes : List (ℕ × ℕ) :=
  [(859, 6), (524645, 3922), (176311, 1488), (18989, 180), (13411, 143), (70489, 850), (24425, 336), (32089, 510), (15993, 299), (8421, 190), (74277, 2108), (12503, 476), (85117, 5088), (29, 5)]

theorem alternating_signs : checkJensenSignAlt36 13 rawBands nodeMagnitudes = true := rfl

/-- The physical input is the two-sided bound for each raw integral. -/
def PhysicalBounds : Prop := ∀ k : ℕ, k ≤ 13 →
  (((rawBands.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ xiPolyaMoments k ∧
  xiPolyaMoments k ≤ (((rawBands.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ)

theorem row13_of_bounds (h : PhysicalBounds) :
    IsHyperbolicRealPoly (jensenPoly Family.xi.gamma 13 0) :=
  jensenPoly_row0_hyperbolic_of_signAlt36 (M := xiPolyaMoments)
    (moms := rawBands) (rNodes := nodeMagnitudes) (fun _ _ => rfl) h alternating_signs

theorem triangle13_of_bounds (h : PhysicalBounds) (d n : ℕ) (hDn : d + n ≤ 13) :
    IsHyperbolicRealPoly (jensenPoly Family.xi.gamma d n) :=
  Family.xi.triangle_from_degree hDn (row13_of_bounds h)

end

#print axioms sum_equal_windows
#print axioms simpson_windows
#print axioms moment_of_simpson_windows
#print axioms checked_window
#print axioms join_bounds
#print axioms moment_seal
#print axioms margins0
#print axioms margins1
#print axioms margins2
#print axioms margins3
#print axioms margins4
#print axioms margins5
#print axioms margins6
#print axioms margins7
#print axioms margins8
#print axioms margins9
#print axioms margins10
#print axioms margins11
#print axioms margins12
#print axioms margins13
#print axioms alternating_signs
#print axioms row13_of_bounds
#print axioms triangle13_of_bounds

end ExactFlickerTheorem.RiemannHypothesis.Research.XiDegree13SimpsonAdapterEngine
