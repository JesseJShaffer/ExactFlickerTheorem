module

public import RiemannHypothesis.Research.DirichletUniformTailAndDampedTuranEngine
public import RiemannHypothesis.Research.DirichletCharTuranBoxEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.G3GuardBoxCheckEngine

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ParametricLogConcaveTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranTailAndMono
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranBoxEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletUniformTailAndDampedTuranEngine

@[expose] public section

/-!
# `GRH37.4` — `G3-GUARD-02` & `G3-GUARD-03` Box Check Engine (`d ∈ {-7, +17, +28, +29, +89}`)
Pure-`ℤ` hybrid interval checker (`expNeg400k5`, `expNegU5`, `xBounds5`, `evalEMon5`, `gBoxDirect5`) and
covering soundness theorems (`charL4Damped_of_covers`, `charL3Damped_of_covers`, `charRad_of_covers`).
-/

def loMul5 (a b : ℕ) : ℕ := (a * b) / 100000
def hiMul5 (a b : ℕ) : ℕ := (a * b + 99999) / 100000

def expNeg400k5 (xN : ℕ) : ℕ × ℕ :=
  let h := xN / 2; let a := expNegPt5 h; let b := expNegPt5 (xN - h)
  (loMul5 a.1 b.1, hiMul5 a.2 b.2)

def expNegU5 (uN : ℕ) : ℕ × ℕ :=
  let h := uN / 2; let a := expNeg400k5 h; let b := expNeg400k5 (uN - h)
  (loMul5 a.1 b.1, hiMul5 a.2 b.2)

def xBounds5 (D uloN uhiN : ℕ) : ℕ × ℕ :=
  let eL := expNegU5 uloN; let eR := expNegU5 uhiN
  ((31415 * (100000 ^ 3 : ℕ) / 10000) / (D * eL.2 * eL.2),
   (cdivZ (31416 * (100000 ^ 3 : ℤ) / 10000) (D * eR.1 * eR.1 : ℕ)).toNat)

def powLoAux5 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 100000
  | s + 1, b, k => let r := powLoAux5 s (loMul5 b b) (k / 2); if k % 2 = 1 then loMul5 r b else r

def powHiAux5 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 100000
  | s + 1, b, k => let r := powHiAux5 s (hiMul5 b b) (k / 2); if k % 2 = 1 then hiMul5 r b else r

def evalEMon5 (j zloN zhiN : ℤ) : ℤ × ℤ :=
  let P : ℤ := 100000
  match j with
  | 0 => (P, P) | 1 => (2 * zloN, 2 * zhiN)
  | 2 => ((4 * zloN * zloN - 4 * P * zhiN) / P, cdivZ (4 * zhiN * zhiN - 4 * P * zloN) P)
  | 3 => ((8 * zloN^3 + 8 * P*P * zloN - 24 * P * zhiN^2) / (P*P),
          cdivZ (8 * zhiN^3 + 8 * P*P * zhiN - 24 * P * zloN^2) (P*P))
  | _ => ((16 * zloN^4 + 112 * P^2 * zloN^2 - 96 * P * zhiN^3 - 16 * P^3 * zhiN) / (P^3),
          cdivZ (16 * zhiN^4 + 112 * P^2 * zhiN^2 - 96 * P * zloN^3 - 16 * P^3 * zloN) (P^3))

def gBoxDirect5 (j a xloN xhiN : ℕ) (eL eR : ℕ × ℕ) : ℤ × ℤ :=
  let ea := if a * xhiN ≤ 400000 then ((expNeg400k5 (a * xhiN)).1, (expNeg400k5 (a * xloN)).2)
            else (powLoAux5 11 eR.1 a, powHiAux5 11 eL.2 a)
  let ep := evalEMon5 j (a * xloN : ℕ) (a * xhiN : ℕ)
  mulIv5 ep.1 ep.2 (ea.1 : ℤ) (ea.2 : ℤ)

def sumPrefixDirect5 (isOdd : Bool) (j xloN xhiN : ℕ) (eL eR : ℕ × ℕ)
    (vals : List ℤ) (k : ℕ := 0) : ℤ × ℤ :=
  match vals with
  | [] => (0, 0)
  | c :: cs =>
    let rest := sumPrefixDirect5 isOdd j xloN xhiN eL eR cs (k + 1)
    if c == 0 then rest else
    let w : ℤ := if isOdd then (k + 2 : ℕ) else 1
    let a : ℕ := (k + 2)^2 - 1
    let sgn : ℤ := if j % 2 == 1 then -c else c
    let g := gBoxDirect5 j a xloN xhiN eL eR
    if 0 ≤ sgn then (rest.1 + sgn * w * g.1, rest.2 + sgn * w * g.2)
    else (rest.1 + sgn * w * g.2, rest.2 + sgn * w * g.1)

def padIv (iv : ℤ × ℤ) (p : ℤ) : ℤ × ℤ := (iv.1 - p, iv.2 + p)

def checkL3Damped5 (xloN uloN bn bd : ℕ) (r0 r1 r2 r3 : ℤ × ℤ) : Bool :=
  let P : ℤ := 100000; let d1l := P + r0.1; let d1h := P + r0.2
  if intLeB 10000 d1l then
    let t1 := if intLeB 0 r3.2 then cdivZ (r3.2 * P) d1l else cdivZ (r3.2 * P) d1h
    let p21 := (mulIv5 r2.1 r2.2 r1.1 r1.2).1; let d2l := (d1l * d1l) / P; let d2h := cdivZ (d1h * d1h) P
    let t2 := if intLeB 0 (-3 * p21) then cdivZ ((-3 * p21) * P) d2l else cdivZ ((-3 * p21) * P) d2h
    let num3 := cdivZ (2 * intMax (r1.1^3) (r1.2^3)) (P * P); let d3l := (d2l * d1l) / P; let d3h := cdivZ (d2h * d1h) P
    let t3 := if intLeB 0 num3 then cdivZ (num3 * P) d3l else cdivZ (num3 * P) d3h
    intLeB (t1 + t2 + t3) (8 * (xloN : ℤ) + ((16 * bn * uloN : ℕ) : ℤ) / (bd : ℤ))
  else false

def checkL4Damped5 (xloN bn bd : ℕ) (r0 r1 r2 r3 r4 : ℤ × ℤ) : Bool :=
  let P : ℤ := 100000; let d1l := P + r0.1; let d1h := P + r0.2
  if intLeB 10000 d1l then
    let divHi (nh dl dh : ℤ) := if intLeB 0 nh then cdivZ (nh * P) dl else cdivZ (nh * P) dh
    let t1 := divHi r4.2 d1l d1h; let p31 := mulIv5 r3.1 r3.2 r1.1 r1.2
    let d2l := (d1l * d1l) / P; let d2h := cdivZ (d1h * d1h) P; let t2 := divHi (-4 * p31.1) d2l d2h
    let r2sq := mulIv5 r2.1 r2.2 r2.1 r2.2; let t3 := divHi (-3 * r2sq.1) d2l d2h
    let r1sq := mulIv5 r1.1 r1.2 r1.1 r1.2; let p2r1 := mulIv5 r2.1 r2.2 r1sq.1 r1sq.2
    let d3l := (d2l * d1l) / P; let d3h := cdivZ (d2h * d1h) P; let t4 := divHi (12 * p2r1.2) d3l d3h
    let r1_4 := mulIv5 r1sq.1 r1sq.2 r1sq.1 r1sq.2; let d4l := (d3l * d1l) / P; let d4h := cdivZ (d3h * d1h) P
    intLeB (t1 + t2 + t3 + t4 + divHi (-6 * r1_4.1) d4l d4h) (16 * (xloN : ℤ) + ((16 * bn * 100000 : ℕ) : ℤ) / (bd : ℤ))
  else false

def checkRadBox5 (isOdd : Bool) (xloN xhiN uloN uhiN : ℕ) (r0 r1 r2 : ℤ × ℤ) : Bool :=
  let P : ℤ := 100000; let d1l := P + r0.1; let d1h := P + r0.2
  if intLeB 10000 d1l then
    let l2_1 := if intLeB 0 r2.2 then cdivZ (r2.2 * P) d1l else cdivZ (r2.2 * P) d1h
    let r1sq_lo := if intLeB r1.1 0 && intLeB 0 r1.2 then 0 else intMin (r1.1*r1.1) (r1.2*r1.2) / P
    let l2_hi := -4 * (xloN : ℤ) + l2_1 - (r1sq_lo * P) / cdivZ (d1h * d1h) P
    let alphaP : ℤ := if isOdd then 150000 else 50000
    let r1_lo := if intLeB 0 r1.1 then (r1.1 * P) / d1h else (r1.1 * P) / d1l
    intLeB (cdivZ (intMax ((uloN : ℤ) * l2_hi) ((uhiN : ℤ) * l2_hi)) P) (alphaP - 2 * (xhiN : ℤ) + r1_lo)
  else false

def coversAndOk (chk : ℕ → ℕ → Bool) (cur tgt : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | [(a, b)] => intLeB a cur && intLeB a b && intLeB tgt b && chk a b
  | (a, b) :: rest => intLeB a cur && intLeB a b && chk a b && coversAndOk chk b tgt rest

def boxChkL4 (D : ℕ) (isOdd : Bool) (bn bd : ℕ) (vals : List ℤ) (p0 p1 p2 p3 p4 : ℤ) (a b : ℕ) : Bool :=
  let (xloN, xhiN) := xBounds5 D a b; let eL := expNeg400k5 xloN; let eR := expNeg400k5 xhiN
  intLeB xloN xhiN && intLeB xhiN 400000 && intLeB (b : ℤ) 800000 && intLeB 1 (expNegU5 b).1 && checkL4Damped5 xloN bn bd
    (padIv (sumPrefixDirect5 isOdd 0 xloN xhiN eL eR vals) p0) (padIv (sumPrefixDirect5 isOdd 1 xloN xhiN eL eR vals) p1)
    (padIv (sumPrefixDirect5 isOdd 2 xloN xhiN eL eR vals) p2) (padIv (sumPrefixDirect5 isOdd 3 xloN xhiN eL eR vals) p3)
    (padIv (sumPrefixDirect5 isOdd 4 xloN xhiN eL eR vals) p4)

def boxChkL3 (D : ℕ) (isOdd : Bool) (bn bd : ℕ) (vals : List ℤ) (p0 p1 p2 p3 : ℤ) (a b : ℕ) : Bool :=
  let (xloN, xhiN) := xBounds5 D a b; let eL := expNeg400k5 xloN; let eR := expNeg400k5 xhiN
  intLeB xloN xhiN && intLeB xhiN 400000 && intLeB (b : ℤ) 800000 && intLeB 1 (expNegU5 b).1 && checkL3Damped5 xloN a bn bd
    (padIv (sumPrefixDirect5 isOdd 0 xloN xhiN eL eR vals) p0) (padIv (sumPrefixDirect5 isOdd 1 xloN xhiN eL eR vals) p1)
    (padIv (sumPrefixDirect5 isOdd 2 xloN xhiN eL eR vals) p2) (padIv (sumPrefixDirect5 isOdd 3 xloN xhiN eL eR vals) p3)

def boxChkRad (D : ℕ) (isOdd : Bool) (vals : List ℤ) (p0 p1 p2 : ℤ) (a b : ℕ) : Bool :=
  let (xloN, xhiN) := xBounds5 D a b; let eL := expNeg400k5 xloN; let eR := expNeg400k5 xhiN
  intLeB xloN xhiN && intLeB xhiN 400000 && intLeB (b : ℤ) 800000 && intLeB 1 (expNegU5 b).1 && checkRadBox5 isOdd xloN xhiN a b
    (padIv (sumPrefixDirect5 isOdd 0 xloN xhiN eL eR vals) p0) (padIv (sumPrefixDirect5 isOdd 1 xloN xhiN eL eR vals) p1)
    (padIv (sumPrefixDirect5 isOdd 2 xloN xhiN eL eR vals) p2)

private lemma loMul5_le (a b : ℕ) : ((loMul5 a b : ℕ) : ℝ) / 100000 ≤ ((a : ℝ) / 100000) * ((b : ℝ) / 100000) := by
  have h : (loMul5 a b : ℝ) * 100000 ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast Nat.div_mul_le_self (a * b) 100000
  linarith

private lemma le_hiMul5 (a b : ℕ) : ((a : ℝ) / 100000) * ((b : ℝ) / 100000) ≤ ((hiMul5 a b : ℕ) : ℝ) / 100000 := by
  have h2 : a * b ≤ hiMul5 a b * 100000 := by
    unfold hiMul5
    have hm := Nat.div_add_mod (a * b + 99999) 100000
    have hl := Nat.mod_lt (a * b + 99999) (by norm_num : 0 < 100000)
    linarith
  have hR : (a : ℝ) * (b : ℝ) ≤ ((hiMul5 a b : ℕ) : ℝ) * 100000 := by exact_mod_cast h2
  linarith

private lemma expNeg400k5_sound {xN : ℕ} (hx : xN ≤ 400000) :
    ((expNeg400k5 xN).1 : ℝ) / 100000 ≤ Real.exp (-((xN : ℝ) / 100000)) ∧
    Real.exp (-((xN : ℝ) / 100000)) ≤ ((expNeg400k5 xN).2 : ℝ) / 100000 := by
  have h1 : xN / 2 ≤ 200000 := Nat.div_le_of_le_mul (by linarith)
  have h2 : xN - xN / 2 ≤ 200000 := by
    have hm := Nat.div_add_mod xN 2; have hl := Nat.mod_lt xN (by norm_num : 0 < 2)
    exact Nat.sub_le_iff_le_add.mpr (by linarith)
  have e1 := expNegPt5_sound h1; have e2 := expNegPt5_sound h2
  have hexp : Real.exp (-((xN : ℝ) / 100000)) =
      Real.exp (-(((xN / 2 : ℕ) : ℝ) / 100000)) * Real.exp (-(((xN - xN / 2 : ℕ) : ℝ) / 100000)) := by
    rw [← Real.exp_add]; congr 1
    have hsum : ((xN / 2 : ℕ) : ℝ) + ((xN - xN / 2 : ℕ) : ℝ) = (xN : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (Nat.div_le_self xN 2)
    linarith
  unfold expNeg400k5; dsimp only; rw [hexp]
  exact ⟨(loMul5_le _ _).trans (mul_le_mul e1.1 e2.1 (by positivity) (Real.exp_pos _).le),
    (mul_le_mul e1.2 e2.2 (Real.exp_pos _).le (by positivity)).trans (le_hiMul5 _ _)⟩

private lemma expNegU5_sound {uN : ℕ} (hu : uN ≤ 800000) :
    ((expNegU5 uN).1 : ℝ) / 100000 ≤ Real.exp (-((uN : ℝ) / 100000)) ∧
    Real.exp (-((uN : ℝ) / 100000)) ≤ ((expNegU5 uN).2 : ℝ) / 100000 := by
  have h1 : uN / 2 ≤ 400000 := Nat.div_le_of_le_mul (by linarith)
  have h2 : uN - uN / 2 ≤ 400000 := by
    have hm := Nat.div_add_mod uN 2; have hl := Nat.mod_lt uN (by norm_num : 0 < 2)
    exact Nat.sub_le_iff_le_add.mpr (by linarith)
  have e1 := expNeg400k5_sound h1; have e2 := expNeg400k5_sound h2
  have hexp : Real.exp (-((uN : ℝ) / 100000)) =
      Real.exp (-(((uN / 2 : ℕ) : ℝ) / 100000)) * Real.exp (-(((uN - uN / 2 : ℕ) : ℝ) / 100000)) := by
    rw [← Real.exp_add]; congr 1
    have hsum : ((uN / 2 : ℕ) : ℝ) + ((uN - uN / 2 : ℕ) : ℝ) = (uN : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (Nat.div_le_self uN 2)
    linarith
  unfold expNegU5; dsimp only; rw [hexp]
  exact ⟨(loMul5_le _ _).trans (mul_le_mul e1.1 e2.1 (by positivity) (Real.exp_pos _).le),
    (mul_le_mul e1.2 e2.2 (Real.exp_pos _).le (by positivity)).trans (le_hiMul5 _ _)⟩

private lemma xBounds5_sound {D uloN uhiN : ℕ} (hD : 0 < D) (hhi : uhiN ≤ 800000)
    (heRpos : 0 < (expNegU5 uhiN).1) {u : ℝ} (hu1 : (uloN : ℝ) / 100000 ≤ u) (hu2 : u ≤ (uhiN : ℝ) / 100000) :
    (((xBounds5 D uloN uhiN).1 : ℕ) : ℝ) / 100000 ≤ charXVar D u ∧
    charXVar D u ≤ (((xBounds5 D uloN uhiN).2 : ℕ) : ℝ) / 100000 := by
  have hlo : uloN ≤ 800000 := (by exact_mod_cast (by linarith : (uloN : ℝ) ≤ uhiN) : uloN ≤ uhiN).trans hhi
  have eL := expNegU5_sound hlo; have eR := expNegU5_sound hhi
  have h_rexp : Real.exp (2 * u) = (Real.exp (-u))⁻¹ ^ 2 := by
    rw [Real.exp_neg, inv_inv, ← Real.exp_natCast_mul]; congr 1
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have heu_L : Real.exp (-u) ≤ ((expNegU5 uloN).2 : ℝ) / 100000 := (Real.exp_le_exp.mpr (by linarith)).trans eL.2
  have heu_R : ((expNegU5 uhiN).1 : ℝ) / 100000 ≤ Real.exp (-u) := eR.1.trans (Real.exp_le_exp.mpr (by linarith))
  have heL_pos : (0 : ℝ) < ((expNegU5 uloN).2 : ℝ) / 100000 := lt_of_lt_of_le (Real.exp_pos _) heu_L
  have heR_pos : (0 : ℝ) < ((expNegU5 uhiN).1 : ℝ) / 100000 := div_pos (Nat.cast_pos.mpr heRpos) (by norm_num)
  have heL_nz : ((expNegU5 uloN).2 : ℝ) ≠ 0 := by linarith
  have heR_nz : ((expNegU5 uhiN).1 : ℝ) ≠ 0 := by linarith
  unfold xBounds5 charXVar; dsimp only; rw [h_rexp]; refine ⟨?_, ?_⟩
  · have hden_pos : (0 : ℝ) < (D : ℝ) * ((expNegU5 uloN).2 : ℝ) * ((expNegU5 uloN).2 : ℝ) := mul_pos (mul_pos hDR (by linarith)) (by linarith)
    have hdiv : (((31415 * (100000 ^ 3 : ℕ) / 10000) / (D * (expNegU5 uloN).2 * (expNegU5 uloN).2) : ℕ) : ℝ) ≤
        ((31415 * (100000 ^ 3 : ℕ) / 10000 : ℕ) : ℝ) / ((D : ℝ) * ((expNegU5 uloN).2 : ℝ) * ((expNegU5 uloN).2 : ℝ)) := by
      rw [le_div_iff₀ hden_pos]; exact_mod_cast Nat.div_mul_le_self _ _
    have h1 : (31415 / 10000 : ℝ) / (D : ℝ) / (((expNegU5 uloN).2 : ℝ) / 100000) ^ 2 ≤
        (Real.pi / (D : ℝ)) * (Real.exp (-u))⁻¹ ^ 2 := by
      have hp := div_le_div_of_nonneg_right (by linarith [Real.pi_gt_d4] : (31415 / 10000 : ℝ) ≤ Real.pi) hDR.le
      have he : ((((expNegU5 uloN).2 : ℝ) / 100000) ^ 2)⁻¹ ≤ (Real.exp (-u))⁻¹ ^ 2 := by
        rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos (Real.exp_pos _)) (pow_le_pow_left₀ (Real.exp_pos _).le heu_L 2)
      calc _ = (31415 / 10000 : ℝ) / (D : ℝ) * ((((expNegU5 uloN).2 : ℝ) / 100000) ^ 2)⁻¹ := by ring
        _ ≤ _ := mul_le_mul hp he (by positivity) (div_nonneg Real.pi_pos.le hDR.le)
    calc _ ≤ ((31415 * (100000 ^ 3 : ℕ) / 10000 : ℕ) : ℝ) /
          ((D : ℝ) * ((expNegU5 uloN).2 : ℝ) * ((expNegU5 uloN).2 : ℝ)) / 100000 := div_le_div_of_nonneg_right hdiv (by norm_num)
      _ = (31415 / 10000 : ℝ) / (D : ℝ) / (((expNegU5 uloN).2 : ℝ) / 100000) ^ 2 := by
          have : ((31415 * (100000 ^ 3 : ℕ) / 10000 : ℕ) : ℝ) = (31415 / 10000 : ℝ) * 100000 ^ 3 := by norm_num
          rw [this]; field_simp [hDR.ne', heL_nz]
      _ ≤ _ := h1
  · have hden_pos : (0 : ℤ) < (D * (expNegU5 uhiN).1 * (expNegU5 uhiN).1 : ℕ) := by
      exact_mod_cast mul_pos (mul_pos hD heRpos) heRpos
    have hc := div_le_cdivZ (a := 31416 * (100000 ^ 3 : ℤ) / 10000) hden_pos
    have hnn : (0 : ℤ) ≤ cdivZ (31416 * (100000 ^ 3 : ℤ) / 10000) (D * (expNegU5 uhiN).1 * (expNegU5 uhiN).1 : ℕ) := by
      have h0 : (0 : ℝ) ≤ ((31416 * (100000 ^ 3 : ℤ) / 10000 : ℤ) : ℝ) / ((D * (expNegU5 uhiN).1 * (expNegU5 uhiN).1 : ℕ) : ℝ) :=
        div_nonneg (by norm_num) (by exact_mod_cast hden_pos.le)
      exact_mod_cast (h0.trans hc)
    have hpi : (Real.pi / (D : ℝ)) * (Real.exp (-u))⁻¹ ^ 2 ≤
        (31416 / 10000 : ℝ) / (D : ℝ) / (((expNegU5 uhiN).1 : ℝ) / 100000) ^ 2 := by
      have hp := div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d4] : Real.pi ≤ (31416 / 10000 : ℝ)) hDR.le
      have he : (Real.exp (-u))⁻¹ ^ 2 ≤ ((((expNegU5 uhiN).1 : ℝ) / 100000) ^ 2)⁻¹ := by
        rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos heR_pos) (pow_le_pow_left₀ heR_pos.le heu_R 2)
      calc _ ≤ (31416 / 10000 : ℝ) / (D : ℝ) * ((((expNegU5 uhiN).1 : ℝ) / 100000) ^ 2)⁻¹ := mul_le_mul hp he (by positivity) (by positivity)
        _ = _ := by ring
    have hcast : (((cdivZ (31416 * (100000 ^ 3 : ℤ) / 10000) (D * (expNegU5 uhiN).1 * (expNegU5 uhiN).1 : ℕ)).toNat : ℕ) : ℝ) =
        ((cdivZ (31416 * (100000 ^ 3 : ℤ) / 10000) (D * (expNegU5 uhiN).1 * (expNegU5 uhiN).1 : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    calc _ ≤ (31416 / 10000 : ℝ) / (D : ℝ) / (((expNegU5 uhiN).1 : ℝ) / 100000) ^ 2 := hpi
      _ = ((31416 * (100000 ^ 3 : ℤ) / 10000 : ℤ) : ℝ) / ((D * (expNegU5 uhiN).1 * (expNegU5 uhiN).1 : ℕ) : ℝ) / 100000 := by
          have : ((31416 * (100000 ^ 3 : ℤ) / 10000 : ℤ) : ℝ) = (31416 / 10000 : ℝ) * 100000 ^ 3 := by norm_num
          rw [this]; push_cast; field_simp [hDR.ne', heR_nz]
      _ ≤ _ := by rw [hcast]; exact div_le_div_of_nonneg_right hc (by norm_num)

private lemma powLoAux5_sound : ∀ (s b k : ℕ) {x : ℝ}, 0 ≤ x → ((b : ℝ) / 100000 ≤ x) → k < 2 ^ s →
    ((powLoAux5 s b k : ℕ) : ℝ) / 100000 ≤ x ^ k
  | 0, b, k, x, _, _, hk => by have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa using hk); subst hk0; simp [powLoAux5]
  | s + 1, b, k, x, hx, hbx, hk => by
    have h2 : k / 2 < 2 ^ s := Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2) |>.mpr (by rw [mul_comm, ← pow_succ']; exact hk)
    have ih := powLoAux5_sound s (loMul5 b b) (k / 2) (sq_nonneg x)
      ((loMul5_le b b).trans (by rw [sq]; exact mul_le_mul hbx hbx (by positivity) hx)) h2
    have hdm : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
    unfold powLoAux5; dsimp only
    by_cases hm : k % 2 = 1
    · simp only [hm, ↓reduceIte]
      have hpow : x ^ k = (x ^ 2) ^ (k / 2) * x := by conv_lhs => rw [← hdm, hm, pow_add, pow_mul, pow_one]
      rw [hpow]; exact (loMul5_le _ _).trans (mul_le_mul ih hbx (by positivity) (pow_nonneg (sq_nonneg x) _))
    · have hm0 : k % 2 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Nat.mod_lt k (by norm_num))) hm)
      simp only [hm, ↓reduceIte]
      have hpow : x ^ k = (x ^ 2) ^ (k / 2) := by conv_lhs => rw [← hdm, hm0, add_zero, pow_mul]
      rw [hpow]; exact ih

private lemma powHiAux5_sound : ∀ (s b k : ℕ) {x : ℝ}, 0 ≤ x → (x ≤ (b : ℝ) / 100000) → k < 2 ^ s →
    x ^ k ≤ ((powHiAux5 s b k : ℕ) : ℝ) / 100000
  | 0, b, k, x, _, _, hk => by have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa using hk); subst hk0; simp [powHiAux5]
  | s + 1, b, k, x, hx, hxb, hk => by
    have h2 : k / 2 < 2 ^ s := Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2) |>.mpr (by rw [mul_comm, ← pow_succ']; exact hk)
    have hsq : x ^ 2 ≤ ((b : ℝ) / 100000) * ((b : ℝ) / 100000) := by
      rw [sq]; exact mul_le_mul hxb hxb hx (by positivity)
    have ih := powHiAux5_sound s (hiMul5 b b) (k / 2) (sq_nonneg x) (hsq.trans (le_hiMul5 b b)) h2
    have hdm : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
    unfold powHiAux5; dsimp only
    by_cases hm : k % 2 = 1
    · simp only [hm, ↓reduceIte]
      have hpow : x ^ k = (x ^ 2) ^ (k / 2) * x := by conv_lhs => rw [← hdm, hm, pow_add, pow_mul, pow_one]
      rw [hpow]; exact (mul_le_mul ih hxb hx (by positivity)).trans (le_hiMul5 _ _)
    · have hm0 : k % 2 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Nat.mod_lt k (by norm_num))) hm)
      simp only [hm, ↓reduceIte]
      have hpow : x ^ k = (x ^ 2) ^ (k / 2) := by conv_lhs => rw [← hdm, hm0, add_zero, pow_mul]
      rw [hpow]; exact ih

private lemma evalEMon5_sound {j : ℕ} (hj : j ≤ 4) {zloN zhiN : ℤ} (h0 : 0 ≤ zloN)
    {z : ℝ} (hz1 : (zloN : ℝ) / 100000 ≤ z) (hz2 : z ≤ (zhiN : ℝ) / 100000) :
    ((evalEMon5 j zloN zhiN).1 : ℝ) / 100000 ≤ polyaEPoly j z ∧ polyaEPoly j z ≤ ((evalEMon5 j zloN zhiN).2 : ℝ) / 100000 := by
  have h0R : (0 : ℝ) ≤ (zloN : ℝ) / 100000 := by positivity
  have hz0 : 0 ≤ z := h0R.trans hz1
  rcases j with _ | _ | _ | _ | j'
  · rw [Nat.cast_zero, show evalEMon5 0 zloN zhiN = (100000, 100000) from rfl, show polyaEPoly 0 z = 1 from rfl]; norm_num
  · rw [show (0 + 1 : ℕ) = 1 from rfl, Nat.cast_one, show evalEMon5 1 zloN zhiN = (2 * zloN, 2 * zhiN) from rfl, show polyaEPoly 1 z = 2 * z from rfl]
    push_cast; constructor <;> linarith
  · rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, Nat.cast_ofNat,
        show evalEMon5 2 zloN zhiN = ((4 * zloN * zloN - 400000 * zhiN) / 100000, cdivZ (4 * zhiN * zhiN - 400000 * zloN) 100000) from rfl,
        show polyaEPoly 2 z = 4 * z ^ 2 - 4 * z from rfl]
    have hl := div_le_div_of_nonneg_right (fdivZ_le_div (a := 4 * zloN * zloN - 400000 * zhiN) (by norm_num : (0 : ℤ) < 100000)) (by norm_num : (0 : ℝ) ≤ 100000)
    have hr := div_le_div_of_nonneg_right (div_le_cdivZ (a := 4 * zhiN * zhiN - 400000 * zloN) (by norm_num : (0 : ℤ) < 100000)) (by norm_num : (0 : ℝ) ≤ 100000)
    push_cast at hl hr
    have hs1 := pow_le_pow_left₀ h0R hz1 2; have hs2 := pow_le_pow_left₀ hz0 hz2 2
    have hL : ((4 * (zloN : ℝ) * zloN - 400000 * zhiN) / 100000) / 100000 ≤ 4 * z ^ 2 - 4 * z := by nlinarith
    have hR : 4 * z ^ 2 - 4 * z ≤ ((4 * (zhiN : ℝ) * zhiN - 400000 * zloN) / 100000) / 100000 := by nlinarith
    exact ⟨le_trans (by linarith [hl]) hL, le_trans hR (by linarith [hr])⟩
  · rw [show (0 + 1 + 1 + 1 : ℕ) = 3 from rfl, Nat.cast_ofNat,
        show evalEMon5 3 zloN zhiN = ((8 * zloN^3 + 80000000000 * zloN - 2400000 * zhiN^2) / 10000000000,
          cdivZ (8 * zhiN^3 + 80000000000 * zhiN - 2400000 * zloN^2) 10000000000) from rfl,
        show polyaEPoly 3 z = 8 * z ^ 3 - 24 * z ^ 2 + 8 * z from rfl]
    have hl := div_le_div_of_nonneg_right (fdivZ_le_div (a := 8 * zloN^3 + 80000000000 * zloN - 2400000 * zhiN^2) (by norm_num : (0 : ℤ) < 10000000000)) (by norm_num : (0 : ℝ) ≤ 100000)
    have hr := div_le_div_of_nonneg_right (div_le_cdivZ (a := 8 * zhiN^3 + 80000000000 * zhiN - 2400000 * zloN^2) (by norm_num : (0 : ℤ) < 10000000000)) (by norm_num : (0 : ℝ) ≤ 100000)
    push_cast at hl hr
    have hc1 := pow_le_pow_left₀ h0R hz1 3; have hc2 := pow_le_pow_left₀ hz0 hz2 3
    have hs1 := pow_le_pow_left₀ h0R hz1 2; have hs2 := pow_le_pow_left₀ hz0 hz2 2
    have hL : ((8 * (zloN : ℝ)^3 + 80000000000 * zloN - 2400000 * zhiN^2) / 10000000000) / 100000 ≤ 8 * z ^ 3 - 24 * z ^ 2 + 8 * z := by nlinarith
    have hR : 8 * z ^ 3 - 24 * z ^ 2 + 8 * z ≤ ((8 * (zhiN : ℝ)^3 + 80000000000 * zhiN - 2400000 * zloN^2) / 10000000000) / 100000 := by nlinarith
    exact ⟨le_trans (by linarith [hl]) hL, le_trans hR (by linarith [hr])⟩
  · have hj0 : j' = 0 := Nat.lt_one_iff.mp (by linarith); subst hj0
    rw [show (0 + 1 + 1 + 1 + 1 : ℕ) = 4 from rfl, Nat.cast_ofNat,
        show evalEMon5 4 zloN zhiN = ((16 * zloN^4 + 1120000000000 * zloN^2 - 9600000 * zhiN^3 - 16000000000000000 * zhiN) / 1000000000000000,
          cdivZ (16 * zhiN^4 + 1120000000000 * zhiN^2 - 9600000 * zloN^3 - 16000000000000000 * zloN) 1000000000000000) from rfl,
        show polyaEPoly 4 z = 16 * z ^ 4 - 96 * z ^ 3 + 112 * z ^ 2 - 16 * z from rfl]
    have hl := div_le_div_of_nonneg_right (fdivZ_le_div (a := 16 * zloN^4 + 1120000000000 * zloN^2 - 9600000 * zhiN^3 - 16000000000000000 * zhiN) (by norm_num : (0 : ℤ) < 1000000000000000)) (by norm_num : (0 : ℝ) ≤ 100000)
    have hr := div_le_div_of_nonneg_right (div_le_cdivZ (a := 16 * zhiN^4 + 1120000000000 * zhiN^2 - 9600000 * zloN^3 - 16000000000000000 * zloN) (by norm_num : (0 : ℤ) < 1000000000000000)) (by norm_num : (0 : ℝ) ≤ 100000)
    push_cast at hl hr
    have h41 := pow_le_pow_left₀ h0R hz1 4; have h42 := pow_le_pow_left₀ hz0 hz2 4; have h31 := pow_le_pow_left₀ h0R hz1 3
    have h32 := pow_le_pow_left₀ hz0 hz2 3; have h21 := pow_le_pow_left₀ h0R hz1 2; have h22 := pow_le_pow_left₀ hz0 hz2 2
    have hL : ((16 * (zloN : ℝ)^4 + 1120000000000 * zloN^2 - 9600000 * zhiN^3 - 16000000000000000 * zhiN) / 1000000000000000) / 100000 ≤ 16 * z ^ 4 - 96 * z ^ 3 + 112 * z ^ 2 - 16 * z := by nlinarith
    have hR : 16 * z ^ 4 - 96 * z ^ 3 + 112 * z ^ 2 - 16 * z ≤ ((16 * (zhiN : ℝ)^4 + 1120000000000 * zhiN^2 - 9600000 * zloN^3 - 16000000000000000 * zloN) / 1000000000000000) / 100000 := by nlinarith
    exact ⟨le_trans (by linarith [hl]) hL, le_trans hR (by linarith [hr])⟩

private lemma gBoxDirect5_sound {j a xloN xhiN : ℕ} (hj : j ≤ 4) (ha : a < 2048) (hxhi : xhiN ≤ 400000)
    {x : ℝ} (hx1 : (xloN : ℝ) / 100000 ≤ x) (hx2 : x ≤ (xhiN : ℝ) / 100000) :
    ((gBoxDirect5 j a xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN)).1 : ℝ) / 100000 ≤ gPolya j ((a : ℝ) * x) ∧
    gPolya j ((a : ℝ) * x) ≤ ((gBoxDirect5 j a xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN)).2 : ℝ) / 100000 := by
  have hxlo : xloN ≤ 400000 := (by exact_mod_cast (by linarith : (xloN : ℝ) ≤ xhiN) : xloN ≤ xhiN).trans hxhi
  have eL := expNeg400k5_sound hxlo; have eR := expNeg400k5_sound hxhi
  have h211 : a < 2 ^ 11 := by linarith
  have hax1 : (((a * xloN : ℕ) : ℤ) : ℝ) / 100000 ≤ (a : ℝ) * x := by
    have := mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg a); push_cast; linarith
  have hax2 : (a : ℝ) * x ≤ (((a * xhiN : ℕ) : ℤ) : ℝ) / 100000 := by
    have := mul_le_mul_of_nonneg_left hx2 (Nat.cast_nonneg a); push_cast; linarith
  have hep := evalEMon5_sound (z := (a : ℝ) * x) hj (Int.natCast_nonneg (a * xloN)) hax1 hax2
  unfold gBoxDirect5 gPolya; dsimp only
  by_cases hle : a * xhiN ≤ 400000
  · simp only [hle, ↓reduceIte]
    have eaR := expNeg400k5_sound hle
    have eaL := expNeg400k5_sound ((Nat.mul_le_mul_left a (by exact_mod_cast (by linarith : (xloN : ℝ) ≤ xhiN))).trans hle)
    have hea1 : (((expNeg400k5 (a * xhiN)).1 : ℤ) : ℝ) / 100000 ≤ Real.exp (-((a : ℝ) * x)) := by
      rw [Int.cast_natCast]; exact eaR.1.trans (Real.exp_le_exp.mpr (by push_cast; nlinarith))
    have hea2 : Real.exp (-((a : ℝ) * x)) ≤ (((expNeg400k5 (a * xloN)).2 : ℤ) : ℝ) / 100000 := by
      rw [Int.cast_natCast]; exact (Real.exp_le_exp.mpr (by push_cast; nlinarith)).trans eaL.2
    exact mulIv5_sound hep.1 hep.2 hea1 hea2
  · simp only [hle, ↓reduceIte]
    have hpow : Real.exp (-((a : ℝ) * x)) = (Real.exp (-x)) ^ a := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have hea1 : ((powLoAux5 11 (expNeg400k5 xhiN).1 a : ℤ) : ℝ) / 100000 ≤ Real.exp (-((a : ℝ) * x)) := by
      rw [Int.cast_natCast, hpow]; exact powLoAux5_sound 11 (expNeg400k5 xhiN).1 a (Real.exp_pos _).le (eR.1.trans (Real.exp_le_exp.mpr (by linarith))) h211
    have hea2 : Real.exp (-((a : ℝ) * x)) ≤ ((powHiAux5 11 (expNeg400k5 xloN).2 a : ℤ) : ℝ) / 100000 := by
      rw [Int.cast_natCast, hpow]; exact powHiAux5_sound 11 (expNeg400k5 xloN).2 a (Real.exp_pos _).le ((Real.exp_le_exp.mpr (by linarith)).trans eL.2) h211
    exact mulIv5_sound hep.1 hep.2 hea1 hea2

private lemma sumPrefixDirect5_sound {D : ℕ} {χZ : ℤ → ℤ} {ε : CharParity} {isOdd : Bool}
    (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    {j xloN xhiN : ℕ} (hj : j ≤ 4) (hxhi : xhiN ≤ 400000)
    {u : ℝ} (hx1 : (xloN : ℝ) / 100000 ≤ charXVar D u) (hx2 : charXVar D u ≤ (xhiN : ℝ) / 100000) :
    ∀ (vals : List ℤ) (k : ℕ), (k + vals.length + 2) ^ 2 - 1 < 2048 →
      (∀ i, i < vals.length → χZ ((k + i + 2 : ℕ) : ℤ) = vals.getD i 0) →
      ((sumPrefixDirect5 isOdd j xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals k).1 : ℝ) / 100000 ≤
        (∑ i ∈ Finset.range vals.length, charRTerm D χZ ε j (k + i) u) ∧
      (∑ i ∈ Finset.range vals.length, charRTerm D χZ ε j (k + i) u) ≤
        ((sumPrefixDirect5 isOdd j xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals k).2 : ℝ) / 100000
  | [], _, _, _ => by simp [sumPrefixDirect5]
  | c :: cs, k, hka, hvals => by
    unfold sumPrefixDirect5; dsimp only
    have hih := sumPrefixDirect5_sound hodd hj hxhi hx1 hx2 cs (k + 1) (by simpa [add_assoc, add_comm, add_left_comm] using hka)
      (fun i hi => by simpa [add_assoc, add_comm, add_left_comm] using hvals (i + 1) (Nat.succ_lt_succ hi))
    have hsplit : (∑ i ∈ Finset.range (c :: cs).length, charRTerm D χZ ε j (k + i) u) =
        charRTerm D χZ ε j k u + ∑ i ∈ Finset.range cs.length, charRTerm D χZ ε j (k + 1 + i) u := by
      rw [List.length_cons, Finset.sum_range_succ', Nat.add_zero, add_comm (charRTerm D χZ ε j k u)]
      congr 1; exact Finset.sum_congr rfl fun i _ => by congr 1; ring
    have hc0 : χZ ((k + 2 : ℕ) : ℤ) = c := by simpa using hvals 0 (Nat.succ_pos _)
    by_cases hc : c = 0
    · have hcB : (c == 0) = true := beq_iff_eq.mpr hc
      rw [hcB]; have ht0 : charRTerm D χZ ε j k u = 0 := by unfold charRTerm; rw [hc0, hc]; simp
      rw [hsplit, ht0, zero_add]; exact hih
    · have hcB : (c == 0) = false := beq_false_of_ne hc
      rw [hcB]
      have ha2048 : (k + 2) ^ 2 - 1 < 2048 := lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.pow_le_pow_left (by linarith) 2) 1) hka
      have hgb := gBoxDirect5_sound hj ha2048 hxhi hx1 hx2
      have hw_eq : charWeight ε (k + 2) = ((if isOdd then ((k + 2 : ℕ) : ℤ) else 1 : ℤ) : ℝ) := by
        rcases hodd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [charWeight]
      have hsgn_eq : (c : ℝ) * (-1 : ℝ) ^ j = ((if j % 2 == 1 then -c else c : ℤ) : ℝ) := by
        have hdm := Nat.div_add_mod j 2; have hlt := Nat.mod_lt j (by norm_num : 0 < 2)
        rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
        · have hm0 : j % 2 = 0 := Nat.lt_one_iff.mp h0
          rw [hm0]; simp only [Nat.zero_ne_one, beq_iff_eq, ↓reduceIte]
          rw [show j = 2 * (j / 2) by linarith, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]
        · rw [h1]; simp only [beq_self_eq_true, ↓reduceIte, Int.cast_neg]
          rw [show j = 2 * (j / 2) + 1 by linarith, pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]; ring
      have ha_eq : charAShift k = (((k + 2) ^ 2 - 1 : ℕ) : ℝ) := by
        unfold charAShift; rw [Nat.cast_sub (Nat.one_le_pow 2 _ (Nat.succ_pos _))]; push_cast; ring
      set w : ℤ := if isOdd then (k + 2 : ℕ) else 1; set sgn : ℤ := if j % 2 == 1 then -c else c
      have hterm : charRTerm D χZ ε j k u = (sgn : ℝ) * (w : ℝ) * gPolya j ((((k + 2) ^ 2 - 1 : ℕ) : ℝ) * charXVar D u) := by
        unfold charRTerm gPolya; rw [hc0, hw_eq, ← ha_eq]
        linear_combination (w : ℝ) * polyaEPoly j (charAShift k * charXVar D u) * Real.exp (-(charAShift k * charXVar D u)) * hsgn_eq
      have hw_nn : (0 : ℝ) ≤ (w : ℝ) := by dsimp only [w]; split_ifs <;> positivity
      by_cases hs : 0 ≤ sgn
      · simp only [hs, ↓reduceIte]; have hsnn : (0 : ℝ) ≤ (sgn : ℝ) * (w : ℝ) := mul_nonneg (by exact_mod_cast hs) hw_nn
        rw [hsplit, hterm]; push_cast; constructor <;> nlinarith [hih.1, hih.2, hgb.1, hgb.2]
      · simp only [hs, ↓reduceIte]; have hsnp : (sgn : ℝ) * (w : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (le_of_not_ge hs)) hw_nn
        rw [hsplit, hterm]; push_cast; constructor <;> nlinarith [hih.1, hih.2, hgb.1, hgb.2]

theorem div_ub_iv {num d : ℝ} {nh dl dh : ℤ} (hdl : 0 < dl) (hdh : 0 < dh)
    (hnum : num ≤ (nh : ℝ) / 100000) (hd1 : (dl : ℝ) / 100000 ≤ d) (hd2 : d ≤ (dh : ℝ) / 100000) :
    num / d ≤ ((if intLeB 0 nh then cdivZ (nh * 100000) dl else cdivZ (nh * 100000) dh : ℤ) : ℝ) / 100000 := by
  have hdlR : (0 : ℝ) < (dl : ℝ) := Int.cast_pos.mpr hdl
  have hdhR : (0 : ℝ) < (dh : ℝ) := Int.cast_pos.mpr hdh
  have hd_pos : 0 < d := lt_of_lt_of_le (div_pos hdlR (by norm_num)) hd1
  by_cases hs : intLeB 0 nh = true
  · simp only [hs, ↓reduceIte]; have hnh : 0 ≤ (nh : ℝ) / 100000 := div_nonneg (by exact_mod_cast intLeB_spec hs) (by norm_num)
    have h1 := (div_le_div_of_nonneg_right hnum hd_pos.le).trans (div_le_div_of_nonneg_left hnh (div_pos hdlR (by norm_num)) hd1)
    have heq : ((nh : ℝ) / 100000) / ((dl : ℝ) / 100000) = ((nh * 100000 : ℤ) : ℝ) / (dl : ℝ) / 100000 := by push_cast; field_simp [hdlR.ne']
    have h2 := div_le_div_of_nonneg_right (div_le_cdivZ (a := nh * 100000) hdl) (by norm_num : (0 : ℝ) ≤ 100000)
    linarith [h1, h2, heq]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have hnh_lt : nh < 0 := by by_contra hge; exact hs (by unfold intLeB; rw [sub_zero, Int.toNat_of_nonneg (le_of_not_gt hge)]; simp)
    have hneg_nh : 0 ≤ -(nh : ℝ) / 100000 := div_nonneg (neg_nonneg.mpr (Int.cast_nonpos.mpr hnh_lt.le)) (by norm_num)
    have hneg := div_le_div_of_nonneg_left hneg_nh hd_pos hd2
    have h1 : ((nh : ℝ) / 100000) / d ≤ ((nh : ℝ) / 100000) / ((dh : ℝ) / 100000) := by
      rw [show ((nh : ℝ) / 100000) / d = -((-(nh : ℝ) / 100000) / d) by ring,
          show ((nh : ℝ) / 100000) / ((dh : ℝ) / 100000) = -((-(nh : ℝ) / 100000) / ((dh : ℝ) / 100000)) by ring]
      exact neg_le_neg hneg
    have heq : ((nh : ℝ) / 100000) / ((dh : ℝ) / 100000) = ((nh * 100000 : ℤ) : ℝ) / (dh : ℝ) / 100000 := by push_cast; field_simp [hdhR.ne']
    have h2 := div_le_div_of_nonneg_right (div_le_cdivZ (a := nh * 100000) hdh) (by norm_num : (0 : ℝ) ≤ 100000)
    have h3 := div_le_div_of_nonneg_right hnum hd_pos.le
    linarith [h1, h2, h3, heq]

theorem div_lb_iv {num d : ℝ} {nl dl dh : ℤ} (hdl : 0 < dl) (hdh : 0 < dh)
    (hnum : (nl : ℝ) / 100000 ≤ num) (hd1 : (dl : ℝ) / 100000 ≤ d) (hd2 : d ≤ (dh : ℝ) / 100000) :
    ((if intLeB 0 nl then (nl * 100000) / dh else (nl * 100000) / dl : ℤ) : ℝ) / 100000 ≤ num / d := by
  have hdlR : (0 : ℝ) < (dl : ℝ) := Int.cast_pos.mpr hdl
  have hdhR : (0 : ℝ) < (dh : ℝ) := Int.cast_pos.mpr hdh
  have hd_pos : 0 < d := lt_of_lt_of_le (div_pos hdlR (by norm_num)) hd1
  by_cases hs : intLeB 0 nl = true
  · simp only [hs, ↓reduceIte]; have hnl : 0 ≤ (nl : ℝ) / 100000 := div_nonneg (by exact_mod_cast intLeB_spec hs) (by norm_num)
    have hf := div_le_div_of_nonneg_right (fdivZ_le_div (a := nl * 100000) hdh) (by norm_num : (0 : ℝ) ≤ 100000)
    have heq : ((nl * 100000 : ℤ) : ℝ) / (dh : ℝ) / 100000 = ((nl : ℝ) / 100000) / ((dh : ℝ) / 100000) := by push_cast; field_simp [hdhR.ne']
    have hl1 := div_le_div_of_nonneg_left hnl hd_pos hd2
    have hl2 := div_le_div_of_nonneg_right hnum hd_pos.le
    linarith [hf, heq, hl1, hl2]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have hnl_lt : nl < 0 := by by_contra hge; exact hs (by unfold intLeB; rw [sub_zero, Int.toNat_of_nonneg (le_of_not_gt hge)]; simp)
    have hf := div_le_div_of_nonneg_right (fdivZ_le_div (a := nl * 100000) hdl) (by norm_num : (0 : ℝ) ≤ 100000)
    have heq : ((nl * 100000 : ℤ) : ℝ) / (dl : ℝ) / 100000 = ((nl : ℝ) / 100000) / ((dl : ℝ) / 100000) := by push_cast; field_simp [hdlR.ne']
    have hneg_nl : 0 ≤ -(nl : ℝ) / 100000 := div_nonneg (neg_nonneg.mpr (Int.cast_nonpos.mpr hnl_lt.le)) (by norm_num)
    have hneg := div_le_div_of_nonneg_left hneg_nl (div_pos hdlR (by norm_num)) hd1
    have h1 : ((nl : ℝ) / 100000) / ((dl : ℝ) / 100000) ≤ ((nl : ℝ) / 100000) / d := by
      rw [show ((nl : ℝ) / 100000) / ((dl : ℝ) / 100000) = -((-(nl : ℝ) / 100000) / ((dl : ℝ) / 100000)) by ring,
          show ((nl : ℝ) / 100000) / d = -((-(nl : ℝ) / 100000) / d) by ring]
      exact neg_le_neg hneg
    have hl2 := div_le_div_of_nonneg_right hnum hd_pos.le
    linarith [hf, heq, h1, hl2]

private lemma mul_pos_iv {d1 d2 : ℝ} {l1 h1 l2 h2 : ℤ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (h1a : (l1 : ℝ) / 100000 ≤ d1) (h1b : d1 ≤ (h1 : ℝ) / 100000)
    (h2a : (l2 : ℝ) / 100000 ≤ d2) (h2b : d2 ≤ (h2 : ℝ) / 100000) (hll : 0 < (l1 * l2) / 100000) :
    0 < (l1 * l2) / 100000 ∧ 0 < cdivZ (h1 * h2) 100000 ∧
    (((l1 * l2) / 100000 : ℤ) : ℝ) / 100000 ≤ d1 * d2 ∧ d1 * d2 ≤ ((cdivZ (h1 * h2) 100000 : ℤ) : ℝ) / 100000 := by
  have hd1 : 0 < d1 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hl1) (by norm_num)) h1a
  have hd2 : 0 < d2 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hl2) (by norm_num)) h2a
  have hc := div_le_cdivZ (a := h1 * h2) (by norm_num : (0 : ℤ) < 100000)
  have hf := fdivZ_le_div (a := l1 * l2) (by norm_num : (0 : ℤ) < 100000)
  have h1pos : (0 : ℝ) < h1 := by linarith [h1a, h1b, hd1]
  have h2pos : (0 : ℝ) < h2 := by linarith [h2a, h2b, hd2]
  have hhh : 0 < (cdivZ (h1 * h2) 100000 : ℝ) := lt_of_lt_of_le (div_pos (mul_pos h1pos h2pos) (by norm_num : (0 : ℝ) < 100000)) (by push_cast at hc; exact hc)
  have hm1 : ((l1 : ℝ) / 100000) * ((l2 : ℝ) / 100000) ≤ d1 * d2 :=
    mul_le_mul h1a h2a (div_nonneg (by exact_mod_cast hl2.le) (by norm_num)) hd1.le
  have hm2 : d1 * d2 ≤ ((h1 : ℝ) / 100000) * ((h2 : ℝ) / 100000) :=
    mul_le_mul h1b h2b hd2.le (le_trans hd1.le h1b)
  have hf' : (((l1 * l2) / 100000 : ℤ) : ℝ) / 100000 ≤ ((l1 : ℝ) / 100000) * ((l2 : ℝ) / 100000) := by
    have hf0 := div_le_div_of_nonneg_right hf (by norm_num : (0 : ℝ) ≤ 100000)
    push_cast at hf0; exact hf0.trans (le_of_eq (by ring))
  have hc' : ((h1 : ℝ) / 100000) * ((h2 : ℝ) / 100000) ≤ ((cdivZ (h1 * h2) 100000 : ℤ) : ℝ) / 100000 := by
    have hc0 := div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 100000)
    push_cast at hc0; exact (le_of_eq (by ring)).trans hc0
  have hposZ : 0 < cdivZ (h1 * h2) 100000 := by exact_mod_cast hhh
  exact ⟨hll, hposZ, hf'.trans hm1, hm2.trans hc'⟩

theorem denom_chain {R0 : ℝ} {r0 : ℤ × ℤ} (hd1l : 10000 ≤ 100000 + r0.1)
    (h01 : (r0.1 : ℝ) / 100000 ≤ R0) (h02 : R0 ≤ (r0.2 : ℝ) / 100000) :
    let d1l := 100000 + r0.1; let d1h := 100000 + r0.2
    let d2l := (d1l * d1l) / 100000; let d2h := cdivZ (d1h * d1h) 100000
    let d3l := (d2l * d1l) / 100000; let d3h := cdivZ (d2h * d1h) 100000
    let d4l := (d3l * d1l) / 100000; let d4h := cdivZ (d3h * d1h) 100000
    0 < 1 + R0 ∧ (0 < d1l ∧ 0 < d1h ∧ (d1l : ℝ) / 100000 ≤ 1 + R0 ∧ 1 + R0 ≤ (d1h : ℝ) / 100000) ∧
    (0 < d2l ∧ 0 < d2h ∧ (d2l : ℝ) / 100000 ≤ (1 + R0)^2 ∧ (1 + R0)^2 ≤ (d2h : ℝ) / 100000) ∧
    (0 < d3l ∧ 0 < d3h ∧ (d3l : ℝ) / 100000 ≤ (1 + R0)^3 ∧ (1 + R0)^3 ≤ (d3h : ℝ) / 100000) ∧
    (0 < d4l ∧ 0 < d4h ∧ (d4l : ℝ) / 100000 ≤ (1 + R0)^4 ∧ (1 + R0)^4 ≤ (d4h : ℝ) / 100000) := by
  intro d1l d1h d2l d2h d3l d3h d4l d4h
  have hd1l_pos : 0 < d1l := by linarith
  have h11 : (d1l : ℝ) / 100000 ≤ 1 + R0 := by dsimp only [d1l]; push_cast; linarith
  have h12 : 1 + R0 ≤ (d1h : ℝ) / 100000 := by dsimp only [d1h]; push_cast; linarith
  have h1R : 0 < 1 + R0 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hd1l_pos) (by norm_num)) h11
  have hd1h_pos : 0 < d1h := Int.cast_pos.mp (by linarith [h1R, h12] : (0 : ℝ) < d1h)
  have ediv_ge : ∀ x y : ℤ, 100 ≤ x → 10000 ≤ y → 0 < (x * y) / 100000 := fun x y hx hy => by
    have hm := Int.emod_add_mul_ediv (x * y) 100000; have hl := Int.emod_lt_of_pos (x * y) (by norm_num : (0 : ℤ) < 100000)
    nlinarith [mul_comm (100000 : ℤ) ((x * y) / 100000)]
  have hd2 := mul_pos_iv hd1l_pos hd1l_pos h11 h12 h11 h12 (ediv_ge d1l d1l (by linarith) hd1l)
  have hd2_1000 : 1000 ≤ d2l := by
    have hm := Int.emod_add_mul_ediv (d1l * d1l) 100000; have hl := Int.emod_lt_of_pos (d1l * d1l) (by norm_num : (0 : ℤ) < 100000)
    nlinarith [mul_comm (100000 : ℤ) ((d1l * d1l) / 100000)]
  have h2lo : (d2l : ℝ) / 100000 ≤ (1 + R0)^2 := by rw [sq]; exact hd2.2.2.1
  have h2hi : (1 + R0)^2 ≤ (d2h : ℝ) / 100000 := by rw [sq]; exact hd2.2.2.2
  have hd3 := mul_pos_iv hd2.1 hd1l_pos h2lo h2hi h11 h12 (ediv_ge d2l d1l (by linarith) hd1l)
  have h3lo : (d3l : ℝ) / 100000 ≤ (1 + R0)^3 := by rw [show (1+R0)^3 = (1+R0)^2 * (1+R0) by ring]; exact hd3.2.2.1
  have h3hi : (1 + R0)^3 ≤ (d3h : ℝ) / 100000 := by rw [show (1+R0)^3 = (1+R0)^2 * (1+R0) by ring]; exact hd3.2.2.2
  have hd4_pos : 0 < d4l := by
    have hd3_100 : 100 ≤ d3l := by
      dsimp only [d3l]
      have hm := Int.emod_add_mul_ediv (d2l * d1l) 100000; have hl := Int.emod_lt_of_pos (d2l * d1l) (by norm_num : (0 : ℤ) < 100000)
      nlinarith [mul_comm (100000 : ℤ) ((d2l * d1l) / 100000)]
    exact ediv_ge d3l d1l hd3_100 hd1l
  have hd4 := mul_pos_iv hd3.1 hd1l_pos h3lo h3hi h11 h12 hd4_pos
  have h4lo : (d4l : ℝ) / 100000 ≤ (1 + R0)^4 := by rw [show (1+R0)^4 = (1+R0)^3 * (1+R0) by ring]; exact hd4.2.2.1
  have h4hi : (1 + R0)^4 ≤ (d4h : ℝ) / 100000 := by rw [show (1+R0)^4 = (1+R0)^3 * (1+R0) by ring]; exact hd4.2.2.2
  exact ⟨h1R, ⟨hd1l_pos, hd1h_pos, h11, h12⟩, ⟨hd2.1, hd2.2.1, h2lo, h2hi⟩, ⟨hd3.1, hd3.2.1, h3lo, h3hi⟩, ⟨hd4.1, hd4.2.1, h4lo, h4hi⟩⟩

theorem sq_iv_lo_hi {a b : ℤ} {v : ℝ} (hv1 : (a : ℝ) / 100000 ≤ v) (hv2 : v ≤ (b : ℝ) / 100000) :
    ((if intLeB a 0 && intLeB 0 b then 0 else intMin (a * a) (b * b) / 100000 : ℤ) : ℝ) / 100000 ≤ v ^ 2 ∧
    v ^ 2 ≤ (cdivZ (intMax (a * a) (b * b)) 100000 : ℝ) / 100000 := by
  refine ⟨?_, ?_⟩
  · split_ifs with hz
    · simp; exact sq_nonneg v
    · have hcase : 0 ≤ (a : ℝ) / 100000 ∨ (b : ℝ) / 100000 ≤ 0 := by
        by_contra hboth
        have hlt1 : (a : ℝ) / 100000 < 0 := lt_of_not_ge (fun h => hboth (Or.inl h))
        have hlt2 : 0 < (b : ℝ) / 100000 := lt_of_not_ge (fun h => hboth (Or.inr h))
        have ha0 : a ≤ 0 := by exact_mod_cast (by linarith : (a : ℝ) ≤ 0)
        have hb0 : 0 ≤ b := by exact_mod_cast (by linarith : (0 : ℝ) ≤ b)
        exact hz (by simp [intLeB]; exact ⟨ha0, hb0⟩)
      have hmn := intMin_le (a * a) (b * b); have hf := fdivZ_le_div (a := intMin (a * a) (b * b)) (by norm_num : (0 : ℤ) < 100000)
      rcases hcase with ha0 | hb0
      · have : ((a : ℝ) / 100000)^2 ≤ v^2 := by nlinarith
        have h1 : ((intMin (a*a) (b*b) : ℤ) : ℝ) ≤ (a : ℝ) * a := by exact_mod_cast hmn.1
        push_cast at hf; linarith
      · have : ((b : ℝ) / 100000)^2 ≤ v^2 := by nlinarith
        have h1 : ((intMin (a*a) (b*b) : ℤ) : ℝ) ≤ (b : ℝ) * b := by exact_mod_cast hmn.2
        push_cast at hf; linarith
  · have hmx := le_intMax (a * a) (b * b); have hc := div_le_cdivZ (a := intMax (a * a) (b * b)) (by norm_num : (0 : ℤ) < 100000)
    push_cast at hc
    rcases le_or_gt 0 v with hv0 | hv0
    · have : v^2 ≤ ((b : ℝ)/100000)^2 := by nlinarith
      have h1 : (b : ℝ)*b ≤ ((intMax (a*a) (b*b) : ℤ) : ℝ) := by exact_mod_cast hmx.2
      linarith
    · have : v^2 ≤ ((a : ℝ)/100000)^2 := by nlinarith
      have h1 : (a : ℝ)*a ≤ ((intMax (a*a) (b*b) : ℤ) : ℝ) := by exact_mod_cast hmx.1
      linarith

theorem cube_iv_bounds {a b : ℤ} {v : ℝ} (hv1 : (a : ℝ) / 100000 ≤ v) (hv2 : v ≤ (b : ℝ) / 100000) :
    ((intMin (a ^ 3) (b ^ 3) / (100000 * 100000) : ℤ) : ℝ) / 100000 ≤ v ^ 3 ∧
    v ^ 3 ≤ (cdivZ (intMax (a ^ 3) (b ^ 3)) (100000 * 100000) : ℝ) / 100000 := by
  have hc1 : ((a : ℝ) / 100000) ^ 3 ≤ v ^ 3 := (Odd.pow_le_pow ⟨1, rfl⟩).mpr hv1
  have hc2 : v ^ 3 ≤ ((b : ℝ) / 100000) ^ 3 := (Odd.pow_le_pow ⟨1, rfl⟩).mpr hv2
  have hmn := intMin_le (a ^ 3) (b ^ 3); have hmx := le_intMax (a ^ 3) (b ^ 3)
  have hf := fdivZ_le_div (a := intMin (a ^ 3) (b ^ 3)) (by norm_num : (0 : ℤ) < 100000 * 100000)
  have hc := div_le_cdivZ (a := intMax (a ^ 3) (b ^ 3)) (by norm_num : (0 : ℤ) < 100000 * 100000)
  have h1 : ((intMin (a ^ 3) (b ^ 3) : ℤ) : ℝ) ≤ (a : ℝ) ^ 3 := by exact_mod_cast hmn.1
  have h2 : (b : ℝ) ^ 3 ≤ ((intMax (a ^ 3) (b ^ 3) : ℤ) : ℝ) := by exact_mod_cast hmx.2
  push_cast at hf hc
  have hf' : ((intMin (a ^ 3) (b ^ 3) / (100000 * 100000) : ℤ) : ℝ) / 100000 ≤ ((a : ℝ) / 100000) ^ 3 :=
    (div_le_div_of_nonneg_right hf (by norm_num : (0 : ℝ) ≤ 100000)).trans (by linarith)
  have hc' : ((b : ℝ) / 100000) ^ 3 ≤ (cdivZ (intMax (a ^ 3) (b ^ 3)) (100000 * 100000) : ℝ) / 100000 :=
    (by linarith : ((b : ℝ) / 100000) ^ 3 ≤ _).trans (div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 100000))
  exact ⟨hf'.trans hc1, hc2.trans hc'⟩

private lemma checkL4Damped5_sound {x R0 R1 R2 R3 R4 β : ℝ} {xloN bn bd : ℕ} {r0 r1 r2 r3 r4 : ℤ × ℤ}
    (hbd : 0 < bd) (hchk : checkL4Damped5 xloN bn bd r0 r1 r2 r3 r4 = true) (hx : (xloN : ℝ) / 100000 ≤ x)
    (h0 : (r0.1 : ℝ) / 100000 ≤ R0 ∧ R0 ≤ (r0.2 : ℝ) / 100000) (h1 : (r1.1 : ℝ) / 100000 ≤ R1 ∧ R1 ≤ (r1.2 : ℝ) / 100000)
    (h2 : (r2.1 : ℝ) / 100000 ≤ R2 ∧ R2 ≤ (r2.2 : ℝ) / 100000) (h3 : (r3.1 : ℝ) / 100000 ≤ R3 ∧ R3 ≤ (r3.2 : ℝ) / 100000)
    (h4 : (r4.1 : ℝ) / 100000 ≤ R4 ∧ R4 ≤ (r4.2 : ℝ) / 100000) (hβ : ((bn : ℝ) / (bd : ℝ)) ≤ β) :
    0 < 1 + R0 ∧ -16 * x + (R4 / (1 + R0) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R0) ^ 2 +
      12 * R2 * R1 ^ 2 / (1 + R0) ^ 3 - 6 * R1 ^ 4 / (1 + R0) ^ 4) ≤ 16 * β := by
  unfold checkL4Damped5 at hchk; dsimp only at hchk
  by_cases hd1l_ok : intLeB 10000 (100000 + r0.1) = true
  · simp only [hd1l_ok, ↓reduceIte] at hchk
    obtain ⟨h1R, ⟨hd1l, hd1h, h11, h12⟩, ⟨hd2l, hd2h, h21, h22⟩, ⟨hd3l, hd3h, h31, h32⟩, ⟨hd4l, hd4h, h41, h42⟩⟩ :=
      denom_chain (intLeB_spec hd1l_ok) h0.1 h0.2
    set d1l := (100000 : ℤ) + r0.1; set d1h := (100000 : ℤ) + r0.2
    set d2l := (d1l * d1l) / 100000; set d2h := cdivZ (d1h * d1h) 100000
    set d3l := (d2l * d1l) / 100000; set d3h := cdivZ (d2h * d1h) 100000
    set d4l := (d3l * d1l) / 100000; set d4h := cdivZ (d3h * d1h) 100000
    set p31 := mulIv5 r3.1 r3.2 r1.1 r1.2; set r2sq := mulIv5 r2.1 r2.2 r2.1 r2.2
    set r1sq := mulIv5 r1.1 r1.2 r1.1 r1.2; set p2r1 := mulIv5 r2.1 r2.2 r1sq.1 r1sq.2
    set r1_4 := mulIv5 r1sq.1 r1sq.2 r1sq.1 r1sq.2
    have hp31 := mulIv5_sound h3.1 h3.2 h1.1 h1.2; have hr2 := mulIv5_sound h2.1 h2.2 h2.1 h2.2
    have hr1 := mulIv5_sound h1.1 h1.2 h1.1 h1.2
    have hr1_sq : (r1sq.1 : ℝ) / 100000 ≤ R1 ^ 2 ∧ R1 ^ 2 ≤ (r1sq.2 : ℝ) / 100000 := by rw [sq]; exact hr1
    have hp2r := mulIv5_sound h2.1 h2.2 hr1_sq.1 hr1_sq.2
    have hr14 := mulIv5_sound hr1_sq.1 hr1_sq.2 hr1_sq.1 hr1_sq.2
    have ht1 := div_ub_iv hd1l hd1h h4.2 h11 h12
    have ht2 := div_ub_iv hd2l hd2h (by push_cast; linarith [hp31.1] : -(4 * R3 * R1) ≤ ((-4 * p31.1 : ℤ) : ℝ) / 100000) h21 h22
    have ht3 := div_ub_iv hd2l hd2h (by push_cast; linarith [hr2.1, show R2 * R2 = R2 ^ 2 by ring] : -(3 * R2 ^ 2) ≤ ((-3 * r2sq.1 : ℤ) : ℝ) / 100000) h21 h22
    have ht4 := div_ub_iv hd3l hd3h (by push_cast; linarith [hp2r.2] : 12 * R2 * R1 ^ 2 ≤ ((12 * p2r1.2 : ℤ) : ℝ) / 100000) h31 h32
    have ht5 := div_ub_iv hd4l hd4h (by push_cast; linarith [hr14.1, show R1 ^ 2 * R1 ^ 2 = R1 ^ 4 by ring] : -(6 * R1 ^ 4) ≤ ((-6 * r1_4.1 : ℤ) : ℝ) / 100000) h41 h42
    have hsum := intLeB_spec hchk
    have hf := fdivZ_le_div (a := ((16 * bn * 100000 : ℕ) : ℤ)) (by exact_mod_cast hbd : (0 : ℤ) < (bd : ℤ))
    have hbdR : (0 : ℝ) < (bd : ℝ) := Nat.cast_pos.mpr hbd
    have hf' : (((((16 * bn * 100000 : ℕ) : ℤ) / (bd : ℤ) : ℤ) : ℝ) / 100000) ≤ 16 * ((bn : ℝ) / (bd : ℝ)) := by
      have hf0 := div_le_div_of_nonneg_right hf (by norm_num : (0 : ℝ) ≤ 100000)
      push_cast at hf0; exact hf0.trans (le_of_eq (by field_simp [hbdR.ne']))
    have hR : (((if intLeB 0 r4.2 then cdivZ (r4.2 * 100000) d1l else cdivZ (r4.2 * 100000) d1h) +
        (if intLeB 0 (-4 * p31.1) then cdivZ ((-4 * p31.1) * 100000) d2l else cdivZ ((-4 * p31.1) * 100000) d2h) +
        (if intLeB 0 (-3 * r2sq.1) then cdivZ ((-3 * r2sq.1) * 100000) d2l else cdivZ ((-3 * r2sq.1) * 100000) d2h) +
        (if intLeB 0 (12 * p2r1.2) then cdivZ ((12 * p2r1.2) * 100000) d3l else cdivZ ((12 * p2r1.2) * 100000) d3h) +
        (if intLeB 0 (-6 * r1_4.1) then cdivZ ((-6 * r1_4.1) * 100000) d4l else cdivZ ((-6 * r1_4.1) * 100000) d4h) : ℤ) : ℝ) ≤
        ((16 * (xloN : ℤ) + ((16 * bn * 100000 : ℕ) : ℤ) / (bd : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsum
    have hR' := div_le_div_of_nonneg_right hR (by norm_num : (0 : ℝ) ≤ 100000)
    repeat rw [Int.cast_add] at hR'
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hR'
    simp only [add_div] at hR'
    have hsumR : ((if intLeB 0 r4.2 then cdivZ (r4.2 * 100000) d1l else cdivZ (r4.2 * 100000) d1h : ℤ) : ℝ) / 100000 +
        ((if intLeB 0 (-4 * p31.1) then cdivZ ((-4 * p31.1) * 100000) d2l else cdivZ ((-4 * p31.1) * 100000) d2h : ℤ) : ℝ) / 100000 +
        ((if intLeB 0 (-3 * r2sq.1) then cdivZ ((-3 * r2sq.1) * 100000) d2l else cdivZ ((-3 * r2sq.1) * 100000) d2h : ℤ) : ℝ) / 100000 +
        ((if intLeB 0 (12 * p2r1.2) then cdivZ ((12 * p2r1.2) * 100000) d3l else cdivZ ((12 * p2r1.2) * 100000) d3h : ℤ) : ℝ) / 100000 +
        ((if intLeB 0 (-6 * r1_4.1) then cdivZ ((-6 * r1_4.1) * 100000) d4l else cdivZ ((-6 * r1_4.1) * 100000) d4h : ℤ) : ℝ) / 100000 ≤
        16 * ((xloN : ℝ) / 100000) + 16 * ((bn : ℝ) / (bd : ℝ)) := by linarith [hR', hf']
    have hrew : R4 / (1 + R0) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R0) ^ 2 + 12 * R2 * R1 ^ 2 / (1 + R0) ^ 3 - 6 * R1 ^ 4 / (1 + R0) ^ 4 =
        R4 / (1 + R0) + -(4 * R3 * R1) / (1 + R0) ^ 2 + -(3 * R2 ^ 2) / (1 + R0) ^ 2 + 12 * R2 * R1 ^ 2 / (1 + R0) ^ 3 + -(6 * R1 ^ 4) / (1 + R0) ^ 4 := by ring
    refine ⟨h1R, ?_⟩; linarith [ht1, ht2, ht3, ht4, ht5, hsumR, hrew, hx, hβ]
  · simp only [hd1l_ok, Bool.false_eq_true, ↓reduceIte] at hchk

private lemma checkL3Damped5_sound {u x R0 R1 R2 R3 β : ℝ} {xloN uloN bn bd : ℕ} {r0 r1 r2 r3 : ℤ × ℤ}
    (hbd : 0 < bd) (hchk : checkL3Damped5 xloN uloN bn bd r0 r1 r2 r3 = true)
    (hx : (xloN : ℝ) / 100000 ≤ x) (hu : (uloN : ℝ) / 100000 ≤ u) (hβ0 : 0 ≤ β)
    (h0 : (r0.1 : ℝ) / 100000 ≤ R0 ∧ R0 ≤ (r0.2 : ℝ) / 100000) (h1 : (r1.1 : ℝ) / 100000 ≤ R1 ∧ R1 ≤ (r1.2 : ℝ) / 100000)
    (h2 : (r2.1 : ℝ) / 100000 ≤ R2 ∧ R2 ≤ (r2.2 : ℝ) / 100000) (h3 : (r3.1 : ℝ) / 100000 ≤ R3 ∧ R3 ≤ (r3.2 : ℝ) / 100000)
    (hβ : ((bn : ℝ) / (bd : ℝ)) ≤ β) :
    0 < 1 + R0 ∧ -8 * x + (R3 / (1 + R0) - 3 * R2 * R1 / (1 + R0) ^ 2 + 2 * R1 ^ 3 / (1 + R0) ^ 3) ≤ 16 * β * u := by
  unfold checkL3Damped5 at hchk; dsimp only at hchk
  by_cases hd1l_ok : intLeB 10000 (100000 + r0.1) = true
  · simp only [hd1l_ok, ↓reduceIte] at hchk
    obtain ⟨h1R, ⟨hd1l, hd1h, h11, h12⟩, ⟨hd2l, hd2h, h21, h22⟩, ⟨hd3l, hd3h, h31, h32⟩, _⟩ := denom_chain (intLeB_spec hd1l_ok) h0.1 h0.2
    set d1l := (100000 : ℤ) + r0.1; set d1h := (100000 : ℤ) + r0.2
    set d2l := (d1l * d1l) / 100000; set d2h := cdivZ (d1h * d1h) 100000
    set d3l := (d2l * d1l) / 100000; set d3h := cdivZ (d2h * d1h) 100000
    set p21 := (mulIv5 r2.1 r2.2 r1.1 r1.2).1; set num3 := cdivZ (2 * intMax (r1.1 ^ 3) (r1.2 ^ 3)) (100000 * 100000)
    have hp21 := mulIv5_sound h2.1 h2.2 h1.1 h1.2
    have hc2 : R1 ^ 3 ≤ ((intMax (r1.1 ^ 3) (r1.2 ^ 3) : ℤ) : ℝ) / (100000 * 100000) / 100000 := by
      have hmx : ((r1.2 : ℝ) ^ 3) ≤ ((intMax (r1.1 ^ 3) (r1.2 ^ 3) : ℤ) : ℝ) := by
        have hm := Int.cast_le (R := ℝ).mpr (le_intMax (r1.1 ^ 3) (r1.2 ^ 3)).2
        push_cast at hm; exact hm
      have hc := (Odd.pow_le_pow ⟨1, rfl⟩).mpr h1.2
      have hc' : (r1.2 : ℝ) ^ 3 / 100000 ^ 3 ≤ ((intMax (r1.1 ^ 3) (r1.2 ^ 3) : ℤ) : ℝ) / 100000 ^ 3 := div_le_div_of_nonneg_right hmx (by positivity)
      linarith
    have hnum3 : 2 * R1 ^ 3 ≤ (num3 : ℝ) / 100000 := by
      have hc := div_le_cdivZ (a := 2 * intMax (r1.1 ^ 3) (r1.2 ^ 3)) (by norm_num : (0 : ℤ) < 100000 * 100000)
      push_cast at hc; exact (by linarith : 2 * R1 ^ 3 ≤ _).trans (div_le_div_of_nonneg_right hc (by norm_num))
    have ht1 := div_ub_iv hd1l hd1h h3.2 h11 h12
    have ht2 := div_ub_iv hd2l hd2h (by push_cast; linarith [hp21.1] : -(3 * R2 * R1) ≤ ((-3 * p21 : ℤ) : ℝ) / 100000) h21 h22
    have ht3 := div_ub_iv hd3l hd3h hnum3 h31 h32
    have hsum := intLeB_spec hchk
    have hf := fdivZ_le_div (a := ((16 * bn * uloN : ℕ) : ℤ)) (by exact_mod_cast hbd : (0 : ℤ) < (bd : ℤ))
    have hbdR : (0 : ℝ) < (bd : ℝ) := Nat.cast_pos.mpr hbd
    have hf' : (((((16 * bn * uloN : ℕ) : ℤ) / (bd : ℤ) : ℤ) : ℝ) / 100000) ≤ 16 * ((bn : ℝ) / (bd : ℝ)) * ((uloN : ℝ) / 100000) := by
      have hf0 := div_le_div_of_nonneg_right hf (by norm_num : (0 : ℝ) ≤ 100000)
      push_cast at hf0; exact hf0.trans (le_of_eq (by field_simp [hbdR.ne']))
    have hR : (((if intLeB 0 r3.2 then cdivZ (r3.2 * 100000) d1l else cdivZ (r3.2 * 100000) d1h) +
        (if intLeB 0 (-3 * p21) then cdivZ ((-3 * p21) * 100000) d2l else cdivZ ((-3 * p21) * 100000) d2h) +
        (if intLeB 0 num3 then cdivZ (num3 * 100000) d3l else cdivZ (num3 * 100000) d3h) : ℤ) : ℝ) ≤
        ((8 * (xloN : ℤ) + ((16 * bn * uloN : ℕ) : ℤ) / (bd : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsum
    have hR' := div_le_div_of_nonneg_right hR (by norm_num : (0 : ℝ) ≤ 100000)
    repeat rw [Int.cast_add] at hR'
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hR'
    simp only [add_div] at hR'
    have hsumR : ((if intLeB 0 r3.2 then cdivZ (r3.2 * 100000) d1l else cdivZ (r3.2 * 100000) d1h : ℤ) : ℝ) / 100000 +
        ((if intLeB 0 (-3 * p21) then cdivZ ((-3 * p21) * 100000) d2l else cdivZ ((-3 * p21) * 100000) d2h : ℤ) : ℝ) / 100000 +
        ((if intLeB 0 num3 then cdivZ (num3 * 100000) d3l else cdivZ (num3 * 100000) d3h : ℤ) : ℝ) / 100000 ≤
        8 * ((xloN : ℝ) / 100000) + 16 * ((bn : ℝ) / (bd : ℝ)) * ((uloN : ℝ) / 100000) := by linarith [hR', hf']
    have hbu : 16 * ((bn : ℝ) / (bd : ℝ)) * ((uloN : ℝ) / 100000) ≤ 16 * β * u :=
      mul_le_mul (mul_le_mul_of_nonneg_left hβ (by norm_num)) hu (by positivity) (by linarith)
    have hrew : R3 / (1 + R0) - 3 * R2 * R1 / (1 + R0) ^ 2 + 2 * R1 ^ 3 / (1 + R0) ^ 3 =
        R3 / (1 + R0) + -(3 * R2 * R1) / (1 + R0) ^ 2 + 2 * R1 ^ 3 / (1 + R0) ^ 3 := by ring
    refine ⟨h1R, ?_⟩; linarith [ht1, ht2, ht3, hsumR, hbu, hrew, hx]
  · simp only [hd1l_ok, Bool.false_eq_true, ↓reduceIte] at hchk

private lemma checkRadBox5_sound {ε : CharParity} {isOdd : Bool}
    (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    {u x R0 R1 R2 : ℝ} {xloN xhiN uloN uhiN : ℕ} {r0 r1 r2 : ℤ × ℤ}
    (hchk : checkRadBox5 isOdd xloN xhiN uloN uhiN r0 r1 r2 = true)
    (hx1 : (xloN : ℝ) / 100000 ≤ x) (hx2 : x ≤ (xhiN : ℝ) / 100000)
    (hu1 : (uloN : ℝ) / 100000 ≤ u) (hu2 : u ≤ (uhiN : ℝ) / 100000)
    (h0 : (r0.1 : ℝ) / 100000 ≤ R0 ∧ R0 ≤ (r0.2 : ℝ) / 100000) (h1 : (r1.1 : ℝ) / 100000 ≤ R1 ∧ R1 ≤ (r1.2 : ℝ) / 100000)
    (h2 : (r2.1 : ℝ) / 100000 ≤ R2 ∧ R2 ≤ (r2.2 : ℝ) / 100000) :
    0 < 1 + R0 ∧ u * (-4 * x + (R2 * (1 + R0) - R1 ^ 2) / (1 + R0) ^ 2) ≤ charAlpha ε - 2 * x + R1 / (1 + R0) := by
  unfold checkRadBox5 at hchk; dsimp only at hchk
  by_cases hd1l_ok : intLeB 10000 (100000 + r0.1) = true
  · simp only [hd1l_ok, ↓reduceIte] at hchk
    obtain ⟨h1R, ⟨hd1l, hd1h, h11, h12⟩, ⟨_, hd2h, _, h22⟩, _, _⟩ := denom_chain (intLeB_spec hd1l_ok) h0.1 h0.2
    have r1sq := sq_iv_lo_hi h1.1 h1.2; have hl2_1 := div_ub_iv hd1l hd1h h2.2 h11 h12; have hr1_lo := div_lb_iv hd1l hd1h h1.1 h11 h12
    set r1sq_lo : ℤ := if intLeB r1.1 0 && intLeB 0 r1.2 then 0 else intMin (r1.1 * r1.1) (r1.2 * r1.2) / 100000
    set d2h : ℤ := cdivZ ((100000 + r0.2) * (100000 + r0.2)) 100000
    have hsq_div : ((r1sq_lo * 100000 / d2h : ℤ) : ℝ) / 100000 ≤ R1 ^ 2 / (1 + R0) ^ 2 := by
      have hf := fdivZ_le_div (a := r1sq_lo * 100000) hd2h
      have h0s : 0 ≤ (r1sq_lo : ℝ) / 100000 := by
        dsimp only [r1sq_lo]; split_ifs with hz; norm_num
        have hnn : 0 ≤ intMin (r1.1 * r1.1) (r1.2 * r1.2) := by unfold intMin; split_ifs <;> nlinarith
        exact div_nonneg (by exact_mod_cast Int.ediv_nonneg hnn (by norm_num)) (by norm_num)
      have hdd := div_le_div_of_nonneg_left h0s (sq_pos_of_pos h1R) h22
      have hdl := div_le_div_of_nonneg_right r1sq.1 (sq_pos_of_pos h1R).le
      have hd2hR : (d2h : ℝ) ≠ 0 := (Int.cast_pos.mpr hd2h).ne'
      have heq : ((r1sq_lo * 100000 : ℤ) : ℝ) / (d2h : ℝ) / 100000 = ((r1sq_lo : ℝ) / 100000) / ((d2h : ℝ) / 100000) := by push_cast; field_simp [hd2hR]
      exact (div_le_div_of_nonneg_right hf (by norm_num)).trans ((heq ▸ hdd).trans hdl)
    set l2_hi : ℤ := -4 * (xloN : ℤ) + (if intLeB 0 r2.2 then cdivZ (r2.2 * 100000) (100000 + r0.1) else cdivZ (r2.2 * 100000) (100000 + r0.2)) -
        (r1sq_lo * 100000 / d2h)
    have hl2_eq : -4 * x + (R2 * (1 + R0) - R1 ^ 2) / (1 + R0) ^ 2 = -4 * x + R2 / (1 + R0) - R1 ^ 2 / (1 + R0) ^ 2 := by field_simp [h1R.ne']; ring
    have hl2_ub : -4 * x + (R2 * (1 + R0) - R1 ^ 2) / (1 + R0) ^ 2 ≤ (l2_hi : ℝ) / 100000 := by
      rw [hl2_eq]; dsimp only [l2_hi]
      rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, sub_div, add_div]
      linarith [hl2_1, hsq_div, hx1]
    have hul_ub : u * (-4 * x + (R2 * (1 + R0) - R1 ^ 2) / (1 + R0) ^ 2) ≤ ((cdivZ (intMax ((uloN : ℤ) * l2_hi) ((uhiN : ℤ) * l2_hi)) 100000 : ℤ) : ℝ) / 100000 := by
      have hmx := le_intMax ((uloN : ℤ) * l2_hi) ((uhiN : ℤ) * l2_hi)
      have hc := div_le_cdivZ (a := intMax ((uloN : ℤ) * l2_hi) ((uhiN : ℤ) * l2_hi)) (by norm_num : (0 : ℤ) < 100000)
      have huv : u * ((l2_hi : ℝ) / 100000) ≤ ((cdivZ (intMax ((uloN : ℤ) * l2_hi) ((uhiN : ℤ) * l2_hi)) 100000 : ℤ) : ℝ) / 100000 := by
        rcases le_or_gt 0 ((l2_hi : ℝ) / 100000) with hl0 | hl0
        · have : u * ((l2_hi : ℝ)/100000) ≤ ((uhiN : ℝ)/100000)*((l2_hi : ℝ)/100000) := mul_le_mul_of_nonneg_right hu2 hl0
          have h2 : (uhiN : ℝ)*l2_hi ≤ ((intMax ((uloN : ℤ)*l2_hi) ((uhiN : ℤ)*l2_hi) : ℤ) : ℝ) := by exact_mod_cast hmx.2
          push_cast at hc; linarith [div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 100000)]
        · have : u * ((l2_hi : ℝ)/100000) ≤ ((uloN : ℝ)/100000)*((l2_hi : ℝ)/100000) := mul_le_mul_of_nonpos_right hu1 hl0.le
          have h2 : (uloN : ℝ)*l2_hi ≤ ((intMax ((uloN : ℤ)*l2_hi) ((uhiN : ℤ)*l2_hi) : ℤ) : ℝ) := by exact_mod_cast hmx.1
          push_cast at hc; linarith [div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 100000)]
      exact (mul_le_mul_of_nonneg_left hl2_ub (le_trans (by positivity) hu1)).trans huv
    have halpha : charAlpha ε = ((if isOdd then (150000 : ℤ) else 50000 : ℤ) : ℝ) / 100000 := by
      rcases hodd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [simp [charAlpha]; simp [charAlpha]] <;> norm_num
    have hsumR : (((cdivZ (intMax ((uloN : ℤ) * l2_hi) ((uhiN : ℤ) * l2_hi)) 100000 : ℤ) : ℝ) / 100000) ≤
        ((if isOdd then (150000 : ℤ) else 50000 : ℤ) : ℝ) / 100000 - 2 * ((xhiN : ℝ) / 100000) +
        ((if intLeB 0 r1.1 then (r1.1 * 100000) / (100000 + r0.2) else (r1.1 * 100000) / (100000 + r0.1) : ℤ) : ℝ) / 100000 := by
      have hR : ((cdivZ (intMax ((uloN : ℤ) * l2_hi) ((uhiN : ℤ) * l2_hi)) 100000 : ℤ) : ℝ) ≤
          ((((if isOdd then (150000 : ℤ) else 50000) - 2 * (xhiN : ℤ) +
          (if intLeB 0 r1.1 then (r1.1 * 100000) / (100000 + r0.2) else (r1.1 * 100000) / (100000 + r0.1)) : ℤ) : ℤ) : ℝ) := by exact_mod_cast intLeB_spec hchk
      rw [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hR; linarith
    refine ⟨h1R, ?_⟩; linarith [hul_ub, hsumR, halpha, hr1_lo, hx2]
  · simp only [hd1l_ok, Bool.false_eq_true, ↓reduceIte] at hchk

theorem coversAndOk_sound {chk : ℕ → ℕ → Bool} :
    ∀ (boxes : List (ℕ × ℕ)) {cur tgt : ℕ} {u : ℝ}, coversAndOk chk cur tgt boxes = true →
      (cur : ℝ) / 100000 ≤ u → u ≤ (tgt : ℝ) / 100000 →
      ∃ a b : ℕ, (a : ℝ) / 100000 ≤ u ∧ u ≤ (b : ℝ) / 100000 ∧ a ≤ b ∧ chk a b = true
  | [], _, _, _, h, _, _ => by simp [coversAndOk] at h
  | [(a, b)], cur, tgt, u, h, h1, h2 => by
    unfold coversAndOk at h; have h12 := Bool.and_eq_true_iff.mp h; have h11 := Bool.and_eq_true_iff.mp h12.1; have h10 := Bool.and_eq_true_iff.mp h11.1
    have ha_c : (a : ℝ) ≤ cur := by exact_mod_cast intLeB_spec h10.1
    have hab : a ≤ b := by exact_mod_cast intLeB_spec h10.2
    have htb : tgt ≤ (b : ℝ) := by exact_mod_cast intLeB_spec h11.2
    exact ⟨a, b, by linarith, by linarith, hab, h12.2⟩
  | (a, b) :: c :: rest, cur, tgt, u, h, h1, h2 => by
    unfold coversAndOk at h; have h12 := Bool.and_eq_true_iff.mp h; have h11 := Bool.and_eq_true_iff.mp h12.1; have h10 := Bool.and_eq_true_iff.mp h11.1
    have ha_c : (a : ℝ) ≤ cur := by exact_mod_cast intLeB_spec h10.1
    have hab : a ≤ b := by exact_mod_cast intLeB_spec h10.2
    rcases le_or_gt u ((b : ℝ) / 100000) with hub | hub
    · exact ⟨a, b, by linarith, hub, hab, h11.2⟩
    · exact coversAndOk_sound (c :: rest) h12.2 hub.le h2

theorem padded_prefix_sound {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    {j xloN xhiN : ℕ} (hj : j ≤ 4) (hxhi : xhiN ≤ 400000) (vals : List ℤ) (pj : ℤ)
    (hka : (vals.length + 2) ^ 2 - 1 < 2048) (hvals : ∀ i < vals.length, χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0)
    {u : ℝ} (hu : -(1 / 10 : ℝ) < u) (hx1 : (xloN : ℝ) / 100000 ≤ charXVar D u) (hx2 : charXVar D u ≤ (xhiN : ℝ) / 100000)
    (htail : |∑' m : ℕ, charRTerm D χZ ε j (m + vals.length) u| ≤ (pj : ℝ) / 100000) :
    ((padIv (sumPrefixDirect5 isOdd j xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) pj).1 : ℝ) / 100000 ≤ charRSeries D χZ ε j u ∧
    charRSeries D χZ ε j u ≤ ((padIv (sumPrefixDirect5 isOdd j xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) pj).2 : ℝ) / 100000 := by
  have hs := sumPrefixDirect5_sound hodd hj hxhi hx1 hx2 vals 0 (by simpa using hka) (by simpa using hvals)
  have hsp := charRSeries_split_prefix hD2 hlift ε j vals.length hu; have hta := abs_le.mp htail; unfold padIv; dsimp only; push_cast
  have hsum : ∑ i ∈ Finset.range vals.length, charRTerm D χZ ε j (0 + i) u = ∑ i ∈ Finset.range vals.length, charRTerm D χZ ε j i u :=
    Finset.sum_congr rfl fun i _ => by rw [zero_add]
  rw [hsum] at hs; constructor <;> linarith [hs.1, hs.2, hta.1, hta.2, hsp]

theorem box_unpack {D a b : ℕ} (hD2 : 2 ≤ D) {u : ℝ} (hu1 : (a : ℝ) / 100000 ≤ u) (hu2 : u ≤ (b : ℝ) / 100000)
    (hb : intLeB (b : ℤ) 800000 = true) (heR : intLeB 1 ((expNegU5 b).1 : ℤ) = true) (hxhi : intLeB ((xBounds5 D a b).2 : ℤ) 400000 = true) :
    ((xBounds5 D a b).1 : ℝ) / 100000 ≤ charXVar D u ∧ charXVar D u ≤ ((xBounds5 D a b).2 : ℝ) / 100000 ∧ (xBounds5 D a b).2 ≤ 400000 := by
  have hxb := xBounds5_sound (D := D) (by linarith) (by exact_mod_cast intLeB_spec hb) (by exact_mod_cast intLeB_spec heR) hu1 hu2
  exact ⟨hxb.1, hxb.2, by exact_mod_cast intLeB_spec hxhi⟩

theorem charL4Damped_of_covers {D bn bd cur tgt : ℕ} (hD2 : 2 ≤ D) (hbd : 0 < bd)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool}
    (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    (vals : List ℤ) (p0 p1 p2 p3 p4 : ℤ) (boxes : List (ℕ × ℕ))
    (hcov : coversAndOk (boxChkL4 D isOdd bn bd vals p0 p1 p2 p3 p4) cur tgt boxes = true)
    (hka : (vals.length + 2) ^ 2 - 1 < 2048) (hvals : ∀ i < vals.length, χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0)
    (htl : ∀ u ∈ Set.Icc ((cur : ℝ) / 100000) ((tgt : ℝ) / 100000),
      |∑' m, charRTerm D χZ ε 0 (m + vals.length) u| ≤ (p0 : ℝ) / 100000 ∧
      |∑' m, charRTerm D χZ ε 1 (m + vals.length) u| ≤ (p1 : ℝ) / 100000 ∧
      |∑' m, charRTerm D χZ ε 2 (m + vals.length) u| ≤ (p2 : ℝ) / 100000 ∧
      |∑' m, charRTerm D χZ ε 3 (m + vals.length) u| ≤ (p3 : ℝ) / 100000 ∧
      |∑' m, charRTerm D χZ ε 4 (m + vals.length) u| ≤ (p4 : ℝ) / 100000)
    {β : ℝ} (hβ : ((bn : ℝ) / (bd : ℝ)) ≤ β) {u : ℝ} (hu : u ∈ Set.Icc ((cur : ℝ) / 100000) ((tgt : ℝ) / 100000)) :
    0 < 1 + charRSeries D χZ ε 0 u ∧ -16 * charXVar D u + charLog1RDeriv4 D χZ ε u ≤ 16 * β := by
  obtain ⟨a, b, ha, hb, _, hchk⟩ := coversAndOk_sound boxes hcov hu.1 hu.2; unfold boxChkL4 at hchk
  have hc1 := Bool.and_eq_true_iff.mp hchk; have hc2 := Bool.and_eq_true_iff.mp hc1.1
  have hc3 := Bool.and_eq_true_iff.mp hc2.1; have hc4 := Bool.and_eq_true_iff.mp hc3.1
  obtain ⟨hx1, hx2, hxhi⟩ := box_unpack hD2 ha hb hc3.2 hc2.2 hc4.2
  have hu0 : -(1 / 10 : ℝ) < u := by linarith [hu.1, show (0 : ℝ) ≤ (cur : ℝ) / 100000 by positivity]
  obtain ⟨ht0, ht1, ht2, ht3, ht4⟩ := htl u hu
  exact checkL4Damped5_sound hbd hc1.2 hx1 (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p0 hka hvals hu0 hx1 hx2 ht0)
    (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p1 hka hvals hu0 hx1 hx2 ht1)
    (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p2 hka hvals hu0 hx1 hx2 ht2)
    (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p3 hka hvals hu0 hx1 hx2 ht3)
    (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p4 hka hvals hu0 hx1 hx2 ht4) hβ

theorem charL3Damped_of_covers {D bn bd cur tgt : ℕ} (hD2 : 2 ≤ D) (hbd : 0 < bd) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    (vals : List ℤ) (p0 p1 p2 p3 : ℤ) (boxes : List (ℕ × ℕ)) (hcov : coversAndOk (boxChkL3 D isOdd bn bd vals p0 p1 p2 p3) cur tgt boxes = true)
    (hka : (vals.length + 2) ^ 2 - 1 < 2048) (hvals : ∀ i < vals.length, χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0)
    (htl : ∀ u ∈ Set.Icc ((cur : ℝ) / 100000) ((tgt : ℝ) / 100000),
      |∑' m, charRTerm D χZ ε 0 (m + vals.length) u| ≤ (p0 : ℝ) / 100000 ∧ |∑' m, charRTerm D χZ ε 1 (m + vals.length) u| ≤ (p1 : ℝ) / 100000 ∧
      |∑' m, charRTerm D χZ ε 2 (m + vals.length) u| ≤ (p2 : ℝ) / 100000 ∧ |∑' m, charRTerm D χZ ε 3 (m + vals.length) u| ≤ (p3 : ℝ) / 100000)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ((bn : ℝ) / (bd : ℝ)) ≤ β) {u : ℝ} (hu : u ∈ Set.Icc ((cur : ℝ) / 100000) ((tgt : ℝ) / 100000)) :
    0 < 1 + charRSeries D χZ ε 0 u ∧ -8 * charXVar D u + charLog1RDeriv3 D χZ ε u ≤ 16 * β * u := by
  obtain ⟨a, b, ha, hb, _, hchk⟩ := coversAndOk_sound boxes hcov hu.1 hu.2; unfold boxChkL3 at hchk
  have hc1 := Bool.and_eq_true_iff.mp hchk; have hc2 := Bool.and_eq_true_iff.mp hc1.1
  have hc3 := Bool.and_eq_true_iff.mp hc2.1; have hc4 := Bool.and_eq_true_iff.mp hc3.1
  obtain ⟨hx1, hx2, hxhi⟩ := box_unpack hD2 ha hb hc3.2 hc2.2 hc4.2
  have hu0 : -(1 / 10 : ℝ) < u := by linarith [hu.1, show (0 : ℝ) ≤ (cur : ℝ) / 100000 by positivity]
  obtain ⟨ht0, ht1, ht2, ht3⟩ := htl u hu
  exact checkL3Damped5_sound hbd hc1.2 hx1 ha hβ0 (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p0 hka hvals hu0 hx1 hx2 ht0)
    (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p1 hka hvals hu0 hx1 hx2 ht1)
    (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p2 hka hvals hu0 hx1 hx2 ht2)
    (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p3 hka hvals hu0 hx1 hx2 ht3) hβ

theorem charRad_of_covers {D cur tgt : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    (vals : List ℤ) (p0 p1 p2 : ℤ) (boxes : List (ℕ × ℕ)) (hcov : coversAndOk (boxChkRad D isOdd vals p0 p1 p2) cur tgt boxes = true)
    (hka : (vals.length + 2) ^ 2 - 1 < 2048) (hvals : ∀ i < vals.length, χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0)
    (htl : ∀ u ∈ Set.Icc ((cur : ℝ) / 100000) ((tgt : ℝ) / 100000),
      |∑' m, charRTerm D χZ ε 0 (m + vals.length) u| ≤ (p0 : ℝ) / 100000 ∧
      |∑' m, charRTerm D χZ ε 1 (m + vals.length) u| ≤ (p1 : ℝ) / 100000 ∧ |∑' m, charRTerm D χZ ε 2 (m + vals.length) u| ≤ (p2 : ℝ) / 100000)
    {u : ℝ} (hu : u ∈ Set.Icc ((cur : ℝ) / 100000) ((tgt : ℝ) / 100000)) :
    0 < 1 + charRSeries D χZ ε 0 u ∧ u * (-4 * charXVar D u + (charRSeries D χZ ε 2 u * (1 + charRSeries D χZ ε 0 u) - charRSeries D χZ ε 1 u ^ 2) /
      (1 + charRSeries D χZ ε 0 u) ^ 2) ≤ charAlpha ε - 2 * charXVar D u + charRSeries D χZ ε 1 u / (1 + charRSeries D χZ ε 0 u) := by
  obtain ⟨a, b, ha, hb, _, hchk⟩ := coversAndOk_sound boxes hcov hu.1 hu.2; unfold boxChkRad at hchk
  have hc1 := Bool.and_eq_true_iff.mp hchk; have hc2 := Bool.and_eq_true_iff.mp hc1.1
  have hc3 := Bool.and_eq_true_iff.mp hc2.1; have hc4 := Bool.and_eq_true_iff.mp hc3.1
  obtain ⟨hx1, hx2, hxhi⟩ := box_unpack hD2 ha hb hc3.2 hc2.2 hc4.2
  have hu0 : -(1 / 10 : ℝ) < u := by linarith [hu.1, show (0 : ℝ) ≤ (cur : ℝ) / 100000 by positivity]
  obtain ⟨ht0, ht1, ht2⟩ := htl u hu
  exact checkRadBox5_sound hodd hc1.2 hx1 hx2 ha hb (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p0 hka hvals hu0 hx1 hx2 ht0)
    (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p1 hka hvals hu0 hx1 hx2 ht1)
    (padded_prefix_sound hD2 hlift hodd (by norm_num) hxhi vals p2 hka hvals hu0 hx1 hx2 ht2)

end

#print axioms charL4Damped_of_covers
#print axioms charL3Damped_of_covers
#print axioms charRad_of_covers

end ExactFlickerTheorem.RiemannHypothesis.Research.G3GuardBoxCheckEngine
