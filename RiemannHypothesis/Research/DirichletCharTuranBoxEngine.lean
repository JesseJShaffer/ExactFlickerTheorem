module

public import RiemannHypothesis.Research.DirichletCharTuranTailAndMono

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranBoxEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranTailAndMono

@[expose] public section

-- ============================================================================
-- SECTION 0: UNIVERSAL ONE-LINE ANALYTIC TAIL BOUND `char_tail_abs_le`
-- ============================================================================

private theorem summable_exp_neg_charAShift_aux {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-c * charAShift k)) := by
  have hgeo : Summable (fun k : ℕ => (Real.exp (-4 * c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hgeo
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [(charAShift_props k).2.1])

/-- Sharp degree-matched monomial bounds `|E_j(z)| ≤ B * z^d` on `z ≥ 1`. -/
theorem polyaEPoly_abs_le_Bd (j : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    match j with
    | 0 => |polyaEPoly 0 z| ≤ 1
    | 1 => |polyaEPoly 1 z| ≤ 2 * z
    | 2 => |polyaEPoly 2 z| ≤ 4 * z ^ 2
    | 3 => |polyaEPoly 3 z| ≤ 8 * z ^ 3
    | _ => |polyaEPoly j z| ≤ 16 * z ^ 4 := by
  have hz2 : z ≤ z ^ 2 := by nlinarith
  have hz3 : z ^ 2 ≤ z ^ 3 := by nlinarith
  have hz4 : z ^ 3 ≤ z ^ 4 := by nlinarith
  rcases j with _ | _ | _ | _ | j'
  · simp only [polyaEPoly]; norm_num
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> linarith
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z - 1)]
  · simp only [polyaEPoly]; rw [abs_le]
    constructor
    · have hsq : 0 ≤ 32 * z * (z - 1) ^ 2 := by positivity
      nlinarith [sq_nonneg (z - 2)]
    · have hfac : 96 * z ^ 3 - 112 * z ^ 2 + 16 * z = 16 * z * (z - 1) * (6 * z - 1) := by ring
      have h2 : 0 ≤ 96 * z ^ 3 - 112 * z ^ 2 + 16 * z := by
        rw [hfac]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith

/-- Universal `(3/4 + 1/4)`-split geometric tail bound for `∑' m, charRTerm D χZ ε j (m + K) u`.
    Notice `(4/3)^p * (3/4)^p` cancels identically, leaving `pref * z0^p * ez0 / (1 - q)`! -/
theorem char_tail_abs_le {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) (ε : CharParity) (j K d : ℕ) {B xmin ez0 q : ℝ}
    (hK1 : 1 ≤ K) (hB : 0 ≤ B) (hd4 : d ≤ 4) (hxmin : 0 < xmin) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hE : ∀ z : ℝ, 1 ≤ z → |polyaEPoly j z| ≤ B * z ^ d)
    (hz0_ge : 8 ≤ charAShift K * xmin)
    (hez0 : Real.exp (-(charAShift K * xmin)) ≤ ez0)
    (hq : Real.exp (-(((2 * K + 5 : ℕ) : ℝ) * xmin / 4)) ≤ q)
    {u : ℝ} (hu_gt : -(1 / 10 : ℝ) < u) (hx : xmin ≤ charXVar D u) :
    let z0 := charAShift K * xmin
    let p := match ε with | .even0 => d | .odd1 => d + 1
    let pref := match ε with | .even0 => B | .odd1 => B / (2 * xmin)
    |∑' m : ℕ, charRTerm D χZ ε j (m + K) u| ≤ pref * z0 ^ p * ez0 / (1 - q) := by
  dsimp only
  set z0 := charAShift K * xmin
  set p := match ε with | .even0 => d | .odd1 => d + 1
  set pref := match ε with | .even0 => B | .odd1 => B / (2 * xmin)
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  have hz0_pos : 0 < z0 := by linarith
  have hp5 : (p : ℝ) ≤ 5 := by
    cases ε
    · dsimp only [p]; exact_mod_cast (by linarith : d ≤ 5)
    · dsimp only [p]; exact_mod_cast (by linarith : d + 1 ≤ 5)
  have hez0_nn : 0 ≤ ez0 := (Real.exp_pos _).le.trans hez0
  have hpref_nn : 0 ≤ pref := by cases ε <;> dsimp only [pref] <;> positivity
  have hstep_ge : ∀ m : ℕ, charAShift K + ((2 * K + 5 : ℕ) : ℝ) * (m : ℝ) ≤ charAShift (m + K) := fun m => by
    unfold charAShift
    cases m with
    | zero => simp
    | succ m' => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m']
  have hterm_bd : ∀ m : ℕ, ‖charRTerm D χZ ε j (m + K) u‖ ≤ (pref * z0 ^ p * ez0) * q ^ m := fun m => by
    set a := charAShift (m + K)
    set z := a * charXVar D u
    have ha_ge : charAShift K + ((2 * K + 5 : ℕ) : ℝ) * (m : ℝ) ≤ a := hstep_ge m
    have haK_pos : 0 < charAShift K := by linarith [(charAShift_props K).1]
    have hz_ge : z0 + ((2 * K + 5 : ℕ) : ℝ) * xmin * (m : ℝ) ≤ z := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have ha_nn : (0 : ℝ) ≤ a := by linarith [(charAShift_props (m + K)).1]
      dsimp only [z, z0]
      calc charAShift K * xmin + ((2 * K + 5 : ℕ) : ℝ) * xmin * (m : ℝ)
          = (charAShift K + ((2 * K + 5 : ℕ) : ℝ) * (m : ℝ)) * xmin := by ring
        _ ≤ a * xmin := mul_le_mul_of_nonneg_right ha_ge hxmin.le
        _ ≤ a * charXVar D u := mul_le_mul_of_nonneg_left hx ha_nn
    have hz_ge_z0 : z0 ≤ z := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hterm_nn : 0 ≤ ((2 * K + 5 : ℕ) : ℝ) * xmin * (m : ℝ) := by positivity
      linarith
    have hz1 : 1 ≤ z := by linarith
    have hw_bd : |charWeight ε (m + K + 2)| * |polyaEPoly j z| ≤ pref * z ^ p := by
      have hEz := hE z hz1
      cases ε
      · dsimp only [pref, p]; unfold charWeight; rw [abs_one, one_mul]; exact hEz
      · dsimp only [pref, p]; unfold charWeight
        have hn3 : (3 : ℝ) ≤ ((m + K + 2 : ℕ) : ℝ) := by exact_mod_cast (by linarith : 3 ≤ m + K + 2)
        have hn_le_half_a : ((m + K + 2 : ℕ) : ℝ) ≤ a / 2 := by
          dsimp only [a]; unfold charAShift; nlinarith [hn3]
        have hn_le_z : ((m + K + 2 : ℕ) : ℝ) ≤ z / (2 * xmin) := by
          rw [le_div_iff₀ (by positivity)]; dsimp only [z]; nlinarith [haK_pos]
        rw [abs_of_nonneg (Nat.cast_nonneg _), pow_succ]
        calc ((m + K + 2 : ℕ) : ℝ) * |polyaEPoly j z|
            ≤ (z / (2 * xmin)) * (B * z ^ d) := mul_le_mul hn_le_z hEz (abs_nonneg _) (by positivity)
          _ = B / (2 * xmin) * (z ^ d * z) := by ring
    have hsplit : Real.exp (-z) = Real.exp (-(3 * z / 4)) * Real.exp (-(z / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hanti : (3 * z / 4) ^ p * Real.exp (-(3 * z / 4)) ≤ (3 * z0 / 4) ^ p * Real.exp (-(3 * z0 / 4)) :=
      pow_mul_exp_neg_antitone p (by linarith) (by linarith)
    have hpow_z : z ^ p * Real.exp (-(3 * z / 4)) ≤ z0 ^ p * Real.exp (-(3 * z0 / 4)) := by
      have hconv1 : z ^ p * Real.exp (-(3 * z / 4)) = (4 / 3 : ℝ) ^ p * ((3 * z / 4) ^ p * Real.exp (-(3 * z / 4))) := by
        calc z ^ p * Real.exp (-(3 * z / 4))
            = ((4 / 3 : ℝ) * (3 * z / 4)) ^ p * Real.exp (-(3 * z / 4)) := by congr 2; ring
          _ = (4 / 3 : ℝ) ^ p * ((3 * z / 4) ^ p * Real.exp (-(3 * z / 4))) := by rw [mul_pow, mul_assoc]
      have hconv0 : z0 ^ p * Real.exp (-(3 * z0 / 4)) = (4 / 3 : ℝ) ^ p * ((3 * z0 / 4) ^ p * Real.exp (-(3 * z0 / 4))) := by
        calc z0 ^ p * Real.exp (-(3 * z0 / 4))
            = ((4 / 3 : ℝ) * (3 * z0 / 4)) ^ p * Real.exp (-(3 * z0 / 4)) := by congr 2; ring
          _ = (4 / 3 : ℝ) ^ p * ((3 * z0 / 4) ^ p * Real.exp (-(3 * z0 / 4))) := by rw [mul_pow, mul_assoc]
      rw [hconv1, hconv0]; exact mul_le_mul_of_nonneg_left hanti (by positivity)
    have hq_pow : Real.exp (-(z / 4)) ≤ Real.exp (-(z0 / 4)) * q ^ m := by
      have h1 : Real.exp (-(z / 4)) ≤ Real.exp (-(z0 / 4)) * Real.exp (-(((2 * K + 5 : ℕ) : ℝ) * xmin / 4) * (m : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(((2 * K + 5 : ℕ) : ℝ) * xmin / 4) * (m : ℝ)) ≤ q ^ m := by
        rw [mul_comm, Real.exp_natCast_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le hq m
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    have hprod_exp : Real.exp (-(3 * z0 / 4)) * Real.exp (-(z0 / 4)) = Real.exp (-z0) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold charRTerm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
    have hχ_le : |(χZ ((m + K + 2 : ℕ) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast habs ((m + K + 2 : ℕ) : ℤ)
    have hpref_bd : |(χZ ((m + K + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (m + K + 2)| * |polyaEPoly j z| ≤ 1 * (pref * z ^ p) := by
      rw [mul_assoc]
      exact mul_le_mul hχ_le hw_bd (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    calc |(χZ ((m + K + 2 : ℕ) : ℤ) : ℝ)| * |charWeight ε (m + K + 2)| * |polyaEPoly j z| * Real.exp (-z)
        ≤ 1 * (pref * z ^ p) * Real.exp (-z) := mul_le_mul_of_nonneg_right hpref_bd (Real.exp_pos _).le
      _ = pref * (z ^ p * Real.exp (-(3 * z / 4))) * Real.exp (-(z / 4)) := by rw [one_mul, hsplit]; ring
      _ ≤ pref * (z0 ^ p * Real.exp (-(3 * z0 / 4))) * (Real.exp (-(z0 / 4)) * q ^ m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_z hpref_nn) hq_pow (Real.exp_pos _).le (by positivity)
      _ = pref * z0 ^ p * (Real.exp (-(3 * z0 / 4)) * Real.exp (-(z0 / 4))) * q ^ m := by ring
      _ = pref * z0 ^ p * Real.exp (-z0) * q ^ m := by rw [hprod_exp]
      _ ≤ pref * z0 ^ p * ez0 * q ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hez0 (by positivity)) (pow_nonneg hq0 _)
  have hgeo : Summable (fun m : ℕ => (pref * z0 ^ p * ez0) * q ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hsum_raw : Summable (fun m : ℕ => charRTerm D χZ ε j (m + K) u) := by
    obtain ⟨r, c₀, M, hr, hc₀, _, _, hbd⟩ := charRTerm_local_bound hD2 hlift ε j hu_gt
    exact (summable_nat_add_iff K).mpr
      (Summable.of_norm_bounded ((summable_exp_neg_charAShift_aux hc₀).mul_left M)
        (fun k => hbd k u (Metric.mem_ball_self hr)))
  have hnorm_le : |∑' m : ℕ, charRTerm D χZ ε j (m + K) u| ≤ ∑' m : ℕ, ‖charRTerm D χZ ε j (m + K) u‖ := by
    rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsum_raw.norm
  refine hnorm_le.trans ((Summable.tsum_le_tsum hterm_bd hsum_raw.norm hgeo).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Splitting `charRSeries D χZ ε j u` into a `K`-term finite prefix + shifted `tsum`. -/
theorem charRSeries_split_prefix {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) (ε : CharParity) (j K : ℕ) {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    charRSeries D χZ ε j u =
      (∑ k ∈ Finset.range K, charRTerm D χZ ε j k u) + ∑' m : ℕ, charRTerm D χZ ε j (m + K) u := by
  obtain ⟨r, c₀, M, hr, hc₀, _, _, hbd⟩ := charRTerm_local_bound hD2 hlift ε j hu
  have hsum : Summable (fun k : ℕ => charRTerm D χZ ε j k u) :=
    Summable.of_norm_bounded ((summable_exp_neg_charAShift_aux hc₀).mul_left M)
      (fun k => hbd k u (Metric.mem_ball_self hr))
  unfold charRSeries
  exact (hsum.sum_add_tsum_nat_add K).symm

-- ============================================================================
-- SECTION 1: PURE-INT `P = 10^5` TURÁN BOX-CHAIN VERIFIER & SOUNDNESS
-- ============================================================================

/-- Accumulates `[lo, hi]` for `∑_{k < vals.length} charRTerm j k u` on box `[xloN, xhiN]`. -/
def sumPrefixBox5 (isOdd : Bool) (j xloN xhiN enLoL enHiL enLoR enHiR : ℕ) :
    ℕ → List ℤ → Option (ℤ × ℤ)
  | _, [] => some (0, 0)
  | k, c :: cs =>
    match sumPrefixBox5 isOdd j xloN xhiN enLoL enHiL enLoR enHiR (k + 1) cs with
    | none => none
    | some (loAcc, hiAcc) =>
      let w : ℤ := if isOdd then ((k + 2 : ℕ) : ℤ) else 1
      let a : ℕ := (k + 2) ^ 2 - 1
      let sgn : ℤ := match j % 2 with | 1 => -c | _ => c
      match sgn with
      | Int.ofNat 0 => some (loAcc, hiAcc)
      | _ =>
        match gBoxIv5 j a xloN xhiN enLoL enHiL enLoR enHiR with
        | none => none
        | some (glo, ghi) =>
          if intLeB 0 sgn then some (loAcc + sgn * w * glo, hiAcc + sgn * w * ghi)
          else some (loAcc + sgn * w * ghi, hiAcc + sgn * w * glo)

/-- Pure `ℤ` verifier that `-16 x + charLog1RDeriv4 ≤ 0` given `P = 10^5` enclosures of `R_0..R_4`. -/
def checkL4Neg5 (xloN : ℕ) (r0 r1 r2 r3 r4 : ℤ × ℤ) : Bool :=
  let P : ℤ := 100000
  let d1l := P + r0.1; let d1h := P + r0.2
  if !intLeB 50000 d1l then false
  else
    let t1 := if intLeB 0 r4.2 then cdivZ (r4.2 * P) d1l else cdivZ (r4.2 * P) d1h
    let p31 := intMin (intMin (r3.1 * r1.1) (r3.1 * r1.2)) (intMin (r3.2 * r1.1) (r3.2 * r1.2)) / P
    let r2sq := if intLeB r2.1 0 && intLeB 0 r2.2 then 0 else intMin (r2.1 * r2.1) (r2.2 * r2.2) / P
    let num2 := 4 * p31 + 3 * r2sq
    let d2l := (d1l * d1l) / P; let d2h := cdivZ (d1h * d1h) P
    let t2 := if intLeB 0 num2 then cdivZ (-num2 * P) d2h else cdivZ (-num2 * P) d2l
    let r1sqL := if intLeB r1.1 0 && intLeB 0 r1.2 then 0 else intMin (r1.1 * r1.1) (r1.2 * r1.2) / P
    let r1sqH := cdivZ (intMax (r1.1 * r1.1) (r1.2 * r1.2)) P
    let n3 := intMax (intMax (12 * r2.1 * r1sqL) (12 * r2.1 * r1sqH))
      (intMax (12 * r2.2 * r1sqL) (12 * r2.2 * r1sqH))
    let num3 := cdivZ n3 P
    let d3l := (d2l * d1l) / P; let d3h := cdivZ (d2h * d1h) P
    let t3 := if intLeB 0 num3 then cdivZ (num3 * P) d3l else cdivZ (num3 * P) d3h
    intLeB (t1 + t2 + t3) (16 * (xloN : ℤ))

/-- Verifies a single `[xloN, xhiN]` box with prefix values `vals` and tail pads `p0..p4`. -/
def checkTuranBox5 (isOdd : Bool) (vals : List ℤ) (p0 p1 p2 p3 p4 : ℤ) (xloN xhiN : ℕ) : Bool :=
  if !(intLeB (xloN : ℤ) (xhiN : ℤ) && intLeB (xhiN : ℤ) 200000) then false
  else
    let eL := expNegPt5 xloN; let eR := expNegPt5 xhiN
    match sumPrefixBox5 isOdd 0 xloN xhiN eL.1 eL.2 eR.1 eR.2 0 vals,
          sumPrefixBox5 isOdd 1 xloN xhiN eL.1 eL.2 eR.1 eR.2 0 vals,
          sumPrefixBox5 isOdd 2 xloN xhiN eL.1 eL.2 eR.1 eR.2 0 vals,
          sumPrefixBox5 isOdd 3 xloN xhiN eL.1 eL.2 eR.1 eR.2 0 vals,
          sumPrefixBox5 isOdd 4 xloN xhiN eL.1 eL.2 eR.1 eR.2 0 vals with
    | some r0, some r1, some r2, some r3, some r4 =>
      checkL4Neg5 xloN (r0.1 - p0, r0.2 + p0) (r1.1 - p1, r1.2 + p1)
        (r2.1 - p2, r2.2 + p2) (r3.1 - p3, r3.2 + p3) (r4.1 - p4, r4.2 + p4)
    | _, _, _, _, _ => false

/-- Verifies an entire adjacent chain of boxes `[x_0, x_1], [x_1, x_2], ...` by `rfl`! -/
def checkTuranChain5 (isOdd : Bool) (vals : List ℤ) (p0 p1 p2 p3 p4 : ℤ) : List ℕ → Bool
  | [xlo, xhi] => checkTuranBox5 isOdd vals p0 p1 p2 p3 p4 xlo xhi
  | xlo :: xhi :: z :: rest =>
    checkTuranBox5 isOdd vals p0 p1 p2 p3 p4 xlo xhi &&
      checkTuranChain5 isOdd vals p0 p1 p2 p3 p4 (xhi :: z :: rest)
  | _ => false

private theorem checkL4Neg5_div_ub (nHi dLo dHi : ℤ) (num den : ℝ) (hdLo : 0 < dLo) (hdHi : 0 < dHi)
    (hnum : num ≤ (nHi : ℝ) / 100000) (hd1 : (dLo : ℝ) / 100000 ≤ den) (hd2 : den ≤ (dHi : ℝ) / 100000) :
    num / den ≤ ((if intLeB 0 nHi then cdivZ (nHi * 100000) dLo else cdivZ (nHi * 100000) dHi : ℤ) : ℝ) / 100000 := by
  have hdLo0 : (0 : ℝ) < (dLo : ℝ) := by exact_mod_cast hdLo
  have hdHi0 : (0 : ℝ) < (dHi : ℝ) := by exact_mod_cast hdHi
  have hdLoR : (0 : ℝ) < (dLo : ℝ) / 100000 := by linarith
  have hdHiR : (0 : ℝ) < (dHi : ℝ) / 100000 := by linarith
  have hden_pos : 0 < den := lt_of_lt_of_le hdLoR hd1
  split_ifs with hnn
  · have hZ : (0 : ℤ) ≤ nHi := intLeB_spec hnn
    have hR : (0 : ℝ) ≤ (nHi : ℝ) := by exact_mod_cast hZ
    have hn_nn : (0 : ℝ) ≤ (nHi : ℝ) / 100000 := by linarith
    have hstep1 : num / den ≤ ((nHi : ℝ) / 100000) / ((dLo : ℝ) / 100000) :=
      (div_le_div_of_nonneg_right hnum hden_pos.le).trans (div_le_div_of_nonneg_left hn_nn hdLoR hd1)
    have hstep2 : ((nHi : ℝ) / 100000) / ((dLo : ℝ) / 100000) = ((nHi * 100000 : ℤ) : ℝ) / (dLo : ℝ) / 100000 := by
      push_cast; field_simp [hdLoR.ne']
    have hc := div_le_cdivZ (a := nHi * 100000) hdLo
    linarith [hstep1, hstep2, hc]
  · have hn_neg : (nHi : ℝ) / 100000 ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hZ : (0 : ℤ) ≤ nHi := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (nHi : ℝ))
      exact hnn (by unfold intLeB; rw [sub_zero, Int.toNat_of_nonneg hZ]; simp)
    have hstep1 : num / den ≤ ((nHi : ℝ) / 100000) / ((dHi : ℝ) / 100000) := by
      have ha : num / den ≤ ((nHi : ℝ) / 100000) / den := div_le_div_of_nonneg_right hnum hden_pos.le
      have hb : ((nHi : ℝ) / 100000) / den ≤ ((nHi : ℝ) / 100000) / ((dHi : ℝ) / 100000) := by
        rw [div_le_div_iff₀ hden_pos hdHiR]; nlinarith
      exact ha.trans hb
    have hstep2 : ((nHi : ℝ) / 100000) / ((dHi : ℝ) / 100000) = ((nHi * 100000 : ℤ) : ℝ) / (dHi : ℝ) / 100000 := by
      push_cast; field_simp [hdHiR.ne']
    have hc := div_le_cdivZ (a := nHi * 100000) hdHi
    linarith [hstep1, hstep2, hc]

private theorem checkL4Neg5_div_ub_neg (num2 d2l d2h : ℤ) (num den : ℝ) (hd2l : 0 < d2l) (hd2h : 0 < d2h)
    (hnum : num ≤ (-(num2 : ℝ)) / 100000) (hd1 : (d2l : ℝ) / 100000 ≤ den) (hd2 : den ≤ (d2h : ℝ) / 100000) :
    num / den ≤ ((if intLeB 0 num2 then cdivZ (-num2 * 100000) d2h else cdivZ (-num2 * 100000) d2l : ℤ) : ℝ) / 100000 := by
  have hd2l0 : (0 : ℝ) < (d2l : ℝ) := by exact_mod_cast hd2l
  have hd2h0 : (0 : ℝ) < (d2h : ℝ) := by exact_mod_cast hd2h
  have hd2lR : (0 : ℝ) < (d2l : ℝ) / 100000 := by linarith
  have hd2hR : (0 : ℝ) < (d2h : ℝ) / 100000 := by linarith
  have hden_pos : 0 < den := lt_of_lt_of_le hd2lR hd1
  split_ifs with hnn
  · have hZ : (0 : ℤ) ≤ num2 := intLeB_spec hnn
    have hR : (0 : ℝ) ≤ (num2 : ℝ) := by exact_mod_cast hZ
    have hstep1 : num / den ≤ (-(num2 : ℝ) / 100000) / ((d2h : ℝ) / 100000) := by
      have ha : num / den ≤ (-(num2 : ℝ) / 100000) / den := div_le_div_of_nonneg_right hnum hden_pos.le
      have hb : (-(num2 : ℝ) / 100000) / den ≤ (-(num2 : ℝ) / 100000) / ((d2h : ℝ) / 100000) := by
        rw [div_le_div_iff₀ hden_pos hd2hR]; nlinarith
      exact ha.trans hb
    have hstep2 : (-(num2 : ℝ) / 100000) / ((d2h : ℝ) / 100000) = ((-num2 * 100000 : ℤ) : ℝ) / (d2h : ℝ) / 100000 := by
      push_cast; field_simp [hd2hR.ne']
    have hc := div_le_cdivZ (a := -num2 * 100000) hd2h
    linarith [hstep1, hstep2, hc]
  · have hn_le : (num2 : ℝ) / 100000 ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hZ : (0 : ℤ) ≤ num2 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (num2 : ℝ))
      exact hnn (by unfold intLeB; rw [sub_zero, Int.toNat_of_nonneg hZ]; simp)
    have hstep1 : num / den ≤ (-(num2 : ℝ) / 100000) / ((d2l : ℝ) / 100000) :=
      (div_le_div_of_nonneg_right hnum hden_pos.le).trans (div_le_div_of_nonneg_left (by linarith) hd2lR hd1)
    have hstep2 : (-(num2 : ℝ) / 100000) / ((d2l : ℝ) / 100000) = ((-num2 * 100000 : ℤ) : ℝ) / (d2l : ℝ) / 100000 := by
      push_cast; field_simp [hd2lR.ne']
    have hc := div_le_cdivZ (a := -num2 * 100000) hd2l
    linarith [hstep1, hstep2, hc]

private theorem checkL4Neg5_sound {xloN : ℕ} {r0 r1 r2 r3 r4 : ℤ × ℤ} {x R0 R1 R2 R3 R4 : ℝ}
    (hchk : checkL4Neg5 xloN r0 r1 r2 r3 r4 = true)
    (hx : (xloN : ℝ) / 100000 ≤ x)
    (h0 : (r0.1 : ℝ) / 100000 ≤ R0 ∧ R0 ≤ (r0.2 : ℝ) / 100000)
    (h1 : (r1.1 : ℝ) / 100000 ≤ R1 ∧ R1 ≤ (r1.2 : ℝ) / 100000)
    (h2 : (r2.1 : ℝ) / 100000 ≤ R2 ∧ R2 ≤ (r2.2 : ℝ) / 100000)
    (h3 : (r3.1 : ℝ) / 100000 ≤ R3 ∧ R3 ≤ (r3.2 : ℝ) / 100000)
    (h4 : (r4.1 : ℝ) / 100000 ≤ R4 ∧ R4 ≤ (r4.2 : ℝ) / 100000) :
    -16 * x + (R4 / (1 + R0) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R0) ^ 2 +
      12 * R2 * R1 ^ 2 / (1 + R0) ^ 3 - 6 * R1 ^ 4 / (1 + R0) ^ 4) ≤ 0 := by
  unfold checkL4Neg5 at hchk; dsimp only at hchk
  set P : ℤ := 100000
  set d1l := P + r0.1; set d1h := P + r0.2
  by_cases hd1l_ok : intLeB 50000 d1l = true
  · simp only [hd1l_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hd1l_50 : 50000 ≤ d1l := intLeB_spec hd1l_ok
    have hd1l_pos : (0 : ℤ) < d1l := by linarith
    have hd1lR : (0 : ℝ) < (d1l : ℝ) / 100000 := by
      have : (50000 : ℝ) ≤ (d1l : ℝ) := by exact_mod_cast hd1l_50
      linarith
    have h1R_lo : (d1l : ℝ) / 100000 ≤ 1 + R0 := by dsimp only [d1l, P]; push_cast; linarith [h0.1]
    have h1R_hi : 1 + R0 ≤ (d1h : ℝ) / 100000 := by dsimp only [d1h, P]; push_cast; linarith [h0.2]
    have h1R_pos : 0 < 1 + R0 := lt_of_lt_of_le hd1lR h1R_lo
    have hd1h_pos : (0 : ℤ) < d1h := by
      have : (0 : ℝ) < (d1h : ℝ) / 100000 := lt_of_lt_of_le h1R_pos h1R_hi
      have : (0 : ℝ) < (d1h : ℝ) := by linarith
      exact_mod_cast this
    have hP_pos : (0 : ℤ) < P := by dsimp only [P]; norm_num
    have hsq_lo : ∀ (a b : ℤ) (v : ℝ), (a : ℝ) / 100000 ≤ v → v ≤ (b : ℝ) / 100000 →
        ((if intLeB a 0 && intLeB 0 b then 0 else intMin (a * a) (b * b) / P : ℤ) : ℝ) / 100000 ≤ v ^ 2 := by
      intro a b v hv1 hv2
      split_ifs with hz
      · simp; exact sq_nonneg v
      · have hcase : 0 ≤ (a : ℝ) / 100000 ∨ (b : ℝ) / 100000 ≤ 0 := by
          by_contra hboth; push Not at hboth
          have ha0 : a ≤ 0 := by exact_mod_cast (by linarith : (a : ℝ) ≤ 0)
          have hb0 : 0 ≤ b := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (b : ℝ))
          have h1 : intLeB a 0 = true := by unfold intLeB; rw [zero_sub, Int.toNat_of_nonneg (by linarith)]; simp
          have h2 : intLeB 0 b = true := by unfold intLeB; rw [sub_zero, Int.toNat_of_nonneg hb0]; simp
          exact hz (by simp [h1, h2])
        have hmn := intMin_le (a * a) (b * b)
        have hf := fdivZ_le_div (a := intMin (a * a) (b * b)) hP_pos
        rcases hcase with ha0 | hb0
        · have hvsq : ((a : ℝ) / 100000) ^ 2 ≤ v ^ 2 := by nlinarith
          have h1 : ((intMin (a * a) (b * b) : ℤ) : ℝ) ≤ (a : ℝ) * (a : ℝ) := by exact_mod_cast hmn.1
          dsimp only [P] at hf; push_cast at hf; linarith
        · have hvsq : ((b : ℝ) / 100000) ^ 2 ≤ v ^ 2 := by nlinarith
          have h1 : ((intMin (a * a) (b * b) : ℤ) : ℝ) ≤ (b : ℝ) * (b : ℝ) := by exact_mod_cast hmn.2
          dsimp only [P] at hf; push_cast at hf; linarith
    have hsq_hi : ∀ (a b : ℤ) (v : ℝ), (a : ℝ) / 100000 ≤ v → v ≤ (b : ℝ) / 100000 →
        v ^ 2 ≤ (cdivZ (intMax (a * a) (b * b)) P : ℝ) / 100000 := by
      intro a b v hv1 hv2
      have hmx := le_intMax (a * a) (b * b)
      have hc := div_le_cdivZ (a := intMax (a * a) (b * b)) hP_pos
      have hvsq : v ^ 2 ≤ ((a : ℝ) / 100000) ^ 2 ∨ v ^ 2 ≤ ((b : ℝ) / 100000) ^ 2 := by
        by_cases hv0 : 0 ≤ v
        · right; nlinarith
        · left; nlinarith
      dsimp only [P] at hc; push_cast at hc
      rcases hvsq with hL | hR
      · have h1 : (a : ℝ) * (a : ℝ) ≤ ((intMax (a * a) (b * b) : ℤ) : ℝ) := by exact_mod_cast hmx.1
        linarith
      · have h1 : (b : ℝ) * (b : ℝ) ≤ ((intMax (a * a) (b * b) : ℤ) : ℝ) := by exact_mod_cast hmx.2
        linarith
    have ht1 := checkL4Neg5_div_ub r4.2 d1l d1h R4 (1 + R0) hd1l_pos hd1h_pos h4.2 h1R_lo h1R_hi
    have hp31 := (mulIv5_sound h3.1 h3.2 h1.1 h1.2).1
    have hr2sq := hsq_lo r2.1 r2.2 R2 h2.1 h2.2
    set p31 := intMin (intMin (r3.1 * r1.1) (r3.1 * r1.2)) (intMin (r3.2 * r1.1) (r3.2 * r1.2)) / P
    set r2sq := if intLeB r2.1 0 && intLeB 0 r2.2 then 0 else intMin (r2.1 * r2.1) (r2.2 * r2.2) / P
    set num2 := 4 * p31 + 3 * r2sq
    set d2l := (d1l * d1l) / P; set d2h := cdivZ (d1h * d1h) P
    have hd2l_ge : 25000 ≤ d2l := by
      dsimp only [d2l, P]
      have hdm := Int.emod_add_mul_ediv (d1l * d1l) 100000
      have hlt := Int.emod_lt_of_pos (d1l * d1l) (by norm_num : (0 : ℤ) < 100000)
      nlinarith [mul_comm (100000 : ℤ) ((d1l * d1l) / 100000)]
    have hd2l_pos : 0 < d2l := by linarith
    have hd2h_pos : 0 < d2h := by
      have hc := div_le_cdivZ (a := d1h * d1h) hP_pos
      have : (0 : ℝ) < (d2h : ℝ) := by
        dsimp only [d2h]; have : (0 : ℝ) < ((d1h * d1h : ℤ) : ℝ) / (P : ℝ) := by dsimp only [P]; positivity
        linarith
      exact_mod_cast this
    have hd2_lo : (d2l : ℝ) / 100000 ≤ (1 + R0) ^ 2 := by
      have hf := fdivZ_le_div (a := d1l * d1l) hP_pos
      dsimp only [d2l, P] at hf ⊢; push_cast at hf ⊢; nlinarith
    have hd2_hi : (1 + R0) ^ 2 ≤ (d2h : ℝ) / 100000 := by
      have hc := div_le_cdivZ (a := d1h * d1h) hP_pos
      dsimp only [d2h, P] at hc ⊢; push_cast at hc ⊢; nlinarith
    have hp31' : (p31 : ℝ) / 100000 ≤ R3 * R1 := by
      have heq : p31 = (mulIv5 r3.1 r3.2 r1.1 r1.2).1 := rfl
      rw [heq]; exact hp31
    have hnum2_ub : -(4 * R3 * R1 + 3 * R2 ^ 2) ≤ -(num2 : ℝ) / 100000 := by
      dsimp only [num2]; push_cast; linarith [hp31', hr2sq]
    set r1sqL := if intLeB r1.1 0 && intLeB 0 r1.2 then 0 else intMin (r1.1 * r1.1) (r1.2 * r1.2) / P
    set r1sqH := cdivZ (intMax (r1.1 * r1.1) (r1.2 * r1.2)) P
    have hr1L := hsq_lo r1.1 r1.2 R1 h1.1 h1.2
    have hr1H := hsq_hi r1.1 r1.2 R1 h1.1 h1.2
    have h12_ub := (mulIv5_sound (by push_cast; linarith [h2.1] : ((12 * r2.1 : ℤ) : ℝ) / 100000 ≤ 12 * R2)
      (by push_cast; linarith [h2.2] : 12 * R2 ≤ ((12 * r2.2 : ℤ) : ℝ) / 100000) hr1L hr1H).2
    set d3l := (d2l * d1l) / P; set d3h := cdivZ (d2h * d1h) P
    have hd3l_pos : 0 < d3l := by
      dsimp only [d3l, P]
      have hdm := Int.emod_add_mul_ediv (d2l * d1l) 100000
      have hlt := Int.emod_lt_of_pos (d2l * d1l) (by norm_num : (0 : ℤ) < 100000)
      nlinarith [mul_comm (100000 : ℤ) ((d2l * d1l) / 100000)]
    have hd3h_pos : 0 < d3h := by
      have hc := div_le_cdivZ (a := d2h * d1h) hP_pos
      have : (0 : ℝ) < (d3h : ℝ) := by
        dsimp only [d3h]; have : (0 : ℝ) < ((d2h * d1h : ℤ) : ℝ) / (P : ℝ) := by dsimp only [P]; positivity
        linarith
      exact_mod_cast this
    have hd3_lo : (d3l : ℝ) / 100000 ≤ (1 + R0) ^ 3 := by
      have hf := fdivZ_le_div (a := d2l * d1l) hP_pos
      dsimp only [d3l, P] at hf ⊢; push_cast at hf ⊢
      have h12 : ((d2l : ℝ) / 100000) * ((d1l : ℝ) / 100000) ≤ (1 + R0) ^ 2 * (1 + R0) :=
        mul_le_mul hd2_lo h1R_lo hd1lR.le (sq_nonneg _)
      have h3 : (1 + R0) ^ 2 * (1 + R0) = (1 + R0) ^ 3 := by ring
      linarith
    have hd3_hi : (1 + R0) ^ 3 ≤ (d3h : ℝ) / 100000 := by
      have hc := div_le_cdivZ (a := d2h * d1h) hP_pos
      dsimp only [d3h, P] at hc ⊢; push_cast at hc ⊢
      have h12 : (1 + R0) ^ 2 * (1 + R0) ≤ ((d2h : ℝ) / 100000) * ((d1h : ℝ) / 100000) :=
        mul_le_mul hd2_hi h1R_hi h1R_pos.le (by positivity)
      have h3 : (1 + R0) ^ 2 * (1 + R0) = (1 + R0) ^ 3 := by ring
      linarith
    set num3 := cdivZ (intMax (intMax (12 * r2.1 * r1sqL) (12 * r2.1 * r1sqH))
      (intMax (12 * r2.2 * r1sqL) (12 * r2.2 * r1sqH))) P
    have hnum3_ub : 12 * R2 * R1 ^ 2 ≤ (num3 : ℝ) / 100000 := by
      have heq : num3 = (mulIv5 (12 * r2.1) (12 * r2.2) r1sqL r1sqH).2 := rfl
      rw [heq]; exact h12_ub
    have ht3 := checkL4Neg5_div_ub num3 d3l d3h (12 * R2 * R1 ^ 2) ((1 + R0) ^ 3) hd3l_pos hd3h_pos
      hnum3_ub hd3_lo hd3_hi
    have ht2' := checkL4Neg5_div_ub_neg num2 d2l d2h (-(4 * R3 * R1 + 3 * R2 ^ 2)) ((1 + R0) ^ 2)
      hd2l_pos hd2h_pos hnum2_ub hd2_lo hd2_hi
    have hsum_le : ((if intLeB 0 r4.2 then cdivZ (r4.2 * P) d1l else cdivZ (r4.2 * P) d1h) +
        (if intLeB 0 num2 then cdivZ (-num2 * P) d2h else cdivZ (-num2 * P) d2l) +
        (if intLeB 0 num3 then cdivZ (num3 * P) d3l else cdivZ (num3 * P) d3h) : ℤ) ≤ 16 * (xloN : ℤ) :=
      intLeB_spec hchk
    have hsumR : (((if intLeB 0 r4.2 then cdivZ (r4.2 * P) d1l else cdivZ (r4.2 * P) d1h : ℤ) : ℝ) +
        ((if intLeB 0 num2 then cdivZ (-num2 * P) d2h else cdivZ (-num2 * P) d2l : ℤ) : ℝ) +
        ((if intLeB 0 num3 then cdivZ (num3 * P) d3l else cdivZ (num3 * P) d3h : ℤ) : ℝ)) / 100000 ≤
        16 * ((xloN : ℝ) / 100000) := by
      have hR : (((if intLeB 0 r4.2 then cdivZ (r4.2 * P) d1l else cdivZ (r4.2 * P) d1h : ℤ) +
          (if intLeB 0 num2 then cdivZ (-num2 * P) d2h else cdivZ (-num2 * P) d2l : ℤ) +
          (if intLeB 0 num3 then cdivZ (num3 * P) d3l else cdivZ (num3 * P) d3h : ℤ) : ℤ) : ℝ) ≤
          (16 * (xloN : ℤ) : ℤ) := by exact_mod_cast hsum_le
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hR; linarith
    have ht4 : 0 ≤ 6 * R1 ^ 4 / (1 + R0) ^ 4 := div_nonneg (by positivity) (pow_nonneg h1R_pos.le 4)
    have hrew : R4 / (1 + R0) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R0) ^ 2 =
        R4 / (1 + R0) + (-(4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R0) ^ 2) := by ring
    dsimp only [P] at hsumR
    linarith [ht1, ht2', ht3, ht4, hrew, hsumR, hx]
  · simp only [Bool.eq_false_iff.mpr hd1l_ok, Bool.not_false, ↓reduceIte] at hchk; simp at hchk

private theorem sumPrefixBox5_sound {D : ℕ} {χZ : ℤ → ℤ} {ε : CharParity} {isOdd : Bool}
    (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    {j xloN xhiN enLoL enHiL enLoR enHiR : ℕ}
    (hL1 : (enLoL : ℝ) / 100000 ≤ Real.exp (-((xloN : ℝ) / 100000)))
    (hL2 : Real.exp (-((xloN : ℝ) / 100000)) ≤ (enHiL : ℝ) / 100000)
    (hR1 : (enLoR : ℝ) / 100000 ≤ Real.exp (-((xhiN : ℝ) / 100000)))
    (hR2 : Real.exp (-((xhiN : ℝ) / 100000)) ≤ (enHiR : ℝ) / 100000)
    {u : ℝ} (hx1 : (xloN : ℝ) / 100000 ≤ charXVar D u) (hx2 : charXVar D u ≤ (xhiN : ℝ) / 100000) :
    ∀ (vals : List ℤ) (k : ℕ) (res : ℤ × ℤ),
      sumPrefixBox5 isOdd j xloN xhiN enLoL enHiL enLoR enHiR k vals = some res →
      (∀ i : ℕ, i < vals.length → χZ ((k + i + 2 : ℕ) : ℤ) = vals.getD i 0) →
      (res.1 : ℝ) / 100000 ≤ (∑ i ∈ Finset.range vals.length, charRTerm D χZ ε j (k + i) u) ∧
      (∑ i ∈ Finset.range vals.length, charRTerm D χZ ε j (k + i) u) ≤ (res.2 : ℝ) / 100000
  | [], k, res, hEq, _ => by simp [sumPrefixBox5] at hEq; subst hEq; simp
  | c :: cs, k, res, hEq, hvals => by
    unfold sumPrefixBox5 at hEq
    cases hrec : sumPrefixBox5 isOdd j xloN xhiN enLoL enHiL enLoR enHiR (k + 1) cs with
    | none => simp [hrec] at hEq
    | some acc =>
      simp only [hrec] at hEq
      have hih := sumPrefixBox5_sound hodd hL1 hL2 hR1 hR2 hx1 hx2 cs (k + 1) acc hrec
        (fun i hi => by
          have := hvals (i + 1) (Nat.succ_lt_succ hi)
          simpa [add_assoc, add_comm, add_left_comm] using this)
      have hsum_split : (∑ i ∈ Finset.range (c :: cs).length, charRTerm D χZ ε j (k + i) u) =
          charRTerm D χZ ε j k u + ∑ i ∈ Finset.range cs.length, charRTerm D χZ ε j (k + 1 + i) u := by
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero, add_comm (charRTerm D χZ ε j k u)]
        congr 1; exact Finset.sum_congr rfl fun i _ => by congr 1; ring
      have hc0 : χZ ((k + 2 : ℕ) : ℤ) = c := by simpa using hvals 0 (Nat.succ_pos _)
      have hw_eq : charWeight ε (k + 2) = (((if isOdd then ((k + 2 : ℕ) : ℤ) else 1 : ℤ)) : ℝ) := by
        rcases hodd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [charWeight]
      have hsgn_eq : (c : ℝ) * (-1 : ℝ) ^ j = (((match j % 2 with | 1 => -c | _ => c : ℤ)) : ℝ) := by
        have hdm := Nat.div_add_mod j 2
        have hlt := Nat.mod_lt j (by norm_num : 0 < 2)
        rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
        · have hm0 : j % 2 = 0 := Nat.lt_one_iff.mp h0
          simp only [hm0]
          rw [show j = 2 * (j / 2) by linarith, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]
        · simp only [h1]
          rw [show j = 2 * (j / 2) + 1 by linarith, pow_succ, pow_mul,
            show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, Int.cast_neg]; ring
      have ha_eq : charAShift k = (((k + 2) ^ 2 - 1 : ℕ) : ℝ) := by
        unfold charAShift
        have h1 : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow 2 (k + 2) (Nat.succ_pos _)
        rw [Nat.cast_sub h1]; push_cast; ring
      set sgn : ℤ := match j % 2 with | 1 => -c | _ => c
      set w : ℤ := if isOdd then ((k + 2 : ℕ) : ℤ) else 1
      have hterm_eq : charRTerm D χZ ε j k u =
          (sgn : ℝ) * (w : ℝ) * gPolya j ((((k + 2) ^ 2 - 1 : ℕ) : ℝ) * charXVar D u) := by
        unfold charRTerm gPolya; rw [hc0, hw_eq, ← ha_eq]; linear_combination
          (w : ℝ) * polyaEPoly j (charAShift k * charXVar D u) * Real.exp (-(charAShift k * charXVar D u)) * hsgn_eq
      have hw_nn : (0 : ℝ) ≤ (w : ℝ) := by dsimp only [w]; split_ifs <;> positivity
      cases hs : sgn with
      | ofNat n =>
        cases n with
        | zero =>
          simp only [hs, Option.some.injEq] at hEq; subst hEq
          have ht0 : charRTerm D χZ ε j k u = 0 := by rw [hterm_eq, hs]; simp
          rw [hsum_split, ht0, zero_add]; exact hih
        | succ m =>
          simp only [hs] at hEq
          cases hg : gBoxIv5 j ((k + 2) ^ 2 - 1) xloN xhiN enLoL enHiL enLoR enHiR with
          | none => simp [hg] at hEq
          | some gp =>
            simp only [hg] at hEq
            have hgb := gBoxIv5_sound hg hL1 hL2 hR1 hR2 hx1 hx2
            have hpos_b : intLeB 0 (Int.ofNat (m + 1)) = true := by unfold intLeB; simp
            simp only [hpos_b, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
            have hs_nn : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ)) * (w : ℝ) := mul_nonneg (Nat.cast_nonneg _) hw_nn
            rw [hsum_split, hterm_eq, hs]
            simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast]
            constructor <;> nlinarith [hih.1, hih.2, hgb.1, hgb.2]
      | negSucc m =>
        simp only [hs] at hEq
        cases hg : gBoxIv5 j ((k + 2) ^ 2 - 1) xloN xhiN enLoL enHiL enLoR enHiR with
        | none => simp [hg] at hEq
        | some gp =>
          simp only [hg] at hEq
          have hgb := gBoxIv5_sound hg hL1 hL2 hR1 hR2 hx1 hx2
          have hneg_b : intLeB 0 (Int.negSucc m) = false := by
            unfold intLeB; rw [sub_zero]; simp only [Int.toNat_negSucc, Nat.cast_zero, beq_eq_false_iff_ne]
            intro h; exact Int.negSucc_ne_zero m h.symm
          simp only [hneg_b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
          have hs_np : -(((m : ℝ) + 1)) * (w : ℝ) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
          rw [hsum_split, hterm_eq, hs]; push_cast
          constructor <;> nlinarith [hih.1, hih.2, hgb.1, hgb.2]

private theorem charL4_nonpos_of_single_box5 {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool}
    (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    (vals : List ℤ) (hvals : ∀ i : ℕ, i < vals.length → χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0)
    (p0 p1 p2 p3 p4 : ℤ) {u : ℝ} (hu : -(1 / 10 : ℝ) < u) {xlo xhi : ℕ}
    (hbox : checkTuranBox5 isOdd vals p0 p1 p2 p3 p4 xlo xhi = true)
    (hx1 : (xlo : ℝ) / 100000 ≤ charXVar D u) (hx2 : charXVar D u ≤ (xhi : ℝ) / 100000)
    (htl : |∑' m : ℕ, charRTerm D χZ ε 0 (m + vals.length) u| ≤ (p0 : ℝ) / 100000 ∧
      |∑' m : ℕ, charRTerm D χZ ε 1 (m + vals.length) u| ≤ (p1 : ℝ) / 100000 ∧
      |∑' m : ℕ, charRTerm D χZ ε 2 (m + vals.length) u| ≤ (p2 : ℝ) / 100000 ∧
      |∑' m : ℕ, charRTerm D χZ ε 3 (m + vals.length) u| ≤ (p3 : ℝ) / 100000 ∧
      |∑' m : ℕ, charRTerm D χZ ε 4 (m + vals.length) u| ≤ (p4 : ℝ) / 100000) :
    -16 * charXVar D u + charLog1RDeriv4 D χZ ε u ≤ 0 := by
  unfold checkTuranBox5 at hbox; dsimp only at hbox
  by_cases hok : (intLeB (xlo : ℤ) (xhi : ℤ) && intLeB (xhi : ℤ) 200000) = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbox
    have hok12 := Bool.and_eq_true_iff.mp hok
    have hxlo_200 : xlo ≤ 200000 := le_trans (by exact_mod_cast intLeB_spec hok12.1) (by exact_mod_cast intLeB_spec hok12.2)
    have hxhi_200 : xhi ≤ 200000 := by exact_mod_cast intLeB_spec hok12.2
    have heL := expNegPt5_sound hxlo_200
    have heR := expNegPt5_sound hxhi_200
    cases h0 : sumPrefixBox5 isOdd 0 xlo xhi (expNegPt5 xlo).1 (expNegPt5 xlo).2 (expNegPt5 xhi).1 (expNegPt5 xhi).2 0 vals with
    | none => simp [h0] at hbox
    | some r0 =>
    cases h1 : sumPrefixBox5 isOdd 1 xlo xhi (expNegPt5 xlo).1 (expNegPt5 xlo).2 (expNegPt5 xhi).1 (expNegPt5 xhi).2 0 vals with
    | none => simp [h0, h1] at hbox
    | some r1 =>
    cases h2 : sumPrefixBox5 isOdd 2 xlo xhi (expNegPt5 xlo).1 (expNegPt5 xlo).2 (expNegPt5 xhi).1 (expNegPt5 xhi).2 0 vals with
    | none => simp [h0, h1, h2] at hbox
    | some r2 =>
    cases h3 : sumPrefixBox5 isOdd 3 xlo xhi (expNegPt5 xlo).1 (expNegPt5 xlo).2 (expNegPt5 xhi).1 (expNegPt5 xhi).2 0 vals with
    | none => simp [h0, h1, h2, h3] at hbox
    | some r3 =>
    cases h4 : sumPrefixBox5 isOdd 4 xlo xhi (expNegPt5 xlo).1 (expNegPt5 xlo).2 (expNegPt5 xhi).1 (expNegPt5 xhi).2 0 vals with
    | none => simp [h0, h1, h2, h3, h4] at hbox
    | some r4 =>
      simp only [h0, h1, h2, h3, h4] at hbox
      have hs0 := sumPrefixBox5_sound hodd heL.1 heL.2 heR.1 heR.2 hx1 hx2 vals 0 r0 h0 (by simpa using hvals)
      have hs1 := sumPrefixBox5_sound hodd heL.1 heL.2 heR.1 heR.2 hx1 hx2 vals 0 r1 h1 (by simpa using hvals)
      have hs2 := sumPrefixBox5_sound hodd heL.1 heL.2 heR.1 heR.2 hx1 hx2 vals 0 r2 h2 (by simpa using hvals)
      have hs3 := sumPrefixBox5_sound hodd heL.1 heL.2 heR.1 heR.2 hx1 hx2 vals 0 r3 h3 (by simpa using hvals)
      have hs4 := sumPrefixBox5_sound hodd heL.1 heL.2 heR.1 heR.2 hx1 hx2 vals 0 r4 h4 (by simpa using hvals)
      have hcomb : ∀ (j : ℕ) (rj : ℤ × ℤ) (pj : ℤ),
          ((rj.1 : ℝ) / 100000 ≤ ∑ i ∈ Finset.range vals.length, charRTerm D χZ ε j (0 + i) u ∧
           (∑ i ∈ Finset.range vals.length, charRTerm D χZ ε j (0 + i) u) ≤ (rj.2 : ℝ) / 100000) →
          |∑' m : ℕ, charRTerm D χZ ε j (m + vals.length) u| ≤ (pj : ℝ) / 100000 →
          (((rj.1 - pj : ℤ) : ℝ) / 100000 ≤ charRSeries D χZ ε j u ∧
            charRSeries D χZ ε j u ≤ ((rj.2 + pj : ℤ) : ℝ) / 100000) := fun j rj pj hpre hta => by
        rw [charRSeries_split_prefix hD2 hlift ε j vals.length hu]
        simp only [zero_add] at hpre
        have hab := abs_le.mp hta
        push_cast; constructor <;> linarith [hpre.1, hpre.2]
      unfold charLog1RDeriv4
      exact checkL4Neg5_sound hbox hx1 (hcomb 0 r0 p0 hs0 htl.1) (hcomb 1 r1 p1 hs1 htl.2.1)
        (hcomb 2 r2 p2 hs2 htl.2.2.1) (hcomb 3 r3 p3 hs3 htl.2.2.2.1) (hcomb 4 r4 p4 hs4 htl.2.2.2.2)
  · simp only [Bool.eq_false_iff.mpr hok, Bool.not_false, ↓reduceIte] at hbox; simp at hbox

/-- **`GRH7e` Box-Chain Soundness Theorem:**
    A single `rfl`-verified `checkTuranChain5` certifies `-16 x + charLog1RDeriv4 ≤ 0` on the ENTIRE
    interval `x ∈ [x_first / 10^5, x_last / 10^5]`! -/
theorem charL4_nonpos_of_chain5 {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool}
    (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    (vals : List ℤ) (hvals : ∀ i : ℕ, i < vals.length → χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0)
    (p0 p1 p2 p3 p4 : ℤ)
    {u : ℝ} (hu : -(1 / 10 : ℝ) < u)
    (htails :
      |∑' m : ℕ, charRTerm D χZ ε 0 (m + vals.length) u| ≤ (p0 : ℝ) / 100000 ∧
      |∑' m : ℕ, charRTerm D χZ ε 1 (m + vals.length) u| ≤ (p1 : ℝ) / 100000 ∧
      |∑' m : ℕ, charRTerm D χZ ε 2 (m + vals.length) u| ≤ (p2 : ℝ) / 100000 ∧
      |∑' m : ℕ, charRTerm D χZ ε 3 (m + vals.length) u| ≤ (p3 : ℝ) / 100000 ∧
      |∑' m : ℕ, charRTerm D χZ ε 4 (m + vals.length) u| ≤ (p4 : ℝ) / 100000) :
    ∀ (xs : List ℕ) (a b : ℕ),
      xs.head? = some a → xs.getLast? = some b →
      checkTuranChain5 isOdd vals p0 p1 p2 p3 p4 xs = true →
      (a : ℝ) / 100000 ≤ charXVar D u → charXVar D u ≤ (b : ℝ) / 100000 →
      -16 * charXVar D u + charLog1RDeriv4 D χZ ε u ≤ 0
  | [], _, _, ha, _, _, _, _ => by simp at ha
  | [_], _, _, _, _, hchk, _, _ => by simp [checkTuranChain5] at hchk
  | [xlo, xhi], a, b, ha, hb, hchk, hx1, hx2 => by
    simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb; subst hb
    unfold checkTuranChain5 at hchk
    exact charL4_nonpos_of_single_box5 hD2 hlift hodd vals hvals p0 p1 p2 p3 p4 hu hchk hx1 hx2 htails
  | xlo :: xhi :: z :: rest, a, b, ha, hb, hchk, hx1, hx2 => by
    simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
    unfold checkTuranChain5 at hchk
    have h12 := Bool.and_eq_true_iff.mp hchk
    by_cases hle : charXVar D u ≤ (xhi : ℝ) / 100000
    · exact charL4_nonpos_of_single_box5 hD2 hlift hodd vals hvals p0 p1 p2 p3 p4 hu h12.1 hx1 hle htails
    · have hgt : (xhi : ℝ) / 100000 ≤ charXVar D u := le_of_not_ge hle
      have hb' : (xhi :: z :: rest).getLast? = some b := by simpa using hb
      exact charL4_nonpos_of_chain5 hD2 hlift hodd vals hvals p0 p1 p2 p3 p4 hu htails
        (xhi :: z :: rest) xhi b rfl hb' h12.2 hgt hx2

-- ============================================================================
-- SECTION 2: ONE-SHOT ANALYTIC TAIL CLOSER `charL4_nonpos_of_tail`
-- ============================================================================

/-- **One-Shot Analytic Tail Closer (`charL4_nonpos_of_tail`):**
    For any real character whose first nonzero perturbation term `k0 < K` has `χZ (k0 + 2) = -1`
    and `charAShift k0 * xmin ≥ 4.5` (where `E_4(z) > 0` so `charRTerm ... 4 k0 u ≤ 0` drops out!),
    this certifies `|R_0| ≤ B0`, `|R_1| ≤ B1`, AND `-16 x + charLog1RDeriv4 ≤ 0` for ALL `x ≥ xmin`! -/
theorem charL4_nonpos_of_tail {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) (ε : CharParity) (k0 K : ℕ) (hk0K : k0 < K)
    (hzeros : ∀ k : ℕ, k < K → k ≠ k0 → χZ ((k + 2 : ℕ) : ℤ) = 0)
    (hneg : χZ ((k0 + 2 : ℕ) : ℤ) = -1)
    {xmin e0 t0 t1 t2 t3 t4 : ℝ}
    (hz0_ge : (45 / 10 : ℝ) ≤ charAShift k0 * xmin)
    (he0 : Real.exp (-(charAShift k0 * xmin)) ≤ e0)
    {u : ℝ} (hu : -(1 / 10 : ℝ) < u) (hx : xmin ≤ charXVar D u)
    (ht0 : |∑' m : ℕ, charRTerm D χZ ε 0 (m + K) u| ≤ t0)
    (ht1 : |∑' m : ℕ, charRTerm D χZ ε 1 (m + K) u| ≤ t1)
    (ht2 : |∑' m : ℕ, charRTerm D χZ ε 2 (m + K) u| ≤ t2)
    (ht3 : |∑' m : ℕ, charRTerm D χZ ε 3 (m + K) u| ≤ t3)
    (ht4 : |∑' m : ℕ, charRTerm D χZ ε 4 (m + K) u| ≤ t4)
    (hB0_lt : charWeight ε (k0 + 2) * e0 + t0 < 1)
    (hmain : let z0 := charAShift k0 * xmin
      let w0 := charWeight ε (k0 + 2)
      let B0 := w0 * e0 + t0
      let B1 := w0 * (2 * z0 * e0) + t1
      let B2 := w0 * (4 * z0 ^ 2 * e0) + t2
      let B3 := w0 * (8 * z0 ^ 3 * e0) + t3
      t4 / (1 - B0) + 4 * B3 * B1 / (1 - B0) ^ 2 + 12 * B2 * B1 ^ 2 / (1 - B0) ^ 3 ≤ 16 * xmin) :
    let z0 := charAShift k0 * xmin
    let w0 := charWeight ε (k0 + 2)
    |charRSeries D χZ ε 0 u| ≤ w0 * e0 + t0 ∧
    |charRSeries D χZ ε 1 u| ≤ w0 * (2 * z0 * e0) + t1 ∧
    -16 * charXVar D u + charLog1RDeriv4 D χZ ε u ≤ 0 := by
  dsimp only at hmain ⊢
  set z0 := charAShift k0 * xmin
  set z := charAShift k0 * charXVar D u
  set w0 := charWeight ε (k0 + 2)
  have hw0_nn : 0 ≤ w0 := by cases ε <;> dsimp only [w0, charWeight] <;> positivity
  have ha0_pos : 0 < charAShift k0 := by linarith [(charAShift_props k0).1]
  have hz_ge : z0 ≤ z := mul_le_mul_of_nonneg_left hx ha0_pos.le
  have hz1 : 1 ≤ z := by linarith
  have hprefix_eq : ∀ j : ℕ, (∑ k ∈ Finset.range K, charRTerm D χZ ε j k u) = charRTerm D χZ ε j k0 u := fun j => by
    rw [Finset.sum_eq_single k0]
    · intro k hk hne
      unfold charRTerm; rw [hzeros k (Finset.mem_range.mp hk) hne]; simp
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk0K))
  have hk0_bd : ∀ j : ℕ, j ≤ 3 → ∀ (C : ℝ), (|polyaEPoly j z| ≤ C * z ^ j) → 0 ≤ C →
      |charRTerm D χZ ε j k0 u| ≤ w0 * (C * z0 ^ j * e0) := fun j hj C hE hC => by
    unfold charRTerm
    rw [hneg, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul, abs_of_nonneg hw0_nn, abs_of_pos (Real.exp_pos _)]
    have hj_le : (j : ℝ) ≤ z0 := by
      have h3 : (j : ℝ) ≤ 3 := by exact_mod_cast hj
      linarith
    have hanti := pow_mul_exp_neg_antitone j hj_le hz_ge
    have hze : z ^ j * Real.exp (-z) ≤ z0 ^ j * e0 :=
      hanti.trans (mul_le_mul_of_nonneg_left he0 (pow_nonneg (by linarith) j))
    calc w0 * |polyaEPoly j z| * Real.exp (-z)
        ≤ w0 * (C * z ^ j) * Real.exp (-z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hw0_nn) (Real.exp_pos _).le
      _ = w0 * C * (z ^ j * Real.exp (-z)) := by ring
      _ ≤ w0 * C * (z0 ^ j * e0) := mul_le_mul_of_nonneg_left hze (mul_nonneg hw0_nn hC)
      _ = w0 * (C * z0 ^ j * e0) := by ring
  have hR0_bd : |charRSeries D χZ ε 0 u| ≤ w0 * e0 + t0 := by
    rw [charRSeries_split_prefix hD2 hlift ε 0 K hu, hprefix_eq 0]
    have h0 := hk0_bd 0 (by norm_num) 1 (by simpa using polyaEPoly_abs_le_Bd 0 hz1) zero_le_one
    simp only [pow_zero, one_mul, mul_one] at h0
    exact (abs_add_le _ _).trans (add_le_add h0 ht0)
  have hR1_bd : |charRSeries D χZ ε 1 u| ≤ w0 * (2 * z0 * e0) + t1 := by
    rw [charRSeries_split_prefix hD2 hlift ε 1 K hu, hprefix_eq 1]
    have h1 := hk0_bd 1 (by norm_num) 2 (by simpa using polyaEPoly_abs_le_Bd 1 hz1) (by norm_num)
    simp only [pow_one] at h1
    exact (abs_add_le _ _).trans (add_le_add h1 ht1)
  have hR2_bd : |charRSeries D χZ ε 2 u| ≤ w0 * (4 * z0 ^ 2 * e0) + t2 := by
    rw [charRSeries_split_prefix hD2 hlift ε 2 K hu, hprefix_eq 2]
    have h2 := hk0_bd 2 (by norm_num) 4 (by simpa using polyaEPoly_abs_le_Bd 2 hz1) (by norm_num)
    exact (abs_add_le _ _).trans (add_le_add h2 ht2)
  have hR3_bd : |charRSeries D χZ ε 3 u| ≤ w0 * (8 * z0 ^ 3 * e0) + t3 := by
    rw [charRSeries_split_prefix hD2 hlift ε 3 K hu, hprefix_eq 3]
    have h3 := hk0_bd 3 (by norm_num) 8 (by simpa using polyaEPoly_abs_le_Bd 3 hz1) (by norm_num)
    exact (abs_add_le _ _).trans (add_le_add h3 ht3)
  have hR4_le : charRSeries D χZ ε 4 u ≤ t4 := by
    rw [charRSeries_split_prefix hD2 hlift ε 4 K hu, hprefix_eq 4]
    have hk0_neg : charRTerm D χZ ε 4 k0 u ≤ 0 := by
      unfold charRTerm; rw [hneg]
      simp only [Int.cast_neg, Int.cast_one, polyaEPoly]
      have hfac : z ^ 3 - 6 * z ^ 2 + 7 * z - 1 = (z - 45 / 10) * (z ^ 2 - 15 / 10 * z + 25 / 100) + 125 / 1000 := by ring
      have hq : 0 ≤ z ^ 2 - 15 / 10 * z + 25 / 100 := by nlinarith
      have hE4 : 0 ≤ 16 * z ^ 4 - 96 * z ^ 3 + 112 * z ^ 2 - 16 * z := by
        have hmul : 16 * z ^ 4 - 96 * z ^ 3 + 112 * z ^ 2 - 16 * z = 16 * z * (z ^ 3 - 6 * z ^ 2 + 7 * z - 1) := by ring
        rw [hmul, hfac]; exact mul_nonneg (by linarith) (by nlinarith)
      have h4p : (-1 : ℝ) ^ 4 = 1 := by norm_num
      rw [h4p]
      nlinarith [mul_nonneg (mul_nonneg hw0_nn hE4) (Real.exp_pos (-z)).le]
    linarith [(abs_le.mp ht4).2]
  refine ⟨hR0_bd, hR1_bd, ?_⟩
  set B0 := w0 * e0 + t0
  set B1 := w0 * (2 * z0 * e0) + t1
  set B2 := w0 * (4 * z0 ^ 2 * e0) + t2
  set B3 := w0 * (8 * z0 ^ 3 * e0) + t3
  have h1B0 : 0 < 1 - B0 := by linarith
  have h1R0_ge : 1 - B0 ≤ 1 + charRSeries D χZ ε 0 u := by linarith [(abs_le.mp hR0_bd).1]
  have h1R0_pos : 0 < 1 + charRSeries D χZ ε 0 u := lt_of_lt_of_le h1B0 h1R0_ge
  have ht4_nn : 0 ≤ t4 := (abs_nonneg _).trans ht4
  have hB1_nn : 0 ≤ B1 := (abs_nonneg _).trans hR1_bd
  have hB2_nn : 0 ≤ B2 := (abs_nonneg _).trans hR2_bd
  have hB3_nn : 0 ≤ B3 := (abs_nonneg _).trans hR3_bd
  unfold charLog1RDeriv4
  have h1 : charRSeries D χZ ε 4 u / (1 + charRSeries D χZ ε 0 u) ≤ t4 / (1 - B0) :=
    (div_le_div_of_nonneg_right hR4_le h1R0_pos.le).trans (div_le_div_of_nonneg_left ht4_nn h1B0 h1R0_ge)
  have h2 : -(4 * charRSeries D χZ ε 3 u * charRSeries D χZ ε 1 u + 3 * charRSeries D χZ ε 2 u ^ 2) /
      (1 + charRSeries D χZ ε 0 u) ^ 2 ≤ 4 * B3 * B1 / (1 - B0) ^ 2 := by
    have hnum : -(4 * charRSeries D χZ ε 3 u * charRSeries D χZ ε 1 u + 3 * charRSeries D χZ ε 2 u ^ 2) ≤ 4 * B3 * B1 := by
      have hab : |charRSeries D χZ ε 3 u * charRSeries D χZ ε 1 u| ≤ B3 * B1 := by
        rw [abs_mul]; exact mul_le_mul hR3_bd hR1_bd (abs_nonneg _) hB3_nn
      linarith [(abs_le.mp hab).1, sq_nonneg (charRSeries D χZ ε 2 u)]
    exact (div_le_div_of_nonneg_right hnum (sq_pos_of_pos h1R0_pos).le).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1B0) (pow_le_pow_left₀ h1B0.le h1R0_ge 2))
  have h3 : 12 * charRSeries D χZ ε 2 u * charRSeries D χZ ε 1 u ^ 2 / (1 + charRSeries D χZ ε 0 u) ^ 3 ≤
      12 * B2 * B1 ^ 2 / (1 - B0) ^ 3 := by
    have hnum : 12 * charRSeries D χZ ε 2 u * charRSeries D χZ ε 1 u ^ 2 ≤ 12 * B2 * B1 ^ 2 := by
      have hsq1 : charRSeries D χZ ε 1 u ^ 2 ≤ B1 ^ 2 := by
        rw [← sq_abs (charRSeries D χZ ε 1 u)]; exact pow_le_pow_left₀ (abs_nonneg _) hR1_bd 2
      have h2le : charRSeries D χZ ε 2 u ≤ B2 := (abs_le.mp hR2_bd).2
      have hmul : charRSeries D χZ ε 2 u * charRSeries D χZ ε 1 u ^ 2 ≤ B2 * B1 ^ 2 :=
        (mul_le_mul_of_nonneg_right h2le (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq1 hB2_nn)
      linarith
    exact (div_le_div_of_nonneg_right hnum (pow_pos h1R0_pos 3).le).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos h1B0 3) (pow_le_pow_left₀ h1B0.le h1R0_ge 3))
  have h4 : 0 ≤ 6 * charRSeries D χZ ε 1 u ^ 4 / (1 + charRSeries D χZ ε 0 u) ^ 4 :=
    div_nonneg (by positivity) (pow_nonneg h1R0_pos.le 4)
  have hrew : charRSeries D χZ ε 4 u / (1 + charRSeries D χZ ε 0 u) -
      (4 * charRSeries D χZ ε 3 u * charRSeries D χZ ε 1 u + 3 * charRSeries D χZ ε 2 u ^ 2) /
        (1 + charRSeries D χZ ε 0 u) ^ 2 =
      charRSeries D χZ ε 4 u / (1 + charRSeries D χZ ε 0 u) +
      -(4 * charRSeries D χZ ε 3 u * charRSeries D χZ ε 1 u + 3 * charRSeries D χZ ε 2 u ^ 2) /
        (1 + charRSeries D χZ ε 0 u) ^ 2 := by ring
  linarith [h1, h2, h3, h4, hrew, hmain, hx]

end

#print axioms polyaEPoly_abs_le_Bd
#print axioms char_tail_abs_le
#print axioms charL4_nonpos_of_chain5
#print axioms charL4_nonpos_of_tail

end ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranBoxEngine
