module

public import RiemannHypothesis.Research.HeckeLowWeightThetaKernelPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HeckeLowWeightThetaAndTuranBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranTailAndMono
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranBoxEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeLowWeightThetaKernelPrelims

/-! # Low-Weight Hecke `θ_{4k}` Box Verifier, All-`n` Degree-2 Turán (`k = 1, 2`) & `R5-GUARD-H2` -/

-- SECTION 1: HYBRID `10^8` / `10^5` INTERVAL VERIFIER FOR `L_k'''' ≤ 0`

private def expNeg4_8 (m : ℕ) : ℕ × ℕ := let e := expNegPt5 m; (e.1 ^ 4 / 10 ^ 12, (e.2 ^ 4 + 10 ^ 12 - 1) / 10 ^ 12)
private def ea8 (e8 : ℕ × ℕ) (a : ℕ) : ℕ × ℕ := let D := (10 ^ 8) ^ (a - 1); (e8.1 ^ a / D, (e8.2 ^ a + D - 1) / D)
private def divUb5 (nHi dLo dHi : ℤ) : ℤ := if intLeB 0 nHi then cdivZ (nHi * 100000) dLo else cdivZ (nHi * 100000) dHi

private def heckeTerm34 (j a xloN xhiN : ℕ) (eL eR : ℕ × ℕ) : Option (ℤ × ℤ) :=
  if intLeB 3 (a : ℤ) && intLeB (xloN : ℤ) (xhiN : ℤ) && intLeB 300000 (xloN : ℤ) then
    let eaL := ea8 eL a; let eaR := ea8 eR a; let epL := evalE5 j (a * xloN); let epR := evalE5 j (a * xhiN)
    if intLeB 0 epL.1 && intLeB 0 epR.1 then some ((epR.1 * (eaR.1 : ℤ)) / 100000000, cdivZ (epL.2 * (eaL.2 : ℤ)) 100000000) else none
  else none

private def heckePrefix4Iv5 (j xloN xhiN : ℕ) (eL eR : ℕ × ℕ) (c2 c4 c5 : ℤ) : Option (ℤ × ℤ) :=
  let s (v : ℤ) := if j % 2 = 1 then -v else v
  let addTerm (c : ℤ) (iv acc : ℤ × ℤ) := if intLeB 0 c then (acc.1 + c * iv.1, acc.2 + c * iv.2) else (acc.1 + c * iv.2, acc.2 + c * iv.1)
  match gBoxIv5 j 1 xloN xhiN (eL.1 / 1000) ((eL.2 + 999) / 1000) (eR.1 / 1000) ((eR.2 + 999) / 1000),
        heckeTerm34 j 3 xloN xhiN eL eR, heckeTerm34 j 4 xloN xhiN eL eR with
  | some iv1, some iv3, some iv4 => some (addTerm (s c2) iv1 (addTerm (s c4) iv3 (addTerm (s c5) iv4 (0, 0))))
  | _, _, _ => none

private def checkHeckeL4Neg5 (xloN : ℕ) (r0 r1 r2 r3 r4 : ℤ × ℤ) : Bool :=
  let d1l := 100000 + r0.1; let d1h := 100000 + r0.2; let d2 := mulIv5 d1l d1h d1l d1h
  let d3 := mulIv5 d2.1 d2.2 d1l d1h; let d4 := mulIv5 d2.1 d2.2 d2.1 d2.2
  if !(intLeB 1 d1l && intLeB 1 d2.1 && intLeB 1 d3.1 && intLeB 1 d4.1) then false else
    let r1sq := mulIv5 r1.1 r1.2 r1.1 r1.2; let r1sqL := intMax 0 r1sq.1; let r2sq := mulIv5 r2.1 r2.2 r2.1 r2.2
    let p31 := mulIv5 r3.1 r3.2 r1.1 r1.2; let p211 := mulIv5 (12 * r2.1) (12 * r2.2) r1sqL r1sq.2; let r1_4 := mulIv5 r1sqL r1sq.2 r1sqL r1sq.2
    intLeB (divUb5 r4.2 d1l d1h + divUb5 (-(4 * p31.1 + 3 * intMax 0 r2sq.1)) d2.1 d2.2 + divUb5 p211.2 d3.1 d3.2 + cdivZ (-6 * intMax 0 r1_4.1 * 100000) d4.2) (16 * (xloN : ℤ))

private def checkHeckeBox5 (c2 c4 c5 p0 p1 p2 p3 p4 : ℤ) (mlo mhi : ℕ) : Bool :=
  if !(intLeB (mlo : ℤ) (mhi : ℤ) && intLeB (mhi : ℤ) 200000) then false else
    let xloN := 4 * mlo; let xhiN := 4 * mhi; let eL := expNeg4_8 mlo; let eR := expNeg4_8 mhi
    match heckePrefix4Iv5 0 xloN xhiN eL eR c2 c4 c5, heckePrefix4Iv5 1 xloN xhiN eL eR c2 c4 c5, heckePrefix4Iv5 2 xloN xhiN eL eR c2 c4 c5,
          heckePrefix4Iv5 3 xloN xhiN eL eR c2 c4 c5, heckePrefix4Iv5 4 xloN xhiN eL eR c2 c4 c5 with
    | some r0, some r1, some r2, some r3, some r4 =>
      checkHeckeL4Neg5 xloN (r0.1 - p0, r0.2 + p0) (r1.1 - p1, r1.2 + p1) (r2.1 - p2, r2.2 + p2) (r3.1 - p3, r3.2 + p3) (r4.1 - p4, r4.2 + p4)
    | _, _, _, _, _ => false

private def checkHeckeChain5 (c2 c4 c5 p0 p1 p2 p3 p4 : ℤ) : List ℕ → Bool
  | [mlo, mhi] => checkHeckeBox5 c2 c4 c5 p0 p1 p2 p3 p4 mlo mhi
  | mlo :: mhi :: z :: rest => checkHeckeBox5 c2 c4 c5 p0 p1 p2 p3 p4 mlo mhi && checkHeckeChain5 c2 c4 c5 p0 p1 p2 p3 p4 (mhi :: z :: rest)
  | _ => false

private lemma evalE5_sound_local (j zN : ℕ) :
    let p := evalE5 j zN; (p.1 : ℝ) / 100000 ≤ polyaEPoly j ((zN : ℝ) / 100000) ∧ polyaEPoly j ((zN : ℝ) / 100000) ≤ (p.2 : ℝ) / 100000 := by
  set z : ℝ := (zN : ℝ) / 100000
  have mk : ∀ (num D : ℤ), 0 < D → (num : ℝ) / (D : ℝ) / 100000 = polyaEPoly j z →
      ((num / D : ℤ) : ℝ) / 100000 ≤ polyaEPoly j z ∧ polyaEPoly j z ≤ ((cdivZ num D : ℤ) : ℝ) / 100000 := fun num D hD heq =>
    ⟨(div_le_div_of_nonneg_right (fdivZ_le_div hD) (by norm_num)).trans_eq heq, heq.symm.trans_le (div_le_div_of_nonneg_right (div_le_cdivZ hD) (by norm_num))⟩
  rcases j with _ | _ | _ | _ | j'
  · simp [evalE5, polyaEPoly]
  · simp only [evalE5, polyaEPoly]; dsimp only [z]; constructor <;> (push_cast; linarith)
  · exact mk (4 * (zN : ℤ) ^ 2 - 4 * 100000 * (zN : ℤ)) 100000 (by norm_num) (by dsimp only [z, polyaEPoly]; push_cast; ring)
  · exact mk (8 * (zN : ℤ) ^ 3 - 24 * 100000 * (zN : ℤ) ^ 2 + 8 * 100000 ^ 2 * (zN : ℤ)) (100000 ^ 2) (by norm_num) (by dsimp only [z, polyaEPoly]; push_cast; ring)
  · exact mk (16 * (zN : ℤ) ^ 4 - 96 * 100000 * (zN : ℤ) ^ 3 + 112 * 100000 ^ 2 * (zN : ℤ) ^ 2 - 16 * 100000 ^ 3 * (zN : ℤ)) (100000 ^ 3) (by norm_num) (by dsimp only [z, polyaEPoly]; push_cast; ring)

private lemma expNeg4_8_sound {m : ℕ} (hm : m ≤ 200000) :
    let e := expNeg4_8 m
    (e.1 : ℝ) / 100000000 ≤ Real.exp (-(((4 * m : ℕ) : ℝ) / 100000)) ∧ Real.exp (-(((4 * m : ℕ) : ℝ) / 100000)) ≤ (e.2 : ℝ) / 100000000 := by
  dsimp only [expNeg4_8]; have h := expNegPt5_sound hm; set e := expNegPt5 m
  have hex : Real.exp (-(((4 * m : ℕ) : ℝ) / 100000)) = (Real.exp (-((m : ℝ) / 100000))) ^ 4 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h1 : ((e.1 ^ 4 / 10 ^ 12 : ℕ) : ℝ) / 100000000 ≤ ((e.1 : ℝ) / 100000) ^ 4 := by
    have hR : ((e.1 ^ 4 / 10 ^ 12 : ℕ) : ℝ) * (10 : ℝ) ^ 12 ≤ (e.1 : ℝ) ^ 4 := by exact_mod_cast Nat.div_mul_le_self _ _
    linarith [show ((e.1 : ℝ) / 100000) ^ 4 = (e.1 : ℝ) ^ 4 / 10 ^ 20 by ring]
  have h2 : ((e.2 : ℝ) / 100000) ^ 4 ≤ (((e.2 ^ 4 + 10 ^ 12 - 1) / 10 ^ 12 : ℕ) : ℝ) / 100000000 := by
    have hsub : e.2 ^ 4 + 10 ^ 12 - 1 = e.2 ^ 4 + (10 ^ 12 - 1) := Nat.add_sub_assoc (by norm_num : 1 ≤ 10 ^ 12) _
    have hmod := Nat.div_add_mod (e.2 ^ 4 + (10 ^ 12 - 1)) (10 ^ 12)
    have hlt : (e.2 ^ 4 + (10 ^ 12 - 1)) % 10 ^ 12 ≤ 10 ^ 12 - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by positivity))
    have hRN : e.2 ^ 4 ≤ ((e.2 ^ 4 + 10 ^ 12 - 1) / 10 ^ 12) * 10 ^ 12 := by
      rw [hsub]; linarith [mul_comm (10 ^ 12) ((e.2 ^ 4 + (10 ^ 12 - 1)) / 10 ^ 12)]
    have hR : (e.2 : ℝ) ^ 4 ≤ (((e.2 ^ 4 + 10 ^ 12 - 1) / 10 ^ 12 : ℕ) : ℝ) * (10 : ℝ) ^ 12 := by exact_mod_cast hRN
    linarith [show ((e.2 : ℝ) / 100000) ^ 4 = (e.2 : ℝ) ^ 4 / 10 ^ 20 by ring]
  rw [hex]; exact ⟨h1.trans (pow_le_pow_left₀ (by positivity) h.1 4), (pow_le_pow_left₀ (Real.exp_pos _).le h.2 4).trans h2⟩

private lemma gPolya_antitone_ge8 {j : ℕ} (hj : j ≤ 4) : AntitoneOn (gPolya j) (Set.Ici (8 : ℝ)) := by
  have hd : ∀ z : ℝ, z ≠ 0 → HasDerivAt (gPolya j) (-(polyaEPolyNext j z) / (2 * z) * Real.exp (-z)) z := fun z hz => by
    unfold gPolya polyaEPolyNext; rcases j with _ | _ | _ | _ | _ | j'
    · simp only [polyaEPoly, one_mul]; exact (hasDerivAt_neg z).exp.congr_deriv (by field_simp [hz])
    · simp only [polyaEPoly]; exact (((hasDerivAt_id z).const_mul 2).mul (hasDerivAt_neg z).exp).congr_deriv (by simp only [id_eq]; field_simp [hz]; ring)
    · simp only [polyaEPoly]; exact ((((hasDerivAt_pow 2 z).const_mul 4).sub ((hasDerivAt_id z).const_mul 4)).mul (hasDerivAt_neg z).exp).congr_deriv (by simp; field_simp [hz]; ring)
    · simp only [polyaEPoly]; exact (((((hasDerivAt_pow 3 z).const_mul 8).sub ((hasDerivAt_pow 2 z).const_mul 24)).add ((hasDerivAt_id z).const_mul 8)).mul (hasDerivAt_neg z).exp).congr_deriv (by simp; field_simp [hz]; ring)
    · simp only [polyaEPoly, polyaEPoly5]; exact ((((((hasDerivAt_pow 4 z).const_mul 16).sub ((hasDerivAt_pow 3 z).const_mul 96)).add ((hasDerivAt_pow 2 z).const_mul 112)).sub ((hasDerivAt_id z).const_mul 16)).mul (hasDerivAt_neg z).exp).congr_deriv (by simp; field_simp [hz]; ring)
    · exfalso; linarith
  refine antitoneOn_of_deriv_nonpos (convex_Ici 8) (continuousOn_of_forall_continuousAt fun z hz => (hd z (by linarith [Set.mem_Ici.mp hz])).continuousAt)
    (fun z hz => (hd z (by linarith [show (8 : ℝ) < z by simpa [interior_Ici] using hz])).differentiableAt.differentiableWithinAt) fun z hz => by
      have hz8 : 8 ≤ z := le_of_lt (by simpa [interior_Ici] using hz); rw [(hd z (by linarith)).deriv]
      have hpos : 0 ≤ polyaEPolyNext j z := by
        rcases j with _ | _ | _ | _ | _ | j'
        · simp only [polyaEPolyNext, polyaEPoly]; linarith
        · simp only [polyaEPolyNext, polyaEPoly]; nlinarith
        · simp only [polyaEPolyNext, polyaEPoly]; nlinarith [sq_nonneg (z - 2)]
        · simp only [polyaEPolyNext, polyaEPoly]; have : 0 ≤ z ^ 2 - 6 * z + 7 := by nlinarith
          nlinarith
        · simp only [polyaEPolyNext, polyaEPoly5]; have : 0 ≤ z * (z - 5) ^ 2 - 15 := by nlinarith [sq_nonneg (z - 5)]
          rw [show 32 * z ^ 5 - 320 * z ^ 4 + 800 * z ^ 3 - 480 * z ^ 2 + 32 * z = 32 * z * (z * (z * (z - 5) ^ 2 - 15) + 1) by ring]; nlinarith
        · exfalso; linarith
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos) (by linarith)) (Real.exp_pos _).le

private lemma heckeTerm34_sound {j a xloN xhiN : ℕ} {eL eR : ℕ × ℕ} {x : ℝ} {iv : ℤ × ℤ} (hj : j ≤ 4) (hterm : heckeTerm34 j a xloN xhiN eL eR = some iv)
    (hL1 : (eL.1 : ℝ) / 100000000 ≤ Real.exp (-((xloN : ℝ) / 100000))) (hL2 : Real.exp (-((xloN : ℝ) / 100000)) ≤ (eL.2 : ℝ) / 100000000)
    (hR1 : (eR.1 : ℝ) / 100000000 ≤ Real.exp (-((xhiN : ℝ) / 100000))) (hR2 : Real.exp (-((xhiN : ℝ) / 100000)) ≤ (eR.2 : ℝ) / 100000000)
    (hx1 : (xloN : ℝ) / 100000 ≤ x) (hx2 : x ≤ (xhiN : ℝ) / 100000) : (iv.1 : ℝ) / 100000 ≤ gPolya j ((a : ℝ) * x) ∧ gPolya j ((a : ℝ) * x) ≤ (iv.2 : ℝ) / 100000 := by
  unfold heckeTerm34 at hterm; dsimp only at hterm
  by_cases hok : (intLeB 3 (a : ℤ) && intLeB (xloN : ℤ) (xhiN : ℤ) && intLeB 300000 (xloN : ℤ)) = true
  · simp only [hok, ↓reduceIte] at hterm; have h12 := Bool.and_eq_true_iff.mp hok; have h1 := Bool.and_eq_true_iff.mp h12.1
    have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast intLeB_spec h1.1
    have h30Z : (300000 : ℤ) ≤ (xloN : ℤ) := intLeB_spec h12.2
    have h30 : (3 : ℝ) ≤ (xloN : ℝ) / 100000 := by
      have : (300000 : ℝ) ≤ (xloN : ℝ) := (by exact_mod_cast h30Z)
      linarith
    by_cases hep : (intLeB 0 (evalE5 j (a * xloN)).1 && intLeB 0 (evalE5 j (a * xhiN)).1) = true
    · simp only [hep, ↓reduceIte, Option.some.injEq] at hterm; subst hterm; have hep12 := Bool.and_eq_true_iff.mp hep
      have heL_nn : (0 : ℝ) ≤ ((evalE5 j (a * xloN)).1 : ℝ) / 100000 := div_nonneg (Int.cast_nonneg (intLeB_spec hep12.1)) (by norm_num)
      have heR_nn : (0 : ℝ) ≤ ((evalE5 j (a * xhiN)).1 : ℝ) / 100000 := div_nonneg (Int.cast_nonneg (intLeB_spec hep12.2)) (by norm_num)
      have hea : ∀ (e : ℕ × ℕ) (xN : ℕ), (e.1 : ℝ) / 100000000 ≤ Real.exp (-((xN : ℝ) / 100000)) → Real.exp (-((xN : ℝ) / 100000)) ≤ (e.2 : ℝ) / 100000000 →
          ((ea8 e a).1 : ℝ) / 100000000 ≤ Real.exp (-((a : ℝ) * ((xN : ℝ) / 100000))) ∧ Real.exp (-((a : ℝ) * ((xN : ℝ) / 100000))) ≤ ((ea8 e a).2 : ℝ) / 100000000 := fun e xN he1 he2 => by
        unfold ea8; set D : ℕ := (10 ^ 8) ^ (a - 1); have hD : 0 < D := pow_pos (by positivity) _
        have ha1 : 1 ≤ a := by exact_mod_cast (by linarith [intLeB_spec h1.1] : (1 : ℤ) ≤ a)
        have hpowD : (100000000 : ℝ) ^ a = (D : ℝ) * 100000000 := by
          dsimp only [D]; push_cast; rw [← pow_succ, Nat.sub_add_cancel ha1]
        have hlo : ((e.1 ^ a / D : ℕ) : ℝ) / 100000000 ≤ ((e.1 : ℝ) / 100000000) ^ a := by
          have hR : ((e.1 ^ a / D : ℕ) : ℝ) * (D : ℝ) ≤ (e.1 : ℝ) ^ a := (by exact_mod_cast Nat.div_mul_le_self _ _)
          rw [div_pow, hpowD]; exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
        have hhi : ((e.2 : ℝ) / 100000000) ^ a ≤ (((e.2 ^ a + D - 1) / D : ℕ) : ℝ) / 100000000 := by
          have hsub : e.2 ^ a + D - 1 = e.2 ^ a + (D - 1) := Nat.add_sub_assoc (Nat.succ_le_of_lt hD) _
          have hmod := Nat.div_add_mod (e.2 ^ a + (D - 1)) D; have hlt : (e.2 ^ a + (D - 1)) % D ≤ D - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hD)
          have hRN : e.2 ^ a ≤ ((e.2 ^ a + D - 1) / D) * D := by rw [hsub]; linarith [mul_comm D ((e.2 ^ a + (D - 1)) / D)]
          have hR : (e.2 : ℝ) ^ a ≤ (((e.2 ^ a + D - 1) / D : ℕ) : ℝ) * (D : ℝ) := (by exact_mod_cast hRN)
          rw [div_pow, hpowD]; exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
        rw [show Real.exp (-((a : ℝ) * ((xN : ℝ) / 100000))) = (Real.exp (-((xN : ℝ) / 100000))) ^ a by rw [← Real.exp_natCast_mul]; congr 1; ring]
        exact ⟨hlo.trans (pow_le_pow_left₀ (by positivity) he1 a), (pow_le_pow_left₀ (Real.exp_pos _).le he2 a).trans hhi⟩
      have hE_L := evalE5_sound_local j (a * xloN); have hE_R := evalE5_sound_local j (a * xhiN); have hA_L := hea eL xloN hL1 hL2; have hA_R := hea eR xhiN hR1 hR2
      have hz_L : (8 : ℝ) ≤ (a : ℝ) * ((xloN : ℝ) / 100000) := by nlinarith
      have hz_mem : (a : ℝ) * x ∈ Set.Icc ((a : ℝ) * ((xloN : ℝ) / 100000)) ((a : ℝ) * ((xhiN : ℝ) / 100000)) := ⟨mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg _), mul_le_mul_of_nonneg_left hx2 (Nat.cast_nonneg _)⟩
      have hanti := gPolya_antitone_ge8 hj; have hP8 : (0 : ℤ) < 100000000 := by norm_num
      have hlo_R : (((evalE5 j (a * xhiN)).1 * ((ea8 eR a).1 : ℤ) / 100000000 : ℤ) : ℝ) / 100000 ≤ gPolya j ((a : ℝ) * ((xhiN : ℝ) / 100000)) := by
        have hf := div_le_div_of_nonneg_right (fdivZ_le_div (a := (evalE5 j (a * xhiN)).1 * ((ea8 eR a).1 : ℤ)) hP8) (by norm_num : (0 : ℝ) ≤ 100000)
        have hp : ((evalE5 j (a * xhiN)).1 : ℝ) / 100000 * (((ea8 eR a).1 : ℝ) / 100000000) ≤ gPolya j ((a : ℝ) * ((xhiN : ℝ) / 100000)) := by
          unfold gPolya; rw [show (a * xhiN : ℕ) = (a : ℝ) * (xhiN : ℝ) from by push_cast; rfl, mul_div_assoc] at hE_R
          exact mul_le_mul hE_R.1 hA_R.1 (by positivity) (heR_nn.trans hE_R.1)
        push_cast at hf; linarith
      have hhi_L : gPolya j ((a : ℝ) * ((xloN : ℝ) / 100000)) ≤ ((cdivZ ((evalE5 j (a * xloN)).2 * ((ea8 eL a).2 : ℤ)) 100000000 : ℤ) : ℝ) / 100000 := by
        have hc := div_le_div_of_nonneg_right (div_le_cdivZ (a := (evalE5 j (a * xloN)).2 * ((ea8 eL a).2 : ℤ)) hP8) (by norm_num : (0 : ℝ) ≤ 100000)
        have hp : gPolya j ((a : ℝ) * ((xloN : ℝ) / 100000)) ≤ ((evalE5 j (a * xloN)).2 : ℝ) / 100000 * (((ea8 eL a).2 : ℝ) / 100000000) := by
          unfold gPolya; rw [show (a * xloN : ℕ) = (a : ℝ) * (xloN : ℝ) from by push_cast; rfl, mul_div_assoc] at hE_L; exact mul_le_mul hE_L.2 hA_L.2 (Real.exp_pos _).le (by linarith [heL_nn, hE_L.1, hE_L.2])
        push_cast at hc; linarith
      exact ⟨hlo_R.trans (hanti (Set.mem_Ici.mpr (by linarith [hz_L, hz_mem.1, hz_mem.2])) (Set.mem_Ici.mpr (by linarith [hz_L, hz_mem.1, hz_mem.2])) hz_mem.2),
        (hanti (Set.mem_Ici.mpr hz_L) (Set.mem_Ici.mpr (by linarith [hz_L, hz_mem.1])) hz_mem.1).trans hhi_L⟩
    · simp [hep] at hterm
  · simp [hok] at hterm

private lemma heckePrefix4Iv5_sound {k j xloN xhiN : ℕ} {eL eR : ℕ × ℕ} {x : ℝ} {c2 c4 c5 : ℤ} {res : ℤ × ℤ} (hj : j ≤ 4)
    (hpfx : heckePrefix4Iv5 j xloN xhiN eL eR c2 c4 c5 = some res) (hc2 : heckeHarmonicCoeff k 2 = (c2 : ℝ)) (hc4 : heckeHarmonicCoeff k 4 = (c4 : ℝ)) (hc5 : heckeHarmonicCoeff k 5 = (c5 : ℝ))
    (hL1 : (eL.1 : ℝ) / 100000000 ≤ Real.exp (-((xloN : ℝ) / 100000))) (hL2 : Real.exp (-((xloN : ℝ) / 100000)) ≤ (eL.2 : ℝ) / 100000000)
    (hR1 : (eR.1 : ℝ) / 100000000 ≤ Real.exp (-((xhiN : ℝ) / 100000))) (hR2 : Real.exp (-((xhiN : ℝ) / 100000)) ≤ (eR.2 : ℝ) / 100000000)
    (hx1 : (xloN : ℝ) / 100000 ≤ x) (hx2 : x ≤ (xhiN : ℝ) / 100000) :
    (res.1 : ℝ) / 100000 ≤ ∑ i ∈ Finset.range 4, heckeRTermX k j i x ∧ (∑ i ∈ Finset.range 4, heckeRTermX k j i x) ≤ (res.2 : ℝ) / 100000 := by
  unfold heckePrefix4Iv5 at hpfx
  cases h1 : gBoxIv5 j 1 xloN xhiN (eL.1 / 1000) ((eL.2 + 999) / 1000) (eR.1 / 1000) ((eR.2 + 999) / 1000) with
  | none => simp [h1] at hpfx
  | some iv1 => cases h3 : heckeTerm34 j 3 xloN xhiN eL eR with
  | none => simp [h1, h3] at hpfx
  | some iv3 => cases h4 : heckeTerm34 j 4 xloN xhiN eL eR with
  | none => simp [h1, h3, h4] at hpfx
  | some iv4 =>
    simp only [h1, h3, h4, Option.some.injEq] at hpfx; subst hpfx
    have hdiv5 : ∀ e : ℕ × ℕ, ∀ z : ℝ, (e.1 : ℝ) / 100000000 ≤ z → z ≤ (e.2 : ℝ) / 100000000 → ((e.1 / 1000 : ℕ) : ℝ) / 100000 ≤ z ∧ z ≤ (((e.2 + 999) / 1000 : ℕ) : ℝ) / 100000 := fun e z hz1 hz2 => by
      have ha : ((e.1 / 1000 : ℕ) : ℝ) * 1000 ≤ (e.1 : ℝ) := by exact_mod_cast Nat.div_mul_le_self e.1 1000
      have hmod := Nat.div_add_mod (e.2 + 999) 1000; have hlt : (e.2 + 999) % 1000 ≤ 999 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by norm_num))
      have hb : (e.2 : ℝ) ≤ (((e.2 + 999) / 1000 : ℕ) : ℝ) * 1000 := by exact_mod_cast (by linarith [mul_comm 1000 ((e.2 + 999) / 1000)] : e.2 ≤ ((e.2 + 999) / 1000) * 1000)
      constructor <;> linarith
    have dL := hdiv5 eL _ hL1 hL2; have dR := hdiv5 eR _ hR1 hR2
    have g1 := gBoxIv5_sound h1 dL.1 dL.2 dR.1 dR.2 hx1 hx2; simp only [Nat.cast_one] at g1
    have g3 := heckeTerm34_sound hj h3 hL1 hL2 hR1 hR2 hx1 hx2; have g4 := heckeTerm34_sound hj h4 hL1 hL2 hR1 hR2 hx1 hx2
    have s_eq : ∀ v : ℤ, (v : ℝ) * (-1 : ℝ) ^ j = (((if j % 2 = 1 then -v else v : ℤ)) : ℝ) := fun v => by
      have hdm := Nat.div_add_mod j 2; rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp (Nat.mod_lt j (by norm_num : 0 < 2))) with h0 | h1'
      · have hm0 : j % 2 = 0 := Nat.lt_one_iff.mp h0; simp only [hm0, show (0 : ℕ) ≠ 1 by norm_num, ↓reduceIte]; rw [show j = 2 * (j / 2) from (Nat.div_add_mod j 2).symm.trans (by rw [hm0, add_zero]), pow_mul]; norm_num
      · simp only [h1', ↓reduceIte, Int.cast_neg]; rw [show j = 2 * (j / 2) + 1 from (Nat.div_add_mod j 2).symm.trans (by rw [h1']), pow_add, pow_one, pow_mul]; norm_num
    have add_ok : ∀ (c : ℤ) (iv acc : ℤ × ℤ) (g a : ℝ), (iv.1 : ℝ) / 100000 ≤ g → g ≤ (iv.2 : ℝ) / 100000 → (acc.1 : ℝ) / 100000 ≤ a → a ≤ (acc.2 : ℝ) / 100000 →
        let p := if intLeB 0 c then (acc.1 + c * iv.1, acc.2 + c * iv.2) else (acc.1 + c * iv.2, acc.2 + c * iv.1)
        (p.1 : ℝ) / 100000 ≤ (c : ℝ) * g + a ∧ (c : ℝ) * g + a ≤ (p.2 : ℝ) / 100000 := fun c iv acc g a hg1 hg2 ha1 ha2 => by
      dsimp only; split_ifs with hc
      · have : (0 : ℝ) ≤ (c : ℝ) := Int.cast_nonneg (intLeB_spec hc); push_cast; constructor <;> nlinarith
      · have : (c : ℝ) ≤ 0 := by by_contra hpos; push Not at hpos; exact hc (by unfold intLeB; rw [sub_zero, Int.toNat_of_nonneg (by exact_mod_cast hpos.le)]; simp)
        push_cast; constructor <;> nlinarith
    have hsum4 : (∑ i ∈ Finset.range 4, heckeRTermX k j i x) =
        (((if j % 2 = 1 then -c2 else c2 : ℤ) : ℝ) * gPolya j (1 * x) + (((if j % 2 = 1 then -c4 else c4 : ℤ) : ℝ) * gPolya j ((3 : ℕ) * x) + (((if j % 2 = 1 then -c5 else c5 : ℤ) : ℝ) * gPolya j ((4 : ℕ) * x) + 0))) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      unfold heckeRTermX gPolya; rw [hc2, (heckeHarmonicCoeff_eval_le7 k).2.2.1, hc4, hc5]
      simp only [add_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd, one_mul]
      rw [← s_eq c2, ← s_eq c4, ← s_eq c5]; ring
    rw [hsum4]
    have step4 := add_ok (if j % 2 = 1 then -c5 else c5) iv4 (0, 0) (gPolya j ((4 : ℕ) * x)) 0 g4.1 g4.2 (by simp) (by simp)
    have step3 := add_ok (if j % 2 = 1 then -c4 else c4) iv3 _ (gPolya j ((3 : ℕ) * x)) _ g3.1 g3.2 step4.1 step4.2
    exact add_ok (if j % 2 = 1 then -c2 else c2) iv1 _ (gPolya j (1 * x)) _ g1.1 g1.2 step3.1 step3.2

private lemma divUb5_sound {nHi dLo dHi : ℤ} {num den : ℝ} (hdL : 0 < dLo) (hdH : 0 < dHi) (hnum : num ≤ (nHi : ℝ) / 100000) (hd1 : (dLo : ℝ) / 100000 ≤ den) (hd2 : den ≤ (dHi : ℝ) / 100000) :
    num / den ≤ (divUb5 nHi dLo dHi : ℝ) / 100000 := by
  have hdLR : (0 : ℝ) < (dLo : ℝ) / 100000 := div_pos (Int.cast_pos.mpr hdL) (by norm_num)
  have hdHR : (0 : ℝ) < (dHi : ℝ) / 100000 := div_pos (Int.cast_pos.mpr hdH) (by norm_num)
  have hden : 0 < den := lt_of_lt_of_le hdLR hd1; unfold divUb5; split_ifs with hnn
  · have hn : (0 : ℝ) ≤ (nHi : ℝ) / 100000 := div_nonneg (Int.cast_nonneg (intLeB_spec hnn)) (by norm_num)
    have h1 := (div_le_div_of_nonneg_right hnum hden.le).trans (div_le_div_of_nonneg_left hn hdLR hd1)
    have h2 : ((nHi : ℝ) / 100000) / ((dLo : ℝ) / 100000) = ((nHi * 100000 : ℤ) : ℝ) / (dLo : ℝ) / 100000 := by push_cast; field_simp [hdLR.ne']
    linarith [div_le_cdivZ (a := nHi * 100000) hdL]
  · have hn : (nHi : ℝ) / 100000 ≤ 0 := by
      by_contra hpos; push Not at hpos; have hpos' : (0 : ℝ) < (nHi : ℝ) := by linarith
      exact hnn (by unfold intLeB; rw [sub_zero, Int.toNat_of_nonneg (by exact_mod_cast hpos'.le)]; simp)
    have h1a := div_le_div_of_nonneg_right hnum hden.le
    have h1b : ((nHi : ℝ) / 100000) / den ≤ ((nHi : ℝ) / 100000) / ((dHi : ℝ) / 100000) := (div_le_div_iff₀ hden hdHR).mpr (by nlinarith)
    have h1 := h1a.trans h1b
    have h2 : ((nHi : ℝ) / 100000) / ((dHi : ℝ) / 100000) = ((nHi * 100000 : ℤ) : ℝ) / (dHi : ℝ) / 100000 := by push_cast; field_simp [hdHR.ne']
    linarith [div_le_cdivZ (a := nHi * 100000) hdH]

private lemma checkHeckeL4Neg5_sound {xloN : ℕ} {r0 r1 r2 r3 r4 : ℤ × ℤ} {x R0 R1 R2 R3 R4 : ℝ}
    (hchk : checkHeckeL4Neg5 xloN r0 r1 r2 r3 r4 = true) (hx : (xloN : ℝ) / 100000 ≤ x)
    (h0 : (r0.1 : ℝ) / 100000 ≤ R0 ∧ R0 ≤ (r0.2 : ℝ) / 100000) (h1 : (r1.1 : ℝ) / 100000 ≤ R1 ∧ R1 ≤ (r1.2 : ℝ) / 100000)
    (h2 : (r2.1 : ℝ) / 100000 ≤ R2 ∧ R2 ≤ (r2.2 : ℝ) / 100000) (h3 : (r3.1 : ℝ) / 100000 ≤ R3 ∧ R3 ≤ (r3.2 : ℝ) / 100000) (h4 : (r4.1 : ℝ) / 100000 ≤ R4 ∧ R4 ≤ (r4.2 : ℝ) / 100000) :
    -16 * x + (R4 / (1 + R0) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R0) ^ 2 + 12 * R2 * R1 ^ 2 / (1 + R0) ^ 3 - 6 * R1 ^ 4 / (1 + R0) ^ 4) ≤ 0 := by
  unfold checkHeckeL4Neg5 at hchk; dsimp only at hchk
  set d1l := (100000 : ℤ) + r0.1; set d1h := (100000 : ℤ) + r0.2; set d2 := mulIv5 d1l d1h d1l d1h; set d3 := mulIv5 d2.1 d2.2 d1l d1h; set d4 := mulIv5 d2.1 d2.2 d2.1 d2.2
  by_cases hdok : (intLeB 1 d1l && intLeB 1 d2.1 && intLeB 1 d3.1 && intLeB 1 d4.1) = true
  · simp only [hdok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hd_all := Bool.and_eq_true_iff.mp hdok; have hd123 := Bool.and_eq_true_iff.mp hd_all.1; have hd12 := Bool.and_eq_true_iff.mp hd123.1
    have hd1l : 0 < d1l := intLeB_spec hd12.1; have hd2l : 0 < d2.1 := intLeB_spec hd12.2; have hd3l : 0 < d3.1 := intLeB_spec hd123.2; have hd4l : 0 < d4.1 := intLeB_spec hd_all.2
    have h1R_lo : (d1l : ℝ) / 100000 ≤ 1 + R0 := by dsimp only [d1l]; push_cast; linarith [h0.1]
    have h1R_hi : 1 + R0 ≤ (d1h : ℝ) / 100000 := by dsimp only [d1h]; push_cast; linarith [h0.2]
    have h1R_pos : 0 < 1 + R0 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hd1l) (by norm_num)) h1R_lo
    have hd1h : 0 < d1h := by exact_mod_cast (by linarith [lt_of_lt_of_le h1R_pos h1R_hi] : (0 : ℝ) < (d1h : ℝ))
    have hd2_bd := mulIv5_sound h1R_lo h1R_hi h1R_lo h1R_hi; rw [← sq] at hd2_bd
    have hd3_bd := mulIv5_sound hd2_bd.1 hd2_bd.2 h1R_lo h1R_hi; rw [← pow_succ] at hd3_bd
    have hd4_bd := mulIv5_sound hd2_bd.1 hd2_bd.2 hd2_bd.1 hd2_bd.2; rw [show (1 + R0) ^ 2 * (1 + R0) ^ 2 = (1 + R0) ^ 4 by ring] at hd4_bd
    have hd2h : 0 < d2.2 := by exact_mod_cast (by linarith [lt_of_lt_of_le (sq_pos_of_pos h1R_pos) hd2_bd.2] : (0 : ℝ) < (d2.2 : ℝ))
    have hd3h : 0 < d3.2 := by exact_mod_cast (by linarith [lt_of_lt_of_le (pow_pos h1R_pos 3) hd3_bd.2] : (0 : ℝ) < (d3.2 : ℝ))
    have hd4h : 0 < d4.2 := by exact_mod_cast (by linarith [lt_of_lt_of_le (pow_pos h1R_pos 4) hd4_bd.2] : (0 : ℝ) < (d4.2 : ℝ))
    have hr1sq := mulIv5_sound h1.1 h1.2 h1.1 h1.2; rw [← sq] at hr1sq; set r1sq := mulIv5 r1.1 r1.2 r1.1 r1.2; set r1sqL := intMax 0 r1sq.1
    have hr1L : (0 : ℝ) ≤ (r1sqL : ℝ) / 100000 ∧ (r1sqL : ℝ) / 100000 ≤ R1 ^ 2 := ⟨div_nonneg (Int.cast_nonneg (le_intMax 0 r1sq.1).1) (by norm_num), by dsimp only [r1sqL, intMax]; split_ifs <;> [exact hr1sq.1; simpa using sq_nonneg R1]⟩
    have hr2sq := mulIv5_sound h2.1 h2.2 h2.1 h2.2; rw [← sq] at hr2sq
    have hr2L : (intMax 0 (mulIv5 r2.1 r2.2 r2.1 r2.2).1 : ℝ) / 100000 ≤ R2 ^ 2 := by unfold intMax; split_ifs <;> [exact hr2sq.1; simpa using sq_nonneg R2]
    have hp31 := mulIv5_sound h3.1 h3.2 h1.1 h1.2
    have h12l : ((12 * r2.1 : ℤ) : ℝ) / 100000 ≤ 12 * R2 := by push_cast; linarith [h2.1]
    have h12h : 12 * R2 ≤ ((12 * r2.2 : ℤ) : ℝ) / 100000 := by push_cast; linarith [h2.2]
    have hp211 := mulIv5_sound h12l h12h hr1L.2 hr1sq.2
    have hr1_4 := mulIv5_sound hr1L.2 hr1sq.2 hr1L.2 hr1sq.2; rw [show R1 ^ 2 * R1 ^ 2 = R1 ^ 4 by ring] at hr1_4
    have hr14L : (intMax 0 (mulIv5 r1sqL r1sq.2 r1sqL r1sq.2).1 : ℝ) / 100000 ≤ R1 ^ 4 := by unfold intMax; split_ifs <;> [exact hr1_4.1; simpa using (pow_nonneg (sq_nonneg R1) 2).trans_eq (by ring)]
    set r2sq := mulIv5 r2.1 r2.2 r2.1 r2.2
    set p31 := mulIv5 r3.1 r3.2 r1.1 r1.2
    set p211 := mulIv5 (12 * r2.1) (12 * r2.2) r1sqL r1sq.2
    set r1_4 := mulIv5 r1sqL r1sq.2 r1sqL r1sq.2
    have hn2 : -(4 * R3 * R1 + 3 * R2 ^ 2) ≤ ((-(4 * p31.1 + 3 * intMax 0 r2sq.1) : ℤ) : ℝ) / 100000 := by push_cast; linarith [hp31.1, hr2L]
    have ht1 := divUb5_sound hd1l hd1h h4.2 h1R_lo h1R_hi; have ht2 := divUb5_sound hd2l hd2h hn2 hd2_bd.1 hd2_bd.2
    have ht3 := divUb5_sound hd3l hd3h hp211.2 hd3_bd.1 hd3_bd.2
    have ht4 := divUb5_sound hd4l hd4h (by push_cast; linarith [hr14L] : -(6 * R1 ^ 4) ≤ ((-6 * intMax 0 r1_4.1 : ℤ) : ℝ) / 100000) hd4_bd.1 hd4_bd.2
    have hc0 : ∀ d : ℤ, 0 < d → cdivZ 0 d = 0 := fun d hd => by unfold cdivZ; exact Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
    have ht4_eq : divUb5 (-6 * intMax 0 r1_4.1) d4.1 d4.2 = cdivZ (-6 * intMax 0 r1_4.1 * 100000) d4.2 := by
      unfold divUb5; split_ifs with hnn
      · have hzero : intMax 0 r1_4.1 = 0 := by linarith [intLeB_spec hnn, (le_intMax 0 r1_4.1).1]
        simp only [hzero, mul_zero, zero_mul, hc0 d4.1 hd4l, hc0 d4.2 hd4h]
      · rfl
    rw [ht4_eq] at ht4
    have hchkR : ((divUb5 r4.2 d1l d1h + divUb5 (-(4 * p31.1 + 3 * intMax 0 r2sq.1)) d2.1 d2.2 + divUb5 p211.2 d3.1 d3.2 + cdivZ (-6 * intMax 0 r1_4.1 * 100000) d4.2 : ℤ) : ℝ) ≤ ((16 * (xloN : ℤ) : ℤ) : ℝ) :=
      Int.cast_le.mpr (intLeB_spec hchk)
    have hs : ((divUb5 r4.2 d1l d1h + divUb5 (-(4 * p31.1 + 3 * intMax 0 r2sq.1)) d2.1 d2.2 + divUb5 p211.2 d3.1 d3.2 + cdivZ (-6 * intMax 0 r1_4.1 * 100000) d4.2 : ℤ) : ℝ) / 100000 ≤ 16 * x :=
      (div_le_div_of_nonneg_right hchkR (by norm_num)).trans (by push_cast; linarith)
    rw [neg_div] at ht2 ht4; push_cast at hs; linarith
  · simp [hdok] at hchk

private lemma heckeL4_nonpos_of_chain5 {k : ℕ} {c2 c4 c5 : ℤ} (hc2 : heckeHarmonicCoeff k 2 = (c2 : ℝ)) (hc4 : heckeHarmonicCoeff k 4 = (c4 : ℝ)) (hc5 : heckeHarmonicCoeff k 5 = (c5 : ℝ))
    (p0 p1 p2 p3 p4 : ℤ) {u : ℝ} (htails : |∑' m : ℕ, heckeRTermX k 0 (m + 4) (polyaXVar u)| ≤ (p0 : ℝ) / 100000 ∧ |∑' m : ℕ, heckeRTermX k 1 (m + 4) (polyaXVar u)| ≤ (p1 : ℝ) / 100000 ∧
      |∑' m : ℕ, heckeRTermX k 2 (m + 4) (polyaXVar u)| ≤ (p2 : ℝ) / 100000 ∧ |∑' m : ℕ, heckeRTermX k 3 (m + 4) (polyaXVar u)| ≤ (p3 : ℝ) / 100000 ∧ |∑' m : ℕ, heckeRTermX k 4 (m + 4) (polyaXVar u)| ≤ (p4 : ℝ) / 100000) :
    ∀ (ms : List ℕ) (a b : ℕ), ms.head? = some a → ms.getLast? = some b → checkHeckeChain5 c2 c4 c5 p0 p1 p2 p3 p4 ms = true →
      ((4 * a : ℕ) : ℝ) / 100000 ≤ polyaXVar u → polyaXVar u ≤ ((4 * b : ℕ) : ℝ) / 100000 → -16 * polyaXVar u + heckeLog1RDeriv4 k u ≤ 0 := by
  have hbox : ∀ mlo mhi : ℕ, checkHeckeBox5 c2 c4 c5 p0 p1 p2 p3 p4 mlo mhi = true →
      ((4 * mlo : ℕ) : ℝ) / 100000 ≤ polyaXVar u → polyaXVar u ≤ ((4 * mhi : ℕ) : ℝ) / 100000 → -16 * polyaXVar u + heckeLog1RDeriv4 k u ≤ 0 := fun mlo mhi hchk hx1 hx2 => by
    unfold checkHeckeBox5 at hchk; dsimp only at hchk
    by_cases hok : (intLeB (mlo : ℤ) (mhi : ℤ) && intLeB (mhi : ℤ) 200000) = true
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk; have h12 := Bool.and_eq_true_iff.mp hok
      have heL := expNeg4_8_sound (le_trans (by exact_mod_cast intLeB_spec h12.1) (by exact_mod_cast intLeB_spec h12.2)); have heR := expNeg4_8_sound (by exact_mod_cast intLeB_spec h12.2)
      cases h0 : heckePrefix4Iv5 0 (4 * mlo) (4 * mhi) (expNeg4_8 mlo) (expNeg4_8 mhi) c2 c4 c5 with
      | none => simp [h0] at hchk
      | some r0 => cases h1 : heckePrefix4Iv5 1 (4 * mlo) (4 * mhi) (expNeg4_8 mlo) (expNeg4_8 mhi) c2 c4 c5 with
      | none => simp [h0, h1] at hchk
      | some r1 => cases h2 : heckePrefix4Iv5 2 (4 * mlo) (4 * mhi) (expNeg4_8 mlo) (expNeg4_8 mhi) c2 c4 c5 with
      | none => simp [h0, h1, h2] at hchk
      | some r2 => cases h3 : heckePrefix4Iv5 3 (4 * mlo) (4 * mhi) (expNeg4_8 mlo) (expNeg4_8 mhi) c2 c4 c5 with
      | none => simp [h0, h1, h2, h3] at hchk
      | some r3 => cases h4 : heckePrefix4Iv5 4 (4 * mlo) (4 * mhi) (expNeg4_8 mlo) (expNeg4_8 mhi) c2 c4 c5 with
      | none => simp [h0, h1, h2, h3, h4] at hchk
      | some r4 =>
        simp only [h0, h1, h2, h3, h4] at hchk
        have comb : ∀ (j : ℕ) (hj : j ≤ 4) (rj : ℤ × ℤ) (pj : ℤ), heckePrefix4Iv5 j (4 * mlo) (4 * mhi) (expNeg4_8 mlo) (expNeg4_8 mhi) c2 c4 c5 = some rj →
            |∑' m : ℕ, heckeRTermX k j (m + 4) (polyaXVar u)| ≤ (pj : ℝ) / 100000 → (((rj.1 - pj : ℤ) : ℝ) / 100000 ≤ heckeRSeries k j u ∧ heckeRSeries k j u ≤ ((rj.2 + pj : ℤ) : ℝ) / 100000) := fun j hj rj pj hrj hta => by
          have hs := heckePrefix4Iv5_sound hj hrj hc2 hc4 hc5 heL.1 heL.2 heR.1 heR.2 hx1 hx2; unfold heckeRSeries; rw [heckeRSeries_split_prefix k j 4 hj (polyaXVar u) (by unfold polyaXVar; positivity)]
          have hab := abs_le.mp hta; push_cast; constructor <;> linarith [hs.1, hs.2]
        unfold heckeLog1RDeriv4; exact checkHeckeL4Neg5_sound hchk hx1 (comb 0 (by norm_num) r0 p0 h0 htails.1) (comb 1 (by norm_num) r1 p1 h1 htails.2.1)
          (comb 2 (by norm_num) r2 p2 h2 htails.2.2.1) (comb 3 (by norm_num) r3 p3 h3 htails.2.2.2.1) (comb 4 (by norm_num) r4 p4 h4 htails.2.2.2.2)
    · simp [hok] at hchk
  intro ms; induction ms with
  | nil => intro _ _ ha; simp at ha
  | cons mlo rest ih =>
    intro a b ha hb hchk hx1 hx2; rcases rest with _ | ⟨mhi, rest'⟩; · simp [checkHeckeChain5] at hchk
    · rcases rest' with _ | ⟨z, rest''⟩
      · simp only [List.head?_cons, Option.some.injEq] at ha; subst ha; simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb; subst hb
        exact hbox mlo mhi hchk hx1 hx2
      · simp only [List.head?_cons, Option.some.injEq] at ha; subst ha; unfold checkHeckeChain5 at hchk; have h12 := Bool.and_eq_true_iff.mp hchk
        by_cases hle : polyaXVar u ≤ ((4 * mhi : ℕ) : ℝ) / 100000
        · exact hbox mlo mhi h12.1 hx1 hle
        · rw [List.getLast?_cons_cons] at hb; exact ih mhi b rfl hb h12.2 (le_of_not_ge hle) hx2

-- SECTION 2: ANALYTIC TAIL BOUNDS, ALL-`n` TURÁN (`k = 1, 2`) & `R5-GUARD-H2`

private lemma hecke_pi_and_tail_bounds {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) {u : ℝ} (hu : 0 ≤ u) :
    (314152 / 100000 : ℝ) ≤ polyaXVar u ∧
    (|∑' m : ℕ, heckeRTermX k 0 (m + 4) (polyaXVar u)| ≤ if k = 1 then 1 / 100000 else 2 / 100000) ∧
    (|∑' m : ℕ, heckeRTermX k 1 (m + 4) (polyaXVar u)| ≤ if k = 1 then 2 / 100000 else 75 / 100000) ∧
    (|∑' m : ℕ, heckeRTermX k 2 (m + 4) (polyaXVar u)| ≤ if k = 1 then 52 / 100000 else 3300 / 100000) ∧
    (|∑' m : ℕ, heckeRTermX k 3 (m + 4) (polyaXVar u)| ≤ if k = 1 then 2300 / 100000 else 145000 / 100000) ∧
    (|∑' m : ℕ, heckeRTermX k 4 (m + 4) (polyaXVar u)| ≤ if k = 1 then 100000 / 100000 else 6360000 / 100000) := by
  have hx : (314152 / 100000 : ℝ) ≤ polyaXVar u := by unfold polyaXVar; nlinarith [Real.one_le_exp (show 0 ≤ 2 * u by linarith), Real.pi_gt_d6]
  have hx0 : (31415 / 10000 : ℝ) ≤ polyaXVar u := by linarith
  have hq : Real.exp (-(31415 / 10000 : ℝ) / 4) ≤ 45598 / 100000 := by
    rw [show -(31415 / 10000 : ℝ) / 4 = -((31415 / 10000 : ℝ) / 4) by ring]
    exact exp_neg_le_pt5_pow (m := 1) (xN := 78537) (eHi := 45598) (by norm_num) rfl (by norm_num) (by norm_num)
  have hez : Real.exp (-(((6 + 1 : ℕ) : ℝ) * (31415 / 10000 : ℝ))) ≤ (45598 / 100000 : ℝ) ^ 28 := exp_neg_le_pt5_pow (m := 28) (xN := 78537) (eHi := 45598) (by norm_num) rfl (by norm_num) le_rfl
  have hrew : ∀ j : ℕ, j ≤ 4 → (∑' m : ℕ, heckeRTermX k j (m + 4) (polyaXVar u)) = ∑' m : ℕ, heckeRTermX k j (m + 6) (polyaXVar u) := fun j hj => by
    have hpx : 0 < polyaXVar u := by linarith
    have h4 := (summable_nat_add_iff 4).mpr (heckeRTermX_summable k j hj hpx); have h5 := (summable_nat_add_iff 5).mpr (heckeRTermX_summable k j hj hpx)
    have hz6 : heckeRTermX k j 4 (polyaXVar u) = 0 := by unfold heckeRTermX; rw [(heckeHarmonicCoeff_eval_le7 k).2.2.2.2.2.1]; simp
    have hz7 : heckeRTermX k j 5 (polyaXVar u) = 0 := by unfold heckeRTermX; rw [(heckeHarmonicCoeff_eval_le7 k).2.2.2.2.2.2]; simp
    have h45 : (fun m : ℕ => heckeRTermX k j (m + 1 + 4) (polyaXVar u)) = fun m => heckeRTermX k j (m + 5) (polyaXVar u) := funext fun m => by rw [show m + 1 + 4 = m + 5 by ring]
    have h56 : (fun m : ℕ => heckeRTermX k j (m + 1 + 5) (polyaXVar u)) = fun m => heckeRTermX k j (m + 6) (polyaXVar u) := funext fun m => by rw [show m + 1 + 5 = m + 6 by ring]
    rw [h4.tsum_eq_zero_add, zero_add, hz6, zero_add, h45, h5.tsum_eq_zero_add, zero_add, hz7, zero_add, h56]
  have tl : ∀ j : ℕ, j ≤ 4 → |∑' m : ℕ, heckeRTermX k j (m + 4) (polyaXVar u)| ≤
      (((8 : ℝ) / 7) / (31415 / 10000)) ^ (2 * k + 1) * (2 : ℝ) ^ j * (7 * (31415 / 10000)) ^ (2 * k + 1 + j) * (45598 / 100000 : ℝ) ^ 28 / (1 - 45598 / 100000) := fun j hj => by
    rw [hrew j hj]
    have hkR : (k : ℝ) ≤ 2 := Nat.cast_le.mpr hk2; have hjR : (j : ℝ) ≤ 4 := Nat.cast_le.mpr hj
    have h := hecke_tail_abs_le k j 6 hj (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) hez hq hx0
    dsimp only at h; norm_num at h ⊢; exact h
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_⟩ <;> (rcases (show k = 1 ∨ k = 2 by rcases eq_or_lt_of_le hk1 with rfl | h; exact Or.inl rfl; exact Or.inr (by linarith)) with rfl | rfl <;>
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by norm_num] <;> exact (tl _ (by norm_num)).trans (by norm_num))

private lemma hecke_K2_R_split_and_term0 (k j : ℕ) (hj : j ≤ 4) {xmin : ℝ} {xN : ℕ} (eHi : ℕ) (hxN : xN ≤ 200000) (he : (expNegPt5 xN).2 = eHi)
    (hxmin : (j : ℝ) ≤ xmin) (hx0 : 1 ≤ xmin) (hx4 : xmin = 4 * ((xN : ℝ) / 100000)) {u : ℝ} (hx : xmin ≤ polyaXVar u) :
    heckeRSeries k j u = heckeRTermX k j 0 (polyaXVar u) + ∑' m : ℕ, heckeRTermX k j (m + 2) (polyaXVar u) ∧
    |heckeRTermX k j 0 (polyaXVar u)| ≤ |heckeHarmonicCoeff k 2| * ((2 * xmin) ^ j * ((eHi : ℝ) / 100000) ^ 4) := by
  set x := polyaXVar u
  have hsp : heckeRSeries k j u = heckeRTermX k j 0 x + ∑' m : ℕ, heckeRTermX k j (m + 2) x := by
    unfold heckeRSeries; rw [heckeRSeries_split_prefix k j 2 hj x (by linarith), Finset.sum_range_succ, Finset.sum_range_one]
    have hc3 : heckeRTermX k j 1 x = 0 := by unfold heckeRTermX; rw [(heckeHarmonicCoeff_eval_le7 k).2.2.1]; simp
    rw [hc3, add_zero]
  have h0_le : |polyaEPoly j x| * Real.exp (-x) ≤ (2 * xmin) ^ j * ((eHi : ℝ) / 100000) ^ 4 := by
    have hpow : x ^ j * Real.exp (-x) ≤ xmin ^ j * ((eHi : ℝ) / 100000) ^ 4 :=
      (pow_mul_exp_neg_antitone j hxmin hx).trans (mul_le_mul_of_nonneg_left (exp_neg_le_pt5_pow (m := 4) hxN he (by norm_num; linarith) le_rfl) (by positivity))
    calc |polyaEPoly j x| * Real.exp (-x) ≤ ((2 : ℝ) ^ j * x ^ j) * Real.exp (-x) := mul_le_mul_of_nonneg_right (hecke_E_abs_le hj (by linarith)).1 (Real.exp_pos _).le
      _ ≤ (2 : ℝ) ^ j * (xmin ^ j * ((eHi : ℝ) / 100000) ^ 4) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [mul_pow]; ring
  refine ⟨hsp, ?_⟩; unfold heckeRTermX; rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
  simp only [zero_add, Nat.cast_one, one_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h0_le (abs_nonneg _)

private lemma hecke_one_L4_ge_799 {u : ℝ} (hx : (799 / 100 : ℝ) ≤ polyaXVar u) : -16 * polyaXVar u + heckeLog1RDeriv4 1 u ≤ 0 := by
  have hq : Real.exp (-(799 / 100 : ℝ) / 4) ≤ 13568 / 100000 := by
    rw [show -(799 / 100 : ℝ) / 4 = -((799 / 100 : ℝ) / 4) by ring]
    exact exp_neg_le_pt5_pow (m := 1) (xN := 199750) (eHi := 13568) (by norm_num) rfl (by norm_num) (by norm_num)
  have hez : Real.exp (-(((2 + 1 : ℕ) : ℝ) * (799 / 100 : ℝ))) ≤ (13568 / 100000 : ℝ) ^ 12 := exp_neg_le_pt5_pow (m := 12) (xN := 199750) (eHi := 13568) (by norm_num) rfl (by norm_num) le_rfl
  have hRj : ∀ j : ℕ, j ≤ 4 → |heckeRSeries 1 j u| ≤ 4 * ((2 * (799 / 100 : ℝ)) ^ j * (13568 / 100000 : ℝ) ^ 4) +
      (((4 : ℝ) / 3) / (799 / 100)) ^ 3 * (2 : ℝ) ^ j * (3 * (799 / 100)) ^ (3 + j) * (13568 / 100000 : ℝ) ^ 12 / (1 - 13568 / 100000) := fun j hj => by
    have hjR : (j : ℝ) ≤ 4 := Nat.cast_le.mpr hj
    have ⟨hsp, ht0⟩ := hecke_K2_R_split_and_term0 1 j hj (xN := 199750) 13568 (by norm_num) rfl (by linarith) (by norm_num) (by norm_num) hx
    have h := hecke_tail_abs_le 1 j 2 hj (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) hez hq hx
    dsimp only at h; rw [heckeHarmonicCoeff_k123_values.1.1] at ht0
    rw [hsp]; refine (abs_add_le _ _).trans (add_le_add (by norm_num at ht0 ⊢; exact ht0) (by norm_num at h ⊢; exact h))
  have h0 := (hRj 0 (by norm_num)).trans (by norm_num : _ ≤ (1 / 100 : ℝ)); have h1 := (hRj 1 (by norm_num)).trans (by norm_num : _ ≤ (3 / 100 : ℝ))
  have h2 := (hRj 2 (by norm_num)).trans (by norm_num : _ ≤ (4 / 10 : ℝ)); have h3 := (hRj 3 (by norm_num)).trans (by norm_num : _ ≤ (6 : ℝ)); have h4 := (hRj 4 (by norm_num)).trans (by norm_num : _ ≤ (90 : ℝ))
  have hd : (99 / 100 : ℝ) ≤ 1 + heckeRSeries 1 0 u := by linarith [(abs_le.mp h0).1]
  have hd_pos : 0 < 1 + heckeRSeries 1 0 u := by linarith
  have t1 : heckeRSeries 1 4 u / (1 + heckeRSeries 1 0 u) ≤ 91 := (div_le_iff₀ hd_pos).mpr (by linarith [(abs_le.mp h4).2])
  have t2 : -(4 * heckeRSeries 1 3 u * heckeRSeries 1 1 u + 3 * heckeRSeries 1 2 u ^ 2) / (1 + heckeRSeries 1 0 u) ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hd_pos)]; have : |heckeRSeries 1 3 u * heckeRSeries 1 1 u| ≤ 6 * (3 / 100) := by rw [abs_mul]; exact mul_le_mul h3 h1 (abs_nonneg _) (by norm_num)
    nlinarith [(abs_le.mp this).1, sq_nonneg (heckeRSeries 1 2 u), hd]
  have t3 : 12 * heckeRSeries 1 2 u * heckeRSeries 1 1 u ^ 2 / (1 + heckeRSeries 1 0 u) ^ 3 ≤ 1 := by
    rw [div_le_iff₀ (pow_pos hd_pos 3)]; have : heckeRSeries 1 1 u ^ 2 ≤ (3 / 100) ^ 2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    nlinarith [(abs_le.mp h2).2, sq_nonneg (heckeRSeries 1 1 u), hd, pow_le_pow_left₀ (by norm_num) hd 3]
  have t4 : -(6 * heckeRSeries 1 1 u ^ 4 / (1 + heckeRSeries 1 0 u) ^ 4) ≤ 0 := neg_nonpos.mpr (by positivity)
  rw [neg_div] at t2; unfold heckeLog1RDeriv4; dsimp only; linarith

private lemma hecke_two_L3_ge_517 {u : ℝ} (hx : (517 / 100 : ℝ) ≤ polyaXVar u) : heckeL3 2 u ≤ 0 := by
  have hq : Real.exp (-(517 / 100 : ℝ) / 4) ≤ 27460 / 100000 := by
    rw [show -(517 / 100 : ℝ) / 4 = -((517 / 100 : ℝ) / 4) by ring]
    exact exp_neg_le_pt5_pow (m := 1) (xN := 129250) (eHi := 27460) (by norm_num) rfl (by norm_num) (by norm_num)
  have hez : Real.exp (-(((2 + 1 : ℕ) : ℝ) * (517 / 100 : ℝ))) ≤ (27460 / 100000 : ℝ) ^ 12 := exp_neg_le_pt5_pow (m := 12) (xN := 129250) (eHi := 27460) (by norm_num) rfl (by norm_num) le_rfl
  have htl : ∀ j : ℕ, j ≤ 3 → |∑' m : ℕ, heckeRTermX 2 j (m + 2) (polyaXVar u)| ≤ (((4 : ℝ) / 3) / (517 / 100)) ^ 5 * (2 : ℝ) ^ j * (3 * (517 / 100)) ^ (5 + j) * (27460 / 100000 : ℝ) ^ 12 / (1 - 27460 / 100000) := fun j hj => by
    have hjR : (j : ℝ) ≤ 3 := Nat.cast_le.mpr hj
    have h := hecke_tail_abs_le 2 j 2 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) hez hq hx
    dsimp only at h; norm_num at h ⊢; exact h
  have hsp0 := hecke_K2_R_split_and_term0 2 0 (by norm_num) (xN := 129250) 27460 (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) hx
  have hsp1 := hecke_K2_R_split_and_term0 2 1 (by norm_num) (xN := 129250) 27460 (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) hx
  have hsp2 := hecke_K2_R_split_and_term0 2 2 (by norm_num) (xN := 129250) 27460 (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) hx
  have hsp3 := hecke_K2_R_split_and_term0 2 3 (by norm_num) (xN := 129250) 27460 (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) hx
  have ht0_nn : 0 ≤ heckeRTermX 2 0 0 (polyaXVar u) := by
    unfold heckeRTermX polyaEPoly; rw [heckeHarmonicCoeff_k123_values.2.1.1]
    simp only [zero_add, Nat.cast_one, one_mul, pow_zero]; positivity
  have ht3_np : heckeRTermX 2 3 0 (polyaXVar u) ≤ 0 := by
    unfold heckeRTermX polyaEPoly; rw [heckeHarmonicCoeff_k123_values.2.1.1]
    simp only [zero_add, Nat.cast_one, one_mul]
    have hE3 : 0 ≤ 8 * polyaXVar u ^ 3 - 24 * polyaXVar u ^ 2 + 8 * polyaXVar u := by rw [show 8 * polyaXVar u ^ 3 - 24 * polyaXVar u ^ 2 + 8 * polyaXVar u = 8 * polyaXVar u * ((polyaXVar u - 3 / 2) ^ 2 - 5 / 4) by ring]; nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hE3) (Real.exp_pos _).le
  have hd : (999 / 1000 : ℝ) ≤ 1 + heckeRSeries 2 0 u := by linarith [(abs_le.mp ((htl 0 (by norm_num)).trans (by norm_num : _ ≤ (1 / 1000 : ℝ)))).1, hsp0.1, ht0_nn]
  have hd_pos : 0 < 1 + heckeRSeries 2 0 u := by linarith
  have hR1 : |heckeRSeries 2 1 u| ≤ 96 / 100 := by rw [hsp1.1]; refine (abs_add_le _ _).trans ((add_le_add hsp1.2 (htl 1 (by norm_num))).trans ?_); rw [heckeHarmonicCoeff_k123_values.2.1.1]; norm_num
  have hR2 : |heckeRSeries 2 2 u| ≤ 10 := by rw [hsp2.1]; refine (abs_add_le _ _).trans ((add_le_add hsp2.2 (htl 2 (by norm_num))).trans ?_); rw [heckeHarmonicCoeff_k123_values.2.1.1]; norm_num
  have hR3 : heckeRSeries 2 3 u ≤ 775 / 100 := by linarith [(abs_le.mp ((htl 3 (by norm_num)).trans (by norm_num : _ ≤ (775 / 100 : ℝ)))).2, hsp3.1, ht3_np]
  have t1 : heckeRSeries 2 3 u / (1 + heckeRSeries 2 0 u) ≤ 776 / 100 := (div_le_iff₀ hd_pos).mpr (by linarith)
  have t2 : -(3 * heckeRSeries 2 2 u * heckeRSeries 2 1 u) / (1 + heckeRSeries 2 0 u) ^ 2 ≤ 29 := by
    rw [div_le_iff₀ (sq_pos_of_pos hd_pos)]; have : |heckeRSeries 2 2 u * heckeRSeries 2 1 u| ≤ 10 * (96 / 100) := by rw [abs_mul]; exact mul_le_mul hR2 hR1 (abs_nonneg _) (by norm_num)
    nlinarith [(abs_le.mp this).1, hd]
  have t3 : 2 * heckeRSeries 2 1 u ^ 3 / (1 + heckeRSeries 2 0 u) ^ 3 ≤ 2 := by
    rw [div_le_iff₀ (pow_pos hd_pos 3)]; have hle : heckeRSeries 2 1 u ^ 3 ≤ (96 / 100 : ℝ) ^ 3 := (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hR1 3)
    nlinarith [pow_le_pow_left₀ (by norm_num) hd 3]
  rw [neg_div] at t2; unfold heckeL3; dsimp only; linarith

private lemma hecke_R_unif_bd {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) {u : ℝ} (hu : 0 ≤ u) : |heckeRSeries k 0 u| ≤ 26000 ∧ |heckeRSeries k 1 u| ≤ 26000 := by
  have hpi := hecke_pi_and_tail_bounds hk1 hk2 hu
  have bd : ∀ j : ℕ, j ≤ 1 → |heckeRSeries k j u| ≤ 26000 := fun j hj => by
    unfold heckeRSeries; rw [heckeRSeries_split_prefix k j 4 (by linarith) (polyaXVar u) (by linarith [hpi.1])]
    have hpre : |∑ m ∈ Finset.range 4, heckeRTermX k j m (polyaXVar u)| ≤ 25000 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m hm => show |heckeRTermX k j m (polyaXVar u)| ≤ 3125 * 2 from by
        have hm4 : m < 4 := Finset.mem_range.mp hm; set z := ((m + 1 : ℕ) : ℝ) * polyaXVar u
        have hz0 : 0 ≤ z := by dsimp only [z]; unfold polyaXVar; positivity
        have h1 : ((m + 2 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by linarith : m + 2 ≤ 5)
        have hp1 : ((m + 2 : ℕ) : ℝ) ^ (2 * k + 1) ≤ (5 : ℝ) ^ (2 * k + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
        have hp2 : (5 : ℝ) ^ (2 * k + 1) ≤ (5 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) (by linarith : 2 * k + 1 ≤ 5)
        have hc : |heckeHarmonicCoeff k (m + 2)| ≤ 3125 := (heckeHarmonicCoeff_abs_le k (m + 2)).trans (hp1.trans (hp2.trans (by norm_num)))
        have hE : |polyaEPoly j z| * Real.exp (-z) ≤ 2 := by
          rcases j with _ | _ | j'
          · simp only [polyaEPoly, abs_one, one_mul]; exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
          · simp only [polyaEPoly]; rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hz0, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos z)]; linarith [Real.add_one_le_exp z]
          · exfalso; linarith
        unfold heckeRTermX; rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (Real.exp_pos _), mul_assoc]; exact mul_le_mul hc hE (by positivity) (by norm_num)).trans_eq (by simp; norm_num))
    have htl : |∑' m : ℕ, heckeRTermX k j (m + 4) (polyaXVar u)| ≤ 1000 := by
      rcases j with _ | _ | j'
      · exact hpi.2.1.trans (by split_ifs <;> norm_num)
      · exact (hpi.2.2.1 : |∑' m : ℕ, heckeRTermX k 1 (m + 4) (polyaXVar u)| ≤ _).trans (by split_ifs <;> norm_num)
      · exfalso; linarith
    exact (abs_add_le _ _).trans (by linarith)
  exact ⟨bd 0 (by norm_num), bd 1 (by norm_num)⟩

/-- `L_1''''(u) ≤ 0` everywhere on `u ≥ 0` (`7` boxes on `[3.14152, 8.0]` + analytic tail `x ≥ 7.99`). -/
theorem hecke_one_log_deriv4_nonpos : ∀ u : ℝ, 0 ≤ u → iteratedDeriv 4 (fun t => Real.log (heckePolyaKernel 1 t)) u ≤ 0 := fun u hu => by
  have ⟨hchain, _, _⟩ := hasDerivAt_log_heckePolyaKernel_chain (k := 1) (by norm_num) (fun _ h => hecke_one_two_1R_pos (Or.inl rfl) h)
  rw [iteratedDeriv_succ, (hchain u (by linarith)).2.2.2.2.2.2.deriv]
  by_cases hle : polyaXVar u ≤ ((4 * 200000 : ℕ) : ℝ) / 100000
  · have hpi := hecke_pi_and_tail_bounds (k := 1) (by norm_num) (by norm_num) hu; simp only [↓reduceIte] at hpi
    have hc2 : heckeHarmonicCoeff 1 2 = ((-4 : ℤ) : ℝ) := by norm_num [heckeHarmonicCoeff_k123_values.1.1]
    have hc4 : heckeHarmonicCoeff 1 4 = ((16 : ℤ) : ℝ) := by norm_num [heckeHarmonicCoeff_k123_values.1.2.1]
    have hc5 : heckeHarmonicCoeff 1 5 = ((-14 : ℤ) : ℝ) := by norm_num [heckeHarmonicCoeff_k123_values.1.2.2]
    exact heckeL4_nonpos_of_chain5 hc2 hc4 hc5
      1 2 52 2300 100000 ⟨by push_cast; exact hpi.2.1, by push_cast; exact hpi.2.2.1, by push_cast; exact hpi.2.2.2.1, by push_cast; exact hpi.2.2.2.2.1, by push_cast; exact hpi.2.2.2.2.2⟩
      [78538, 87458, 108370, 112250, 112525, 162475, 163025, 200000] 78538 200000 rfl rfl rfl (by linarith [hpi.1]) hle
  · exact hecke_one_L4_ge_799 (by linarith)

theorem hecke_one_L3_nonpos : ∀ u : ℝ, 0 ≤ u → iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel 1 t)) u ≤ 0 := fun u hu => by
  have ⟨hchain, _, hd3_0⟩ := hasDerivAt_log_heckePolyaKernel_chain (k := 1) (by norm_num) (fun _ h => hecke_one_two_1R_pos (Or.inl rfl) h)
  have hanti : AntitoneOn (iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel 1 t))) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuousOn_of_forall_continuousAt fun t ht => (hchain t (by linarith [Set.mem_Ici.mp ht])).2.2.2.2.2.2.continuousAt)
      (fun t ht => (hchain t (by linarith [show (0 : ℝ) < t by simpa [interior_Ici] using ht])).2.2.2.2.2.2.differentiableAt.differentiableWithinAt)
      fun t ht => by have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht); rw [← iteratedDeriv_succ]; exact hecke_one_log_deriv4_nonpos t ht0
  exact hd3_0 ▸ hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu

theorem hecke_one_all_n_turan_and_deg2_jensen_hyperbolic :
    (∀ u : ℝ, 0 ≤ u → 0 < heckePolyaKernel 1 u) ∧ (∀ n : ℕ, Tendsto (fun u : ℝ => u ^ (2 * n + 1) * heckePolyaKernel 1 u) atTop (𝓝 0)) ∧
    MonotoneOn (fun u : ℝ => -deriv (heckePolyaKernel 1) u / (u * heckePolyaKernel 1 u)) (Set.Ioi 0) ∧
    (∀ n : ℕ, let γ := heckePolyaJensenGamma 1; 0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n)) :=
  hecke_turan_of_L3_nonpos (by norm_num) (fun _ h => hecke_one_two_1R_pos (Or.inl rfl) h) (by norm_num) (fun _ hu => hecke_R_unif_bd (by norm_num) (by norm_num) hu) hecke_one_L3_nonpos

theorem hecke_one_radial_logSlope_monotone : MonotoneOn (fun u : ℝ => -deriv (heckePolyaKernel 1) u / (u * heckePolyaKernel 1 u)) (Set.Ioi 0) :=
  hecke_one_all_n_turan_and_deg2_jensen_hyperbolic.2.2.1

/-- `L_2'''(u) ≤ 0` on `u ≥ 0` (`38` boxes `L_2'''' ≤ 0` on `[0, 1/4]` + analytic `L_2''' ≤ 0` on `[1/4, ∞)`). -/
theorem hecke_two_log_deriv3_nonpos : ∀ u : ℝ, 0 ≤ u → iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel 2 t)) u ≤ 0 := fun u hu => by
  have ⟨hchain, _, hd3_0⟩ := hasDerivAt_log_heckePolyaKernel_chain (k := 2) (by norm_num) (fun _ h => hecke_one_two_1R_pos (Or.inr rfl) h)
  have hx_q : (517 / 100 : ℝ) ≤ polyaXVar (1 / 4) ∧ polyaXVar (1 / 4) ≤ (519 / 100 : ℝ) := by
    have hs := expNegPt5_sound (by norm_num : 50000 ≤ 200000); change (60648 : ℝ) / 100000 ≤ Real.exp (-((50000 : ℝ) / 100000)) ∧ Real.exp (-((50000 : ℝ) / 100000)) ≤ 60655 / 100000 at hs
    rw [show -((50000 : ℝ) / 100000) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg] at hs
    have hinv_lo : (100000 / 60655 : ℝ) ≤ Real.exp (1 / 2) := by rw [div_le_iff₀ (by norm_num)]; nlinarith [hs.2, mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
    have hinv_hi : Real.exp (1 / 2) ≤ (100000 / 60648 : ℝ) := by rw [le_div_iff₀ (by norm_num)]; nlinarith [hs.1, mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
    unfold polyaXVar; rw [show (2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num]; constructor <;> nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]
  by_cases hq : u ≤ 1 / 4
  · have hanti : AntitoneOn (iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel 2 t))) (Set.Icc 0 (1 / 4)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 4)) (continuousOn_of_forall_continuousAt fun t ht => (hchain t (by linarith [ht.1])).2.2.2.2.2.2.continuousAt)
        (fun t ht => (hchain t (by linarith [(interior_subset ht).1])).2.2.2.2.2.2.differentiableAt.differentiableWithinAt)
        fun t ht => by
          have htI := interior_subset ht; have hpi := hecke_pi_and_tail_bounds (k := 2) (by norm_num) (by norm_num) htI.1; simp only [show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte] at hpi
          have hx_ub : polyaXVar t ≤ 519 / 100 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [htI.2])) Real.pi_pos.le).trans hx_q.2
          rw [(hchain t (by linarith [htI.1])).2.2.2.2.2.2.deriv]
          have hc2 : heckeHarmonicCoeff 2 2 = ((16 : ℤ) : ℝ) := by norm_num [heckeHarmonicCoeff_k123_values.2.1.1]
          have hc4 : heckeHarmonicCoeff 2 4 = ((256 : ℤ) : ℝ) := by norm_num [heckeHarmonicCoeff_k123_values.2.1.2.1]
          have hc5 : heckeHarmonicCoeff 2 5 = ((-1054 : ℤ) : ℝ) := by norm_num [heckeHarmonicCoeff_k123_values.2.1.2.2]
          have hts : |∑' m : ℕ, heckeRTermX 2 0 (m + 4) (polyaXVar t)| ≤ (2 : ℝ) / 100000 ∧
              |∑' m : ℕ, heckeRTermX 2 1 (m + 4) (polyaXVar t)| ≤ (75 : ℝ) / 100000 ∧
              |∑' m : ℕ, heckeRTermX 2 2 (m + 4) (polyaXVar t)| ≤ (3300 : ℝ) / 100000 ∧
              |∑' m : ℕ, heckeRTermX 2 3 (m + 4) (polyaXVar t)| ≤ (145000 : ℝ) / 100000 ∧
              |∑' m : ℕ, heckeRTermX 2 4 (m + 4) (polyaXVar t)| ≤ (6360000 : ℝ) / 100000 :=
            ⟨hpi.2.1, hpi.2.2.1, hpi.2.2.2.1, hpi.2.2.2.2.1, hpi.2.2.2.2.2⟩
          rcases le_or_gt (polyaXVar t) ((4 * 82480 : ℕ) / 100000 : ℝ) with h1 | h1
          · exact heckeL4_nonpos_of_chain5 hc2 hc4 hc5 2 75 3300 145000 6360000 hts
              [78538, 78820, 79126, 79428, 79724, 80024, 80338, 80676, 81000, 81326, 81700, 82092, 82480] 78538 82480 rfl rfl rfl (by linarith [hpi.1]) h1
          · rcases le_or_gt (polyaXVar t) ((4 * 87974 : ℕ) / 100000 : ℝ) with h2 | h2
            · exact heckeL4_nonpos_of_chain5 hc2 hc4 hc5 2 75 3300 145000 6360000 hts
                [82480, 82878, 83320, 83780, 84264, 84756, 85318, 85597, 85876, 86530, 87210, 87974] 82480 87974 rfl rfl rfl (by linarith [h1]) h2
            · rcases le_or_gt (polyaXVar t) ((4 * 103606 : ℕ) / 100000 : ℝ) with h3 | h3
              · exact heckeL4_nonpos_of_chain5 hc2 hc4 hc5 2 75 3300 145000 6360000 hts
                  [87974, 88814, 89766, 90822, 92072, 93484, 95252, 97382, 100094, 103606] 87974 103606 rfl rfl rfl (by linarith [h2]) h3
              · exact heckeL4_nonpos_of_chain5 hc2 hc4 hc5 2 75 3300 145000 6360000 hts
                  [103606, 108254, 112250, 112525, 120106, 129130, 129750] 103606 129750 rfl rfl rfl (by linarith [h3]) (by norm_num; exact hx_ub)
    exact hd3_0 ▸ hanti ⟨le_rfl, by norm_num⟩ ⟨hu, hq⟩ hu
  · rw [(hchain u (by linarith)).2.2.2.2.2.1]
    exact hecke_two_L3_ge_517 (hx_q.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [not_le.mp hq])) Real.pi_pos.le))

theorem hecke_two_all_n_turan_and_deg2_jensen_hyperbolic :
    (∀ u : ℝ, 0 ≤ u → 0 < heckePolyaKernel 2 u) ∧ (∀ n : ℕ, Tendsto (fun u : ℝ => u ^ (2 * n + 1) * heckePolyaKernel 2 u) atTop (𝓝 0)) ∧
    MonotoneOn (fun u : ℝ => -deriv (heckePolyaKernel 2) u / (u * heckePolyaKernel 2 u)) (Set.Ioi 0) ∧
    (∀ n : ℕ, let γ := heckePolyaJensenGamma 2; 0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n)) :=
  hecke_turan_of_L3_nonpos (by norm_num) (fun _ h => hecke_one_two_1R_pos (Or.inr rfl) h) (by norm_num) (fun _ hu => hecke_R_unif_bd (by norm_num) (by norm_num) hu) hecke_two_log_deriv3_nonpos

theorem hecke_two_radial_logSlope_monotone : MonotoneOn (fun u : ℝ => -deriv (heckePolyaKernel 2) u / (u * heckePolyaKernel 2 u)) (Set.Ioi 0) :=
  hecke_two_all_n_turan_and_deg2_jensen_hyperbolic.2.2.1

/-- **`R5-GUARD-H2`:** Positive fourth log-derivative witness `L_2''''(2/5) > 0`. -/
theorem r5_guard_h2_psi2_fourth_deriv_pos_witness : 0 < iteratedDeriv 4 (fun u => Real.log (heckePolyaKernel 2 u)) (2 / 5) := by
  have ⟨hchain, _, _⟩ := hasDerivAt_log_heckePolyaKernel_chain (k := 2) (by norm_num) (fun _ h => hecke_one_two_1R_pos (Or.inr rfl) h)
  rw [iteratedDeriv_succ, (hchain (2 / 5) (by norm_num)).2.2.2.2.2.2.deriv]
  set x := polyaXVar (2 / 5)
  have hx_bd : (699120 / 100000 : ℝ) ≤ x ∧ x ≤ (699240 / 100000 : ℝ) := by
    have hs := expNegPt5_sound (by norm_num : 80000 ≤ 200000); change (44930 : ℝ) / 100000 ≤ Real.exp (-((80000 : ℝ) / 100000)) ∧ Real.exp (-((80000 : ℝ) / 100000)) ≤ 44935 / 100000 at hs
    rw [show -((80000 : ℝ) / 100000) = -(4 / 5 : ℝ) by norm_num, Real.exp_neg] at hs
    have hlo : (100000 / 44935 : ℝ) ≤ Real.exp (4 / 5) := by rw [div_le_iff₀ (by norm_num)]; nlinarith [hs.2, mul_inv_cancel₀ (Real.exp_pos (4 / 5 : ℝ)).ne']
    have hhi : Real.exp (4 / 5) ≤ (100000 / 44930 : ℝ) := by rw [le_div_iff₀ (by norm_num)]; nlinarith [hs.1, mul_inv_cancel₀ (Real.exp_pos (4 / 5 : ℝ)).ne']
    change (699120 / 100000 : ℝ) ≤ Real.pi * Real.exp (2 * (2 / 5)) ∧ Real.pi * Real.exp (2 * (2 / 5)) ≤ 699240 / 100000
    rw [show 2 * (2 / 5 : ℝ) = 4 / 5 by norm_num]; constructor <;> nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]
  have heL := expNeg4_8_sound (by norm_num : 174780 ≤ 200000); have heR := expNeg4_8_sound (by norm_num : 174810 ≤ 200000)
  have hdL : (((expNeg4_8 174780).1 / 1000 : ℕ) : ℝ) / 100000 ≤ Real.exp (-((699120 : ℕ) / 100000 : ℝ)) ∧ Real.exp (-((699120 : ℕ) / 100000 : ℝ)) ≤ ((((expNeg4_8 174780).2 + 999) / 1000 : ℕ) : ℝ) / 100000 := by
    have h1 : (((expNeg4_8 174780).1 / 1000 : ℕ) : ℝ) * 1000 ≤ ((expNeg4_8 174780).1 : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ 1000
    have hmod := Nat.div_add_mod ((expNeg4_8 174780).2 + 999) 1000; have hlt : ((expNeg4_8 174780).2 + 999) % 1000 ≤ 999 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by norm_num))
    have h2 : ((expNeg4_8 174780).2 : ℝ) ≤ ((((expNeg4_8 174780).2 + 999) / 1000 : ℕ) : ℝ) * 1000 := by exact_mod_cast (by linarith [mul_comm 1000 (((expNeg4_8 174780).2 + 999) / 1000)] : (expNeg4_8 174780).2 ≤ (((expNeg4_8 174780).2 + 999) / 1000) * 1000)
    rw [show (4 * 174780 : ℕ) = 699120 by norm_num] at heL; push_cast at heL ⊢; constructor <;> linarith
  have hdR : (((expNeg4_8 174810).1 / 1000 : ℕ) : ℝ) / 100000 ≤ Real.exp (-((699240 : ℕ) / 100000 : ℝ)) ∧ Real.exp (-((699240 : ℕ) / 100000 : ℝ)) ≤ ((((expNeg4_8 174810).2 + 999) / 1000 : ℕ) : ℝ) / 100000 := by
    have h1 : (((expNeg4_8 174810).1 / 1000 : ℕ) : ℝ) * 1000 ≤ ((expNeg4_8 174810).1 : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ 1000
    have hmod := Nat.div_add_mod ((expNeg4_8 174810).2 + 999) 1000; have hlt : ((expNeg4_8 174810).2 + 999) % 1000 ≤ 999 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by norm_num))
    have h2 : ((expNeg4_8 174810).2 : ℝ) ≤ ((((expNeg4_8 174810).2 + 999) / 1000 : ℕ) : ℝ) * 1000 := by exact_mod_cast (by linarith [mul_comm 1000 (((expNeg4_8 174810).2 + 999) / 1000)] : (expNeg4_8 174810).2 ≤ (((expNeg4_8 174810).2 + 999) / 1000) * 1000)
    rw [show (4 * 174810 : ℕ) = 699240 by norm_num] at heR; push_cast at heR ⊢; constructor <;> linarith
  have hq : Real.exp (-(699120 / 100000 : ℝ) / 4) ≤ 17417 / 100000 := by
    rw [show -(699120 / 100000 : ℝ) / 4 = -((699120 / 100000 : ℝ) / 4) by ring]
    exact exp_neg_le_pt5_pow (m := 1) (xN := 174780) (eHi := 17417) (by norm_num) rfl (by norm_num) (by norm_num)
  have hez : Real.exp (-(((2 + 1 : ℕ) : ℝ) * (699120 / 100000 : ℝ))) ≤ (17417 / 100000 : ℝ) ^ 12 := exp_neg_le_pt5_pow (m := 12) (xN := 174780) (eHi := 17417) (by norm_num) rfl (by norm_num) le_rfl
  have htl : ∀ j : ℕ, j ≤ 4 → |∑' m : ℕ, heckeRTermX 2 j (m + 2) x| ≤ (((4 : ℝ) / 3) / (699120 / 100000)) ^ 5 * (2 : ℝ) ^ j * (3 * (699120 / 100000)) ^ (5 + j) * (17417 / 100000 : ℝ) ^ 12 / (1 - 17417 / 100000) := fun j hj => by
    have hjR : (j : ℝ) ≤ 4 := Nat.cast_le.mpr hj
    have h := hecke_tail_abs_le 2 j 2 hj (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) hez hq hx_bd.1
    dsimp only at h; norm_num at h ⊢; exact h
  have hsp : ∀ j : ℕ, j ≤ 4 → heckeRSeries 2 j (2 / 5) = 16 * (-1 : ℝ) ^ j * gPolya j x + ∑' m : ℕ, heckeRTermX 2 j (m + 2) x := fun j hj => by
    unfold heckeRSeries; rw [heckeRSeries_split_prefix 2 j 2 hj x (by linarith), Finset.sum_range_succ, Finset.sum_range_one]
    have hc3 : heckeRTermX 2 j 1 x = 0 := by unfold heckeRTermX; rw [(heckeHarmonicCoeff_eval_le7 2).2.2.1]; simp
    rw [hc3, add_zero]; unfold heckeRTermX gPolya; rw [heckeHarmonicCoeff_k123_values.2.1.1]; simp only [zero_add, Nat.cast_one, one_mul]; ring
  have hg0 := gBoxIv5_sound (j := 0) (a := 1) (xloN := 699120) (xhiN := 699240) (res := (91, 93)) rfl hdL.1 hdL.2 hdR.1 hdR.2 hx_bd.1 hx_bd.2
  have hg1 := gBoxIv5_sound (j := 1) (a := 1) (xloN := 699120) (xhiN := 699240) (res := (1272, 1301)) rfl hdL.1 hdL.2 hdR.1 hdR.2 hx_bd.1 hx_bd.2
  have hg2 := gBoxIv5_sound (j := 2) (a := 1) (xloN := 699120) (xhiN := 699240) (res := (15252, 15582)) rfl hdL.1 hdL.2 hdR.1 hdR.2 hx_bd.1 hx_bd.2
  have hg3 := gBoxIv5_sound (j := 3) (a := 1) (xloN := 699120) (xhiN := 699240) (res := (147198, 150340)) rfl hdL.1 hdL.2 hdR.1 hdR.2 hx_bd.1 hx_bd.2
  have hg4 := gBoxIv5_sound (j := 4) (a := 1) (xloN := 699120) (xhiN := 699240) (res := (982143, 1002686)) rfl hdL.1 hdL.2 hdR.1 hdR.2 hx_bd.1 hx_bd.2
  simp only [Nat.cast_one, one_mul] at hg0 hg1 hg2 hg3 hg4
  have hR0 : 0 ≤ heckeRSeries 2 0 (2 / 5) ∧ heckeRSeries 2 0 (2 / 5) ≤ 16 / 1000 := by rw [hsp 0 (by norm_num)]; have ht := (htl 0 (by norm_num)).trans (by norm_num : _ ≤ (1 / 100000 : ℝ)); norm_num at hg0; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  have hR1 : -(21 / 100 : ℝ) ≤ heckeRSeries 2 1 (2 / 5) ∧ heckeRSeries 2 1 (2 / 5) ≤ -(20 / 100) := by rw [hsp 1 (by norm_num)]; have ht := (htl 1 (by norm_num)).trans (by norm_num : _ ≤ (1 / 10000 : ℝ)); norm_num at hg1; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  have hR2 : (243 / 100 : ℝ) ≤ heckeRSeries 2 2 (2 / 5) ∧ heckeRSeries 2 2 (2 / 5) ≤ 251 / 100 := by rw [hsp 2 (by norm_num)]; have ht := (htl 2 (by norm_num)).trans (by norm_num : _ ≤ (2 / 1000 : ℝ)); norm_num at hg2; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  have hR3 : -(242 / 10 : ℝ) ≤ heckeRSeries 2 3 (2 / 5) ∧ heckeRSeries 2 3 (2 / 5) ≤ -(234 / 10) := by rw [hsp 3 (by norm_num)]; have ht := (htl 3 (by norm_num)).trans (by norm_num : _ ≤ (8 / 100 : ℝ)); norm_num at hg3; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  have hR4 : (154 : ℝ) ≤ heckeRSeries 2 4 (2 / 5) := by rw [hsp 4 (by norm_num)]; have ht := (htl 4 (by norm_num)).trans (by norm_num : _ ≤ (3 : ℝ)); norm_num at hg4; linarith [(abs_le.mp ht).1]
  have hd1 : (1 : ℝ) ≤ 1 + heckeRSeries 2 0 (2 / 5) := by linarith
  have ht1 : (1515 / 10 : ℝ) ≤ heckeRSeries 2 4 (2 / 5) / (1 + heckeRSeries 2 0 (2 / 5)) :=
    (le_div_iff₀ (by linarith)).mpr (by nlinarith only [hR0.2, hR4])
  have ht2 : -(393 / 10 : ℝ) ≤ -(4 * heckeRSeries 2 3 (2 / 5) * heckeRSeries 2 1 (2 / 5) + 3 * heckeRSeries 2 2 (2 / 5) ^ 2) / (1 + heckeRSeries 2 0 (2 / 5)) ^ 2 := by
    have hd2 : (1 : ℝ) ≤ (1 + heckeRSeries 2 0 (2 / 5)) ^ 2 := one_le_pow₀ hd1
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith only [hR1.1, hR1.2, hR2.1, hR2.2, hR3.1, hR3.2, hd2]
  have ht3 : (1 : ℝ) ≤ 12 * heckeRSeries 2 2 (2 / 5) * heckeRSeries 2 1 (2 / 5) ^ 2 / (1 + heckeRSeries 2 0 (2 / 5)) ^ 3 := by
    have hd3 : (1 + heckeRSeries 2 0 (2 / 5)) ^ 3 ≤ (1016 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith [hR0.2]) 3
    have h1sq : (20 / 100 : ℝ) ^ 2 ≤ heckeRSeries 2 1 (2 / 5) ^ 2 := by nlinarith only [hR1.1, hR1.2]
    rw [le_div_iff₀ (pow_pos (by linarith) 3)]; nlinarith only [hR2.1, h1sq, hd3]
  have ht4 : 6 * heckeRSeries 2 1 (2 / 5) ^ 4 / (1 + heckeRSeries 2 0 (2 / 5)) ^ 4 ≤ 1 / 10 := by
    have hsq : heckeRSeries 2 1 (2 / 5) ^ 2 ≤ (21 / 100 : ℝ) ^ 2 := by nlinarith only [hR1.1, hR1.2]
    have h4 : heckeRSeries 2 1 (2 / 5) ^ 4 ≤ (21 / 100 : ℝ) ^ 4 := by
      rw [show heckeRSeries 2 1 (2 / 5) ^ 4 = (heckeRSeries 2 1 (2 / 5) ^ 2) ^ 2 by ring,
          show (21 / 100 : ℝ) ^ 4 = ((21 / 100 : ℝ) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
    have hd4 : (1 : ℝ) ≤ (1 + heckeRSeries 2 0 (2 / 5)) ^ 4 := one_le_pow₀ hd1
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [h4, hd4])
  rw [neg_div] at ht2; unfold heckeLog1RDeriv4; dsimp only; linarith only [hx_bd.2, ht1, ht2, ht3, ht4]

/-- Master summary bundling `H1` low-weight modular inversion, theta positivity, real-axis zero-freeness, all-`n` degree-2 Turán (`k = 1, 2`), and formal guardrails `R5-GUARD-H1` & `R5-GUARD-H2`. -/
theorem hecke_low_weight_theta_turan_and_guards_summary :
    (∀ {k : ℕ} {t : ℝ}, 1 ≤ k → 0 < t → heckeTheta4k k (1 / t) = t ^ (4 * k + 1) * heckeTheta4k k t) ∧
    (∀ k : ℕ, k = 1 ∨ k = 2 → ∀ σ : ℝ, 0 < heckeLambdaReal k σ ∧ heckeLambda k (σ : ℂ) ≠ 0) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ u : ℝ, heckePolyaKernel k (-u) = heckePolyaKernel k u) ∧
    (∀ k : ℕ, ContDiff ℝ 5 (heckePolyaKernel k)) ∧
    (∀ u : ℝ, 0 ≤ u → iteratedDeriv 4 (fun t => Real.log (heckePolyaKernel 1 t)) u ≤ 0) ∧
    (∀ u : ℝ, 0 ≤ u → iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel 2 t)) u ≤ 0) ∧
    (∀ k : ℕ, k = 1 ∨ k = 2 → ∀ n : ℕ, let γ := heckePolyaJensenGamma k; 0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n)) ∧
    heckeTheta4k 3 1 < 0 ∧
    0 < iteratedDeriv 4 (fun u => Real.log (heckePolyaKernel 2 u)) (2 / 5) :=
  ⟨fun hk ht => heckeTheta4k_one_div hk ht, heckeLambda_one_two_real_axis_pos_and_ne_zero, fun _ hk u => heckePolyaKernel_even hk u,
    heckePolyaKernel_contDiff, hecke_one_log_deriv4_nonpos, hecke_two_log_deriv3_nonpos,
    fun k hk => by rcases hk with rfl | rfl; exact hecke_one_all_n_turan_and_deg2_jensen_hyperbolic.2.2.2; exact hecke_two_all_n_turan_and_deg2_jensen_hyperbolic.2.2.2,
    r5_guard_h1_theta12_neg_at_one, r5_guard_h2_psi2_fourth_deriv_pos_witness⟩

theorem hecke_lowWeight_theta_and_turan_summary :
    (∀ {k : ℕ} {t : ℝ}, 1 ≤ k → 0 < t → heckeTheta4k k (1 / t) = t ^ (4 * k + 1) * heckeTheta4k k t) ∧
    (∀ k : ℕ, k = 1 ∨ k = 2 → ∀ σ : ℝ, 0 < heckeLambdaReal k σ ∧ heckeLambda k (σ : ℂ) ≠ 0) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ u : ℝ, heckePolyaKernel k (-u) = heckePolyaKernel k u) ∧
    (∀ k : ℕ, ContDiff ℝ 5 (heckePolyaKernel k)) ∧
    (∀ u : ℝ, 0 ≤ u → iteratedDeriv 4 (fun t => Real.log (heckePolyaKernel 1 t)) u ≤ 0) ∧
    (∀ u : ℝ, 0 ≤ u → iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel 2 t)) u ≤ 0) ∧
    (∀ k : ℕ, k = 1 ∨ k = 2 → ∀ n : ℕ, let γ := heckePolyaJensenGamma k; 0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n)) ∧
    heckeTheta4k 3 1 < 0 ∧
    0 < iteratedDeriv 4 (fun u => Real.log (heckePolyaKernel 2 u)) (2 / 5) :=
  hecke_low_weight_theta_turan_and_guards_summary

end
end ExactFlickerTheorem.RiemannHypothesis.Research.HeckeLowWeightThetaAndTuranBridge
