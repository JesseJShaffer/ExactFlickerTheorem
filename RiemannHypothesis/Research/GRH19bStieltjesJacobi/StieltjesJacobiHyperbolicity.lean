module

public import Topologies.EuclideanFractionSignatures
public import RiemannHypothesis.Research.GRH19bJacobi.TridiagonalJacobiCharpoly
public import RiemannHypothesis.Research.GRH19bJacobi.TridiagonalWeylPerturbation
public import RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

public import RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.V338

@[expose] public section
open Topologies.EuclideanFractionSignatures
open V331 Polynomial Matrix
open RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
open RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

open RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine

theorem ordered_charpoly (D E : ℕ → ℝ) (d : ℕ) :
    let P := (jacobiMat D E d).charpoly
    P.Monic ∧ P.natDegree = d ∧
    (∃ u : Fin d → ℝ, Monotone u ∧ P = ∏ i, (X - C (u i))) ∧ IsHyperbolicRealPoly P := by
  have h := jacobiMat_isHermitian D E d
  have fac : (jacobiMat D E d).charpoly = ∏ i, (X - C (ordered h i)) := by
    apply Polynomial.funext
    intro x
    simp only [ordered_prod h, eval_prod, eval_sub, eval_X, eval_C]
  refine ⟨Matrix.charpoly_monic _, ?_, ⟨_, ordered_mono h, fac⟩, ?_⟩
  · simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · intro z hz
    rw [fac, map_prod] at hz
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    rw [_root_.map_sub, aeval_X, aeval_C, sub_eq_zero] at hi
    rw [hi]
    exact Complex.ofReal_im _

theorem stieltjes_jacobi_charpoly_and_hyperbolicity
    (P : ℕ → Polynomial ℝ) (D B : ℕ → ℝ)
    (h₀ : P 0 = 1) (h₁ : P 1 = X - C (D 0))
    (step : ∀ k, P (k+2) = (X - C (D (k+1))) * P (k+1) - C (B k) * P k)
    (pos : ∀ k, 0 ≤ B k) (d : ℕ) :
    P d = (jacobiMat D (fun k => Real.sqrt (B k)) d).charpoly ∧
    (P d).Monic ∧ (P d).natDegree = d ∧
    (∃ u : Fin d → ℝ, Monotone u ∧ P d = ∏ i, (X - C (u i))) ∧ IsHyperbolicRealPoly (P d) := by
  let E := fun k => Real.sqrt (B k)
  have det (m : ℕ) (x : ℝ) : (P m).eval x = (x • 1 - jacobiMat D E m).det := by
    induction m using Nat.twoStepInduction with
    | zero => simp [h₀]
    | one => simp [h₁, jacobiMat]
    | more k hk hl =>
      rw [step, jacobi_continuant]
      simp only [eval_sub, eval_mul, eval_X, eval_C, hk, hl, E, Real.sq_sqrt (pos k)]
  have eq : P d = (jacobiMat D E d).charpoly :=
    Polynomial.funext fun x => (det d x).trans (jacobi_eval D E d x).symm
  exact ⟨eq, eq.symm ▸ ordered_charpoly D E d⟩

/-- The quotient is X-a. Read the negative Euclidean remainder coefficient by coefficient. -/
def negRest (f g : ℕ → ℚ) (a : ℚ) (i : ℕ) : ℚ :=
  (if i = 0 then 0 else g (i-1)) - a*g i - f i

def scanStieltjes : ℕ → (ℕ → ℚ) → (ℕ → ℚ) → Bool
  | 0, f, g => f 1 == 1 && g 0 == 1
  | k+1, f, g =>
    let rest := negRest f g (g k - f (k+1))
    let b := rest k
    if 0 < b then f (k+2) == 1 && g (k+1) == 1 &&
      scanStieltjes k g (fun i => rest i / b)
    else false

def checkCoeffs : ℕ → (ℕ → ℚ) → Bool
  | 0, f => f 0 == 1
  | k+1, f => scanStieltjes k f (fun i => f (i+1) * (i+1 : ℚ) / (k+1 : ℚ))

def checkStieltjesPos (P : Polynomial ℚ) : Bool := checkCoeffs P.natDegree P.coeff

noncomputable def continuantsQ (D B : ℕ → ℚ) : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => X - C (D 0)
  | k+2 => (X - C (D (k+1))) * continuantsQ D B (k+1) - C (B k) * continuantsQ D B k

theorem extend_chain (D B : ℕ → ℚ) (k : ℕ) (a b : ℚ) (i : ℕ) (hi : i ≤ k+1) :
    continuantsQ (fun j => if j = k+1 then a else D j) (fun j => if j = k then b else B j) i =
    continuantsQ D B i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [continuantsQ]
  | one => simp [continuantsQ]
  | more j hj hl =>
    rw [continuantsQ, continuantsQ, hj (by linarith), hl (by linarith)]
    simp only [ite_eq_right (show j ≠ k by linarith), ite_eq_right (show j+1 ≠ k+1 by linarith)]

theorem negative_remainder_read (F G : Polynomial ℚ) (a : ℚ) (i : ℕ) :
    ((X - C a)*G - F).coeff i = negRest F.coeff G.coeff a i := by
  cases i <;> simp [negRest, sub_mul, coeff_C_mul, coeff_X_mul]

theorem remainder_degree (F G : Polynomial ℚ) (k : ℕ)
    (hf : F.natDegree ≤ k+2) (hg : G.natDegree ≤ k+1)
    (lf : F.coeff (k+2) = 1) (lg : G.coeff (k+1) = 1) :
    ((X - C (G.coeff k - F.coeff (k+1)))*G - F).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  cases i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ j =>
    simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    by_cases h : j = k
    · rw [h, lg]
      ring
    have hj : k < j := lt_of_le_of_ne (Nat.le_of_lt_succ hi) (Ne.symm h)
    rw [coeff_eq_zero_of_natDegree_lt (show G.natDegree < j+1 by linarith)]
    by_cases h' : j = k+1
    · rw [h', lg, lf]
      ring
    have hj' : k+1 < j := lt_of_le_of_ne hj (Ne.symm h')
    rw [coeff_eq_zero_of_natDegree_lt (show G.natDegree < j by linarith),
        coeff_eq_zero_of_natDegree_lt (show F.natDegree < j+1 by linarith)]
    ring

theorem scan_chain (k : ℕ) (F G : Polynomial ℚ)
    (hf : F.natDegree ≤ k+1) (hg : G.natDegree ≤ k)
    (yes : scanStieltjes k F.coeff G.coeff = true) :
    ∃ D B : ℕ → ℚ, (∀ j, 0 < B j) ∧ F = continuantsQ D B (k+1) ∧ G = continuantsQ D B k := by
  induction k generalizing F G with
  | zero =>
    simp only [scanStieltjes, Bool.and_eq_true, beq_iff_eq] at yes
    refine ⟨fun _ => -F.coeff 0, fun _ => 1, fun _ => one_pos, ?_, ?_⟩
    · ext i
      match i with
      | 0 => simp [continuantsQ]
      | 1 => simp [continuantsQ, yes.1]
      | j+2 =>
        rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree < j+2 by linarith)]
        simp [continuantsQ, coeff_X]
    · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hg), yes.2, continuantsQ, map_one]
  | succ k ih =>
    let a := G.coeff k - F.coeff (k+1)
    let b := negRest F.coeff G.coeff a k
    let R := (X - C a)*G - F
    let T := C b⁻¹ * R
    rw [scanStieltjes] at yes
    split at yes
    next hb =>
      have hp : 0 < b := hb
      simp only [Bool.and_eq_true, beq_iff_eq] at yes
      have deg : R.natDegree ≤ k := remainder_degree F G k hf hg yes.1.1 yes.1.2
      have ht : T.natDegree ≤ k := (natDegree_C_mul_le _ _).trans deg
      have ct : T.coeff = fun i => negRest F.coeff G.coeff a i / b := by
        funext i
        simp only [T, R, coeff_C_mul, negative_remainder_read, div_eq_mul_inv]
        exact mul_comm _ _
      obtain ⟨D,B,hB,hG,hT⟩ := ih G T hg ht (by rw [ct]; exact yes.2)
      refine ⟨fun j => if j = k+1 then a else D j, fun j => if j = k then b else B j,
        fun j => by dsimp only; split; exact hp; exact hB j, ?_, ?_⟩
      · rw [continuantsQ, extend_chain D B k a b _ le_rfl,
            extend_chain D B k a b _ (by linarith), ← hG, ← hT]
        simp only [ite_true, T, ← mul_assoc, ← _root_.map_mul, mul_inv_cancel₀ hp.ne',
          map_one, one_mul]
        unfold R
        ring
      · rw [extend_chain D B k a b _ le_rfl]
        exact hG
    next => contradiction

theorem checkStieltjesPos_sound (P : Polynomial ℚ) (yes : checkStieltjesPos P = true) :
    IsHyperbolicRealPoly (P.map (algebraMap ℚ ℝ)) := by
  unfold checkStieltjesPos at yes
  cases h : P.natDegree with
  | zero =>
    rw [h, checkCoeffs, beq_iff_eq] at yes
    rw [eq_C_of_natDegree_eq_zero h, yes, map_one, Polynomial.map_one]
    intro z hz
    simp at hz
  | succ k =>
    rw [h, checkCoeffs] at yes
    let G := C (k+1 : ℚ)⁻¹ * derivative P
    have hg : G.natDegree ≤ k := (natDegree_C_mul_le _ _).trans
      ((natDegree_derivative_le P).trans (by rw [h, Nat.add_sub_cancel]))
    have cg : G.coeff = fun i => P.coeff (i+1) * (i+1 : ℚ) / (k+1 : ℚ) := by
      funext i
      simp only [G, coeff_C_mul, coeff_derivative]
      ring
    obtain ⟨D,B,pos,hp,_⟩ := scan_chain k P G h.le hg (by rw [cg]; exact yes)
    rw [hp]
    exact (stieltjes_jacobi_charpoly_and_hyperbolicity
      (fun i => (continuantsQ D B i).map (algebraMap ℚ ℝ)) (fun j => D j) (fun j => B j)
      (by simp [continuantsQ]) (by simp [continuantsQ, Polynomial.map_sub])
      (fun j => by simp [continuantsQ, Polynomial.map_sub, Polynomial.map_mul])
      (fun j => by exact_mod_cast (pos j).le) (k+1)).2.2.2.2

/-- Fixed-point input to the executable verifier. The index is the power of X. -/
def readSurveyPolynomial (digits : ℕ) (xs : Array ℤ) : Polynomial ℚ :=
  let f := fun i : ℕ => (xs[i]?.getD 0 : ℚ) / ((radixAnchor 10 (by norm_num)).prod digits : ℚ)
  ⟨⟨(Finset.range xs.size).filter (fun i => f i ≠ 0),
    fun i => if i < xs.size then f i else 0, by
      intro i
      by_cases h : i < xs.size <;> simp [h]⟩⟩

theorem readSurveyPolynomial_coeff (digits : ℕ) (xs : Array ℤ) (i : ℕ) (hi : i < xs.size) :
    (readSurveyPolynomial digits xs).coeff i = (xs[i] : ℚ) / 10^digits := by
  change (if i < xs.size then (xs[i]?.getD 0 : ℚ) /
    ((radixAnchor 10 (by norm_num)).prod digits : ℚ) else 0) = _
  simp [hi, radixAnchor_prod]

noncomputable def hermiteQ := continuantsQ (fun _ => 0) (fun i => i+1)

theorem hermiteQ_step (k : ℕ) :
    hermiteQ (k+2) = X * hermiteQ (k+1) - C (k+1 : ℚ) * hermiteQ k := by
  unfold hermiteQ
  rw [continuantsQ, map_zero, sub_zero]

theorem hermiteQ_real (d : ℕ) :
    (hermiteQ d).map (algebraMap ℚ ℝ) = hermiteProbPoly d := by
  induction d using Nat.twoStepInduction with
  | zero | one => simp [hermiteQ, continuantsQ, hermiteProbPoly]
  | more k hk hl =>
    rw [hermiteQ_step, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, hk, hl,
      hermiteProbPoly]
    simp

theorem hermiteQ_lead (d : ℕ) :
    (hermiteQ d).natDegree = d ∧ (hermiteQ d).coeff d = 1 := by
  obtain ⟨hm, hd⟩ := hermiteProbPoly_monic_and_natDegree d
  have lead := hm.coeff_natDegree
  rw [hd, ← hermiteQ_real, coeff_map] at lead
  rw [← hermiteQ_real, natDegree_map_eq_of_injective (f := algebraMap ℚ ℝ)
    (by exact Rat.cast_injective)] at hd
  exact ⟨hd, Rat.cast_injective (α := ℝ) (lead.trans (map_one (algebraMap ℚ ℝ)).symm)⟩

theorem hermiteQ_second (k : ℕ) : (hermiteQ (k+1)).coeff k = 0 := by
  induction k with
  | zero => simp [hermiteQ, continuantsQ]
  | succ k ih =>
    rw [hermiteQ_step, coeff_sub, coeff_X_mul, coeff_C_mul, ih,
      coeff_eq_zero_of_natDegree_lt (show (hermiteQ k).natDegree < k+1 by
        rw [(hermiteQ_lead k).1]; exact Nat.lt_succ_self _)]
    ring

/-- The actual quotient pivot vanishes and the negative remainder has leading term k+1. -/
theorem hermite_stieltjes_read (k : ℕ) :
    let f := (hermiteQ (k+2)).coeff
    let g := (hermiteQ (k+1)).coeff
    g k - f (k+1) = 0 ∧
    (∀ i, negRest f g (g k - f (k+1)) i = (k+1 : ℚ) * (hermiteQ k).coeff i) ∧
    negRest f g (g k - f (k+1)) k = (k+1 : ℚ) := by
  have ha : (hermiteQ (k+1)).coeff k - (hermiteQ (k+2)).coeff (k+1) = 0 := by
    rw [hermiteQ_second, hermiteQ_second, sub_zero]
  have hr (i : ℕ) : negRest (hermiteQ (k+2)).coeff (hermiteQ (k+1)).coeff 0 i =
      (k+1 : ℚ) * (hermiteQ k).coeff i := by
    rw [← negative_remainder_read, map_zero, sub_zero, hermiteQ_step, sub_sub_cancel, coeff_C_mul]
  dsimp only
  rw [ha]
  exact ⟨rfl, hr, by rw [hr, (hermiteQ_lead k).2, mul_one]⟩

theorem hermite_scan (k : ℕ) :
    scanStieltjes k (hermiteQ (k+1)).coeff (hermiteQ k).coeff = true := by
  induction k with
  | zero => simp [scanStieltjes, (hermiteQ_lead 1).2, (hermiteQ_lead 0).2]
  | succ k ih =>
    obtain ⟨_,hr,hb⟩ := hermite_stieltjes_read k
    have hp : (0 : ℚ) < k+1 := by positivity
    rw [scanStieltjes]
    simp only [hb, hp, ite_true, (hermiteQ_lead (k+2)).2, (hermiteQ_lead (k+1)).2,
      hr, mul_div_cancel_left₀ _ hp.ne', ih, beq_self_eq_true, Bool.and_self]

theorem hermite_derivative_agreement (k : ℕ) :
    derivative (hermiteQ (k+1)) = C (k+1 : ℚ) * hermiteQ k := by
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (by exact Rat.cast_injective)
  rw [← derivative_map, hermiteQ_real, hermiteProbPoly_derivative, Polynomial.map_mul, hermiteQ_real]
  simp

theorem hermite_verifier_agreement (d : ℕ) :
    checkStieltjesPos (hermiteQ d) = true ∧
    (hermiteQ d).map (algebraMap ℚ ℝ) = (jacobiMat diagH offH d).charpoly := by
  refine ⟨?_, (hermiteQ_real d).trans (Polynomial.funext fun x =>
    (hermite_jacobi_charpoly d x).symm)⟩
  rw [checkStieltjesPos, (hermiteQ_lead d).1]
  cases d with
  | zero => simp [checkCoeffs, (hermiteQ_lead 0).2]
  | succ k =>
    have hp : (0 : ℚ) < k+1 := by positivity
    have h : (fun i => (hermiteQ (k+1)).coeff (i+1) * (i+1 : ℚ) / (k+1 : ℚ)) =
        (hermiteQ k).coeff := by
      funext i
      rw [← coeff_derivative, hermite_derivative_agreement, coeff_C_mul, mul_div_cancel_left₀ _ hp.ne']
    rw [checkCoeffs, h, hermite_scan]

end
end ExactFlickerTheorem.Research.V338
