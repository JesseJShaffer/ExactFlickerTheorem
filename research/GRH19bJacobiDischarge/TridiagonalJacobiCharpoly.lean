module

public import RiemannHypothesis.Research.V331Promos.GRH19bAllDegreeRolleSturm
public import RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
public import RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
public import Topologies.EuclideanFractionSignatures
public import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.V331

@[expose] public noncomputable section

open Matrix Finset Topologies.EuclideanFractionSignatures
open RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
open RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge

/-- The edge indexed by k joins k to k+1. -/
def jacobiMat (diag off : ℕ → ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i.val = j.val then diag i.val
    else if i.val+1 = j.val then off i.val else if j.val+1 = i.val then off j.val else 0

variable (D E : ℕ → ℝ)

theorem jacobiMat_isHermitian (d : ℕ) : (jacobiMat D E d).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp only [conjTranspose_apply,star_trivial,jacobiMat,of_apply]
  by_cases he : j.val = i.val
  · simp [he]
  rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
  split_ifs <;> first | rfl | linarith

theorem jacobi_corner (n : ℕ) :
    (jacobiMat D E (n+1)).submatrix Fin.castSucc Fin.castSucc = jacobiMat D E n := by
  ext i j
  rfl

theorem jacobi_below (n : ℕ) (i : Fin n) :
    jacobiMat D E (n+2) (Fin.last (n+1)) i.castSucc.castSucc = 0 := by
  simp only [jacobiMat,of_apply,Fin.val_last,Fin.val_castSucc]
  split_ifs <;> first | rfl | linarith [i.isLt]

theorem jacobi_above (n : ℕ) (i : Fin n) :
    jacobiMat D E (n+2) i.castSucc.castSucc (Fin.last (n+1)) = 0 := by
  simp only [jacobiMat,of_apply,Fin.val_last,Fin.val_castSucc]
  split_ifs <;> first | rfl | linarith [i.isLt]

theorem cofactor_sign (n : ℕ) : (-1:ℝ)^(n+n) = 1 := by
  rw [pow_add,← mul_pow]
  simp

/-- After deleting the last row and penultimate column only the bottom
    entry remains in the last column. -/
theorem jacobi_minor (n : ℕ) :
    ((jacobiMat D E (n+2)).submatrix Fin.castSucc
      (Fin.last n).castSucc.succAbove).det = E n * (jacobiMat D E n).det := by
  have sub : ((jacobiMat D E (n+2)).submatrix Fin.castSucc
      (Fin.last n).castSucc.succAbove).submatrix Fin.castSucc Fin.castSucc = jacobiMat D E n := by
    ext i j
    simp only [submatrix_apply,Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last j)]
    rfl
  rw [det_succ_column _ (Fin.last n),Fin.sum_univ_castSucc]
  rw [sum_eq_zero]
  · simp only [Fin.succAbove_last,sub,zero_add,Fin.val_last,cofactor_sign,one_mul,
      submatrix_apply,Fin.succAbove_castSucc_self]
    congr 1
    simp [jacobiMat]
  · intro i _
    simp only [submatrix_apply,Fin.succAbove_castSucc_self,Fin.succ_last,jacobi_above,
      mul_zero,zero_mul]

theorem jacobi_det_step (n : ℕ) :
    (jacobiMat D E (n+2)).det = D (n+1)*(jacobiMat D E (n+1)).det -
      E n ^ 2 * (jacobiMat D E n).det := by
  have he : jacobiMat D E (n+2) (Fin.last (n+1)) (Fin.last n).castSucc = E n := by
    simp [jacobiMat]; intro hh; linarith
  have hd : jacobiMat D E (n+2) (Fin.last (n+1)) (Fin.last (n+1)) = D (n+1) := by
    simp [jacobiMat]
  rw [det_succ_row _ (Fin.last (n+1)),Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  rw [sum_eq_zero]
  · simp only [Fin.succAbove_last,jacobi_corner,jacobi_minor,he,hd,Fin.val_last,
      Fin.val_castSucc,cofactor_sign,zero_add]
    rw [Nat.succ_add,pow_succ,cofactor_sign]
    ring
  · intro i _
    rw [jacobi_below,mul_zero,zero_mul]

theorem jacobi_shift (x : ℝ) (d : ℕ) :
    x • (1 : Matrix (Fin d) (Fin d) ℝ) - jacobiMat D E d =
    jacobiMat (fun i => x-D i) (fun i => -E i) d := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,← Fin.val_inj,jacobiMat,of_apply]
  split_ifs <;> ring

theorem jacobi_continuant (x : ℝ) (n : ℕ) :
    (x • 1 - jacobiMat D E (n+2)).det =
      (x-D (n+1))*(x • 1 - jacobiMat D E (n+1)).det -
      E n^2 * (x • 1 - jacobiMat D E n).det := by
  rw [jacobi_shift,jacobi_shift,jacobi_shift,jacobi_det_step,neg_sq]

theorem jacobi_eval (d : ℕ) (x : ℝ) :
    (jacobiMat D E d).charpoly.eval x = (x • 1 - jacobiMat D E d).det := by
  rw [Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]


def diagH (_ : ℕ) : ℝ := 0
def offH (k : ℕ) : ℝ := Real.sqrt (k+1)
def diagL (b t : ℝ) (j : ℕ) : ℝ := (b-2*j)/t
def offL (a t : ℝ) (k : ℕ) : ℝ := Real.sqrt ((k+1)*(a+k))/t

theorem hermite_jacobi_charpoly (d : ℕ) (x : ℝ) :
    (jacobiMat diagH offH d).charpoly.eval x = heval d x := by
  rw [jacobi_eval]
  induction d using Nat.twoStepInduction with
  | zero => simp [heval,hermiteProbPoly]
  | one => simp [jacobiMat,diagH,heval,hermiteProbPoly]
  | more k hk hl =>
    rw [jacobi_continuant,hl,hk,heval_step (k+1)]
    simp [diagH,offH,Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem laguerre_continuant {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (b x : ℝ) (d : ℕ) :
    (x • 1 - jacobiMat (diagL b t) (offL a t) d).det = lagRead a b t d x := by
  induction d using Nat.twoStepInduction with
  | zero => rw [det_fin_zero,(lag_seed a b x ht).1]
  | one => rw [(lag_seed a b x ht).2]; simp [jacobiMat,diagL]
  | more k hk hl =>
    rw [jacobi_continuant,hl,hk,lag_step a b x ht]
    unfold offL diagL
    rw [div_pow, Real.sq_sqrt (by positivity), Nat.cast_succ]
    ring

theorem scaleJ_positive (mode : Bool) (d : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < scaleJ mode d a := by
  cases mode <;> simp only [scaleJ,Bool.false_eq_true,ite_false,ite_true] <;> positivity

/-- The dimension d and the translation b stay fixed across the smaller minors. -/
theorem laguerre_jacobi_charpoly (mode : Bool) (d n : ℕ) (x : ℝ) :
    let a := (n:ℝ)+1/2
    let b := if mode then (d:ℝ)-1 else 0
    let t := scaleJ mode d a
    (jacobiMat (diagL b t) (offL a t) d).charpoly.eval x = factRead mode d n x := by
  dsimp only [factRead]
  rw [jacobi_eval,laguerre_continuant (by positivity) (scaleJ_positive _ _ (by positivity))]

/-- The same polynomial in the original factorial normalization of the EFT rung. -/
theorem laguerre_jacobi_factorial (mode : Bool) (d n : ℕ) (x : ℝ) :
    let a := (n:ℝ)+1/2
    let b := if mode then (d:ℝ)-1 else 0
    let t := scaleJ mode d a
    (jacobiMat (diagL b t) (offL a t) d).charpoly.eval x =
      (d.factorial:ℝ)/t^d * (genLaguerrePoly (a-1) d).eval (a+b-t*x) := by
  dsimp only
  rw [laguerre_jacobi_charpoly]
  simp only [factRead,lagRead,factorialAnchor_prod]

end
end ExactFlickerTheorem.Research.V331

