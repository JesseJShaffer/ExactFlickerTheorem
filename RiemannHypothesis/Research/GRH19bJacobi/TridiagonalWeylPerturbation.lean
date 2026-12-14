module

public import RiemannHypothesis.Research.GRH19bJacobi.TridiagonalJacobiCharpoly
public import Mathlib.Analysis.Matrix.Spectrum
public import RiemannHypothesis.Research.V331Promos.GRH19bAllDegreeRolleSturm
public import Topologies.EuclideanFractionSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.V331

@[expose] public noncomputable section

open Matrix Finset Topologies.EuclideanFractionSignatures
open scoped RealInnerProductSpace

variable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}

/-- Undo the arbitrary spectral indexing, then reverse the decreasing order. -/
def rootOrder (d : ℕ) : Equiv.Perm (Fin d) :=
  (Fin.revPerm.trans (finCongr (Fintype.card_fin d).symm)).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))

def ordered (h : A.IsHermitian) (i : Fin d) := h.eigenvalues (rootOrder d i)
def axis (h : A.IsHermitian) (i : Fin d) := h.eigenvectorBasis (rootOrder d i)

theorem ordered_mono (h : A.IsHermitian) : Monotone (ordered h) := by
  intro i j hij
  simp only [ordered,IsHermitian.eigenvalues,rootOrder,Equiv.trans_apply,Equiv.symm_apply_apply]
  apply h.eigenvalues₀_antitone
  exact Fin.rev_le_rev.mpr hij

theorem ordered_prod (h : A.IsHermitian) (x : ℝ) :
    A.charpoly.eval x = ∏ i, (x-ordered h i) := by
  rw [h.charpoly_eq,Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,RCLike.ofReal_real_eq_id,id]
  exact (Equiv.prod_comp (rootOrder d) (fun i => x-h.eigenvalues i)).symm

theorem axis_sq (h : A.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i, ⟪axis h i,v⟫^2 = ‖v‖^2 := by
  unfold axis
  rw [Equiv.sum_comp (rootOrder d) (fun i => ⟪h.eigenvectorBasis i,v⟫^2)]
  exact h.eigenvectorBasis.sum_sq_inner_right v

theorem rayleigh_sum (h : A.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v,A.toEuclideanLin v⟫ = ∑ i, ordered h i * ⟪axis h i,v⟫^2 := by
  rw [← h.eigenvectorBasis.sum_inner_mul_inner v (A.toEuclideanLin v),
    ← Equiv.sum_comp (rootOrder d)]
  refine sum_congr rfl fun i _ => ?_
  let u := axis h i
  have he : A.toEuclideanLin u = ordered h i • u := by
    apply WithLp.ofLp_injective
    exact h.mulVec_eigenvectorBasis (rootOrder d i)
  change ⟪v,u⟫*⟪u,A.toEuclideanLin v⟫ = ordered h i * ⟪u,v⟫^2
  rw [← (isSymmetric_toEuclideanLin_iff.mpr h) u v, he, real_inner_smul_left,
    real_inner_comm v u]
  ring

/-- The intersection of the two required spectral subspaces is the kernel
    of at most d-1 coordinates. Repeated eigenvalues cause no difficulty. -/
theorem rayleigh_crossing (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin d) :
    ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧
      ⟪v,A.toEuclideanLin v⟫ ≤ ordered ha i * ‖v‖^2 ∧
      ordered hb i * ‖v‖^2 ≤ ⟪v,B.toEuclideanLin v⟫ := by
  let rows : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ({j : Fin d // j ≠ i} → ℝ) :=
    LinearMap.pi fun j => innerₗ _ (if j.val < i then axis hb j.val else axis ha j.val)
  have hk : rows.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi,finrank_euclideanSpace]
    exact Fintype.card_subtype_lt (x := i) (by simp)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have kill (j : Fin d) (hji : j ≠ i) :
      ⟪if j < i then axis hb j else axis ha j,v⟫ = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) ⟨j,hji⟩
  refine ⟨v,hne,?_,?_⟩
  · rw [rayleigh_sum ha,← axis_sq ha,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases le_or_gt j i with h|h
    · exact mul_le_mul_of_nonneg_right (ordered_mono ha h) (sq_nonneg _)
    have he := kill j h.ne'
    rw [ite_eq_right h.not_gt] at he
    simp [he]
  · rw [rayleigh_sum hb,← axis_sq hb,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases le_or_gt i j with h|h
    · exact mul_le_mul_of_nonneg_right (ordered_mono hb h) (sq_nonneg _)
    have he := kill j h.ne
    rw [ite_eq_left h] at he
    simp [he]

theorem weyl_upper (ha : A.IsHermitian) (hb : B.IsHermitian) {M : ℝ}
    (h : ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v,B.toEuclideanLin v⟫ - ⟪v,A.toEuclideanLin v⟫ ≤ M * ‖v‖^2) (i : Fin d) :
    ordered hb i - ordered ha i ≤ M := by
  obtain ⟨v,hv,h1,h2⟩ := rayleigh_crossing ha hb i
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hv))
  rw [sub_mul]
  exact (sub_le_sub h2 h1).trans (h v)

theorem weyl_sorted (ha : A.IsHermitian) (hb : B.IsHermitian) {M : ℝ}
    (h : ∀ v : EuclideanSpace ℝ (Fin d),
      |⟪v,(B-A).toEuclideanLin v⟫| ≤ M * ‖v‖^2) (i : Fin d) :
    |ordered hb i - ordered ha i| ≤ M := by
  simp only [map_sub,LinearMap.sub_apply,inner_sub_right] at h
  have h₁ := weyl_upper ha hb (fun v => (le_abs_self _).trans (h v)) i
  have h₂ := weyl_upper hb ha (M := M) (fun v => by
    rw [← neg_sub]
    exact (neg_le_abs _).trans (h v)) i
  exact abs_le.mpr ⟨by linarith,h₁⟩

theorem single_edge_sum (P : Fin d → Prop) [DecidablePred P] {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ i j, P i → P j → i = j) :
    (∑ i : Fin d, if P i then c else 0) ≤ c := by
  by_cases h : ∃ i, P i
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => ite_eq_right
      (fun h => hj (hu j i h hi))),ite_eq_left hi]
  · push Not at h
    simpa only [h,↓reduceIte,sum_const_zero] using hc

theorem row_sum_bound (D E : ℕ → ℝ) {R S : ℝ} (hs : 0 ≤ S)
    (hd : ∀ i < d, |D i| ≤ R) (he : ∀ i, i+1 < d → |E i| ≤ S) (i : Fin d) :
    (∑ j, |jacobiMat D E d i j|) ≤ R + 2*S := by
  have h (j : Fin d) : |jacobiMat D E d i j| ≤ (if i = j then R else 0) +
      (if i.val+1 = j.val then S else 0) + (if j.val+1 = i.val then S else 0) := by
    have hR := (abs_nonneg _).trans (hd i i.isLt)
    simp only [jacobiMat,of_apply,← Fin.val_inj]
    split_ifs <;> first | linarith [hd i i.isLt] |
      linarith [he i (by linarith [j.isLt])] | linarith [he j (by linarith [i.isLt])] |
      (rw [abs_zero]; linarith)
  apply (sum_le_sum (fun j _ => h j)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i)]
  have h₁ := single_edge_sum (fun j : Fin d => i.val+1 = j.val) hs
    (fun j k hj hk => Fin.ext (hj.symm.trans hk))
  have h₂ := single_edge_sum (fun j : Fin d => j.val+1 = i.val) hs
    (fun j k hj hk => Fin.ext (Nat.succ.inj (hj.trans hk.symm)))
  linarith

theorem symmetric_form (ha : A.IsHermitian) {M : ℝ} (h : ∀ i, (∑ j, |A i j|) ≤ M)
    (v : EuclideanSpace ℝ (Fin d)) : |⟪v,A.toEuclideanLin v⟫| ≤ M * ‖v‖^2 := by
  let w (i j : Fin d) := |A i j| * (v i)^2
  have entry (i j : Fin d) : |A i j * v j * v i| ≤ (w i j + w j i)/2 := by
    have sym : A j i = A i j := by simpa using ha.apply i j
    unfold w
    rw [abs_mul,abs_mul,sym,mul_assoc,← mul_add,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith only [sq_nonneg (|v j|-|v i|),sq_abs (v i),sq_abs (v j)]
  have hw : (∑ i, ∑ j, w i j) ≤ M * ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [w,← sum_mul,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  have eq : ⟪v,A.toEuclideanLin v⟫ = ∑ i, ∑ j, A i j * v j * v i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ((A *ᵥ v.ofLp) ⬝ᵥ star v.ofLp) = _
    simp only [star_trivial,dotProduct,mulVec,sum_mul]
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => entry i j)).trans
  simp only [← sum_div,sum_add_distrib]
  have flip : (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j := sum_comm
  linarith only [hw,flip]

theorem tridiag_weyl_bound (D E : ℕ → ℝ) {R S : ℝ} (hs : 0 ≤ S)
    (hd : ∀ i < d, |D i| ≤ R) (he : ∀ i, i+1 < d → |E i| ≤ S)
    (v : EuclideanSpace ℝ (Fin d)) :
    |⟪v,(jacobiMat D E d).toEuclideanLin v⟫| ≤ (R+2*S)*‖v‖^2 :=
  symmetric_form (jacobiMat_isHermitian D E d) (row_sum_bound D E hs hd he) v


theorem jacobi_difference (D E D' E' : ℕ → ℝ) (m : ℕ) :
    jacobiMat D E m - jacobiMat D' E' m =
      jacobiMat (fun i => D i-D' i) (fun i => E i-E' i) m := by
  ext i j
  simp only [Matrix.sub_apply,jacobiMat,of_apply]
  split_ifs <;> simp

theorem tridiagonal_maxima (hd : 2 ≤ d) (D E : ℕ → ℝ) :
    ∃ j k : ℕ, j < d ∧ k+1 < d ∧ ∀ v : EuclideanSpace ℝ (Fin d),
    |⟪v,(jacobiMat D E d).toEuclideanLin v⟫| ≤ (|D j| + 2*|E k|)*‖v‖^2 := by
  obtain ⟨j,hj,hD⟩ := exists_max_image (range d) (fun i => |D i|) (nonempty_range_iff.mpr (by linarith))
  obtain ⟨k,hk,hE⟩ := exists_max_image (range (d-1)) (fun i => |E i|)
    (nonempty_range_iff.mpr (Nat.sub_pos_of_lt hd).ne')
  exact ⟨j,k,mem_range.mp hj,Nat.add_lt_of_lt_sub (mem_range.mp hk),
    tridiag_weyl_bound D E (abs_nonneg _) (fun i h => hD i (mem_range.mpr h))
      (fun i h => hE i (mem_range.mpr (Nat.lt_sub_of_add_lt h)))⟩

theorem off_distance {t : ℝ} (ht : 0 < t) (a : ℝ) (k : ℕ) :
    t * |offL a t k - offH k| = Real.sqrt (k+1) * |Real.sqrt (a+k)-t| := by
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht,← abs_of_nonneg (Real.sqrt_nonneg (k+1)),
    ← abs_mul]
  unfold offL offH
  rw [Real.sqrt_mul (by positivity),mul_sub,mul_div_cancel₀ _ ht.ne']
  congr 1
  ring

/-- Both witnesses are attained once, independently of the eigenvalue index. -/
theorem jacobi_matching_unconditional (hd : 2 ≤ d) (mode : Bool) (n : ℕ) :
    JacobiMatching mode d n := by
  let a : ℝ := n+1/2
  let b : ℝ := if mode then (d:ℝ)-1 else 0
  let t := scaleJ mode d a
  have ht : 0 < t := scaleJ_positive mode d (by unfold a; positivity)
  have hH := jacobiMat_isHermitian diagH offH d
  have hL := jacobiMat_isHermitian (diagL b t) (offL a t) d
  refine ⟨ordered hH,ordered hL,fun x => (hermite_jacobi_charpoly d x).symm.trans
    (ordered_prod hH x),?_,?_⟩
  · intro x
    rw [← ordered_prod hL,laguerre_jacobi_factorial mode d n x]
    simp only [factRead,lagRead,factorialAnchor_prod]
  intro i
  obtain ⟨j,k,hj,hk,hbound⟩ := tridiagonal_maxima hd
    (fun i => diagL b t i-diagH i) (fun i => offL a t i-offH i)
  refine ⟨j,k,hj,hk,?_⟩
  have gap := weyl_sorted hH hL (M := |diagL b t j-diagH j| + 2*|offL a t k-offH k|)
    (by rw [jacobi_difference]; exact hbound) i
  apply (mul_le_mul_of_nonneg_left gap ht.le).trans
  have hdiag : t * |diagL b t j-diagH j| = |2*(j:ℝ)-b| := by
    rw [diagL,diagH,sub_zero,abs_div,abs_of_pos ht,mul_div_cancel₀ _ ht.ne',abs_sub_comm]
  rw [mul_add,hdiag,mul_left_comm t,off_distance ht]
  exact le_of_eq (by rw [← mul_assoc])

end
end ExactFlickerTheorem.Research.V331

