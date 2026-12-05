module

public import RiemannHypothesis.Research.HeatVelocityBarrierFourAndResidueStieltjesBridge
public import RiemannHypothesis.Research.HermiteLadderOperatorAndGaussianMultiplierBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ResidueMatrixShiftedMomentAndColumnMonotoneBridge

@[expose] public section
noncomputable section

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.HeatVelocityBarrierFourAndResidueStieltjesBridge
  (centered_variance_sq_le)

/-!
# Run 22 `23-M1` — Residue Matrix, Shifted-Moment Certificates & Column-Monotone Bridge
Quarantined pure-`ℝ` bridge reusing `22-M1` and `22-M3`: (1) residue operator `W`, weighted Gram
`G W = Wᵀ G = D`, inverse-residue trace & Loewner wall (`Run 30/32 A1`); (2) all-`p` 1-outlier
bound, mean-centered obstruction, quartic/sextic/exp velocity certificates & fixed-center Jensen
breakdown; (3) column-monotone reduction, 4th-power induction, Hankel-pivot ratio hierarchy &
strongly log-concave `K(u) = exp(-u^2) (1 + u^2 / 8)^2` counterexample (`Run 30/32 A2`).
-/

/-! ## Section 1: Residue Operator, Weighted Gram Diagonalization & Loewner Wall (`Run 30/32 A1`) -/

/-- Identity `d × d` matrix on `Fin d → Fin d → ℝ`. -/
def idMat {d : ℕ} : Fin d → Fin d → ℝ := fun i j => if i = j then 1 else 0
/-- Diagonal `d × d` matrix built from `v : Fin d → ℝ`. -/
def diagMat {d : ℕ} (v : Fin d → ℝ) : Fin d → Fin d → ℝ := fun i j => if i = j then v i else 0
/-- Matrix transpose on `Fin d → Fin d → ℝ`. -/
def matTranspose {d : ℕ} (A : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ := fun i j => A j i
/-- Matrix multiplication on `Fin d → Fin d → ℝ`. -/
def matMul {d : ℕ} (A B : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ := fun i j => ∑ k : Fin d, A i k * B k j
/-- Matrix-vector product `(A v)_i = ∑_j A_{i,j} v_j`. -/
def matVec {d : ℕ} (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) : Fin d → ℝ := fun i => ∑ j : Fin d, A i j * v j
/-- Quadratic form `vᵀ A v = ∑_i ∑_j v_i A_{i,j} v_j`. -/
def quadForm {d : ℕ} (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, ∑ j : Fin d, v i * A i j * v j

private theorem matMul_assoc {d : ℕ} (A B C : Fin d → Fin d → ℝ) : matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j; unfold matMul
  calc ∑ k, (∑ l, A i l * B l k) * C k j
      = ∑ k, ∑ l, A i l * (B l k * C k j) := Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = ∑ l, ∑ k, A i l * (B l k * C k j) := Finset.sum_comm
    _ = ∑ l, A i l * ∑ k, B l k * C k j := Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

private theorem matMul_idMat_left {d : ℕ} (A : Fin d → Fin d → ℝ) : matMul idMat A = A := by funext i j; unfold matMul idMat; simp
private theorem matMul_idMat_right {d : ℕ} (A : Fin d → Fin d → ℝ) : matMul A idMat = A := by funext i j; unfold matMul idMat; simp
private theorem matTranspose_mul {d : ℕ} (A B : Fin d → Fin d → ℝ) : matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j; unfold matTranspose matMul; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private theorem matTranspose_diagMat {d : ℕ} (v : Fin d → ℝ) : matTranspose (diagMat v) = diagMat v := by
  funext i j; unfold matTranspose diagMat; exact if h : j = i then by subst h; simp else by simp [h, Ne.symm h]
private theorem matTranspose_idMat {d : ℕ} : matTranspose (idMat (d := d)) = idMat := matTranspose_diagMat (fun _ => 1)
private theorem matMul_diagMat_diagMat {d : ℕ} (u v : Fin d → ℝ) : matMul (diagMat u) (diagMat v) = diagMat (fun i => u i * v i) := by
  funext i j; unfold matMul diagMat; exact if h : i = j then by subst h; simp else by simp [h]

private theorem matVec_mul {d : ℕ} (A B : Fin d → Fin d → ℝ) (v : Fin d → ℝ) : matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i; unfold matVec matMul
  calc ∑ j, (∑ k, A i k * B k j) * v j
      = ∑ j, ∑ k, A i k * (B k j * v j) := Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = ∑ k, ∑ j, A i k * (B k j * v j) := Finset.sum_comm
    _ = ∑ k, A i k * ∑ j, B k j * v j := Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

private theorem quadForm_diagMat {d : ℕ} (D v : Fin d → ℝ) : quadForm (diagMat D) v = ∑ i : Fin d, D i * (v i) ^ 2 := by
  unfold quadForm diagMat; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun hi => absurd (Finset.mem_univ i) hi)]; simp only [↓reduceIte, sq]; ring

private theorem quadForm_V_diag_VT {d : ℕ} (V : Fin d → Fin d → ℝ) (w v : Fin d → ℝ) :
    quadForm (matMul (matMul V (diagMat w)) (matTranspose V)) v = ∑ k : Fin d, w k * (matVec (matTranspose V) v k) ^ 2 := by
  have hentry : ∀ i j : Fin d, matMul (matMul V (diagMat w)) (matTranspose V) i j = ∑ k, w k * V i k * V j k := fun i j => by
    unfold matMul diagMat matTranspose; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hlk => by simp [hlk]) (fun hk => absurd (Finset.mem_univ k) hk)]; simp only [↓reduceIte]; ring
  unfold quadForm matVec matTranspose
  calc ∑ i, ∑ j, v i * matMul (matMul V (diagMat w)) (matTranspose V) i j * v j
      = ∑ i, ∑ j, ∑ k, w k * (V i k * v i) * (V j k * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hentry i j, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, ∑ k, ∑ j, w k * (V i k * v i) * (V j k * v j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, w k * (V i k * v i) * (V j k * v j) := Finset.sum_comm
    _ = ∑ k, w k * (∑ i, V i k * v i) ^ 2 := Finset.sum_congr rfl fun k _ => by
          have h1 : ∀ i, ∑ j, w k * (V i k * v i) * (V j k * v j) = w k * (V i k * v i) * ∑ j, V j k * v j := fun _ => (Finset.mul_sum _ _ _).symm
          simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, sq, mul_assoc]

private theorem quadForm_row_Vinv {d : ℕ} (V Vinv : Fin d → Fin d → ℝ) (w : Fin d → ℝ) (hV : matMul Vinv V = idMat) (k : Fin d) :
    quadForm (matMul V (matTranspose V)) (fun i => Vinv k i) = 1 ∧
      quadForm (matMul (matMul V (diagMat w)) (matTranspose V)) (fun i => Vinv k i) = w k := by
  have hmv : ∀ j : Fin d, matVec (matTranspose V) (fun i => Vinv k i) j = if k = j then 1 else 0 := fun j => by
    have h1 : matVec (matTranspose V) (fun i => Vinv k i) j = matMul Vinv V k j := by unfold matVec matTranspose matMul; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1, hV]; rfl
  have hG : matMul V (matTranspose V) = matMul (matMul V (diagMat (fun _ => (1 : ℝ)))) (matTranspose V) := by
    change matMul V (matTranspose V) = matMul (matMul V idMat) (matTranspose V); rw [matMul_idMat_right]
  exact ⟨by rw [hG, quadForm_V_diag_VT, Finset.sum_eq_single k (fun j _ hjk => by rw [hmv j]; simp [Ne.symm hjk]) (fun hk => absurd (Finset.mem_univ k) hk), hmv k]; simp,
    by rw [quadForm_V_diag_VT, Finset.sum_eq_single k (fun j _ hjk => by rw [hmv j]; simp [Ne.symm hjk]) (fun hk => absurd (Finset.mem_univ k) hk), hmv k]; simp⟩

private theorem matMul_comm_id {d : ℕ} {A B : Fin d → Fin d → ℝ} (h : matMul A B = idMat) : matMul B A = idMat := by
  let toLin : (Fin d → Fin d → ℝ) → ((Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := fun M =>
    { toFun := matVec M
      map_add' := fun x y => funext fun i => by simp only [Pi.add_apply]; unfold matVec; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
      map_smul' := fun r x => funext fun i => by unfold matVec; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  have hfg : ∀ v : Fin d → ℝ, toLin A (toLin B v) = v := fun v => by
    funext i; change matVec A (matVec B v) i = v i; rw [← matVec_mul, h]; unfold matVec idMat; simp
  have hgf : ∀ v : Fin d → ℝ, toLin B (toLin A v) = v := fun v => by
    obtain ⟨u, rfl⟩ := LinearMap.surjective_of_injective (Function.LeftInverse.injective hfg) v; rw [hfg u]
  funext i j; have hij := congrFun (hgf (fun l => if l = j then (1 : ℝ) else 0)) i
  change matVec B (matVec A (fun l => if l = j then 1 else 0)) i = if i = j then 1 else 0 at hij
  rw [← matVec_mul] at hij; unfold matVec at hij; simpa [idMat] using hij

private theorem row_nonzero_of_mul_id {d : ℕ} {A B : Fin d → Fin d → ℝ} (h : matMul A B = idMat) (i : Fin d) : ∃ k : Fin d, A i k ≠ 0 := by
  by_contra hall; push Not at hall
  have hii : matMul A B i i = 1 := by rw [h]; simp [idMat]
  unfold matMul at hii; have h0 : ∑ k : Fin d, A i k * B k i = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
  linarith

private theorem matTranspose_resOp {d : ℕ} (V Vinv : Fin d → Fin d → ℝ) (w : Fin d → ℝ) :
    matTranspose (matMul (matMul (matTranspose Vinv) (diagMat w)) (matTranspose V)) = matMul (matMul V (diagMat w)) Vinv := by
  rw [matTranspose_mul, matTranspose_mul, matTranspose_diagMat, matMul_assoc]; rfl

/-- Exact eigenvector law for `W = V⁻ᵀ diag(w) Vᵀ`: `Wᵀ (V e_k) = w_k (V e_k)`. -/
theorem residue_matrix_eval_eigenvector_eq {d : ℕ} (V Vinv : Fin d → Fin d → ℝ) (w : Fin d → ℝ)
    (hV : matMul Vinv V = idMat) (k : Fin d) :
    let W := matMul (matMul (matTranspose Vinv) (diagMat w)) (matTranspose V)
    matVec (matTranspose W) (fun i => V i k) = fun i => w k * V i k := by
  intro W; have hv1 : matVec Vinv (fun i => V i k) = fun j => if j = k then 1 else 0 := by funext j; change (matMul Vinv V) j k = _; rw [hV]; rfl
  rw [show matTranspose W = matMul (matMul V (diagMat w)) Vinv from matTranspose_resOp V Vinv w, matVec_mul, matVec_mul, hv1]
  funext i; unfold matVec diagMat; rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hjk]) (fun hk => absurd (Finset.mem_univ k) hk)]; simp [mul_comm]

/-- Weighted Gram diagonalization (`Run 32 A1 L17`): `G W = D`, `Wᵀ G = D`, and positive residues
hold iff every orthogonal-polynomial norm diagonal entry `D i` is positive. -/
theorem weighted_gram_diagonal_eq {d : ℕ} (V Vinv : Fin d → Fin d → ℝ) (w D : Fin d → ℝ)
    (hV : matMul Vinv V = idMat) (hD : matMul (matMul V (diagMat w)) (matTranspose V) = diagMat D) :
    let G := matMul V (matTranspose V); let W := matMul (matMul (matTranspose Vinv) (diagMat w)) (matTranspose V)
    matMul G W = diagMat D ∧ matMul (matTranspose W) G = diagMat D ∧ ((∀ k : Fin d, 0 < w k) ↔ (∀ i : Fin d, 0 < D i)) := by
  intro G W
  have hVT : matMul (matTranspose V) (matTranspose Vinv) = idMat := by rw [← matTranspose_mul, hV, matTranspose_idMat]
  have hGW : matMul G W = diagMat D := by
    dsimp only [G, W]; rw [matMul_assoc, ← matMul_assoc (matTranspose V), ← matMul_assoc (matTranspose V), hVT, matMul_idMat_left, ← matMul_assoc, hD]
  have hWTG : matMul (matTranspose W) G = diagMat D := by
    dsimp only [G, W]; rw [matTranspose_resOp, matMul_assoc, ← matMul_assoc Vinv, hV, matMul_idMat_left, hD]
  refine ⟨hGW, hWTG, ⟨fun hw i => ?_, fun hDpos k => ?_⟩⟩
  · let e : Fin d → ℝ := fun j => if j = i then 1 else 0
    have hq := congrArg (fun M => quadForm M e) hD; rw [quadForm_V_diag_VT, quadForm_diagMat] at hq
    have hR : ∑ j : Fin d, D j * (e j) ^ 2 = D i := by
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [e, hji]) (fun hi => absurd (Finset.mem_univ i) hi)]; simp [e]
    obtain ⟨k0, hk0⟩ := row_nonzero_of_mul_id (matMul_comm_id hV) i
    have hmv : matVec (matTranspose V) e k0 = V i k0 := by
      unfold matVec matTranspose e; rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (fun hi => absurd (Finset.mem_univ i) hi)]; simp
    rw [hR] at hq; rw [← hq]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (le_of_lt (hw k)) (sq_nonneg _)) ⟨k0, Finset.mem_univ k0, by rw [hmv]; exact mul_pos (hw k0) (sq_pos_of_ne_zero hk0)⟩
  · obtain ⟨i0, hi0⟩ := row_nonzero_of_mul_id hV k
    rw [← (quadForm_row_Vinv V Vinv w hV k).2, hD, quadForm_diagMat]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hDpos i)) (sq_nonneg _)) ⟨i0, Finset.mem_univ i0, mul_pos (hDpos i0) (sq_pos_of_ne_zero hi0)⟩

/-- Exact inverse residue matrix and trace identity (`Run 32 A1 L21`):
`W⁻¹ = diag(D⁻¹) G` obeys `W⁻¹ W = I` and `∑_k w_k⁻¹ = ∑_i G_{i,i} / D_i`. -/
theorem inverse_residue_trace_eq {d : ℕ} (V Vinv : Fin d → Fin d → ℝ) (w D : Fin d → ℝ)
    (hV : matMul Vinv V = idMat) (hD : matMul (matMul V (diagMat w)) (matTranspose V) = diagMat D)
    (hw : ∀ k : Fin d, w k ≠ 0) (hDne : ∀ i : Fin d, D i ≠ 0) :
    let G := matMul V (matTranspose V); let W := matMul (matMul (matTranspose Vinv) (diagMat w)) (matTranspose V)
    let W_inv := matMul (diagMat (fun i => (D i)⁻¹)) G
    matMul W_inv W = idMat ∧ ∑ k : Fin d, (w k)⁻¹ = ∑ i : Fin d, G i i / D i := by
  intro G W W_inv
  have hWinvW : matMul W_inv W = idMat := by
    dsimp only [W_inv]; rw [matMul_assoc, (weighted_gram_diagonal_eq V Vinv w D hV hD).1, matMul_diagMat_diagMat]
    funext i j; unfold diagMat idMat; exact if h : i = j then by subst h; simp [inv_mul_cancel₀ (hDne i)] else by simp [h]
  refine ⟨hWinvW, ?_⟩
  let U := matMul (matMul (matTranspose Vinv) (diagMat (fun k => (w k)⁻¹))) (matTranspose V)
  have hVT : matMul (matTranspose V) (matTranspose Vinv) = idMat := by rw [← matTranspose_mul, hV, matTranspose_idMat]
  have hWU : matMul W U = idMat := by
    dsimp only [W, U]
    rw [matMul_assoc, ← matMul_assoc (matTranspose V), ← matMul_assoc (matTranspose V), hVT, matMul_idMat_left,
      ← matMul_assoc (matMul (matTranspose Vinv) (diagMat w)), matMul_assoc (matTranspose Vinv), matMul_diagMat_diagMat]
    have hdiag : diagMat (fun k : Fin d => w k * (w k)⁻¹) = idMat := by
      funext i j; unfold diagMat idMat; exact if h : i = j then by subst h; simp [mul_inv_cancel₀ (hw i)] else by simp [h]
    rw [hdiag, matMul_idMat_right, ← matTranspose_mul, matMul_comm_id hV, matTranspose_idMat]
  have hWinv_eq_U : W_inv = U := by rw [← matMul_idMat_right W_inv, ← hWU, ← matMul_assoc, hWinvW, matMul_idMat_left]
  have htrU : ∑ i : Fin d, U i i = ∑ k : Fin d, (w k)⁻¹ := by
    have hUii : ∀ i : Fin d, U i i = ∑ k : Fin d, (w k)⁻¹ * (Vinv k i * V i k) := fun i => by
      dsimp only [U]; unfold matMul matTranspose diagMat; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k (fun l _ hlk => by simp [hlk]) (fun hk => absurd (Finset.mem_univ k) hk)]; simp only [↓reduceIte]; ring
    calc ∑ i, U i i = ∑ i, ∑ k, (w k)⁻¹ * (Vinv k i * V i k) := Finset.sum_congr rfl fun i _ => hUii i
      _ = ∑ k, ∑ i, (w k)⁻¹ * (Vinv k i * V i k) := Finset.sum_comm
      _ = ∑ k, (w k)⁻¹ * (matMul Vinv V k k) := Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k, (w k)⁻¹ := Finset.sum_congr rfl fun k _ => by rw [hV]; simp [idMat]
  have htrW : ∑ i : Fin d, W_inv i i = ∑ i : Fin d, G i i / D i := Finset.sum_congr rfl fun i _ => by
    dsimp only [W_inv]; unfold matMul diagMat
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun hi => absurd (Finset.mem_univ i) hi)]; simp only [↓reduceIte, div_eq_inv_mul]
  rw [← htrU, ← hWinv_eq_U, htrW]

/-- Generalized-eigenvalue wall from a Loewner dominance `f D ≽ η G` (`Run 32 A1 L21`):
every residue satisfies `w k > 0` and `1 / (f * w k) ≤ 1 / η`. -/
theorem generalized_eigenvalue_wall_of_loewner {d : ℕ} (V Vinv : Fin d → Fin d → ℝ) (w D : Fin d → ℝ)
    (f η : ℝ) (hf : 0 < f) (hη : 0 < η) (hV : matMul Vinv V = idMat)
    (hD : matMul (matMul V (diagMat w)) (matTranspose V) = diagMat D)
    (hloew : ∀ v : Fin d → ℝ, η * quadForm (matMul V (matTranspose V)) v ≤ f * quadForm (diagMat D) v) :
    ∀ k : Fin d, 0 < w k ∧ 1 / (f * w k) ≤ 1 / η := fun k => by
  obtain ⟨hG1, hDw⟩ := quadForm_row_Vinv V Vinv w hV k; rw [hD] at hDw
  have hle : η ≤ f * w k := by simpa [hG1, hDw] using hloew (fun i => Vinv k i)
  exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le hη hle) (le_of_lt hf), one_div_le_one_div_of_le hη hle⟩

/-! ## Section 2: All-`p` 1-Outlier Bound, Fixed-Center Breakdown & Velocity Certificates (`Run 30/32 A1`) -/

/-- Tangent-line convexity inequality for every even power `2 p` (`p ≥ 1`, pure polynomial). -/
theorem even_pow_ge_tangent (p : ℕ) (hp : 1 ≤ p) (a b : ℝ) :
    b ^ (2 * p) + (2 * p : ℝ) * b ^ (2 * p - 1) * (a - b) ≤ a ^ (2 * p) := by
  cases p with
  | zero => exact absurd hp (Nat.not_succ_le_zero 0)
  | succ m =>
    have hle_case : ∀ x y : ℝ, y ≤ x → y ^ (2 * (m + 1)) + (2 * ((m + 1 : ℕ) : ℝ)) * y ^ (2 * (m + 1) - 1) * (x - y) ≤ x ^ (2 * (m + 1)) := by
      intro x y hyx
      let g : ℝ → ℝ := fun t => t ^ (2 * (m + 1)) - y ^ (2 * (m + 1)) - (2 * ((m + 1 : ℕ) : ℝ)) * y ^ (2 * (m + 1) - 1) * (t - y)
      have hderiv : ∀ t : ℝ, HasDerivAt g ((2 * ((m + 1 : ℕ) : ℝ)) * (t ^ (2 * m + 1) - y ^ (2 * m + 1))) t := fun t => by
        convert ((hasDerivAt_pow (2 * (m + 1)) t).sub (hasDerivAt_const t (y ^ (2 * (m + 1))))).sub
          (((hasDerivAt_id' t).sub_const y).const_mul ((2 * ((m + 1 : ℕ) : ℝ)) * y ^ (2 * (m + 1) - 1))) using 1
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by exact Nat.add_sub_cancel (2 * m + 1) 1]; push_cast; ring
      have hgb : g y ≤ g x := monotoneOn_of_deriv_nonneg (convex_Ici y)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t).deriv]
          exact mul_nonneg (by positivity) (sub_nonneg.mpr
            ((Odd.strictMono_pow (⟨m, rfl⟩ : Odd (2 * m + 1))).monotone (le_of_lt (by simpa [interior_Ici] using ht)))))
        (le_refl y) hyx hyx
      dsimp only [g] at hgb; linarith
    rcases le_total b a with hba | hab
    · exact hle_case a b hba
    · have h := hle_case (-a) (-b) (neg_le_neg hab)
      have hev : ∀ u : ℝ, (-u) ^ (2 * (m + 1)) = u ^ (2 * (m + 1)) := fun u => by rw [pow_mul, neg_sq, ← pow_mul]
      have hodd : (-b) ^ (2 * (m + 1) - 1) = -(b ^ (2 * (m + 1) - 1)) := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by exact Nat.add_sub_cancel (2 * m + 1) 1]; exact Odd.neg_pow ⟨m, rfl⟩ b
      rw [hev a, hev b, hodd] at h; linarith

private theorem jensen_even_pow {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (p : ℕ) (hp : 1 ≤ p) (f : ι → ℝ) :
    (S.card : ℝ) * ((∑ j ∈ S, f j) / (S.card : ℝ)) ^ (2 * p) ≤ ∑ j ∈ S, (f j) ^ (2 * p) := by
  set m0 : ℝ := (∑ j ∈ S, f j) / (S.card : ℝ)
  have hsum : ∑ j ∈ S, (m0 ^ (2 * p) + (2 * p : ℝ) * m0 ^ (2 * p - 1) * (f j - m0)) ≤ ∑ j ∈ S, (f j) ^ (2 * p) :=
    Finset.sum_le_sum fun j _ => even_pow_ge_tangent p hp (f j) m0
  have hzero : ∑ j ∈ S, (f j - m0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)), sub_self]
  rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hzero, mul_zero, add_zero] at hsum

/-- Sharp all-`p` 1-outlier bound (`Run 30 B1`, generalizing `22-M1.centered_variance_sq_le` at `p = 1`). -/
theorem sharp_oneOutlier_evenPower_bound {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (hd : 2 ≤ d) (ρ : Fin d → ℝ) :
    let μ : ℝ := (∑ j : Fin d, ρ j) / (d : ℝ)
    ∀ k : Fin d, (1 + (1 / ((d : ℝ) - 1)) ^ (2 * p - 1)) * (ρ k - μ) ^ (2 * p) ≤ ∑ j : Fin d, (ρ j - μ) ^ (2 * p) := by
  intro μ k; have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hdsub_pos : (0 : ℝ) < (d : ℝ) - 1 := by have h2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  let x : Fin d → ℝ := fun j => ρ j - μ; let S : Finset (Fin d) := Finset.univ.erase k
  have hScard : S.card = d - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  have hsum0 : ∑ j : Fin d, x j = 0 := by
    dsimp only [x, μ]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1))), sub_self]
  have hsumS : ∑ j ∈ S, x j = -x k := by
    have hsp := Finset.add_sum_erase Finset.univ x (Finset.mem_univ k); change x k + ∑ j ∈ S, x j = ∑ j : Fin d, x j at hsp; linarith
  have hjen := jensen_even_pow S (Finset.card_pos.mp (by rw [hScard]; exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hd))) p hp x
  rw [hScard, Nat.cast_sub hd1, Nat.cast_one, hsumS] at hjen
  have hev : (-x k / ((d : ℝ) - 1)) ^ (2 * p) = (x k) ^ (2 * p) / ((d : ℝ) - 1) ^ (2 * p) := by rw [div_pow, pow_mul, neg_sq, ← pow_mul]
  have hpow : ((d : ℝ) - 1) ^ (2 * p) = ((d : ℝ) - 1) * ((d : ℝ) - 1) ^ (2 * p - 1) := by
    cases p with
    | zero => exact absurd hp (Nat.not_succ_le_zero 0)
    | succ m => rw [show 2 * (m + 1) - 1 = 2 * m + 1 by exact Nat.add_sub_cancel (2 * m + 1) 1, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ']
  have hlhs : ((d : ℝ) - 1) * (-x k / ((d : ℝ) - 1)) ^ (2 * p) = (1 / ((d : ℝ) - 1)) ^ (2 * p - 1) * (x k) ^ (2 * p) := by
    rw [hev, hpow, one_div_pow]; field_simp [ne_of_gt hdsub_pos]
  rw [hlhs] at hjen
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => (x j) ^ (2 * p)) (Finset.mem_univ k)
  change (x k) ^ (2 * p) + ∑ j ∈ S, (x j) ^ (2 * p) = ∑ j : Fin d, (x j) ^ (2 * p) at hsplit; dsimp only [x] at hjen hsplit ⊢; linarith

/-- Specialization at `p = 1`: recovers `22-M1.centered_variance_sq_le` directly. -/
theorem sharp_oneOutlier_p1_eq_centered_variance {d : ℕ} (hd : 2 ≤ d) (ρ : Fin d → ℝ) :
    let μ : ℝ := (∑ j : Fin d, ρ j) / (d : ℝ); let V : ℝ := (∑ j : Fin d, (ρ j - μ) ^ 2) / (d : ℝ)
    ∀ k : Fin d, (ρ k - μ) ^ 2 ≤ ((d : ℝ) - 1) * V := centered_variance_sq_le (le_trans (by norm_num) hd) ρ

/-- Mean-centered even-power lower obstruction (`Run 30 B1` / `R30-GUARD-MOMENT-MEAN-CENTERED-QI-OBSTRUCTION`):
any symmetric mean-centered ceiling with `μ ≤ 1` and `1 ≤ 2 μ - ρ k₀` fails for ALL `p ≥ 1`. -/
theorem meanCentered_evenPower_lower_obstruction {d : ℕ} (p : ℕ) (_hp : 1 ≤ p) (ρ : Fin d → ℝ) (k₀ : Fin d) :
    let μ : ℝ := (∑ j : Fin d, ρ j) / (d : ℝ)
    (μ - ρ k₀) ^ (2 * p) ≤ ∑ j : Fin d, (ρ j - μ) ^ (2 * p) ∧
      (μ ≤ 1 → 1 ≤ 2 * μ - ρ k₀ → (1 - μ) ^ (2 * p) ≤ ∑ j : Fin d, (ρ j - μ) ^ (2 * p)) := by
  intro μ
  have hsingle : (μ - ρ k₀) ^ (2 * p) ≤ ∑ j : Fin d, (ρ j - μ) ^ (2 * p) := by
    rw [show μ - ρ k₀ = -(ρ k₀ - μ) by ring, pow_mul, neg_sq, ← pow_mul]
    exact Finset.single_le_sum (f := fun j => (ρ j - μ) ^ (2 * p)) (fun j _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p) (Finset.mem_univ k₀)
  exact ⟨hsingle, fun hμ hge => le_trans (pow_le_pow_left₀ (by linarith) (by linarith) (2 * p)) hsingle⟩

/-- Fixed-center quartic unit-interval velocity certificate (`Run 30 B1`). -/
theorem fixedCenter_quartic_unit_interval_cert {d : ℕ} (ρ : Fin d → ℝ)
    (h : ∑ k : Fin d, (1 - 2 * ρ k) ^ 4 < 1) : ∀ k : Fin d, 0 < ρ k ∧ ρ k < 1 := fun k => by
  have hk : (1 - 2 * ρ k) ^ 4 < 1 := lt_of_le_of_lt (Finset.single_le_sum (f := fun j => (1 - 2 * ρ j) ^ 4)
    (fun j _ => by rw [show (1 - 2 * ρ j) ^ 4 = ((1 - 2 * ρ j) ^ 2) ^ 2 by ring]; exact sq_nonneg _) (Finset.mem_univ k)) h
  have hsq : (1 - 2 * ρ k) ^ 2 < 1 := by nlinarith [sq_nonneg ((1 - 2 * ρ k) ^ 2 - 1)]
  constructor <;> nlinarith

/-- Shifted-sextic seam velocity certificate at center `c = 1 / 3` (`Run 30 B1`). -/
theorem shiftedSextic_seam_velocity_cert {d : ℕ} (ρ : Fin d → ℝ)
    (h : ∑ k : Fin d, ((3 / 2 : ℝ) * ρ k - 1 / 2) ^ 6 < 1) : ∀ k : Fin d, -(1 / 3 : ℝ) < ρ k ∧ ρ k < 1 := fun k => by
  set t : ℝ := (3 / 2 : ℝ) * ρ k - 1 / 2 with ht_def
  have ht : t ^ 6 < 1 := lt_of_le_of_lt (Finset.single_le_sum (f := fun j => ((3 / 2 : ℝ) * ρ j - 1 / 2) ^ 6)
    (fun j _ => by rw [show ((3 / 2 : ℝ) * ρ j - 1 / 2) ^ 6 = (((3 / 2 : ℝ) * ρ j - 1 / 2) ^ 3) ^ 2 by ring]; exact sq_nonneg _) (Finset.mem_univ k)) h
  have htsq : t ^ 2 < 1 := by
    by_contra hge; push Not at hge
    have h6 : 1 ≤ t ^ 6 := by have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hge 3; rwa [one_pow, ← pow_mul] at this
    linarith
  have h1 : -1 < t := by nlinarith
  have h2 : t < 1 := by nlinarith
  constructor <;> linarith

/-- Fixed-center Jensen breakdown lower bound (`Run 32 A1 L23`):
`d * ((μ - c) / (1 - c))^(2p) ≤ ∑_k ((ρ k - c) / (1 - c))^(2p)`. -/
theorem fixedCenter_jensen_breakdown_lower_bound {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d)
    (c : ℝ) (hc : c < 1) (ρ : Fin d → ℝ) :
    let μ : ℝ := (∑ k : Fin d, ρ k) / (d : ℝ)
    (d : ℝ) * ((μ - c) / (1 - c)) ^ (2 * p) ≤ ∑ k : Fin d, ((ρ k - c) / (1 - c)) ^ (2 * p) := by
  intro μ
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd))
  have hcne : 1 - c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hc)
  have hjen := jensen_even_pow (Finset.univ : Finset (Fin d)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩ p hp (fun k => (ρ k - c) / (1 - c))
  rw [Finset.card_fin] at hjen
  have hmean : (∑ k : Fin d, (ρ k - c) / (1 - c)) / (d : ℝ) = (μ - c) / (1 - c) := by
    dsimp only [μ]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hdne, hcne]
  rwa [hmean] at hjen

/-- Adaptive exponential trace velocity certificate (`Run 32 A1 L25`):
for any `β > 0`, `∑_k exp(β (ρ k - 1)) < 1` forces `ρ k < 1` for every `k`. -/
theorem adaptive_exp_trace_velocity_cert {d : ℕ} (β : ℝ) (hβ : 0 < β) (ρ : Fin d → ℝ)
    (h : ∑ k : Fin d, Real.exp (β * (ρ k - 1)) < 1) : ∀ k : Fin d, ρ k < 1 := fun k => by
  by_contra hge; push Not at hge
  have h1 : 1 ≤ Real.exp (β * (ρ k - 1)) := Real.one_le_exp (mul_nonneg (le_of_lt hβ) (sub_nonneg.mpr hge))
  have hle : Real.exp (β * (ρ k - 1)) ≤ ∑ j : Fin d, Real.exp (β * (ρ j - 1)) :=
    Finset.single_le_sum (f := fun j => Real.exp (β * (ρ j - 1))) (fun j _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ k)
  linarith

/-! ## Section 3: Column-Monotone Boundary Reduction, Hankel-Pivot Hierarchy & `K(u)` Counterexample -/

/-- Column-monotone boundary reduction (`Run 30 B2`): nondecreasing columns plus positive
two-entry boundaries `(2d - 2, 2d - 1)` propagate positivity to every active S-fraction entry. -/
theorem sfraction_all_pos_of_boundary_and_colMono (c : ℕ → ℕ → ℝ) (hmono : ∀ d j, c d j ≤ c (d + 1) j)
    (hbd : ∀ d, 1 ≤ d → 0 < c d (2 * d - 2) ∧ 0 < c d (2 * d - 1)) : ∀ d, 1 ≤ d → ∀ j, j < 2 * d → 0 < c d j := by
  intro d hd; induction d, hd using Nat.le_induction with
  | base =>
    intro j hj; cases j with
    | zero => exact (hbd 1 (le_refl 1)).1
    | succ j' => cases j' with | zero => exact (hbd 1 (le_refl 1)).2 | succ k => exact absurd hj (Nat.not_lt.mpr (Nat.le_add_left 2 k))
  | succ k hk ih =>
    intro j hj; rcases lt_or_ge j (2 * k) with hlt | hge
    · exact lt_of_lt_of_le (ih j hlt) (hmono k j)
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · simpa [show 2 * (k + 1) - 2 = 2 * k by rw [mul_add, mul_one, Nat.add_sub_cancel]] using (hbd (k + 1) (Nat.le_add_right_of_le hk)).1
      · have hle : j ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (by rwa [show 2 * (k + 1) = (2 * k + 1) + 1 by ring] at hj)
        rw [Nat.le_antisymm hle hgt]
        simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by rw [mul_add, show 2 * 1 = 1 + 1 from rfl, ← add_assoc, Nat.add_sub_cancel]] using
          (hbd (k + 1) (Nat.le_add_right_of_le hk)).2

/-- Fourth-power penultimate-step induction (`Run 30 B2`, polynomial form):
`M ≤ c d₀` and `d * c(d)^4 ≤ (d + 1) * c(d + 1)^4` propagate `d₀ * M^4 ≤ d * c(d)^4` for all `d ≥ d₀`. -/
theorem sfraction_penultimate_quarter_induction (c : ℕ → ℝ) (M : ℝ) (d₀ : ℕ)
    (hM : 0 < M) (hd₀ : 1 ≤ d₀) (hbase : M ≤ c d₀)
    (hstep : ∀ d, d₀ ≤ d → (d : ℝ) * (c d) ^ 4 ≤ ((d + 1 : ℕ) : ℝ) * (c (d + 1)) ^ 4) :
    ∀ d, d₀ ≤ d → (d₀ : ℝ) * M ^ 4 ≤ (d : ℝ) * (c d) ^ 4 := by
  intro d hd; induction d, hd using Nat.le_induction with
  | base => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hM) hbase 4) (le_of_lt (by exact_mod_cast hd₀ : (0 : ℝ) < (d₀ : ℝ)))
  | succ k hk ih => exact le_trans ih (hstep k hk)

/-- Exact Hankel-pivot ratio hierarchy equivalence (`Run 32 A2 L104`):
column monotonicity of `c₁ = b0 0`, `c_{2i+2} = b1 i / b0 i`, `c_{2i+3} = b0 (i+1) / b1 i`
is equivalent to the nondecreasing pivot-ratio chain `1 ≤ r0 0 ≤ r1 0 ≤ r0 1 ≤ ...`. -/
theorem hankel_pivot_ratio_iff_colMono {d : ℕ} (hd : 1 ≤ d) (b0 b1 b0' b1' : Fin d → ℝ)
    (hb0 : ∀ i, 0 < b0 i) (hb1 : ∀ i, 0 < b1 i) (hb0' : ∀ i, 0 < b0' i) (hb1' : ∀ i, 0 < b1' i) :
    (b0 ⟨0, hd⟩ ≤ b0' ⟨0, hd⟩ ∧ (∀ i : Fin d, b1 i / b0 i ≤ b1' i / b0' i) ∧
      (∀ (i : Fin d) (h : i.val + 1 < d), b0 ⟨i.val + 1, h⟩ / b1 i ≤ b0' ⟨i.val + 1, h⟩ / b1' i)) ↔
    (1 ≤ b0' ⟨0, hd⟩ / b0 ⟨0, hd⟩ ∧ (∀ i : Fin d, b0' i / b0 i ≤ b1' i / b1 i) ∧
      (∀ (i : Fin d) (h : i.val + 1 < d), b1' i / b1 i ≤ b0' ⟨i.val + 1, h⟩ / b0 ⟨i.val + 1, h⟩)) := by
  have h1 : b0 ⟨0, hd⟩ ≤ b0' ⟨0, hd⟩ ↔ 1 ≤ b0' ⟨0, hd⟩ / b0 ⟨0, hd⟩ := (one_le_div (hb0 ⟨0, hd⟩)).symm
  have h2 : ∀ i : Fin d, b1 i / b0 i ≤ b1' i / b0' i ↔ b0' i / b0 i ≤ b1' i / b1 i := fun i => by
    rw [div_le_div_iff₀ (hb0 i) (hb0' i), div_le_div_iff₀ (hb0 i) (hb1 i), mul_comm (b1 i) (b0' i)]
  have h3 : ∀ (i : Fin d) (h : i.val + 1 < d), b0 ⟨i.val + 1, h⟩ / b1 i ≤ b0' ⟨i.val + 1, h⟩ / b1' i ↔ b1' i / b1 i ≤ b0' ⟨i.val + 1, h⟩ / b0 ⟨i.val + 1, h⟩ :=
    fun i h => by rw [div_le_div_iff₀ (hb1 i) (hb1' i), div_le_div_iff₀ (hb1 i) (hb0 ⟨i.val + 1, h⟩), mul_comm (b0 ⟨i.val + 1, h⟩) (b1' i)]
  exact ⟨fun ⟨a, b, c⟩ => ⟨h1.mp a, fun i => (h2 i).mp (b i), fun i h => (h3 i h).mp (c i h)⟩,
    fun ⟨a, b, c⟩ => ⟨h1.mpr a, fun i => (h2 i).mpr (b i), fun i h => (h3 i h).mpr (c i h)⟩⟩

/-- Moments `γ_j = 1 + (j + 1/2)/4 + (j + 1/2)(j + 3/2)/64` of `K(u) = exp(-u^2) (1 + u^2 / 8)^2`. -/
def counterexampleGamma (j : ℕ) : ℝ := 1 + ((j : ℝ) + 1 / 2) / 4 + ((j : ℝ) + 1 / 2) * ((j : ℝ) + 3 / 2) / 64
/-- Normalized Turán defect `h_j = 1 - γ_{j-1} γ_{j+1} / γ_j^2`. -/
def turanDefect (γ : ℕ → ℝ) (j : ℕ) : ℝ := 1 - γ (j - 1) * γ (j + 1) / (γ j) ^ 2

/-- Exact first-step `c₂` difference identity (`Run 32 A2 L102`): `c₂(2) - c₂(1) = (γ₁ / (2 γ₂ h₂)) * (h₂ (1 + 3 h₁) - h₁)`. -/
theorem sfraction_c2_step_one_identity (γ : ℕ → ℝ) (hγ1 : γ 1 ≠ 0) (hγ2 : γ 2 ≠ 0) (hh2 : turanDefect γ 2 ≠ 0) :
    let h1 := turanDefect γ 1; let h2 := turanDefect γ 2
    let c2_1 := (γ 0 / γ 1) * 2 / 2; let c2_2 := (γ 1 / γ 2) * (3 - (1 - h2) * h1 / h2) / 2
    c2_2 - c2_1 = (γ 1 / (2 * γ 2 * h2)) * (h2 * (1 + 3 * h1) - h1) := by
  intro h1 h2 c2_1 c2_2; have hh2' : h2 ≠ 0 := hh2; have hh1_def : h1 = 1 - γ 0 * γ 2 / (γ 1) ^ 2 := rfl
  dsimp only [c2_1, c2_2]; rw [hh1_def]; field_simp [hγ1, hγ2, hh2']; ring

/-- Exact second derivative of `log(exp(-u^2) (1 + u^2 / 8)^2)` (`Run 32 A2 L114`). -/
theorem counterexample_log_secondDeriv_eq (u : ℝ) :
    HasDerivAt (fun x : ℝ => deriv (fun y => Real.log (Real.exp (-y ^ 2) * (1 + y ^ 2 / 8) ^ 2)) x)
      (-2 + (1 / 2 - u ^ 2 / 16) / (1 + u ^ 2 / 8) ^ 2) u := by
  have hlog : ∀ y : ℝ, Real.log (Real.exp (-y ^ 2) * (1 + y ^ 2 / 8) ^ 2) = -y ^ 2 + 2 * Real.log (1 + y ^ 2 / 8) := fun y => by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (sq_pos_of_pos (by positivity))), Real.log_exp, Real.log_pow]; push_cast; ring
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y => Real.log (Real.exp (-y ^ 2) * (1 + y ^ 2 / 8) ^ 2)) (-2 * x + (x / 2) / (1 + x ^ 2 / 8)) x := fun x => by
    rw [show (fun y => Real.log (Real.exp (-y ^ 2) * (1 + y ^ 2 / 8) ^ 2)) = fun y => -y ^ 2 + 2 * Real.log (1 + y ^ 2 / 8) from funext hlog]
    have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 8) (x / 4) x := by convert (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 8) using 1; ring
    have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 + 2 * Real.log (1 + y ^ 2 / 8)) (-(2 * x ^ 1) + 2 * ((x / 4) / (1 + x ^ 2 / 8))) x :=
      ((hasDerivAt_pow 2 x).neg).add ((hq.log (ne_of_gt (by positivity : (0 : ℝ) < 1 + x ^ 2 / 8))).const_mul 2)
    convert h1 using 1; ring
  rw [show (fun x : ℝ => deriv (fun y => Real.log (Real.exp (-y ^ 2) * (1 + y ^ 2 / 8) ^ 2)) x) = fun x => -2 * x + (x / 2) / (1 + x ^ 2 / 8) from funext fun x => (hd1 x).deriv]
  have hlin : HasDerivAt (fun x : ℝ => -2 * x) (-2) u := by simpa using (hasDerivAt_id' u).const_mul (-2 : ℝ)
  have hnum : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := by simpa using (hasDerivAt_id' u).div_const 2
  have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2 / 8) (u / 4) u := by convert (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).div_const 8) using 1; ring
  have h2 : HasDerivAt (fun x : ℝ => -2 * x + (x / 2) / (1 + x ^ 2 / 8)) (-2 + ((1 / 2) * (1 + u ^ 2 / 8) - (u / 2) * (u / 4)) / (1 + u ^ 2 / 8) ^ 2) u :=
    hlin.add (hnum.div hden (ne_of_gt (by positivity : (0 : ℝ) < 1 + u ^ 2 / 8)))
  convert h2 using 1; ring

/-- Strongly log-concave counterexample (`Run 32 A2 L114–L116`, `R32-GUARD-A2`):
`K(u) = exp(-u^2) (1 + u^2 / 8)^2` has `(log K)''(u) ≤ -3/2`, positive `h₁, h₂, h₃` and positive
normalized 2nd Turán curvature at `j = 2`, yet decreasing `c₂(2) - c₂(1) = -6486918 / 85241255 < 0`. -/
theorem strongly_logconcave_counterexample_c2_decrease :
    let g := counterexampleGamma; let h := turanDefect g
    let c2_1 := (g 0 / g 1) * 2 / 2; let c2_2 := (g 1 / g 2) * (3 - (1 - h 2) * h 1 / h 2) / 2
    (∀ u : ℝ, -2 + (1 / 2 - u ^ 2 / 16) / (1 + u ^ 2 / 8) ^ 2 ≤ -(3 / 2 : ℝ)) ∧
      g 0 = 291 / 256 ∧ g 1 = 367 / 256 ∧ g 2 = 451 / 256 ∧ g 3 = 543 / 256 ∧
      h 1 = 3448 / 134689 ∧ 0 < h 1 ∧ h 2 = 4120 / 203401 ∧ 0 < h 2 ∧ h 3 = 4856 / 294849 ∧ 0 < h 3 ∧
      h 2 ^ 2 - (1 - h 2) ^ 2 * h 1 * h 3 = 512 / 91733851 ∧ 0 < h 2 ^ 2 - (1 - h 2) ^ 2 * h 1 * h 3 ∧
      c2_2 - c2_1 = -(6486918 / 85241255) ∧ c2_2 - c2_1 < 0 := by
  intro g h c2_1 c2_2
  have hg : g 0 = 291 / 256 ∧ g 1 = 367 / 256 ∧ g 2 = 451 / 256 ∧ g 3 = 543 / 256 ∧ g 4 = 643 / 256 := by unfold g counterexampleGamma; norm_num
  have hh1 : h 1 = 3448 / 134689 := by unfold h turanDefect; rw [hg.1, hg.2.1, hg.2.2.1]; norm_num
  have hh2 : h 2 = 4120 / 203401 := by unfold h turanDefect; rw [hg.2.1, hg.2.2.1, hg.2.2.2.1]; norm_num
  have hh3 : h 3 = 4856 / 294849 := by unfold h turanDefect; rw [hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2]; norm_num
  have ht2 : h 2 ^ 2 - (1 - h 2) ^ 2 * h 1 * h 3 = 512 / 91733851 := by rw [hh1, hh2, hh3]; norm_num
  have hc2 : c2_2 - c2_1 = -(6486918 / 85241255) := by dsimp only [c2_1, c2_2]; rw [hg.1, hg.2.1, hg.2.2.1, hh1, hh2]; norm_num
  refine ⟨fun u => ?_, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hh1, by rw [hh1]; norm_num, hh2, by rw [hh2]; norm_num,
    hh3, by rw [hh3]; norm_num, ht2, by rw [ht2]; norm_num, hc2, by rw [hc2]; norm_num⟩
  have hdiv : (1 / 2 - u ^ 2 / 16) / (1 + u ^ 2 / 8) ^ 2 ≤ 1 / 2 :=
    (div_le_iff₀ (sq_pos_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2 / 8))).mpr (by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)])
  linarith

end
end
end ExactFlickerTheorem.RiemannHypothesis.Research.ResidueMatrixShiftedMomentAndColumnMonotoneBridge
