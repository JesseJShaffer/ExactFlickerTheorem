module

public import RiemannHypothesis.Research.RealFussCatalanCubicSummationSolverBridge
public import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UniversalOrderKFussCatalanAndBringJerrardBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealFussCatalanCubicSummationSolverBridge
  (fussCatalanCoeff fussCatalanTerm fussCatalanSolver fussCatalanPartial
    fussCatalan_depressed_cubic_root)
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
  (fussCatalan_three_real_roots_strict_order fussCatalan_partialSum_cert)

/-! # `25-M1b` — Universal Order-`k` Fuss–Catalan, Bring–Jerrard Quintic & Real Fixed-Point Pullback -/

-- Section 1: `Option A` All-Degree Order-`k` Fuss–Catalan (`∀ k ≥ 2`)

/-- Order-`k` Fuss–Catalan number `F_k(n) = C(k * n, n) / ((k - 1) * n + 1)`. -/
def orderKFussCatalan (k n : ℕ) : ℕ := Nat.choose (k * n) n / ((k - 1) * n + 1)

private lemma orderKFussCatalan_succ_mul_sub (k n : ℕ) (hk : 1 ≤ k) :
    ((k - 1) * (n + 1) + 1) * (Nat.choose (k * (n + 1)) (n + 1) - (k - 1) * Nat.choose (k * (n + 1)) n) =
      Nat.choose (k * (n + 1)) (n + 1) := by
  have hch := Nat.choose_succ_right_eq (k * (n + 1)) n
  have hsub : k * (n + 1) - n = (k - 1) * (n + 1) + 1 := Nat.sub_eq_of_eq_add (by
    calc k * (n + 1) = ((k - 1) + 1) * (n + 1) := by rw [Nat.sub_add_cancel hk]
      _ = (k - 1) * (n + 1) + 1 + n := by ring)
  rw [hsub] at hch
  have hmul : ((k - 1) * (n + 1) + 1) * ((k - 1) * Nat.choose (k * (n + 1)) n) =
      (k - 1) * (n + 1) * Nat.choose (k * (n + 1)) (n + 1) := by
    calc ((k - 1) * (n + 1) + 1) * ((k - 1) * Nat.choose (k * (n + 1)) n)
        = (k - 1) * (Nat.choose (k * (n + 1)) n * ((k - 1) * (n + 1) + 1)) := by ring
      _ = (k - 1) * (Nat.choose (k * (n + 1)) (n + 1) * (n + 1)) := by rw [← hch]
      _ = (k - 1) * (n + 1) * Nat.choose (k * (n + 1)) (n + 1) := by ring
  rw [Nat.mul_sub_left_distrib, hmul]; exact Nat.sub_eq_of_eq_add (by ring)

/-- Exact divisibility `((k - 1) * n + 1) ∣ Nat.choose (k * n) n` for all `k ≥ 2` and `n : ℕ`. -/
theorem orderKFussCatalan_dvd {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : ((k - 1) * n + 1) ∣ Nat.choose (k * n) n := by
  cases n with
  | zero => simp
  | succ m => exact ⟨_, (orderKFussCatalan_succ_mul_sub k m (Nat.le_trans (by norm_num) hk)).symm⟩

private lemma orderKFussCatalan_mul {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((k - 1) * n + 1) * orderKFussCatalan k n = Nat.choose (k * n) n :=
  Nat.mul_div_cancel' (orderKFussCatalan_dvd hk n)

private lemma orderKFussCatalan_mul_factorials {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    orderKFussCatalan k n * Nat.factorial n * Nat.factorial ((k - 1) * n + 1) = Nat.factorial (k * n) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by norm_num) hk
  have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ k * n by nlinarith)
  have hsub : k * n - n = (k - 1) * n := Nat.sub_eq_of_eq_add (by
    calc k * n = ((k - 1) + 1) * n := by rw [Nat.sub_add_cancel hk1]
      _ = (k - 1) * n + n := by ring)
  rw [hsub, ← orderKFussCatalan_mul hk n] at hch; rw [Nat.factorial_succ]
  linarith [hch, show orderKFussCatalan k n * Nat.factorial n * (((k - 1) * n + 1) * Nat.factorial ((k - 1) * n)) =
    ((k - 1) * n + 1) * orderKFussCatalan k n * Nat.factorial n * Nat.factorial ((k - 1) * n) by ring]

private lemma orderKFussCatalan_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : 0 < orderKFussCatalan k n := by
  by_contra h; have hf := orderKFussCatalan_mul_factorials hk n
  rw [Nat.eq_zero_of_not_pos h, zero_mul, zero_mul] at hf; exact Nat.ne_of_lt (Nat.factorial_pos (k * n)) hf

private lemma Icc_one_succ (m : ℕ) : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]
  exact ⟨fun ⟨a, b⟩ => (eq_or_lt_of_le b).imp id fun h => ⟨a, Nat.lt_succ_iff.mp h⟩,
    fun h => h.elim (fun e => by subst e; exact ⟨Nat.succ_pos m, le_refl _⟩) fun ⟨a, b⟩ => ⟨a, le_trans b (Nat.le_succ m)⟩⟩

private lemma factorial_add_eq_mul_prod_Icc (a b : ℕ) :
    Nat.factorial (a + b) = Nat.factorial a * ∏ j ∈ Finset.Icc 1 b, (a + j) := by
  induction b with
  | zero => rw [add_zero, Finset.Icc_eq_empty_of_lt (by norm_num), Finset.prod_empty, mul_one]
  | succ m ih =>
      have hnot : m + 1 ∉ Finset.Icc 1 m := fun h => by linarith [(Finset.mem_Icc.mp h).2]
      rw [← add_assoc, Nat.factorial_succ, ih, Icc_one_succ, Finset.prod_insert hnot]; ring

/-- Exact factorwise ratio identity `F_k(n+1) / F_k(n) = k * ∏_{j=1}^{k-1} (k n + j) / ((k - 1) n + j + 1)`. -/
theorem orderKFussCatalan_succ_ratio_identity {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (orderKFussCatalan k (n + 1) : ℝ) / (orderKFussCatalan k n : ℝ) =
      (k : ℝ) * ∏ j ∈ Finset.Icc 1 (k - 1), (((k : ℝ) * (n : ℝ) + (j : ℝ)) / (((k : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1)) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by norm_num) hk
  let M : ℕ := (n + 1) * Nat.factorial n * Nat.factorial ((k - 1) * n + 1)
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.factorial_pos n)) (Nat.factorial_pos _)
  have h1 := orderKFussCatalan_mul_factorials hk (n + 1)
  rw [Nat.factorial_succ n, show (k - 1) * (n + 1) + 1 = ((k - 1) * n + 1) + (k - 1) by ring, factorial_add_eq_mul_prod_Icc] at h1
  rw [Finset.prod_congr rfl (fun j _ => show (k - 1) * n + 1 + j = (k - 1) * n + j + 1 by ring)] at h1
  have hIcc_k : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    simpa only [Nat.sub_add_cancel hk1] using Icc_one_succ (k - 1)
  have hk_not : k ∉ Finset.Icc 1 (k - 1) := fun h => by linarith [(Finset.mem_Icc.mp h).2, Nat.sub_add_cancel hk1]
  have h2 : Nat.factorial (k * (n + 1)) = Nat.factorial (k * n) * (k * (n + 1)) * ∏ j ∈ Finset.Icc 1 (k - 1), (k * n + j) := by
    rw [show k * (n + 1) = k * n + k by ring, factorial_add_eq_mul_prod_Icc, hIcc_k, Finset.prod_insert hk_not,
      show k * n + k = k * (n + 1) by ring]; ring
  rw [← orderKFussCatalan_mul_factorials hk n] at h2
  have hnat : orderKFussCatalan k (n + 1) * ∏ j ∈ Finset.Icc 1 (k - 1), ((k - 1) * n + j + 1) =
      orderKFussCatalan k n * k * ∏ j ∈ Finset.Icc 1 (k - 1), (k * n + j) := by
    refine Nat.eq_of_mul_eq_mul_right hM ?_
    calc orderKFussCatalan k (n + 1) * (∏ j ∈ Finset.Icc 1 (k - 1), ((k - 1) * n + j + 1)) * M
        = orderKFussCatalan k (n + 1) * ((n + 1) * Nat.factorial n) *
            (Nat.factorial ((k - 1) * n + 1) * ∏ j ∈ Finset.Icc 1 (k - 1), ((k - 1) * n + j + 1)) := by dsimp only [M]; ring
      _ = Nat.factorial (k * (n + 1)) := h1
      _ = orderKFussCatalan k n * Nat.factorial n * Nat.factorial ((k - 1) * n + 1) * (k * (n + 1)) * ∏ j ∈ Finset.Icc 1 (k - 1), (k * n + j) := h2
      _ = orderKFussCatalan k n * k * (∏ j ∈ Finset.Icc 1 (k - 1), (k * n + j)) * M := by dsimp only [M]; ring
  have hreal := congrArg ((↑) : ℕ → ℝ) hnat
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk1] at hreal
  have hFn_ne : (orderKFussCatalan k n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (orderKFussCatalan_pos hk n))
  have hden_ne : (∏ j ∈ Finset.Icc 1 (k - 1), (((k : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ne_of_gt ?_
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_eq_div_iff hFn_ne hden_ne]; linarith [hreal]

private lemma prod_Icc_lt_const_pow {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℝ} {c : ℝ}
    (hpos : ∀ j ∈ Finset.Icc 1 m, 0 < f j) (hlt : ∀ j ∈ Finset.Icc 1 m, f j < c) :
    ∏ j ∈ Finset.Icc 1 m, f j < c ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by linarith : m ≠ 0)
  induction m' with
  | zero => rw [Finset.Icc_self, Finset.prod_singleton, pow_one]; exact hlt 1 (Finset.mem_Icc.mpr ⟨le_refl 1, le_refl 1⟩)
  | succ r ih =>
      have hnot : r + 2 ∉ Finset.Icc 1 (r + 1) := fun h => by linarith [(Finset.mem_Icc.mp h).2]
      have hmem : r + 2 ∈ Finset.Icc 1 (r + 2) := Finset.mem_Icc.mpr ⟨Nat.succ_pos _, le_refl _⟩
      have hsub : ∀ j ∈ Finset.Icc 1 (r + 1), j ∈ Finset.Icc 1 (r + 2) := fun j hj =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 (Nat.le_succ _)⟩
      have hc : 0 < c := lt_trans (hpos _ hmem) (hlt _ hmem)
      have hp : 0 < ∏ j ∈ Finset.Icc 1 (r + 1), f j := Finset.prod_pos fun j hj => hpos j (hsub j hj)
      have ih' := ih (Nat.succ_pos r) (fun j hj => hpos j (hsub j hj)) (fun j hj => hlt j (hsub j hj))
      rw [Icc_one_succ, Finset.prod_insert hnot]
      exact (mul_lt_mul_of_pos_right (hlt _ hmem) hp).trans ((mul_lt_mul_of_pos_left ih' hc).trans_eq (pow_succ' c (r + 1)).symm)

/-- Strict exponential-rate bound `F_k(n+1) < (k^k / (k - 1)^(k - 1)) * F_k(n)` for all `k ≥ 2`. -/
theorem orderKFussCatalan_succ_lt_mul {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (orderKFussCatalan k (n + 1) : ℝ) < ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * (orderKFussCatalan k n : ℝ) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by norm_num) hk
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hpos : ∀ j ∈ Finset.Icc 1 (k - 1), 0 < ((k : ℝ) * (n : ℝ) + (j : ℝ)) / (((k : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1) := fun j hj => by
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    exact div_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hlt : ∀ j ∈ Finset.Icc 1 (k - 1),
      ((k : ℝ) * (n : ℝ) + (j : ℝ)) / (((k : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1) < (k : ℝ) / ((k : ℝ) - 1) := fun j hj => by
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hden_pos : 0 < ((k : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [div_lt_div_iff₀ hden_pos hk1_pos]
    have hgap : (k : ℝ) * (((k : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1) - ((k : ℝ) * (n : ℝ) + (j : ℝ)) * ((k : ℝ) - 1) = (k : ℝ) + (j : ℝ) := by ring
    linarith [show (0 : ℝ) < (k : ℝ) + (j : ℝ) by linarith]
  have hprod_lt := prod_Icc_lt_const_pow (Nat.le_sub_of_add_le hk) hpos hlt
  have hrate : (k : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) = (k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1) := by
    rw [div_pow, ← mul_div_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
  have hdiv_lt : (orderKFussCatalan k (n + 1) : ℝ) / (orderKFussCatalan k n : ℝ) < (k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1) := by
    rw [orderKFussCatalan_succ_ratio_identity hk n, ← hrate]; exact mul_lt_mul_of_pos_left hprod_lt hk_pos
  exact (div_lt_iff₀ (Nat.cast_pos.mpr (orderKFussCatalan_pos hk n))).mp hdiv_lt

/-- Order-`k` Fuss–Catalan series term `F_k(n) * c^n * t^((k - 1) * n + 1)`. -/
noncomputable def orderKFussCatalanTerm (k : ℕ) (t c : ℝ) (n : ℕ) : ℝ :=
  (orderKFussCatalan k n : ℝ) * c ^ n * t ^ ((k - 1) * n + 1)

/-- Order-`k` Fuss–Catalan infinite series solver `∑' n, F_k(n) * c^n * t^((k - 1) * n + 1)`. -/
noncomputable def orderKFussCatalanSolver (k : ℕ) (t c : ℝ) : ℝ := ∑' n : ℕ, orderKFussCatalanTerm k t c n

/-- Order-`k` Fuss–Catalan partial sum `∑_{n=0}^{N} F_k(n) * c^n * t^((k - 1) * n + 1)`. -/
noncomputable def orderKFussCatalanPartial (k : ℕ) (t c : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), orderKFussCatalanTerm k t c n

private lemma abs_orderKFussCatalanTerm_succ_le {k : ℕ} (hk : 2 ≤ k) (t c : ℝ) (n : ℕ) :
    |orderKFussCatalanTerm k t c (n + 1)| ≤
      (((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1)) * |orderKFussCatalanTerm k t c n| := by
  unfold orderKFussCatalanTerm
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_pow, abs_pow, abs_pow, abs_pow,
    pow_succ', show (k - 1) * (n + 1) + 1 = ((k - 1) * n + 1) + (k - 1) by ring, pow_add]
  have hm := mul_le_mul_of_nonneg_right (le_of_lt (orderKFussCatalan_succ_lt_mul hk n))
    (show 0 ≤ |c| * |t| ^ (k - 1) * |c| ^ n * |t| ^ ((k - 1) * n + 1) by positivity)
  linarith [hm, show (orderKFussCatalan k (n + 1) : ℝ) * (|c| ^ n * |c|) * (|t| ^ ((k - 1) * n + 1) * |t| ^ (k - 1)) =
      (orderKFussCatalan k (n + 1) : ℝ) * (|c| * |t| ^ (k - 1) * |c| ^ n * |t| ^ ((k - 1) * n + 1)) by ring,
    show ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * (orderKFussCatalan k n : ℝ) * (|c| * |t| ^ (k - 1) * |c| ^ n * |t| ^ ((k - 1) * n + 1)) =
      ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1) * ((orderKFussCatalan k n : ℝ) * |c| ^ n * |t| ^ ((k - 1) * n + 1)) by ring]

private lemma abs_orderKFussCatalanTerm_add_le {k : ℕ} (hk : 2 ≤ k) (t c : ℝ) (m r : ℕ) :
    |orderKFussCatalanTerm k t c (r + m)| ≤
      |orderKFussCatalanTerm k t c m| * (((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk1R : 0 ≤ (k : ℝ) - 1 := by linarith
      have hpos_rate : 0 ≤ ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1) := by positivity
      rw [show r + 1 + m = (r + m) + 1 by ring]
      exact (abs_orderKFussCatalanTerm_succ_le hk t c (r + m)).trans
        ((mul_le_mul_of_nonneg_left ih hpos_rate).trans (by rw [pow_succ']; ring_nf; rfl))

private lemma ratio_lt_one_of_orderK_cond {k : ℕ} (hk : 2 ≤ k) {t c : ℝ}
    (hρ : (k : ℝ) ^ k * |c| * |t| ^ (k - 1) < ((k : ℝ) - 1) ^ (k - 1)) :
    ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1) < 1 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [mul_assoc, div_mul_eq_mul_div, div_lt_one (pow_pos (by linarith) _)]
  linarith [show (k : ℝ) ^ k * (|c| * |t| ^ (k - 1)) = (k : ℝ) ^ k * |c| * |t| ^ (k - 1) by ring]

private lemma summable_norm_orderKFussCatalanTerm {k : ℕ} (hk : 2 ≤ k) {t c : ℝ}
    (hρ : (k : ℝ) ^ k * |c| * |t| ^ (k - 1) < ((k : ℝ) - 1) ^ (k - 1)) :
    Summable (fun n : ℕ => ‖orderKFussCatalanTerm k t c n‖) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1R : 0 ≤ (k : ℝ) - 1 := by linarith
  have hρ0 : 0 ≤ ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1) := by positivity
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by simpa only [Real.norm_eq_abs, add_zero] using abs_orderKFussCatalanTerm_add_le hk t c 0 n)
    ((summable_geometric_of_lt_one hρ0 (ratio_lt_one_of_orderK_cond hk hρ)).mul_left |orderKFussCatalanTerm k t c 0|)

/-- Unconditional summability of the order-`k` Fuss–Catalan series when `k^k |c| |t|^(k - 1) < (k - 1)^(k - 1)`. -/
theorem summable_orderKFussCatalanTerm {k : ℕ} (hk : 2 ≤ k) {t c : ℝ}
    (hρ : (k : ℝ) ^ k * |c| * |t| ^ (k - 1) < ((k : ℝ) - 1) ^ (k - 1)) :
    Summable (orderKFussCatalanTerm k t c) := (summable_norm_orderKFussCatalanTerm hk hρ).of_norm

/-- Geometric tail bound for the order-`k` Fuss–Catalan series inside `k^k |c| |t|^(k - 1) < (k - 1)^(k - 1)`. -/
theorem orderKFussCatalan_tail_bound {k : ℕ} (hk : 2 ≤ k) {t c : ℝ}
    (hρ : (k : ℝ) ^ k * |c| * |t| ^ (k - 1) < ((k : ℝ) - 1) ^ (k - 1)) (N : ℕ) :
    |orderKFussCatalanSolver k t c - orderKFussCatalanPartial k t c N| ≤
      |orderKFussCatalanTerm k t c (N + 1)| / (1 - ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1R : 0 ≤ (k : ℝ) - 1 := by linarith
  have hρ0 : 0 ≤ ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1) := by positivity
  have hρ1 := ratio_lt_one_of_orderK_cond hk hρ
  have htail : orderKFussCatalanSolver k t c - orderKFussCatalanPartial k t c N = ∑' r : ℕ, orderKFussCatalanTerm k t c (r + (N + 1)) := by
    have hsplit := (summable_orderKFussCatalanTerm hk hρ).sum_add_tsum_nat_add (N + 1); unfold orderKFussCatalanSolver orderKFussCatalanPartial; linarith [hsplit]
  have hsn := (summable_nat_add_iff (N + 1)).mpr (summable_norm_orderKFussCatalanTerm hk hρ); rw [htail, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum (fun r => by simpa only [Real.norm_eq_abs] using abs_orderKFussCatalanTerm_add_le hk t c (N + 1) r)
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, ← div_eq_mul_inv]))

-- Section 2: Bring–Jerrard Quintic Specialization (`k = 5`)

/-- Exact initial Bring–Jerrard quintic Fuss–Catalan coefficients `F_5(0..5) = 1, 1, 5, 35, 285, 2530`. -/
theorem bringJerrard_quintic_small_values :
    orderKFussCatalan 5 0 = 1 ∧ orderKFussCatalan 5 1 = 1 ∧ orderKFussCatalan 5 2 = 5 ∧
    orderKFussCatalan 5 3 = 35 ∧ orderKFussCatalan 5 4 = 285 ∧ orderKFussCatalan 5 5 = 2530 := by
  simp only [orderKFussCatalan, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]

/-- Bring–Jerrard quintic (`k = 5`) convergence and geometric tail bound under `3125 |c| t^4 < 256`. -/
theorem bringJerrard_quintic_convergence_and_tail {t c : ℝ} (hρ : 3125 * |c| * t ^ 4 < 256) (N : ℕ) :
    Summable (orderKFussCatalanTerm 5 t c) ∧
      |orderKFussCatalanSolver 5 t c - orderKFussCatalanPartial 5 t c N| ≤
        |orderKFussCatalanTerm 5 t c (N + 1)| / (1 - (3125 / 256 : ℝ) * |c| * t ^ 4) := by
  have ht4 : |t| ^ (5 - 1) = t ^ 4 := by
    calc |t| ^ (5 - 1) = (|t| ^ 2) ^ 2 := by rw [show (5 - 1 : ℕ) = 2 * 2 by norm_num, pow_mul]
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ 4 := by ring
  have hcond : ((5 : ℕ) : ℝ) ^ 5 * |c| * |t| ^ (5 - 1) < (((5 : ℕ) : ℝ) - 1) ^ (5 - 1) := by rw [ht4]; norm_num; linarith
  have htail := orderKFussCatalan_tail_bound (k := 5) (by norm_num) hcond N
  rw [show (((5 : ℕ) : ℝ) ^ 5 / (((5 : ℕ) : ℝ) - 1) ^ (5 - 1)) * |c| * |t| ^ (5 - 1) = (3125 / 256 : ℝ) * |c| * t ^ 4 by rw [ht4]; norm_num] at htail
  exact ⟨summable_orderKFussCatalanTerm (by norm_num) hcond, htail⟩

-- Section 3: Unified Real Fixed-Point Pullback `v = 1/w > (k - 1)/k`, `z = v^(k - 1)(1 - v)`

/-- Pullback parameterization `z(v) = v^(k - 1) * (1 - v)` for `w = 1 + z * w^k` via `v = 1 / w`. -/
def pullbackZ (k : ℕ) (v : ℝ) : ℝ := v ^ (k - 1) * (1 - v)

/-- Unified real fixed-point pullback & regime equivalence for `w = 1 + z * w^k` across all `z`. -/
theorem fixedPoint_pullback_iff_and_regimes {k : ℕ} (hk : 2 ≤ k) {z w : ℝ} (hw : 0 < w) :
    (w = 1 + z * w ^ k ↔ z = pullbackZ k (1 / w)) ∧
      (w = 1 + z * w ^ k → ((k : ℝ) - 1) / (k : ℝ) < 1 / w →
        let v := 1 / w
        (0 < z ↔ 1 < w) ∧ (1 < w ↔ v ∈ Set.Ioo (((k : ℝ) - 1) / (k : ℝ)) 1) ∧
        (z = 0 ↔ w = 1) ∧ (w = 1 ↔ v = 1) ∧
        (z < 0 ↔ w ∈ Set.Ioo 0 1) ∧ (w ∈ Set.Ioo 0 1 ↔ 1 < v)) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by norm_num) hk
  have hw_ne : w ≠ 0 := ne_of_gt hw; have hwk_ne : w ^ k ≠ 0 := pow_ne_zero k hw_ne
  have hmul : w ^ k * pullbackZ k (1 / w) = w - 1 := by
    unfold pullbackZ
    have hpow : w ^ k * (1 / w) ^ (k - 1) = w := by
      nth_rw 1 [← Nat.sub_add_cancel hk1]
      rw [pow_succ, one_div, inv_pow, mul_comm (w ^ (k - 1)) w, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw_ne), mul_one]
    calc w ^ k * ((1 / w) ^ (k - 1) * (1 - 1 / w)) = (w ^ k * (1 / w) ^ (k - 1)) * (1 - 1 / w) := by ring
      _ = w * (1 - 1 / w) := by rw [hpow]
      _ = w - 1 := by field_simp [hw_ne]
  have hiff : w = 1 + z * w ^ k ↔ z = pullbackZ k (1 / w) :=
    ⟨fun h => mul_left_cancel₀ hwk_ne (by rw [hmul]; linarith), fun h => by rw [h, mul_comm _ (w ^ k), hmul]; ring⟩
  refine ⟨hiff, fun heq hv_gt => ?_⟩
  dsimp only; set v : ℝ := 1 / w
  have hz : z = v ^ (k - 1) * (1 - v) := hiff.mp heq
  have hvp : 0 < v ^ (k - 1) := pow_pos (div_pos one_pos hw) _
  have h1w : 1 < w ↔ v < 1 := (div_lt_one hw).symm
  have hw1 : w = 1 ↔ v = 1 := by rw [show v = 1 / w from rfl, div_eq_one_iff_eq hw_ne]; exact eq_comm
  have hw01 : w < 1 ↔ 1 < v := (one_lt_div hw).symm
  refine ⟨⟨fun hz0 => h1w.mpr ?_, fun hwgt => ?_⟩, ⟨fun hwgt => ⟨hv_gt, h1w.mp hwgt⟩, fun hmem => h1w.mpr hmem.2⟩,
    ⟨fun hz0 => hw1.mpr ?_, fun hw_eq => ?_⟩, hw1,
    ⟨fun hz0 => ⟨hw, hw01.mpr ?_⟩, fun hmem => ?_⟩, ⟨fun hmem => hw01.mp hmem.2, fun hv1 => ⟨hw, hw01.mpr hv1⟩⟩⟩
  · rw [hz] at hz0; by_contra h; exact absurd (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hvp) (by linarith [not_lt.mp h])) (not_le.mpr hz0)
  · rw [hz]; exact mul_pos hvp (by linarith [h1w.mp hwgt])
  · rw [hz] at hz0; have h0 := (mul_eq_zero.mp hz0).resolve_left (ne_of_gt hvp); linarith
  · rw [hz, hw1.mp hw_eq]; ring
  · rw [hz] at hz0; by_contra h; exact absurd (mul_nonneg (le_of_lt hvp) (by linarith [not_lt.mp h])) (not_le.mpr hz0)
  · rw [hz]; exact mul_neg_of_pos_of_neg hvp (by linarith [hw01.mp hmem.2])

private lemma hasDerivAt_pullbackZ {k : ℕ} (hk : 2 ≤ k) (v : ℝ) :
    HasDerivAt (pullbackZ k) (v ^ (k - 2) * ((k : ℝ) - 1 - (k : ℝ) * v)) v := by
  have hk1 : 1 ≤ k := Nat.le_trans (by norm_num) hk
  have h1 : HasDerivAt (fun x : ℝ => x ^ (k - 1)) (((k - 1 : ℕ) : ℝ) * v ^ (k - 2)) v := by
    simpa only [Nat.sub_sub] using hasDerivAt_pow (k - 1) v
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
    simpa using (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v)
  have hpow : v ^ (k - 1) = v ^ (k - 2) * v := by
    nth_rw 1 [← Nat.sub_add_cancel (Nat.le_sub_of_add_le hk)]; rw [pow_succ]; rfl
  unfold pullbackZ
  refine (h1.fun_mul h2).congr_deriv ?_
  rw [Nat.cast_sub hk1, Nat.cast_one, hpow]; ring

/-- Strict anti-monotonicity on `[(k - 1) / k, ∞)`, critical threshold, and global barrier on `w > 0`. -/
theorem fixedPoint_pullback_strictAnti_and_barrier {k : ℕ} (hk : 2 ≤ k) :
    let v₀ := ((k : ℝ) - 1) / (k : ℝ)
    StrictAntiOn (pullbackZ k) (Set.Ici v₀) ∧ pullbackZ k v₀ = ((k : ℝ) - 1) ^ (k - 1) / (k : ℝ) ^ k ∧
      pullbackZ k 1 = 0 ∧ (∀ v : ℝ, 0 ≤ v → pullbackZ k v ≤ ((k : ℝ) - 1) ^ (k - 1) / (k : ℝ) ^ k) := by
  dsimp only; set v₀ : ℝ := ((k : ℝ) - 1) / (k : ℝ)
  have hk1 : 1 ≤ k := Nat.le_trans (by norm_num) hk
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hv₀_pos : 0 < v₀ := div_pos (by linarith) hk_pos
  have hcont : ContinuousOn (pullbackZ k) (Set.Ici v₀) := ((continuous_pow (k - 1)).mul (continuous_const.sub continuous_id)).continuousOn
  have hanti : StrictAntiOn (pullbackZ k) (Set.Ici v₀) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici v₀) hcont (fun v _ => (hasDerivAt_pullbackZ hk v).hasDerivWithinAt) (fun v hv => ?_)
    rw [interior_Ici] at hv
    have hlt : (k : ℝ) - 1 < (k : ℝ) * v := by have := mul_lt_mul_of_pos_left hv hk_pos; rwa [mul_div_cancel₀ _ hk_ne] at this
    exact mul_neg_of_pos_of_neg (pow_pos (lt_trans hv₀_pos hv) _) (by linarith)
  have hv₀_val : pullbackZ k v₀ = ((k : ℝ) - 1) ^ (k - 1) / (k : ℝ) ^ k := by
    unfold pullbackZ; have h1v : 1 - v₀ = 1 / (k : ℝ) := by dsimp only [v₀]; field_simp [hk_ne]; ring
    dsimp only [v₀] at h1v ⊢; rw [h1v, div_pow, mul_one_div, div_div, ← pow_succ, Nat.sub_add_cancel hk1]
  have hmono : MonotoneOn (pullbackZ k) (Set.Icc 0 v₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v₀)
      ((continuous_pow (k - 1)).mul (continuous_const.sub continuous_id)).continuousOn
      (fun v _ => (hasDerivAt_pullbackZ hk v).hasDerivWithinAt) (fun v hv => ?_)
    have hv_mem := interior_subset hv
    have hle : (k : ℝ) * v ≤ (k : ℝ) - 1 := by have := mul_le_mul_of_nonneg_left hv_mem.2 (le_of_lt hk_pos); rwa [mul_div_cancel₀ _ hk_ne] at this
    exact mul_nonneg (pow_nonneg hv_mem.1 _) (by linarith)
  refine ⟨hanti, hv₀_val, by simp [pullbackZ], fun v hv => ?_⟩
  rw [← hv₀_val]; rcases le_or_gt v v₀ with hle | hgt
  · exact hmono ⟨hv, hle⟩ ⟨le_of_lt hv₀_pos, le_refl v₀⟩ hle
  · exact le_of_lt (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hgt)) hgt)

/-- Existence and uniqueness of the positive fixed-point root `w` with `1 / w > (k - 1) / k` for all `z < (k-1)^(k-1)/k^k`. -/
theorem fixedPoint_pullback_exists_unique_all_regimes {k : ℕ} (hk : 2 ≤ k) {z : ℝ}
    (hz : z < ((k : ℝ) - 1) ^ (k - 1) / (k : ℝ) ^ k) :
    ∃! w : ℝ, 0 < w ∧ ((k : ℝ) - 1) / (k : ℝ) < 1 / w ∧ w = 1 + z * w ^ k := by
  set v₀ : ℝ := ((k : ℝ) - 1) / (k : ℝ); set b : ℝ := max 2 (1 - z)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hv₀_lt1 : v₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hb2 : 2 ≤ b := le_max_left 2 (1 - z); have hbz : 1 - z ≤ b := le_max_right 2 (1 - z)
  have hpb : pullbackZ k b ≤ z := by
    unfold pullbackZ; have hpow : 1 ≤ b ^ (k - 1) := one_le_pow₀ (by linarith)
    have hneg : b ^ (k - 1) * (1 - b) - (1 - b) ≤ 0 := by
      rw [show b ^ (k - 1) * (1 - b) - (1 - b) = (b ^ (k - 1) - 1) * (1 - b) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  obtain ⟨hanti, hv₀_val, _, _⟩ := fixedPoint_pullback_strictAnti_and_barrier hk
  have hcont : ContinuousOn (pullbackZ k) (Set.Icc v₀ b) := ((continuous_pow (k - 1)).mul (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hpb, by linarith [hv₀_val]⟩
  have hv_gt : v₀ < v := lt_of_le_of_ne hv_mem.1 fun h => by rw [← h, hv₀_val] at hv_eq; linarith
  have hv_pos : 0 < v := lt_trans (div_pos (by linarith) (by linarith)) hv_gt
  refine ⟨1 / v, ⟨div_pos one_pos hv_pos, by rwa [one_div_one_div],
    (fixedPoint_pullback_iff_and_regimes hk (div_pos one_pos hv_pos)).1.mpr (by rw [one_div_one_div]; exact hv_eq.symm)⟩, ?_⟩
  intro w' ⟨hw'_pos, hw'_gt, hw'_eq⟩
  have hz' : z = pullbackZ k (1 / w') := (fixedPoint_pullback_iff_and_regimes hk hw'_pos).1.mp hw'_eq
  have heq_v : 1 / w' = v := by
    rcases lt_trichotomy (1 / w') v with hlt | heq | hgt
    · exfalso; linarith [hanti (Set.mem_Ici.mpr (le_of_lt hw'_gt)) (Set.mem_Ici.mpr (le_of_lt hv_gt)) hlt]
    · exact heq
    · exfalso; linarith [hanti (Set.mem_Ici.mpr (le_of_lt hv_gt)) (Set.mem_Ici.mpr (le_of_lt hw'_gt)) hgt]
  calc w' = 1 / (1 / w') := (one_div_one_div w').symm
    _ = 1 / v := by rw [heq_v]

-- Section 4: `Option C` Compatibility Weld (`k = 3 ↔ 17-M3/23-M3`) & Degree-3 Jensen Gate Hook

/-- `Option C` compatibility: order-3 `orderKFussCatalan` agrees identically with `17-M3.fussCatalanCoeff`. -/
theorem orderKFussCatalan_three_eq_fussCatalanCoeff (n : ℕ) : orderKFussCatalan 3 n = fussCatalanCoeff n := rfl

/-- Degree-3 `orderKFussCatalan` / `17-M3` / `23-M3` Jensen hyperbolicity gate hook via Tschirnhaus depression. -/
theorem orderKFussCatalan_degree3_jensen_gate_hook {g₀ g₁ g₂ g₃ : ℝ} (hg₃ : g₃ ≠ 0) (hp_neg : g₁ * g₃ < g₂ ^ 2)
    (hdisc : 27 * ((g₀ * g₃ ^ 2 - 3 * g₁ * g₂ * g₃ + 2 * g₂ ^ 3) / g₃ ^ 3) ^ 2 + 4 * (3 * (g₁ * g₃ - g₂ ^ 2) / g₃ ^ 2) ^ 3 < 0) (N : ℕ) :
    let p := 3 * (g₁ * g₃ - g₂ ^ 2) / g₃ ^ 2; let q := (g₀ * g₃ ^ 2 - 3 * g₁ * g₂ * g₃ + 2 * g₂ ^ 3) / g₃ ^ 3
    let t := -q / p; let c := -1 / p; let X₁ := orderKFussCatalanSolver 3 t c; let Δ₂ := -4 * p - 3 * X₁ ^ 2
    let y_low := (-X₁ - Real.sqrt Δ₂) / 2 - g₂ / g₃; let Y₁ := X₁ - g₂ / g₃; let y_high := (-X₁ + Real.sqrt Δ₂) / 2 - g₂ / g₃
    let B := |orderKFussCatalanTerm 3 t c (N + 1)| / (1 - (27 / 4 : ℝ) * |c| * t ^ 2)
    27 * |c| * t ^ 2 < 4 ∧ y_low < Y₁ ∧ Y₁ < y_high ∧
      g₃ * y_low ^ 3 + 3 * g₂ * y_low ^ 2 + 3 * g₁ * y_low + g₀ = 0 ∧
      g₃ * Y₁ ^ 3 + 3 * g₂ * Y₁ ^ 2 + 3 * g₁ * Y₁ + g₀ = 0 ∧
      g₃ * y_high ^ 3 + 3 * g₂ * y_high ^ 2 + 3 * g₁ * y_high + g₀ = 0 ∧
      orderKFussCatalanPartial 3 t c N - B ≤ X₁ ∧ X₁ ≤ orderKFussCatalanPartial 3 t c N + B := by
  dsimp only
  set p : ℝ := 3 * (g₁ * g₃ - g₂ ^ 2) / g₃ ^ 2; set q : ℝ := (g₀ * g₃ ^ 2 - 3 * g₁ * g₂ * g₃ + 2 * g₂ ^ 3) / g₃ ^ 3
  have hp : p < 0 := div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hg₃)
  have hterm : ∀ t c : ℝ, orderKFussCatalanTerm 3 t c = fussCatalanTerm t c := fun t c => by
    funext n; unfold orderKFussCatalanTerm fussCatalanTerm; rw [orderKFussCatalan_three_eq_fussCatalanCoeff]
  have hsol : ∀ t c : ℝ, orderKFussCatalanSolver 3 t c = fussCatalanSolver t c := fun t c => by
    unfold orderKFussCatalanSolver fussCatalanSolver; rw [hterm]
  have hpart : ∀ t c : ℝ, orderKFussCatalanPartial 3 t c N = fussCatalanPartial t c N := fun t c => by
    unfold orderKFussCatalanPartial fussCatalanPartial; rw [hterm]
  obtain ⟨hρ, _⟩ := fussCatalan_depressed_cubic_root hp hdisc
  obtain ⟨_, hxlo, hxhi, hrl, hr1, hrh⟩ := fussCatalan_three_real_roots_strict_order hp hdisc
  obtain ⟨_, hcert_lo, hcert_hi⟩ := fussCatalan_partialSum_cert hρ N
  have hdep : ∀ X : ℝ, g₃ * (X - g₂ / g₃) ^ 3 + 3 * g₂ * (X - g₂ / g₃) ^ 2 + 3 * g₁ * (X - g₂ / g₃) + g₀ =
      g₃ * (X ^ 3 + p * X + q) := fun X => by dsimp only [p, q]; field_simp [hg₃]; ring
  rw [hsol, hterm, hpart]
  exact ⟨hρ, by linarith, by linarith, by rw [hdep, hrl, mul_zero], by rw [hdep, hr1, mul_zero], by rw [hdep, hrh, mul_zero], hcert_lo, hcert_hi⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.UniversalOrderKFussCatalanAndBringJerrardBridge
