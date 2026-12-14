module
public import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.RealFussCatalanCubicSummationSolverBridge
@[expose] public section
open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge (korial)

/-! # Pure-Real Fuss–Catalan Cubic Summation Solver & `Real.log` MUR Crossovers (`17-M3`) -/

-- Section 1: Exact Fuss–Catalan Combinatorics & Ratio Contraction
def fussCatalanCoeff (n : ℕ) : ℕ := Nat.choose (3 * n) n / (2 * n + 1)
private lemma fussCatalan_succ_mul_sub (n : ℕ) :
    (2 * n + 3) * (Nat.choose (3 * (n + 1)) (n + 1) - 2 * Nat.choose (3 * (n + 1)) n) = Nat.choose (3 * (n + 1)) (n + 1) := by
  have hch := Nat.choose_succ_right_eq (3 * (n + 1)) n
  rw [show 3 * (n + 1) - n = 2 * n + 3 from Nat.sub_eq_of_eq_add (by ring)] at hch
  rw [Nat.mul_sub_left_distrib, show (2 * n + 3) * (2 * Nat.choose (3 * (n + 1)) n) = (2 * n + 2) * Nat.choose (3 * (n + 1)) (n + 1) by
    calc (2 * n + 3) * (2 * Nat.choose (3 * (n + 1)) n) = 2 * (Nat.choose (3 * (n + 1)) n * (2 * n + 3)) := by ring
      _ = 2 * (Nat.choose (3 * (n + 1)) (n + 1) * (n + 1)) := by rw [← hch]
      _ = (2 * n + 2) * Nat.choose (3 * (n + 1)) (n + 1) := by ring]
  exact Nat.sub_eq_of_eq_add (by ring)
theorem fussCatalan_dvd (n : ℕ) : (2 * n + 1) ∣ Nat.choose (3 * n) n := by
  cases n with
  | zero => exact dvd_refl 1
  | succ k => exact ⟨_, by simpa only [show 2 * (k + 1) + 1 = 2 * k + 3 by ring] using (fussCatalan_succ_mul_sub k).symm⟩
theorem fussCatalanCoeff_mul (n : ℕ) : (2 * n + 1) * fussCatalanCoeff n = Nat.choose (3 * n) n := Nat.mul_div_cancel' (fussCatalan_dvd n)
theorem fussCatalanCoeff_succ_eq_sub (n : ℕ) :
    fussCatalanCoeff (n + 1) = Nat.choose (3 * (n + 1)) (n + 1) - 2 * Nat.choose (3 * (n + 1)) n := by
  have h1 := fussCatalanCoeff_mul (n + 1); rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (h1.trans (fussCatalan_succ_mul_sub n).symm)
theorem fussCatalanCoeff_small_values :
    fussCatalanCoeff 0 = 1 ∧ fussCatalanCoeff 1 = 1 ∧ fussCatalanCoeff 2 = 3 ∧
    fussCatalanCoeff 3 = 12 ∧ (fussCatalanCoeff 3 : ℝ) / 59049 = 4 / 19683 := by
  have h3 : fussCatalanCoeff 3 = 12 := rfl; exact ⟨rfl, rfl, rfl, h3, by rw [h3]; norm_num⟩
private lemma fussCatalanCoeff_mul_factorials (n : ℕ) :
    fussCatalanCoeff n * Nat.factorial n * Nat.factorial (2 * n + 1) = Nat.factorial (3 * n) := by
  have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by linarith)
  rw [show 3 * n - n = 2 * n from Nat.sub_eq_of_eq_add (by ring), ← fussCatalanCoeff_mul n] at hch
  rw [Nat.factorial_succ]; linarith [hch, show fussCatalanCoeff n * Nat.factorial n * ((2 * n + 1) * Nat.factorial (2 * n)) =
    (2 * n + 1) * fussCatalanCoeff n * Nat.factorial n * Nat.factorial (2 * n) by ring]
private lemma fussCatalanCoeff_pos (n : ℕ) : 0 < fussCatalanCoeff n := by
  by_contra h; have hf := fussCatalanCoeff_mul_factorials n
  rw [Nat.eq_zero_of_not_pos h, zero_mul, zero_mul] at hf; exact Nat.ne_of_lt (Nat.factorial_pos _) hf
theorem fussCatalanCoeff_succ_ratio_identity (n : ℕ) :
    (fussCatalanCoeff (n + 1) : ℝ) * (2 * n + 2) * (2 * n + 3) = (fussCatalanCoeff n : ℝ) * 3 * (3 * n + 1) * (3 * n + 2) := by
  have hnat : fussCatalanCoeff (n + 1) * (2 * n + 2) * (2 * n + 3) = fussCatalanCoeff n * 3 * (3 * n + 1) * (3 * n + 2) := by
    let M := (n + 1) * Nat.factorial n * Nat.factorial (2 * n + 1)
    have hM : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.factorial_pos n)) (Nat.factorial_pos _)
    have h1 := fussCatalanCoeff_mul_factorials (n + 1)
    rw [Nat.factorial_succ n, show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring, Nat.factorial_succ,
      show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ] at h1
    have h2 : Nat.factorial (3 * (n + 1)) = (3 * n + 3) * (3 * n + 2) * (3 * n + 1) * Nat.factorial (3 * n) := by
      rw [show 3 * (n + 1) = (3 * n + 2) + 1 by ring, Nat.factorial_succ, show 3 * n + 2 = (3 * n + 1) + 1 by ring,
        Nat.factorial_succ, show 3 * n + 1 = (3 * n) + 1 by ring, Nat.factorial_succ]; ring
    rw [← fussCatalanCoeff_mul_factorials n] at h2
    exact Nat.eq_of_mul_eq_mul_right hM (by
      calc fussCatalanCoeff (n + 1) * (2 * n + 2) * (2 * n + 3) * M
          = fussCatalanCoeff (n + 1) * ((n + 1) * Nat.factorial n) * ((2 * n + 2 + 1) * ((2 * n + 1 + 1) * Nat.factorial (2 * n + 1))) := by dsimp only [M]; ring
        _ = Nat.factorial (3 * (n + 1)) := h1
        _ = fussCatalanCoeff n * 3 * (3 * n + 1) * (3 * n + 2) * M := by rw [h2]; dsimp only [M]; ring)
  exact_mod_cast hnat
theorem fussCatalanCoeff_succ_lt_mul (n : ℕ) : (fussCatalanCoeff (n + 1) : ℝ) < (27 / 4 : ℝ) * (fussCatalanCoeff n : ℝ) := by
  have hpos : (0 : ℝ) < (fussCatalanCoeff n : ℝ) := Nat.cast_pos.mpr (fussCatalanCoeff_pos n)
  have hden : (0 : ℝ) < (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3) := by positivity
  have hdiff : ((27 / 4 : ℝ) * (fussCatalanCoeff n : ℝ) - (fussCatalanCoeff (n + 1) : ℝ)) * ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)) =
      (fussCatalanCoeff n : ℝ) * ((81 / 2 : ℝ) * (n : ℝ) + (69 / 2 : ℝ)) := by linear_combination -(fussCatalanCoeff_succ_ratio_identity n)
  nlinarith [mul_pos hpos (show (0 : ℝ) < (81 / 2 : ℝ) * (n : ℝ) + (69 / 2 : ℝ) by positivity)]
theorem fussCatalanCoeff_le_pow (n : ℕ) : (fussCatalanCoeff n : ℝ) ≤ (27 / 4 : ℝ) ^ n := by
  induction n with
  | zero => rw [fussCatalanCoeff_small_values.1]; norm_num
  | succ k ih => exact (le_of_lt (fussCatalanCoeff_succ_lt_mul k)).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans (by rw [pow_succ']))

-- Section 2: Pure-Real Summability & Geometric Tail Bound
noncomputable def fussCatalanTerm (t c : ℝ) (n : ℕ) : ℝ := (fussCatalanCoeff n : ℝ) * c ^ n * t ^ (2 * n + 1)
noncomputable def fussCatalanSolver (t c : ℝ) : ℝ := ∑' n : ℕ, fussCatalanTerm t c n
noncomputable def fussCatalanPartial (t c : ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), fussCatalanTerm t c n

theorem norm_fussCatalanTerm_succ_le (t c : ℝ) (n : ℕ) :
    |fussCatalanTerm t c (n + 1)| ≤ ((27 / 4 : ℝ) * |c| * t ^ 2) * |fussCatalanTerm t c n| := by
  unfold fussCatalanTerm
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_pow, abs_pow, abs_pow, abs_pow,
    pow_succ', show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add, sq_abs]
  have hm := mul_le_mul_of_nonneg_right (le_of_lt (fussCatalanCoeff_succ_lt_mul n))
    (show 0 ≤ |c| * t ^ 2 * |c| ^ n * |t| ^ (2 * n + 1) by positivity)
  linarith [hm, show (fussCatalanCoeff (n + 1) : ℝ) * (|c| * |c| ^ n) * (|t| ^ (2 * n + 1) * t ^ 2) =
    (fussCatalanCoeff (n + 1) : ℝ) * (|c| * t ^ 2 * |c| ^ n * |t| ^ (2 * n + 1)) by ring,
    show (27 / 4 : ℝ) * (fussCatalanCoeff n : ℝ) * (|c| * t ^ 2 * |c| ^ n * |t| ^ (2 * n + 1)) =
    (27 / 4 : ℝ) * |c| * t ^ 2 * ((fussCatalanCoeff n : ℝ) * |c| ^ n * |t| ^ (2 * n + 1)) by ring]

private lemma abs_fussCatalanTerm_add_le (t c : ℝ) (m k : ℕ) :
    |fussCatalanTerm t c (k + m)| ≤ |fussCatalanTerm t c m| * ((27 / 4 : ℝ) * |c| * t ^ 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [show k + 1 + m = (k + m) + 1 by ring]; exact (norm_fussCatalanTerm_succ_le t c (k + m)).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans (by rw [pow_succ']; ring_nf; rfl))
theorem summable_norm_fussCatalanTerm {t c : ℝ} (hρ : 27 * |c| * t ^ 2 < 4) : Summable (fun n : ℕ => ‖fussCatalanTerm t c n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs, add_zero] using abs_fussCatalanTerm_add_le t c 0 n)
    ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left |fussCatalanTerm t c 0|)
theorem summable_fussCatalanTerm {t c : ℝ} (hρ : 27 * |c| * t ^ 2 < 4) : Summable (fussCatalanTerm t c) := (summable_norm_fussCatalanTerm hρ).of_norm
theorem fussCatalan_tail_bound {t c : ℝ} (hρ : 27 * |c| * t ^ 2 < 4) (N : ℕ) :
    |fussCatalanSolver t c - fussCatalanPartial t c N| ≤ |fussCatalanTerm t c (N + 1)| / (1 - (27 / 4 : ℝ) * |c| * t ^ 2) := by
  have hρ0 : 0 ≤ (27 / 4 : ℝ) * |c| * t ^ 2 := by positivity
  have hρ1 : (27 / 4 : ℝ) * |c| * t ^ 2 < 1 := by linarith
  have htail : fussCatalanSolver t c - fussCatalanPartial t c N = ∑' k : ℕ, fussCatalanTerm t c (k + (N + 1)) := by
    have hs := (summable_fussCatalanTerm hρ).sum_add_tsum_nat_add (N + 1); unfold fussCatalanSolver fussCatalanPartial; linarith [hs]
  have hsn := (summable_nat_add_iff (N + 1)).mpr (summable_norm_fussCatalanTerm hρ); rw [htail, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum (fun k => by simpa only [Real.norm_eq_abs] using abs_fussCatalanTerm_add_le t c (N + 1) k)
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, ← div_eq_mul_inv]))

-- Section 3: Exact Cubic Root Identity `X₁ = t + c * X₁³` & Three-Real-Root Recovery
private noncomputable def fcSeries (w : ℝ) : ℝ := ∑' n : ℕ, (fussCatalanCoeff n : ℝ) * w ^ n
private noncomputable def fcSeriesD1 (w : ℝ) : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (fussCatalanCoeff (n + 1) : ℝ) * w ^ n
private noncomputable def fcSeriesD2 (w : ℝ) : ℝ := ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (fussCatalanCoeff (n + 2) : ℝ) * w ^ n

private lemma summable_of_abs_le {f g : ℕ → ℝ} (hg : Summable g) (h : ∀ n, |f n| ≤ g n) : Summable f := by
  have hn : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact h n) hg; exact hn.of_norm
private lemma summable_fc_term {w : ℝ} (hw : 27 * |w| < 4) (m k : ℕ) (c : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ ((n + 3 : ℕ) : ℝ) ^ k) : Summable (fun n : ℕ => c n * (fussCatalanCoeff (n + m) : ℝ) * w ^ n) := by
  let q : ℝ := ((27 / 4 : ℝ) * |w| + 1) / 2; have h27 : (0 : ℝ) ≤ 27 / 4 := by norm_num
  have hq0 : 0 < q := by dsimp only [q]; linarith [abs_nonneg w]
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hbase : Summable (fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ k * q ^ n) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_of_nonneg (le_of_lt hq0)]; exact hq1)
    have h2 : Summable (fun n : ℕ => ((n + 3 : ℕ) : ℝ) ^ k * q ^ (n + 3)) := (summable_nat_add_iff 3).mpr h1
    exact (h2.mul_right (q ^ 3)⁻¹).congr fun n => by rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 (ne_of_gt hq0)), mul_one]
  refine summable_of_abs_le (hbase.mul_left ((27 / 4 : ℝ) ^ m)) fun n => ?_
  have hfc : (fussCatalanCoeff (n + m) : ℝ) * |w| ^ n ≤ (27 / 4 : ℝ) ^ m * q ^ n := by
    calc (fussCatalanCoeff (n + m) : ℝ) * |w| ^ n ≤ (27 / 4 : ℝ) ^ (n + m) * |w| ^ n := mul_le_mul_of_nonneg_right (fussCatalanCoeff_le_pow (n + m)) (pow_nonneg (abs_nonneg w) n)
      _ = (27 / 4 : ℝ) ^ m * ((27 / 4 : ℝ) * |w|) ^ n := by rw [pow_add, mul_pow]; ring
      _ ≤ (27 / 4 : ℝ) ^ m * q ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h27 (abs_nonneg w)) (by dsimp only [q]; linarith) n) (pow_nonneg h27 m)
  have hmul := mul_le_mul (hc n).2 hfc (mul_nonneg (Nat.cast_nonneg (α := ℝ) (fussCatalanCoeff (n + m))) (pow_nonneg (abs_nonneg w) n)) (pow_nonneg (Nat.cast_nonneg (α := ℝ) (n + 3)) k)
  rw [abs_mul, abs_mul, abs_of_nonneg (hc n).1, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (fussCatalanCoeff (n + m))), abs_pow, mul_assoc]; exact hmul.trans_eq (by ring)

private lemma abs_pow_sub_linear_le {w h r : ℝ} (hw : |w| ≤ r) (hwh : |w + h| ≤ r) (n : ℕ) :
    |(w + h) ^ (n + 2) - w ^ (n + 2) - ((n + 2 : ℕ) : ℝ) * w ^ (n + 1) * h| ≤ (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * r ^ n * h ^ 2 := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg w) hw
  induction n with
  | zero => rw [show (w + h) ^ 2 - w ^ 2 - ((2 : ℕ) : ℝ) * w ^ 1 * h = h ^ 2 by push_cast; ring, abs_of_nonneg (sq_nonneg h)]; push_cast; nlinarith [sq_nonneg h]
  | succ k ih =>
      rw [show (w + h) ^ (k + 3) - w ^ (k + 3) - ((k + 3 : ℕ) : ℝ) * w ^ (k + 2) * h =
        (w + h) * ((w + h) ^ (k + 2) - w ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * w ^ (k + 1) * h) + ((k + 2 : ℕ) : ℝ) * w ^ (k + 1) * h ^ 2 by push_cast; ring]
      have h1 : |(w + h) * ((w + h) ^ (k + 2) - w ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * w ^ (k + 1) * h)| ≤
          r * ((((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * r ^ k * h ^ 2) := by rw [abs_mul]; exact mul_le_mul hwh ih (abs_nonneg _) hr0
      have h2 : |((k + 2 : ℕ) : ℝ) * w ^ (k + 1) * h ^ 2| ≤ ((k + 2 : ℕ) : ℝ) * r ^ (k + 1) * h ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 2)), abs_pow, abs_of_nonneg (sq_nonneg h)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) hw (k + 1)) (Nat.cast_nonneg (α := ℝ) (k + 2))) (sq_nonneg h)
      have htr := (abs_add_le _ _).trans (add_le_add h1 h2)
      have hst := mul_le_mul_of_nonneg_right (show ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) + ((k + 2 : ℕ) : ℝ) ≤
        ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) by push_cast; nlinarith) (mul_nonneg (pow_nonneg hr0 (k + 1)) (sq_nonneg h))
      linarith [show r * ((((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * r ^ k * h ^ 2) + ((k + 2 : ℕ) : ℝ) * r ^ (k + 1) * h ^ 2 =
        (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) + ((k + 2 : ℕ) : ℝ)) * (r ^ (k + 1) * h ^ 2) by rw [pow_succ']; ring]

private lemma powerSeries_rem_eq (a : ℕ → ℝ) (w x : ℝ) (hsx : Summable (fun n : ℕ => a n * x ^ n))
    (hsw : Summable (fun n : ℕ => a n * w ^ n)) (hsw1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * a (n + 1) * w ^ n)) :
    (∑' n : ℕ, a n * x ^ n) - (∑' n : ℕ, a n * w ^ n) - (x - w) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a (n + 1) * w ^ n) =
      ∑' n : ℕ, a (n + 2) * ((w + (x - w)) ^ (n + 2) - w ^ (n + 2) - ((n + 2 : ℕ) : ℝ) * w ^ (n + 1) * (x - w)) := by
  have hsx2 := (summable_nat_add_iff 2).mpr hsx; have hsw2 := (summable_nat_add_iff 2).mpr hsw
  have hcomb : (∑' n : ℕ, a (n + 2) * x ^ (n + 2)) - (∑' n : ℕ, a (n + 2) * w ^ (n + 2)) -
      (x - w) * (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * a (n + 2) * w ^ (n + 1)) =
      ∑' n : ℕ, a (n + 2) * ((w + (x - w)) ^ (n + 2) - w ^ (n + 2) - ((n + 2 : ℕ) : ℝ) * w ^ (n + 1) * (x - w)) := by
    rw [← tsum_mul_left, ← hsx2.tsum_sub hsw2, ← (hsx2.sub hsw2).tsum_sub (((summable_nat_add_iff 1).mpr hsw1).mul_left (x - w))]
    exact tsum_congr fun n => by rw [add_sub_cancel]; ring
  rw [← hsx.sum_add_tsum_nat_add 2, ← hsw.sum_add_tsum_nat_add 2, ← hsw1.sum_add_tsum_nat_add 1,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
  linarith [hcomb, show (a 0 * x ^ 0 + a 1 * x ^ 1) - (a 0 * w ^ 0 + a 1 * w ^ 1) - (x - w) * (((0 + 1 : ℕ) : ℝ) * a (0 + 1) * w ^ 0) = 0 by push_cast; ring]

private lemma hasDerivAt_powerSeries (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {w r : ℝ} (hwr : |w| < r)
    (hs0 : Summable (fun n : ℕ => a n * r ^ n)) (hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * a (n + 1) * r ^ n))
    (hs2 : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * a (n + 2) * r ^ n)) :
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, a n * x ^ n) (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a (n + 1) * w ^ n) w := by
  have hsx : ∀ x : ℝ, |x| ≤ r → Summable (fun n : ℕ => a n * x ^ n) := fun x hx => summable_of_abs_le hs0 fun n => by
    rw [abs_mul, abs_of_nonneg (ha n), abs_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (ha n)
  have hsw1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * a (n + 1) * w ^ n) := summable_of_abs_le hs1 fun n => by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)), abs_of_nonneg (ha (n + 1)), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) (le_of_lt hwr) n) (mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) (ha (n + 1)))
  rw [hasDerivAt_iff_tendsto]; let C : ℝ := ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * a (n + 2) * r ^ n
  have hClim : Filter.Tendsto (fun x : ℝ => C * ‖x - w‖) (nhds w) (nhds 0) := by
    have hc : Continuous (fun x : ℝ => C * ‖x - w‖) := continuous_const.mul (continuous_id.sub continuous_const).norm
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto w
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ hClim
  refine Metric.eventually_nhds_iff.mpr ⟨r - |w|, by linarith, fun x hx => ?_⟩
  have hxr : |x| ≤ r := by have htr := abs_add_le w (x - w); rw [add_sub_cancel] at htr; linarith [show |x - w| < r - |w| by simpa only [Real.dist_eq] using hx]
  have htle : ∀ n : ℕ, ‖a (n + 2) * ((w + (x - w)) ^ (n + 2) - w ^ (n + 2) - ((n + 2 : ℕ) : ℝ) * w ^ (n + 1) * (x - w))‖ ≤
      ((((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * a (n + 2) * r ^ n) * (x - w) ^ 2 := fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha (n + 2))]
    linarith [mul_le_mul_of_nonneg_left (abs_pow_sub_linear_le (le_of_lt hwr) (by rwa [add_sub_cancel]) n) (ha (n + 2))]
  have hns := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htle (hs2.mul_right ((x - w) ^ 2))
  have hb : ‖(∑' n : ℕ, a n * x ^ n) - (∑' n : ℕ, a n * w ^ n) - (x - w) • (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a (n + 1) * w ^ n)‖ ≤ C * (x - w) ^ 2 := by
    rw [smul_eq_mul, powerSeries_rem_eq a w x (hsx x hxr) (hsx w (le_of_lt hwr)) hsw1]
    exact (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum htle (hs2.mul_right ((x - w) ^ 2))).trans (by rw [tsum_mul_right]))
  by_cases hh : x - w = 0
  · simp [hh]
  · have hp : 0 < ‖x - w‖ := norm_pos_iff.mpr hh
    refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (le_of_lt hp))).trans_eq ?_
    rw [← sq_abs, ← Real.norm_eq_abs, sq, mul_comm C, mul_assoc, ← mul_assoc ‖x - w‖⁻¹, inv_mul_cancel₀ (ne_of_gt hp), one_mul, mul_comm]

private lemma hasDerivAt_fcSeries_and_D1 {w : ℝ} (hw : |w| < 4 / 27) :
    HasDerivAt fcSeries (fcSeriesD1 w) w ∧ HasDerivAt fcSeriesD1 (fcSeriesD2 w) w := by
  let r : ℝ := (|w| + 4 / 27) / 2; have hwr : |w| < r := by dsimp only [r]; linarith
  have hr : 27 * |r| < 4 := by rw [abs_of_nonneg (le_trans (abs_nonneg w) (le_of_lt hwr))]; dsimp only [r]; linarith
  have hs0 : Summable (fun n : ℕ => (fussCatalanCoeff n : ℝ) * r ^ n) :=
    (summable_fc_term hr 0 0 (fun _ => 1) fun _ => by norm_num).congr fun n => by rw [one_mul, add_zero]
  have hs1 := summable_fc_term hr 1 1 (fun n => ((n + 1 : ℕ) : ℝ)) fun n => ⟨Nat.cast_nonneg (α := ℝ) (n + 1), by push_cast; linarith⟩
  have hs2 := summable_fc_term hr 2 2 (fun n => ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) fun n =>
    ⟨mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 2)) (Nat.cast_nonneg (α := ℝ) (n + 1)), by push_cast; nlinarith⟩
  have hs3 : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * (((n + 2 + 1 : ℕ) : ℝ) * (fussCatalanCoeff (n + 2 + 1) : ℝ)) * r ^ n) :=
    (summable_fc_term hr 3 3 (fun n => (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * ((n + 3 : ℕ) : ℝ)) fun n =>
      ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 2)) (Nat.cast_nonneg (α := ℝ) (n + 1))) (Nat.cast_nonneg (α := ℝ) (n + 3)),
        by push_cast; nlinarith⟩).congr fun n => by ring
  refine ⟨hasDerivAt_powerSeries (fun n => (fussCatalanCoeff n : ℝ)) (fun n => Nat.cast_nonneg (α := ℝ) (fussCatalanCoeff n)) hwr hs0 hs1 hs2, ?_⟩
  have hd := hasDerivAt_powerSeries (fun n => ((n + 1 : ℕ) : ℝ) * (fussCatalanCoeff (n + 1) : ℝ))
    (fun n => mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) (Nat.cast_nonneg (α := ℝ) (fussCatalanCoeff (n + 1)))) hwr hs1
    (hs2.congr fun n => by push_cast; ring) hs3
  unfold fcSeriesD1 fcSeriesD2; exact hd.congr_deriv (tsum_congr fun n => by push_cast; ring)

private lemma fcSeries_ode {w : ℝ} (hw : |w| < 4 / 27) :
    w * (4 - 27 * w) * fcSeriesD2 w + (6 - 54 * w) * fcSeriesD1 w - 6 * fcSeries w = 0 := by
  have hw27 : 27 * |w| < 4 := by linarith
  have hS0 := (summable_fc_term hw27 0 0 (fun _ => 1) fun _ => by norm_num).congr fun n => by rw [one_mul, add_zero]
  have hS1 := summable_fc_term hw27 1 1 (fun n => ((n + 1 : ℕ) : ℝ)) fun n => ⟨Nat.cast_nonneg (α := ℝ) (n + 1), by push_cast; linarith⟩
  have hA1 := summable_fc_term hw27 1 2 (fun n => (n : ℝ) * ((n + 1 : ℕ) : ℝ)) fun n =>
    ⟨mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) (n + 1)), by push_cast; nlinarith⟩
  have hB2 := (summable_fc_term hw27 0 2 (fun n => (n : ℝ) * ((n : ℝ) - 1)) fun n => by
    rcases n with _ | k
    · norm_num
    · exact ⟨mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) (by push_cast; linarith), by push_cast; nlinarith⟩).congr fun n => by rw [add_zero]
  have hB1 := (summable_fc_term hw27 0 1 (fun n => (n : ℝ)) fun n => ⟨Nat.cast_nonneg (α := ℝ) n, by push_cast; linarith⟩).congr fun n => by rw [add_zero]
  have hwD2 : w * fcSeriesD2 w = ∑' n : ℕ, ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) * (fussCatalanCoeff (n + 1) : ℝ) * w ^ n := by
    have h := hA1.sum_add_tsum_nat_add 1; rw [Finset.sum_range_one] at h; unfold fcSeriesD2
    rw [← tsum_mul_left, ← h, show (((0 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ)) * (fussCatalanCoeff 1 : ℝ) * w ^ 0 = 0 by simp, zero_add]
    exact tsum_congr fun n => by rw [pow_succ']; push_cast; ring
  have hw2D2 : w ^ 2 * fcSeriesD2 w = ∑' n : ℕ, ((n : ℝ) * ((n : ℝ) - 1)) * (fussCatalanCoeff n : ℝ) * w ^ n := by
    have h := hB2.sum_add_tsum_nat_add 2; rw [Finset.sum_range_succ, Finset.sum_range_one] at h; unfold fcSeriesD2
    rw [← tsum_mul_left, ← h, show (((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1)) * (fussCatalanCoeff 0 : ℝ) * w ^ 0 +
      (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1)) * (fussCatalanCoeff 1 : ℝ) * w ^ 1 = 0 by push_cast; ring, zero_add]
    exact tsum_congr fun n => by rw [pow_add]; push_cast; ring
  have hwD1 : w * fcSeriesD1 w = ∑' n : ℕ, (n : ℝ) * (fussCatalanCoeff n : ℝ) * w ^ n := by
    have h := hB1.sum_add_tsum_nat_add 1; rw [Finset.sum_range_one] at h; unfold fcSeriesD1
    rw [← tsum_mul_left, ← h, show ((0 : ℕ) : ℝ) * (fussCatalanCoeff 0 : ℝ) * w ^ 0 = 0 by simp, zero_add]
    exact tsum_congr fun n => by rw [pow_succ']; push_cast; ring
  have heq : 4 * (w * fcSeriesD2 w) + 6 * fcSeriesD1 w = 27 * (w ^ 2 * fcSeriesD2 w) + 54 * (w * fcSeriesD1 w) + 6 * fcSeries w := by
    rw [hwD2, hw2D2, hwD1]; unfold fcSeriesD1 fcSeries
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (hA1.mul_left 4).tsum_add (hS1.mul_left 6), ← (hB2.mul_left 27).tsum_add (hB1.mul_left 54),
      ← ((hB2.mul_left 27).add (hB1.mul_left 54)).tsum_add (hS0.mul_left 6)]
    exact tsum_congr fun n => by push_cast; linear_combination (fussCatalanCoeff_succ_ratio_identity n) * w ^ n
  linear_combination heq

private lemma hasDerivAt_comp_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) : HasDerivAt (fun t => f (g t)) (f' * g') x := by
  have h : HasDerivAt (f ∘ g) (f' * g') x := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, one_mul, mul_one, mul_comm] using (HasFDerivAt.comp x hf.hasFDerivAt hg.hasFDerivAt).hasDerivAt
  exact h

private lemma fcSeries_cubic_eq {z : ℝ} (hz : |z| < 4 / 27) : fcSeries z = 1 + z * (fcSeries z) ^ 3 := by
  let p : ℝ → ℝ := fun u => u * (1 - u) ^ 2
  have hp_cont : ContinuousOn p (Set.Icc (-1 / 3 : ℝ) (1 / 3)) := (continuous_id.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
  have hp_mono : ∀ {u v : ℝ}, u ≤ v → v ≤ 1 / 3 → p u ≤ p v := fun {u v} huv hv => by
    have hfac : p v - p u = (v - u) * ((1 / 3 - u) + (1 / 3 - v) + (1 / 3 - u) ^ 2 + (1 / 3 - u) * (1 / 3 - v) + (1 / 3 - v) ^ 2) := by
      dsimp only [p]; ring
    nlinarith [mul_nonneg (show 0 ≤ 1 / 3 - u by linarith) (show 0 ≤ 1 / 3 - v by linarith)]
  have hz_mem : z ∈ Set.Icc (p (-1 / 3)) (p (1 / 3)) := by obtain ⟨hzl, hzr⟩ := abs_lt.mp hz; dsimp only [p]; constructor <;> linarith
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3) hp_cont hz_mem
  have hu₀_lt : u₀ < 1 / 3 := by
    by_contra h; have heq : u₀ = 1 / 3 := le_antisymm hu₀_mem.2 (not_lt.mp h)
    rw [heq] at hu₀_eq; dsimp only [p] at hu₀_eq; linarith [(abs_lt.mp hz).2]
  let a : ℝ := min 0 u₀; let b : ℝ := max 0 u₀
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_left 0 u₀, le_max_left 0 u₀⟩
  have hu₀_ab : u₀ ∈ Set.Icc a b := ⟨min_le_right 0 u₀, le_max_right 0 u₀⟩
  have hp_bound : ∀ u ∈ Set.Icc a b, |p u| < 4 / 27 ∧ u < 1 / 3 := fun u hu => by
    have hub : b < 1 / 3 := max_lt (by norm_num) hu₀_lt; have hu_lt : u < 1 / 3 := lt_of_le_of_lt hu.2 hub
    have hpa : -(4 / 27 : ℝ) < p a := by dsimp only [a]; rcases min_choice 0 u₀ with h | h <;> rw [h]; · dsimp only [p]; norm_num
                                         · rw [hu₀_eq]; exact (abs_lt.mp hz).1
    have hpb : p b < 4 / 27 := by dsimp only [b]; rcases max_choice 0 u₀ with h | h <;> rw [h]; · dsimp only [p]; norm_num
                                  · rw [hu₀_eq]; exact (abs_lt.mp hz).2
    exact ⟨abs_lt.mpr ⟨by linarith [hp_mono hu.1 (le_of_lt hu_lt)], by linarith [hp_mono hu.2 (le_of_lt hub)]⟩, hu_lt⟩
  have hsq_d : ∀ {g : ℝ → ℝ} {g' u : ℝ}, HasDerivAt g g' u → HasDerivAt (fun x => g x ^ 2) (2 * g u * g') u :=
    fun {g g' u} hg => by convert hg.fun_mul hg using 1; · funext x; ring
                          · ring
  have h1x : ∀ u : ℝ, HasDerivAt (fun x : ℝ => 1 - x) (-1) u := fun u => by simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
  have hp_deriv : ∀ u : ℝ, HasDerivAt p ((1 - u) * (1 - 3 * u)) u := fun u => by convert (hasDerivAt_id' u).fun_mul (hsq_d (h1x u)) using 1; ring
  let f : ℝ → ℝ := fun u => (1 - u) * fcSeries (p u)
  let f1 : ℝ → ℝ := fun u => -fcSeries (p u) + (1 - u) ^ 2 * (1 - 3 * u) * fcSeriesD1 (p u)
  let f2 : ℝ → ℝ := fun u => -6 * (1 - u) * (1 - 2 * u) * fcSeriesD1 (p u) + (1 - u) ^ 3 * (1 - 3 * u) ^ 2 * fcSeriesD2 (p u)
  let E : ℝ → ℝ := fun u => u ^ 3 * (4 - 3 * u) * (f1 u) ^ 2
  have hf_d : ∀ u ∈ Set.Icc a b, HasDerivAt f (f1 u) u := fun u hu => by
    convert (h1x u).fun_mul (hasDerivAt_comp_real (hasDerivAt_fcSeries_and_D1 (hp_bound u hu).1).1 (hp_deriv u)) using 1; dsimp only [f1]; ring
  have hf1_d : ∀ u ∈ Set.Icc a b, HasDerivAt f1 (f2 u) u := fun u hu => by
    have hd := hasDerivAt_fcSeries_and_D1 (hp_bound u hu).1
    have h3x : HasDerivAt (fun x : ℝ => 1 - 3 * x) (-3) u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).const_mul 3)
    convert (hasDerivAt_comp_real hd.1 (hp_deriv u)).fun_neg.fun_add (((hsq_d (h1x u)).fun_mul h3x).fun_mul (hasDerivAt_comp_real hd.2 (hp_deriv u))) using 1; dsimp only [f2]; ring
  have hE_d : ∀ u ∈ Set.Icc a b, HasDerivAt E 0 u := fun u hu => by
    have hx3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by convert (hasDerivAt_id' u).fun_mul (hsq_d (hasDerivAt_id' u)) using 1; · funext x; ring
                                                                   · ring
    have h43 : HasDerivAt (fun x : ℝ => 4 - 3 * x) (-3) u := by simpa using (hasDerivAt_const u (4 : ℝ)).fun_sub ((hasDerivAt_id' u).const_mul 3)
    convert (hx3.fun_mul h43).fun_mul (hsq_d (hf1_d u hu)) using 1
    rw [show (3 * u ^ 2 * (4 - 3 * u) + u ^ 3 * -3) * f1 u ^ 2 + u ^ 3 * (4 - 3 * u) * (2 * f1 u * f2 u) =
        2 * u ^ 2 * f1 u * (1 - u) * (p u * (4 - 27 * p u) * fcSeriesD2 (p u) + (6 - 54 * p u) * fcSeriesD1 (p u) -
          6 * fcSeries (p u)) by dsimp only [f1, f2, p]; ring, fcSeries_ode (hp_bound u hu).1, mul_zero]
  have hS0 : fcSeries 0 = 1 := by unfold fcSeries; rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero]), fussCatalanCoeff_small_values.1]; norm_num
  have hS10 : fcSeriesD1 0 = 1 := by unfold fcSeriesD1; rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero]), fussCatalanCoeff_small_values.2.1]; norm_num
  have hE_const := constant_of_has_deriv_right_zero (fun u hu => (hE_d u hu).continuousAt.continuousWithinAt) (fun u hu => (hE_d u ⟨hu.1, le_of_lt hu.2⟩).hasDerivWithinAt)
  have hf_zero : ∀ u ∈ Set.Icc a b, HasDerivAt f 0 u := fun u hu => by
    have hf1z : f1 u = 0 := by
      by_cases hzu : u = 0
      · rw [hzu]; dsimp only [f1, p]; rw [show (0 : ℝ) * (1 - 0) ^ 2 = 0 by ring, hS0, hS10]; ring
      · have hEu : E u = 0 := by linarith [hE_const u hu, hE_const 0 h0_mem, show E 0 = 0 by dsimp only [E]; ring]
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hEu).resolve_left (mul_ne_zero (pow_ne_zero 3 hzu) (ne_of_gt (by linarith [(hp_bound u hu).2]))))
    rw [← hf1z]; exact hf_d u hu
  have hf_const := constant_of_has_deriv_right_zero (fun u hu => (hf_zero u hu).continuousAt.continuousWithinAt) (fun u hu => (hf_zero u ⟨hu.1, le_of_lt hu.2⟩).hasDerivWithinAt)
  let y := fcSeries z
  have hy : (1 - u₀) * y = 1 := by
    have hf0 : f 0 = 1 := by dsimp only [f, p]; rw [show (0 : ℝ) * (1 - 0) ^ 2 = 0 by ring, hS0]; ring
    have hfu : f u₀ = (1 - u₀) * y := by dsimp only [f, y]; rw [hu₀_eq]
    linarith [hf_const u₀ hu₀_ab, hf_const 0 h0_mem]
  have hcub : (1 - u₀) ^ 3 * (y - (1 + z * y ^ 3)) = 0 := by
    rw [← hu₀_eq]; dsimp only [p]
    linear_combination ((1 - u₀) ^ 2 - u₀ * (1 - u₀) ^ 2 * (((1 - u₀) * y) ^ 2 + (1 - u₀) * y + 1)) * hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcub).resolve_left (pow_ne_zero 3 (by linarith)))
theorem fussCatalanSolver_root_eq {t c : ℝ} (hρ : 27 * |c| * t ^ 2 < 4) : fussCatalanSolver t c = t + c * (fussCatalanSolver t c) ^ 3 := by
  have hsol : fussCatalanSolver t c = t * fcSeries (c * t ^ 2) := by
    unfold fussCatalanSolver fussCatalanTerm fcSeries; rw [← tsum_mul_left]; exact tsum_congr fun n => by rw [mul_pow, ← pow_mul, pow_succ']; ring
  have hcub := fcSeries_cubic_eq (by rw [abs_mul, abs_of_nonneg (sq_nonneg t)]; linarith : |c * t ^ 2| < 4 / 27)
  rw [hsol]; linear_combination t * hcub
theorem fussCatalan_depressed_cubic_root {p q : ℝ} (hp : p < 0) (hdisc : 27 * q ^ 2 + 4 * p ^ 3 < 0) :
    let t := -q / p; let c := -1 / p; let X₁ := fussCatalanSolver t c; 27 * |c| * t ^ 2 < 4 ∧ X₁ ^ 3 + p * X₁ + q = 0 := by
  dsimp only; have hp_ne : p ≠ 0 := ne_of_lt hp
  have hρ : 27 * |-1 / p| * (-q / p) ^ 2 < 4 := by
    rw [abs_of_pos (div_pos_of_neg_of_neg (by norm_num) hp), show 27 * (-1 / p) * (-q / p) ^ 2 = -(27 * q ^ 2) / p ^ 3 by field_simp [hp_ne],
      div_lt_iff_of_neg (by nlinarith [sq_pos_of_neg hp] : p ^ 3 < 0)]; linarith
  refine ⟨hρ, ?_⟩
  have hmul := congrArg (p * ·) (fussCatalanSolver_root_eq hρ)
  have hrhs : p * (-q / p + -1 / p * fussCatalanSolver (-q / p) (-1 / p) ^ 3) = -q - fussCatalanSolver (-q / p) (-1 / p) ^ 3 := by field_simp [hp_ne]; ring
  linarith
theorem depressed_cubic_factor_and_discriminant {p q X₁ : ℝ} (hroot : X₁ ^ 3 + p * X₁ + q = 0) :
    (∀ X : ℝ, X ^ 3 + p * X + q = (X - X₁) * (X ^ 2 + X₁ * X + (X₁ ^ 2 + p))) ∧
    -(27 * q ^ 2 + 4 * p ^ 3) = (-4 * p - 3 * X₁ ^ 2) * (3 * X₁ ^ 2 + p) ^ 2 ∧ (27 * q ^ 2 + 4 * p ^ 3 < 0 → 0 < -4 * p - 3 * X₁ ^ 2) := by
  have hq : q = -(X₁ ^ 3 + p * X₁) := by linarith
  refine ⟨fun X => by rw [hq]; ring, by rw [hq]; ring, fun hlt => ?_⟩
  have hpos : 0 < (-4 * p - 3 * X₁ ^ 2) * (3 * X₁ ^ 2 + p) ^ 2 := by
    have hd : -(27 * q ^ 2 + 4 * p ^ 3) = (-4 * p - 3 * X₁ ^ 2) * (3 * X₁ ^ 2 + p) ^ 2 := by rw [hq]; ring
    linarith
  rcases eq_or_ne (3 * X₁ ^ 2 + p) 0 with h0 | hne; · rw [h0] at hpos; linarith
  · nlinarith [sq_pos_of_ne_zero hne]
theorem depressed_cubic_three_real_roots {p q X₁ : ℝ} (hroot : X₁ ^ 3 + p * X₁ + q = 0) (hdisc : 27 * q ^ 2 + 4 * p ^ 3 < 0) :
    let Δ₂ := -4 * p - 3 * X₁ ^ 2; let X₂ := (-X₁ + Real.sqrt Δ₂) / 2; let X₃ := (-X₁ - Real.sqrt Δ₂) / 2
    0 < Δ₂ ∧ X₂ ≠ X₃ ∧ X₂ ^ 3 + p * X₂ + q = 0 ∧ X₃ ^ 3 + p * X₃ + q = 0 ∧ ∀ X : ℝ, X ^ 3 + p * X + q = (X - X₁) * (X - X₂) * (X - X₃) := by
  obtain ⟨hfac, _, hpos_fn⟩ := depressed_cubic_factor_and_discriminant hroot
  have hΔ : 0 < -4 * p - 3 * X₁ ^ 2 := hpos_fn hdisc; have hsq := Real.sq_sqrt (le_of_lt hΔ); have hrt := Real.sqrt_pos.mpr hΔ; dsimp only
  have hprod : ∀ X : ℝ, X ^ 3 + p * X + q = (X - X₁) * (X - (-X₁ + Real.sqrt (-4 * p - 3 * X₁ ^ 2)) / 2) * (X - (-X₁ - Real.sqrt (-4 * p - 3 * X₁ ^ 2)) / 2) := fun X => by
    rw [hfac X, mul_assoc, show (X - (-X₁ + Real.sqrt (-4 * p - 3 * X₁ ^ 2)) / 2) * (X - (-X₁ - Real.sqrt (-4 * p - 3 * X₁ ^ 2)) / 2) =
      X ^ 2 + X₁ * X + (X₁ ^ 2 - Real.sqrt (-4 * p - 3 * X₁ ^ 2) ^ 2) / 4 by ring, hsq]; ring
  exact ⟨hΔ, by linarith, by rw [hprod]; ring, by rw [hprod]; ring, hprod⟩
theorem depressed_cubic_rho_one_repeated_root {p q : ℝ} (hp : p < 0) (hdisc : 27 * q ^ 2 + 4 * p ^ 3 = 0) :
    let X_rep := -3 * q / (2 * p); ∀ X : ℝ, X ^ 3 + p * X + q = (X + 2 * X_rep) * (X - X_rep) ^ 2 := by
  dsimp only; intro X; have hp_ne : p ≠ 0 := ne_of_lt hp
  have hmul : 8 * p ^ 3 * ((X ^ 3 + p * X + q) - (X + 2 * (-3 * q / (2 * p))) * (X - -3 * q / (2 * p)) ^ 2) = (2 * p * X + 2 * q) * (27 * q ^ 2 + 4 * p ^ 3) := by field_simp [hp_ne]; ring
  rw [hdisc, mul_zero] at hmul; exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp_ne)))

-- Section 4: `Real.log` Crossovers for `KFlexp` & All-Radius MUR
private lemma korial_mur_allRadius_nat {M r : ℕ} (hr : r < M) : korial (M - r) (2 * r + 1) = M * ∏ j ∈ Finset.Icc 1 r, (M ^ 2 - j ^ 2) := by
  induction r with
  | zero => simp [korial]
  | succ k ih =>
      have hk : k < M := Nat.lt_of_succ_lt hr; have h2 := Nat.sub_add_cancel (le_of_lt hr); have h3 := Nat.sub_add_cancel (le_of_lt hk)
      have hfront : korial (M - (k + 1)) (2 * (k + 1) + 1) = (M - (k + 1)) * korial (M - k) (2 * k + 2) := by
        unfold korial; rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Finset.prod_range_succ', add_zero, mul_comm]
        congr 1; exact Finset.prod_congr rfl fun j _ => by rw [show M - (k + 1) + (j + 1) = (M - (k + 1) + 1) + j by ring, show M - (k + 1) + 1 = M - k by linarith]
      have hback : korial (M - k) (2 * k + 2) = korial (M - k) (2 * k + 1) * (M + (k + 1)) := by
        unfold korial; rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Finset.prod_range_succ, show M - k + (2 * k + 1) = M + (k + 1) by linarith]
      have hdsq : (M - (k + 1)) * (M + (k + 1)) = M ^ 2 - (k + 1) ^ 2 := Nat.eq_sub_of_add_eq (by
        calc (M - (k + 1)) * (M + (k + 1)) + (k + 1) ^ 2 = (M - (k + 1)) * (M - (k + 1) + (k + 1) + (k + 1)) + (k + 1) ^ 2 := by nth_rw 2 [← h2]
          _ = (M - (k + 1) + (k + 1)) ^ 2 := by ring
          _ = M ^ 2 := by rw [h2])
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]
        exact ⟨fun ⟨a, b⟩ => (eq_or_lt_of_le b).imp id fun h => ⟨a, Nat.lt_succ_iff.mp h⟩,
          fun h => h.elim (fun e => by subst e; exact ⟨Nat.succ_pos k, le_refl _⟩) fun ⟨a, b⟩ => ⟨a, le_trans b (Nat.le_succ k)⟩⟩
      rw [hfront, hback, ih hk, hins, Finset.prod_insert (fun hm => by linarith [(Finset.mem_Icc.mp hm).2])]
      calc (M - (k + 1)) * (M * (∏ j ∈ Finset.Icc 1 k, (M ^ 2 - j ^ 2)) * (M + (k + 1))) = M * ((M - (k + 1)) * (M + (k + 1)) * ∏ j ∈ Finset.Icc 1 k, (M ^ 2 - j ^ 2)) := by ring
        _ = M * ((M ^ 2 - (k + 1) ^ 2) * ∏ j ∈ Finset.Icc 1 k, (M ^ 2 - j ^ 2)) := by rw [hdsq]
theorem real_log_korial_mur_allRadius {M r : ℕ} (hr : r < M) :
    Real.log (korial (M - r) (2 * r + 1) : ℝ) = (2 * r + 1 : ℝ) * Real.log (M : ℝ) + ∑ j ∈ Finset.Icc 1 r, Real.log (1 - (j : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le r) hr); have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hcast : (korial (M - r) (2 * r + 1) : ℝ) = (M : ℝ) ^ (2 * r + 1) * ∏ j ∈ Finset.Icc 1 r, (1 - (j : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
    rw [korial_mur_allRadius_nat hr]; push_cast
    have hterm : ∀ j ∈ Finset.Icc 1 r, ((M ^ 2 - j ^ 2 : ℕ) : ℝ) = (M : ℝ) ^ 2 * (1 - (j : ℝ) ^ 2 / (M : ℝ) ^ 2) := fun j hj => by
      rw [Nat.cast_sub (Nat.pow_le_pow_left (le_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hr)) 2)]; push_cast; field_simp [hM_ne]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, show r + 1 - 1 = r from Nat.add_sub_cancel r 1, ← pow_mul, mul_comm 2 r, ← mul_assoc, ← pow_succ']
  have hfac_ne : ∀ j ∈ Finset.Icc 1 r, (1 - (j : ℝ) ^ 2 / (M : ℝ) ^ 2) ≠ 0 := fun j hj => by
    have hjM : (j : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hr)
    linarith [(div_lt_one (sq_pos_of_pos hM_pos)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j] : (j : ℝ) ^ 2 < (M : ℝ) ^ 2)]
  rw [hcast, Real.log_mul (pow_ne_zero _ hM_ne) (Finset.prod_ne_zero_iff.mpr hfac_ne), Real.log_pow, Real.log_prod hfac_ne]; push_cast; ring
theorem real_log_korial_centered_cube {d : ℕ} (hd : 2 ≤ d) : Real.log (korial (d - 1) 3 : ℝ) = 3 * Real.log (d : ℝ) + Real.log (1 - 1 / (d : ℝ) ^ 2) := by
  have h := real_log_korial_mur_allRadius (M := d) (r := 1) (by linarith); rw [Finset.Icc_self, Finset.sum_singleton] at h
  simpa only [show 2 * 1 + 1 = 3 by norm_num, Nat.cast_one, one_pow, show (2 * (1 : ℝ) + 1) = 3 by norm_num] using h
private lemma korial_one_eq_factorial (n : ℕ) : korial 1 n = Nat.factorial n := by
  induction n with | zero => simp [korial] | succ k ih => unfold korial at ih ⊢; rw [Finset.prod_range_succ, ih, Nat.factorial_succ, add_comm 1 k, mul_comm]
theorem real_log_odd_factorial_mur {M : ℕ} (hM : 1 ≤ M) :
    Real.log (Nat.factorial (2 * M - 1) : ℝ) = (2 * M - 1 : ℝ) * Real.log (M : ℝ) + ∑ j ∈ Finset.Icc 1 (M - 1), Real.log (1 - (j : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
  have h := real_log_korial_mur_allRadius (Nat.sub_lt hM Nat.zero_lt_one); have hM1 := Nat.sub_add_cancel hM
  rw [show M - (M - 1) = 1 from Nat.sub_eq_of_eq_add (by linarith), show 2 * (M - 1) + 1 = 2 * M - 1 from (Nat.sub_eq_of_eq_add (by linarith)).symm, korial_one_eq_factorial] at h
  rw [h, Nat.cast_sub hM, Nat.cast_one]; ring
end
end ExactFlickerTheorem.RiemannHypothesis.Research.RealFussCatalanCubicSummationSolverBridge
