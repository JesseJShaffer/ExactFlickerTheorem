module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Riemann1859RealRootAndMellinChannelBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
  (kFlexp kFlexp_two_div_cube_eq_recip_sq mur_allRadius_korial_div_pow_rat mur_allRadius_m4_r3_witness)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (korial)

/-!
# Run 19 `20-M4` — Riemann 1859 Finite Hadamard Lock, All-Degree Pólya–Jensen Algebra & `19#` Crossover
Quarantined pure-`ℝ` bridge reusing `17-M2` (`KFlexpCrossoversAndKlein4Mod12Bridge`):
1. Riemann 1859 finite Hadamard difference-of-squares zero-locus equivalence (`1 - t^2 / α^2`),
   strict positivity of imaginary-shift factors (`1 + t^2 / β^2`), and direct embedding of `17-M2`'s
   all-radius MUR korial product and cubic `kFlexp` crossover into the Hadamard factor pattern.
2. All-degree (`∀ d`) Pólya–Jensen polynomial `jensenPoly`: strict positivity on `[0, ∞)`,
   strict negativity of every real root (and nonzero `t` under `x = -t^2`), all-degree Pascal
   recurrence, exact degree-2 Turán/Newton discriminant equivalence (plus two distinct negative
   roots under strict log-concavity), and strict ratio decay under strict log-concavity.
3. Unconditional `19#` vs. Montgomery–Vaughan width crossover (`Run 24 A2`): pure-`ℝ` repeated
   quartic bounds from `Real.add_one_le_exp` certifying the exact integer threshold `w ≥ 119,883`
   (`Real.log 119882 < 2 * 9699690 / 1658880 < Real.log 119883`).
-/

/-! ## Section 1: Riemann 1859 Finite Hadamard Difference-of-Squares Lock & `17-M2` Embedding -/

theorem hadamard_real_factor_eq_zero_iff (α t : ℝ) (hα : 0 < α) :
    1 - t ^ 2 / α ^ 2 = 0 ↔ t = α ∨ t = -α := by
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hfac : 1 - t ^ 2 / α ^ 2 = -((t - α) * (t + α)) / α ^ 2 := by field_simp; ring
  rw [hfac, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  simp [pow_ne_zero 2 hα0]

theorem hadamard_real_factor_pos_of_abs_lt {α t : ℝ} (hα : 0 < α) (ht : |t| < α) :
    0 < 1 - t ^ 2 / α ^ 2 := by
  have hsq : t ^ 2 < α ^ 2 := by
    rw [← sq_abs t]
    exact sq_lt_sq' (by linarith [abs_nonneg t]) ht
  have hdiv : t ^ 2 / α ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hα)).mpr hsq
  linarith

theorem hadamard_imag_factor_ge_one (β t : ℝ) :
    1 ≤ 1 + t ^ 2 / β ^ 2 :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg t) (sq_nonneg β))

theorem hadamard_imag_factor_pos (β t : ℝ) (hβ : 0 < β) :
    0 < 1 + t ^ 2 / β ^ 2 := by
  have _ := hβ
  linarith [hadamard_imag_factor_ge_one β t]

theorem hadamard_finite_prod_eq_zero_iff {ι : Type*} (s : Finset ι) (α : ι → ℝ) (t : ℝ)
    (hα : ∀ i ∈ s, 0 < α i) :
    (∏ i ∈ s, (1 - t ^ 2 / (α i) ^ 2)) = 0 ↔ ∃ i ∈ s, t = α i ∨ t = -α i := by
  rw [Finset.prod_eq_zero_iff]
  exact exists_congr fun i => and_congr_right fun hi =>
    hadamard_real_factor_eq_zero_iff (α i) t (hα i hi)

theorem hadamard_finite_imag_prod_pos {ι : Type*} (s : Finset ι) (β : ι → ℝ) (t : ℝ)
    (hβ : ∀ i ∈ s, 0 < β i) :
    0 < ∏ i ∈ s, (1 + t ^ 2 / (β i) ^ 2) :=
  Finset.prod_pos fun i hi => hadamard_imag_factor_pos (β i) t (hβ i hi)

theorem hadamard_mixed_finite_prod_eq_zero_iff {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (α : ι₁ → ℝ) (β : ι₂ → ℝ) (t : ℝ)
    (hα : ∀ i ∈ s₁, 0 < α i) (hβ : ∀ j ∈ s₂, 0 < β j) :
    (∏ i ∈ s₁, (1 - t ^ 2 / (α i) ^ 2)) * (∏ j ∈ s₂, (1 + t ^ 2 / (β j) ^ 2)) = 0 ↔
      ∃ i ∈ s₁, t = α i ∨ t = -α i := by
  have him : (∏ j ∈ s₂, (1 + t ^ 2 / (β j) ^ 2)) ≠ 0 :=
    ne_of_gt (hadamard_finite_imag_prod_pos s₂ β t hβ)
  rw [mul_eq_zero, or_iff_left him, hadamard_finite_prod_eq_zero_iff s₁ α t hα]

/-- `17-M2` cubic `kFlexp` ratio embedded as a single Riemann 1859 Hadamard real factor at `t = 1`. -/
theorem kFlexp_two_div_cube_eq_hadamard_factor {d : ℕ} (hd : 1 ≤ d) :
    (kFlexp (d + 1) 2 : ℝ) / (d : ℝ) ^ 3 = 1 - (1 : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (kFlexp_two_div_cube_eq_recip_sq hd)
  push_cast at hq
  simpa only [one_pow] using hq

theorem kFlexp_two_div_cube_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) :
    (kFlexp (d + 1) 2 : ℝ) / (d : ℝ) ^ 3 = 0 ↔ d = 1 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [kFlexp_two_div_cube_eq_hadamard_factor hd, hadamard_real_factor_eq_zero_iff (d : ℝ) 1 hdpos]
  constructor
  · rintro (h1 | hm1)
    · exact_mod_cast h1.symm
    · linarith
  · intro h1; left; rw [h1]; norm_num

/-- `17-M2` all-radius MUR symmetric korial product realized as a finite Hadamard real-factor product. -/
theorem mur_allRadius_korial_eq_hadamard_prod {M r : ℕ} (hr : r < M) :
    (korial (M - r) (2 * r + 1) : ℝ) / (M : ℝ) ^ (2 * r + 1) =
      ∏ j ∈ Finset.Icc 1 r, (1 - (1 / (M : ℝ)) ^ 2 / (1 / (j : ℝ)) ^ 2) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (mur_allRadius_korial_div_pow_rat hr)
  push_cast at hq
  rw [hq]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le r) hr)
  field_simp

theorem mur_allRadius_korial_pos_of_lt {M r : ℕ} (hr : r < M) :
    0 < (korial (M - r) (2 * r + 1) : ℝ) / (M : ℝ) ^ (2 * r + 1) := by
  rw [mur_allRadius_korial_eq_hadamard_prod hr]
  refine Finset.prod_pos fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hjM : (j : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_le_of_lt hjr hr)
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_trans hjpos hjM
  refine hadamard_real_factor_pos_of_abs_lt (by positivity) ?_
  rw [abs_of_pos (by positivity)]
  exact one_div_lt_one_div_of_lt hjpos hjM

theorem mur_allRadius_m4_r3_hadamard_witness :
    ∏ j ∈ Finset.Icc (1 : ℕ) 3, (1 - (1 / (4 : ℝ)) ^ 2 / (1 / (j : ℝ)) ^ 2) = 315 / 1024 := by
  have hprod := mur_allRadius_korial_eq_hadamard_prod (M := 4) (r := 3) (by norm_num)
  have hq := congrArg (Rat.cast : ℚ → ℝ) mur_allRadius_m4_r3_witness
  push_cast at hprod hq
  rw [← hprod, hq]

/-! ## Section 2: All-Degree (`∀ d`) Pólya–Jensen Real-Root Algebra (`Track II R1859-1`) -/

/-- The `(d, n)` Jensen polynomial associated to a real Taylor/moment sequence `γ : ℕ → ℝ`. -/
def jensenPoly (γ : ℕ → ℝ) (d n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * γ (n + j) * x ^ j

theorem jensenPoly_eval_zero (γ : ℕ → ℝ) (d n : ℕ) :
    jensenPoly γ d n 0 = γ n := by
  unfold jensenPoly
  rw [Finset.sum_range_succ']
  have htail : (∑ j ∈ Finset.range d, (Nat.choose d (j + 1) : ℝ) * γ (n + (j + 1)) * (0 : ℝ) ^ (j + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp
  rw [htail]; simp

theorem jensenPoly_deg0_eq (γ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    jensenPoly γ 0 n x = γ n := by
  simp [jensenPoly]

theorem jensenPoly_deg1_eq (γ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    jensenPoly γ 1 n x = γ n + γ (n + 1) * x := by
  unfold jensenPoly
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

theorem jensenPoly_deg2_eq (γ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    jensenPoly γ 2 n x = γ n + 2 * γ (n + 1) * x + γ (n + 2) * x ^ 2 := by
  unfold jensenPoly
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

theorem jensenPoly_pos_of_nonneg (γ : ℕ → ℝ) (d n : ℕ)
    (hγ : ∀ j ≤ d, 0 < γ (n + j)) (x : ℝ) (hx : 0 ≤ x) :
    0 < jensenPoly γ d n x := by
  unfold jensenPoly
  rw [Finset.sum_range_succ']
  have htail : 0 ≤ ∑ j ∈ Finset.range d,
      (Nat.choose d (j + 1) : ℝ) * γ (n + (j + 1)) * x ^ (j + 1) := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hle : j + 1 ≤ d := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hγ (j + 1) hle))) (pow_nonneg hx _)
  have hhead : 0 < (Nat.choose d 0 : ℝ) * γ (n + 0) * x ^ 0 := by
    simpa using hγ 0 (Nat.zero_le d)
  linarith

theorem jensenPoly_real_root_neg (γ : ℕ → ℝ) (d n : ℕ)
    (hγ : ∀ j ≤ d, 0 < γ (n + j)) (x : ℝ) (hroot : jensenPoly γ d n x = 0) :
    x < 0 :=
  lt_of_not_ge fun hx => ne_of_gt (jensenPoly_pos_of_nonneg γ d n hγ x hx) hroot

theorem jensenPoly_neg_sq_root_ne_zero (γ : ℕ → ℝ) (d n : ℕ)
    (hγ : ∀ j ≤ d, 0 < γ (n + j)) (t : ℝ) (hroot : jensenPoly γ d n (-(t ^ 2)) = 0) :
    t ≠ 0 := by
  have hneg := jensenPoly_real_root_neg γ d n hγ (-(t ^ 2)) hroot
  intro ht
  rw [ht] at hneg
  norm_num at hneg

/-- All-degree Pascal recurrence linking degree `d + 1` to degree `d` at shifts `n` and `n + 1`. -/
theorem jensenPoly_succ_deg_recurrence (γ : ℕ → ℝ) (d n : ℕ) (x : ℝ) :
    jensenPoly γ (d + 1) n x = jensenPoly γ d n x + x * jensenPoly γ d (n + 1) x := by
  unfold jensenPoly
  rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ _ d]
  have hmid :
      (∑ j ∈ Finset.range d, (Nat.choose (d + 1) (j + 1) : ℝ) * γ (n + (j + 1)) * x ^ (j + 1)) =
      (∑ j ∈ Finset.range d, (Nat.choose d (j + 1) : ℝ) * γ (n + (j + 1)) * x ^ (j + 1)) +
        x * (∑ j ∈ Finset.range d, (Nat.choose d j : ℝ) * γ (n + 1 + j) * x ^ j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, show n + (j + 1) = n + 1 + j by ring, pow_succ]
    ring
  rw [hmid, Finset.sum_range_succ' _ d, Finset.sum_range_succ _ d]
  have htop : (Nat.choose (d + 1) (d + 1) : ℝ) * γ (n + (d + 1)) * x ^ (d + 1) =
      x * ((Nat.choose d d : ℝ) * γ (n + 1 + d) * x ^ d) := by
    rw [Nat.choose_self, Nat.choose_self, show n + (d + 1) = n + 1 + d by ring, pow_succ]
    ring
  have hbot : (Nat.choose (d + 1) 0 : ℝ) * γ (n + 0) * x ^ 0 =
      (Nat.choose d 0 : ℝ) * γ (n + 0) * x ^ 0 := by simp
  rw [htop, hbot]
  ring

theorem jensenPoly_deg2_real_root_iff_turan (γ : ℕ → ℝ) (n : ℕ) (h2 : 0 < γ (n + 2)) :
    (∃ x : ℝ, jensenPoly γ 2 n x = 0) ↔ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 := by
  have hsq : ∀ x : ℝ, γ (n + 2) * jensenPoly γ 2 n x =
      (γ (n + 2) * x + γ (n + 1)) ^ 2 + (γ n * γ (n + 2) - γ (n + 1) ^ 2) := fun x => by
    rw [jensenPoly_deg2_eq]; ring
  constructor
  · rintro ⟨x, hx⟩
    have h0 := hsq x
    rw [hx, mul_zero] at h0
    nlinarith [sq_nonneg (γ (n + 2) * x + γ (n + 1))]
  · intro hturan
    set D : ℝ := γ (n + 1) ^ 2 - γ n * γ (n + 2)
    have hD : 0 ≤ D := sub_nonneg.mpr hturan
    refine ⟨(-γ (n + 1) + Real.sqrt D) / γ (n + 2), ?_⟩
    have hmul : γ (n + 2) * jensenPoly γ 2 n ((-γ (n + 1) + Real.sqrt D) / γ (n + 2)) = 0 := by
      rw [hsq, mul_div_cancel₀ _ (ne_of_gt h2)]
      have hlin : -γ (n + 1) + Real.sqrt D + γ (n + 1) = Real.sqrt D := by ring
      rw [hlin, Real.sq_sqrt hD]
      dsimp only [D]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt h2)

theorem jensenPoly_deg2_two_distinct_neg_roots_of_strict_turan (γ : ℕ → ℝ) (n : ℕ)
    (h0 : 0 < γ n) (h1 : 0 < γ (n + 1)) (h2 : 0 < γ (n + 2))
    (hstrict : γ n * γ (n + 2) < γ (n + 1) ^ 2) :
    ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ x₂ < 0 ∧ jensenPoly γ 2 n x₁ = 0 ∧ jensenPoly γ 2 n x₂ = 0 := by
  set D : ℝ := γ (n + 1) ^ 2 - γ n * γ (n + 2)
  have hD : 0 < D := sub_pos.mpr hstrict
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  set x₁ : ℝ := (-γ (n + 1) - Real.sqrt D) / γ (n + 2)
  set x₂ : ℝ := (-γ (n + 1) + Real.sqrt D) / γ (n + 2)
  have hsq : ∀ x : ℝ, γ (n + 2) * jensenPoly γ 2 n x =
      (γ (n + 2) * x + γ (n + 1)) ^ 2 - D := fun x => by
    rw [jensenPoly_deg2_eq]; dsimp only [D]; ring
  have hr1 : jensenPoly γ 2 n x₁ = 0 := by
    have hmul : γ (n + 2) * jensenPoly γ 2 n x₁ = 0 := by
      rw [hsq, show γ (n + 2) * x₁ + γ (n + 1) = -Real.sqrt D by dsimp only [x₁]; field_simp; ring,
        neg_sq, Real.sq_sqrt (le_of_lt hD), sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt h2)
  have hr2 : jensenPoly γ 2 n x₂ = 0 := by
    have hmul : γ (n + 2) * jensenPoly γ 2 n x₂ = 0 := by
      rw [hsq, show γ (n + 2) * x₂ + γ (n + 1) = Real.sqrt D by dsimp only [x₂]; field_simp; ring,
        Real.sq_sqrt (le_of_lt hD), sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt h2)
  have hpos_all : ∀ j ≤ 2, 0 < γ (n + j) := fun j hj => by
    rcases j with _ | _ | _ | j'
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · exfalso; linarith
  refine ⟨x₁, x₂, ?_, jensenPoly_real_root_neg γ 2 n hpos_all x₂ hr2, hr1, hr2⟩
  dsimp only [x₁, x₂]
  exact div_lt_div_of_pos_right (by linarith) h2

theorem ratio_strictAnti_of_strict_logConcave (γ : ℕ → ℝ) (n : ℕ)
    (h0 : 0 < γ n) (h1 : 0 < γ (n + 1)) (hstrict : γ n * γ (n + 2) < γ (n + 1) ^ 2) :
    γ (n + 2) / γ (n + 1) < γ (n + 1) / γ n := by
  rw [div_lt_div_iff₀ h1 h0]
  nlinarith

theorem ratio_strictAnti_all_of_strict_logConcave (γ : ℕ → ℝ)
    (hpos : ∀ n, 0 < γ n) (hstrict : ∀ n, γ n * γ (n + 2) < γ (n + 1) ^ 2) :
    StrictAnti (fun n => γ (n + 1) / γ n) :=
  strictAnti_nat_of_succ_lt fun n =>
    ratio_strictAnti_of_strict_logConcave γ n (hpos n) (hpos (n + 1)) (hstrict n)

/-! ## Section 3: Unconditional `19#` vs. Montgomery–Vaughan Width Crossover (`w ≥ 119,883`) -/

private theorem exp_le_of_inv_one_sub {t a : ℝ} (ht : t < 1) (ha : (1 - t)⁻¹ ≤ a) :
    Real.exp t ≤ a := by
  have hpos : 0 < 1 - t := sub_pos.mpr ht
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [← inv_inv (Real.exp t), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  exact h2.trans ha

private theorem exp_div_four_pow_step_le {x a b : ℝ} {n : ℕ}
    (h1 : Real.exp (x / 4 ^ (n + 1)) ≤ a) (h2 : a ^ 4 ≤ b) :
    Real.exp (x / 4 ^ n) ≤ b := by
  have h4 : x / 4 ^ n =
      (x / 4 ^ (n + 1) + x / 4 ^ (n + 1)) + (x / 4 ^ (n + 1) + x / 4 ^ (n + 1)) := by ring
  rw [h4, Real.exp_add, Real.exp_add, show ∀ r : ℝ, (r * r) * (r * r) = r ^ 4 from fun r => by ring]
  exact (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 4).trans h2

private theorem exp_div_four_pow_step_ge {x a b : ℝ} {n : ℕ} (ha : 0 ≤ a)
    (h1 : a ≤ Real.exp (x / 4 ^ (n + 1))) (h2 : b ≤ a ^ 4) :
    b ≤ Real.exp (x / 4 ^ n) := by
  have h4 : x / 4 ^ n =
      (x / 4 ^ (n + 1) + x / 4 ^ (n + 1)) + (x / 4 ^ (n + 1) + x / 4 ^ (n + 1)) := by ring
  rw [h4, Real.exp_add, Real.exp_add, show ∀ r : ℝ, (r * r) * (r * r) = r ^ 4 from fun r => by ring]
  exact h2.trans (pow_le_pow_left₀ ha h1 4)

theorem mv_lt_density_of_two_div_lt_log {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    (hlog : 2 / d < Real.log w) :
    2 * w / Real.log w < w * d := by
  have hlog_pos : 0 < Real.log w := lt_trans (div_pos (by norm_num) hd) hlog
  rw [div_lt_iff₀ hlog_pos]
  have h1 : 2 < d * Real.log w := by
    have h := (div_lt_iff₀ hd).mp hlog
    linarith
  nlinarith

theorem two_mul_19primorial_ratio_lt_log_119883 :
    2 * (9699690 : ℝ) / 1658880 < Real.log 119883 := by
  have hxeq : 2 * (9699690 : ℝ) / 1658880 = (323323 : ℝ) / 27648 := by norm_num
  rw [hxeq, Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 119883)]
  set x : ℝ := (323323 : ℝ) / 27648
  have h12 : Real.exp (x / 4 ^ 12) ≤ 25000017425823 / 25000000000000 :=
    exp_le_of_inv_one_sub (by dsimp only [x]; norm_num) (by dsimp only [x]; norm_num)
  have h11 := exp_div_four_pow_step_le h12 (by norm_num : ((25000017425823 : ℝ) / 25000000000000) ^ 4 ≤ 5000013940673 / 5000000000000)
  have h10 := exp_div_four_pow_step_le h11 (by norm_num : ((5000013940673 : ℝ) / 5000000000000) ^ 4 ≤ 10000111525851 / 10000000000000)
  have h09 := exp_div_four_pow_step_le h10 (by norm_num : ((10000111525851 : ℝ) / 10000000000000) ^ 4 ≤ 1000044611087 / 1000000000000)
  have h08 := exp_div_four_pow_step_le h09 (by norm_num : ((1000044611087 : ℝ) / 1000000000000) ^ 4 ≤ 100017845629 / 100000000000)
  have h07 := exp_div_four_pow_step_le h08 (by norm_num : ((100017845629 : ℝ) / 100000000000) ^ 4 ≤ 100071401627 / 100000000000)
  have h06 := exp_div_four_pow_step_le h07 (by norm_num : ((100071401627 : ℝ) / 100000000000) ^ 4 ≤ 50142956273 / 50000000000)
  have h05 := exp_div_four_pow_step_le h06 (by norm_num : ((50142956273 : ℝ) / 50000000000) ^ 4 ≤ 1011485643 / 1000000000)
  have h04 := exp_div_four_pow_step_le h05 (by norm_num : ((1011485643 : ℝ) / 1000000000) ^ 4 ≤ 1046740171 / 1000000000)
  have h03 := exp_div_four_pow_step_le h04 (by norm_num : ((1046740171 : ℝ) / 1000000000) ^ 4 ≤ 1200481761 / 1000000000)
  have h02 := exp_div_four_pow_step_le h03 (by norm_num : ((1200481761 : ℝ) / 1000000000) ^ 4 ≤ 103846597 / 50000000)
  have h01 := exp_div_four_pow_step_le h02 (by norm_num : ((103846597 : ℝ) / 50000000) ^ 4 ≤ 186075443 / 10000000)
  have h00 := exp_div_four_pow_step_le h01 (by norm_num : ((186075443 : ℝ) / 10000000) ^ 4 ≤ 599413129 / 5000)
  rw [pow_zero, div_one] at h00
  exact lt_of_le_of_lt h00 (by norm_num)

/-- Sharpness lower companion: `119,882` still lies strictly below the `19#` crossover threshold. -/
theorem log_119882_lt_two_mul_19primorial_ratio :
    Real.log 119882 < 2 * (9699690 : ℝ) / 1658880 := by
  have hxeq : 2 * (9699690 : ℝ) / 1658880 = (323323 : ℝ) / 27648 := by norm_num
  rw [hxeq, Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 119882)]
  set x : ℝ := (323323 : ℝ) / 27648
  have h14 : (10000000435645267 : ℝ) / 10000000000000000 ≤ Real.exp (x / 4 ^ 14) :=
    (by dsimp only [x]; norm_num : (10000000435645267 : ℝ) / 10000000000000000 ≤ x / 4 ^ 14 + 1).trans (Real.add_one_le_exp _)
  have h13 := exp_div_four_pow_step_ge (by norm_num) h14 (by norm_num : (10000001742581181 : ℝ) / 10000000000000000 ≤ ((10000000435645267 : ℝ) / 10000000000000000) ^ 4)
  have h12 := exp_div_four_pow_step_ge (by norm_num) h13 (by norm_num : (500000348516327 : ℝ) / 500000000000000 ≤ ((10000001742581181 : ℝ) / 10000000000000000) ^ 4)
  have h11 := exp_div_four_pow_step_ge (by norm_num) h12 (by norm_num : (1000002788133531 : ℝ) / 1000000000000000 ≤ ((500000348516327 : ℝ) / 500000000000000) ^ 4)
  have h10 := exp_div_four_pow_step_ge (by norm_num) h11 (by norm_num : (25000278814519 : ℝ) / 25000000000000 ≤ ((1000002788133531 : ℝ) / 1000000000000000) ^ 4)
  have h09 := exp_div_four_pow_step_ge (by norm_num) h10 (by norm_num : (25001115276733 : ℝ) / 25000000000000 ≤ ((25000278814519 : ℝ) / 25000000000000) ^ 4)
  have h08 := exp_div_four_pow_step_ge (by norm_num) h09 (by norm_num : (2000356912437 : ℝ) / 2000000000000 ≤ ((25001115276733 : ℝ) / 25000000000000) ^ 4)
  have h07 := exp_div_four_pow_step_ge (by norm_num) h08 (by norm_num : (125089251997 : ℝ) / 125000000000 ≤ ((2000356912437 : ℝ) / 2000000000000) ^ 4)
  have h06 := exp_div_four_pow_step_ge (by norm_num) h07 (by norm_num : (1002859124273 : ℝ) / 1000000000000 ≤ ((125089251997 : ℝ) / 125000000000) ^ 4)
  have h05 := exp_div_four_pow_step_ge (by norm_num) h06 (by norm_num : (101148563819 : ℝ) / 100000000000 ≤ ((1002859124273 : ℝ) / 1000000000000) ^ 4)
  have h04 := exp_div_four_pow_step_ge (by norm_num) h05 (by norm_num : (5233700751 : ℝ) / 5000000000 ≤ ((101148563819 : ℝ) / 100000000000) ^ 4)
  have h03 := exp_div_four_pow_step_ge (by norm_num) h04 (by norm_num : (240096333 : ℝ) / 200000000 ≤ ((5233700751 : ℝ) / 5000000000) ^ 4)
  have h02 := exp_div_four_pow_step_ge (by norm_num) h03 (by norm_num : (207693127 : ℝ) / 100000000 ≤ ((240096333 : ℝ) / 200000000) ^ 4)
  have h01 := exp_div_four_pow_step_ge (by norm_num) h02 (by norm_num : (93037601 : ℝ) / 5000000 ≤ ((207693127 : ℝ) / 100000000) ^ 4)
  have h00 := exp_div_four_pow_step_ge (by norm_num) h01 (by norm_num : (599410023 : ℝ) / 5000 ≤ ((93037601 : ℝ) / 5000000) ^ 4)
  rw [pow_zero, div_one] at h00
  exact lt_of_lt_of_le (by norm_num) h00

theorem mv_lt_wheel19_of_ge_threshold (w : ℝ) (hw : (119883 : ℝ) ≤ w) :
    2 * w / Real.log w < w * ((1658880 : ℝ) / 9699690) := by
  have hlog : 2 / ((1658880 : ℝ) / 9699690) < Real.log w := by
    have hrew : 2 / ((1658880 : ℝ) / 9699690) = 2 * (9699690 : ℝ) / 1658880 := by norm_num
    rw [hrew]
    exact lt_of_lt_of_le two_mul_19primorial_ratio_lt_log_119883
      (Real.log_le_log (by norm_num : (0 : ℝ) < 119883) hw)
  exact mv_lt_density_of_two_div_lt_log (by norm_num) (by linarith) hlog

theorem mv_lt_wheel19_of_ge_120000 (w : ℝ) (hw : (120000 : ℝ) ≤ w) :
    2 * w / Real.log w < w * ((1658880 : ℝ) / 9699690) :=
  mv_lt_wheel19_of_ge_threshold w (by linarith)

end

end ExactFlickerTheorem.RiemannHypothesis.Research.Riemann1859RealRootAndMellinChannelBridge
