module

public import RiemannHypothesis.Research.LogConcaveKernelConcentrationEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteLimitGORZBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelConcentrationEngine

@[expose] public section

/-!
# `GRH20a`: Exponential-Perturbation & Tail-Glued Log-Concave All-Degree GORZ Engine

Generalizes `GRH19b` (`logConcave_expCurvature_kernel_gorz`) from kernels that are globally
log-concave on `[0, ∞)` to **ANY** kernel `Φ : ℝ → ℝ` that is merely continuous on `[0, u₀]`
(even if `Φ` changes sign near `0`, as on inert Heegner champions, or loses log-concavity at
`u = 0`, as on `RH-GUARD-13` `d = -8`!) and satisfies the two-sided exponential log-curvature
sandwich on the tail `[u₀, ∞)`.
-/

private theorem tendsto_rpow_mul_inv_four_pow (d : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / 2) * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
  have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  refine squeeze_zero_norm' (a := fun n : ℕ => ((Nat.factorial (d + 1) : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h4 : Real.exp (n : ℝ) ≤ (4 : ℝ) ^ n := by
      have h1 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_natCast_mul, mul_one]
      rw [h1]; exact pow_le_pow_left₀ (Real.exp_pos 1).le he4 n
    have hinv4 : (1 / 4 : ℝ) ^ n ≤ Real.exp (-(n : ℝ)) := by
      rw [one_div, inv_pow, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h4
    have hpow_le : (n : ℝ) ^ ((d : ℝ) / 2) ≤ (n : ℝ) ^ d := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hfac := pow_mul_exp_neg_le_fact (d + 1) zero_lt_one hn_pos.le
    rw [one_pow, div_one, neg_one_mul] at hfac
    have hmul : (n : ℝ) ^ d * Real.exp (-(n : ℝ)) ≤ (Nat.factorial (d + 1) : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_one, ← div_eq_mul_inv, le_div_iff₀ hn_pos]
      calc (n : ℝ) ^ d * Real.exp (-(n : ℝ)) * (n : ℝ)
          = (n : ℝ) ^ (d + 1) * Real.exp (-(n : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (Nat.factorial (d + 1) : ℝ) := hfac
    exact (mul_le_mul hpow_le hinv4 (by positivity) (by positivity)).trans hmul
  · simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop).const_mul _

private theorem tendsto_finset_sum_grh20 {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem tendsto_zero_of_rpow_neg_grh20 {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-α)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

/-- **`GRH20a.1` (Exponentially Perturbed GORZ All-Degree Hyperbolicity Bridge):**
    If `M_aux` satisfies the GORZ Gaussian moment expansion `(B, a, rem)` and `M` agrees with
    `M_aux` up to a `C * (1/4)^n` relative error, then `M` is eventually strictly positive and
    its degree-`d` Jensen polynomials are eventually hyperbolic! -/
theorem exp_perturbed_gorz_eventually_hyperbolic {M_aux M B : ℕ → ℝ} {a rem : ℕ → ℕ → ℝ} {d : ℕ}
    (hd : 1 ≤ d)
    (hMaux_pos : ∀ n : ℕ, 0 < M_aux n) (hB_pos : ∀ n : ℕ, 0 < B n)
    (hexp : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ d →
      M_aux (n + k) / (M_aux n * B n ^ k) = 1 + (∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r) + rem n k)
    (ha_lim : ∀ r ∈ Finset.Icc 1 d, Tendsto (fun n : ℕ => (n : ℝ) ^ ((r : ℝ) / 2) * a n r) atTop (𝓝 0))
    (hrem_lim : ∀ k : ℕ, k ≤ d → Tendsto (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / 2) * rem n k) atTop (𝓝 0))
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hpert : ∀ n : ℕ, |M n - M_aux n| ≤ C * (1 / 4 : ℝ) ^ n * M_aux n) :
    let γ : ℕ → ℝ := fun n => ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) * M n
    (∀ᶠ n : ℕ in atTop, 0 < M n) ∧
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly γ d n) := by
  dsimp only
  have h14_lim : Tendsto (fun n : ℕ => C * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    simpa using h0.const_mul C
  have h14_ev : ∀ᶠ n : ℕ in atTop, C * (1 / 4 : ℝ) ^ n ≤ 1 / 2 :=
    (h14_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  rw [Filter.eventually_atTop] at h14_ev
  obtain ⟨N₁_raw, hN₁_raw⟩ := h14_ev
  set N₁ := max N₁_raw 1
  have hN₁_ge : ∀ n : ℕ, N₁ ≤ n → C * (1 / 4 : ℝ) ^ n ≤ 1 / 2 := fun n hn =>
    hN₁_raw n (le_trans (le_max_left _ _) hn)
  have hM_ge_half : ∀ n : ℕ, N₁ ≤ n → (1 / 2 : ℝ) * M_aux n ≤ M n := fun n hn => by
    have h1 := (abs_le.mp (hpert n)).1
    have h2 : C * (1 / 4 : ℝ) ^ n * M_aux n ≤ (1 / 2 : ℝ) * M_aux n :=
      mul_le_mul_of_nonneg_right (hN₁_ge n hn) (hMaux_pos n).le
    linarith
  have hM_ev_pos : ∀ᶠ n : ℕ in atTop, 0 < M n :=
    (eventually_ge_atTop N₁).mono fun n hn =>
      lt_of_lt_of_le (mul_pos (by norm_num) (hMaux_pos n)) (hM_ge_half n hn)
  refine ⟨hM_ev_pos, ?_⟩
  let M' : ℕ → ℝ := fun n => if n < N₁ then M_aux n else M n
  have hM'_pos : ∀ n : ℕ, 0 < M' n := fun n => by
    dsimp only [M']; split_ifs with hlt
    · exact hMaux_pos n
    · exact lt_of_lt_of_le (mul_pos (by norm_num) (hMaux_pos n)) (hM_ge_half n (Nat.le_of_not_lt hlt))
  let rem' : ℕ → ℕ → ℝ := fun n k =>
    M' (n + k) / (M' n * B n ^ k) - (1 + ∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r)
  have hexp' : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ d →
      M' (n + k) / (M' n * B n ^ k) = 1 + (∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r) + rem' n k :=
    fun _ _ _ _ => by dsimp only [rem']; ring
  have hMaux_ratio_lim1 : ∀ k : ℕ, k ≤ d →
      Tendsto (fun n : ℕ => M_aux (n + k) / (M_aux n * B n ^ k)) atTop (𝓝 1) := fun k hkd => by
    have hsum0 : Tendsto (fun n : ℕ => ∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r) atTop (𝓝 0) := by
      have hz : (0 : ℝ) = ∑ _r ∈ Finset.Icc 1 d, (0 : ℝ) := by simp
      rw [hz]; refine tendsto_finset_sum_grh20 _ _ _ fun r hr => ?_
      have hr_pos : (0 : ℝ) < (r : ℝ) / 2 := by
        have h1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hr).1; linarith
      have hrew : ∀ᶠ n : ℕ in atTop, a n r * (k : ℝ) ^ r =
          (n : ℝ) ^ (-((r : ℝ) / 2)) * ((n : ℝ) ^ ((r : ℝ) / 2) * a n r) * (k : ℝ) ^ r := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [← mul_assoc ((n : ℝ) ^ (-((r : ℝ) / 2))), ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      simpa using ((tendsto_zero_of_rpow_neg_grh20 hr_pos).mul (ha_lim r hr)).mul_const ((k : ℝ) ^ r)
    have hr0 : Tendsto (fun n : ℕ => rem n k) atTop (𝓝 0) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith
      have hrew : ∀ᶠ n : ℕ in atTop, rem n k = (n : ℝ) ^ (-((d : ℝ) / 2)) * ((n : ℝ) ^ ((d : ℝ) / 2) * rem n k) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      simpa using (tendsto_zero_of_rpow_neg_grh20 hd_pos).mul (hrem_lim k hkd)
    refine Tendsto.congr' ((eventually_ge_atTop 1).mono fun n hn => (hexp n hn k hkd).symm) ?_
    simpa using (tendsto_const_nhds.add hsum0).add hr0
  have hrem'_lim : ∀ k : ℕ, k ≤ d → Tendsto (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / 2) * rem' n k) atTop (𝓝 0) := by
    intro k hkd
    have hdiff_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / 2) * (rem' n k - rem n k)) atTop (𝓝 0) := by
      have hbd_ratio : ∀ᶠ n : ℕ in atTop, M_aux (n + k) / (M_aux n * B n ^ k) ≤ 2 :=
        ((hMaux_ratio_lim1 k hkd).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h => h.le
      refine squeeze_zero_norm' (a := fun n : ℕ => (8 * C) * ((n : ℝ) ^ ((d : ℝ) / 2) * (1 / 4 : ℝ) ^ n)) ?_ ?_
      · filter_upwards [eventually_ge_atTop N₁, hbd_ratio] with n hn hrat
        have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hM'n : M' n = M n := by dsimp only [M']; simp only [not_lt.mpr hn, ↓reduceIte]
        have hM'nk : M' (n + k) = M (n + k) := by dsimp only [M']; simp only [show ¬ n + k < N₁ by lia, ↓reduceIte]
        set δ : ℕ → ℝ := fun m => M m / M_aux m - 1
        have hδ_le : ∀ m : ℕ, |δ m| ≤ C * (1 / 4 : ℝ) ^ m := fun m => by
          dsimp only [δ]
          rw [show M m / M_aux m - 1 = (M m - M_aux m) / M_aux m by field_simp [(hMaux_pos m).ne'],
            abs_div, abs_of_pos (hMaux_pos m), div_le_iff₀ (hMaux_pos m)]
          exact hpert m
        have h1δ_ge : (1 / 2 : ℝ) ≤ 1 + δ n := by
          have := (abs_le.mp (hδ_le n)).1; linarith [hN₁_ge n hn]
        have hrem_diff : rem' n k - rem n k =
            (M_aux (n + k) / (M_aux n * B n ^ k)) * ((δ (n + k) - δ n) / (1 + δ n)) := by
          dsimp only [rem']; rw [hM'n, hM'nk]
          have h1 := hexp n hn1 k hkd
          have hM_eq : ∀ m, M m = M_aux m * (1 + δ m) := fun m => by
            dsimp only [δ]; field_simp [(hMaux_pos m).ne']; ring
          have hsub : M (n + k) / (M n * B n ^ k) - M_aux (n + k) / (M_aux n * B n ^ k) =
              (M_aux (n + k) / (M_aux n * B n ^ k)) * ((δ (n + k) - δ n) / (1 + δ n)) := by
            rw [hM_eq (n + k), hM_eq n]
            field_simp [(hMaux_pos n).ne', (pow_pos (hB_pos n) k).ne', (by linarith : 1 + δ n ≠ 0)]
            ring
          linarith
        rw [hrem_diff, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
          abs_of_pos (div_pos (hMaux_pos (n + k)) (mul_pos (hMaux_pos n) (pow_pos (hB_pos n) k))),
          abs_div, abs_of_pos (by linarith : 0 < 1 + δ n)]
        have hδ_sub : |δ (n + k) - δ n| ≤ 2 * C * (1 / 4 : ℝ) ^ n := by
          have hpow_le : (1 / 4 : ℝ) ^ (n + k) ≤ (1 / 4 : ℝ) ^ n := by
            rw [pow_add]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
          have htri := abs_sub (δ (n + k)) (δ n)
          have h1 := hδ_le (n + k)
          have h2 := hδ_le n
          nlinarith
        have hfrac : |δ (n + k) - δ n| / (1 + δ n) ≤ 4 * C * (1 / 4 : ℝ) ^ n := by
          rw [div_le_iff₀ (by linarith : 0 < 1 + δ n)]
          have hnn : 0 ≤ C * (1 / 4 : ℝ) ^ n := by positivity
          nlinarith [hδ_sub, h1δ_ge, hnn]
        have hprod : (M_aux (n + k) / (M_aux n * B n ^ k)) * (|δ (n + k) - δ n| / (1 + δ n)) ≤
            8 * C * (1 / 4 : ℝ) ^ n :=
          (mul_le_mul hrat hfrac (by positivity) (by norm_num)).trans_eq (by ring)
        calc (n : ℝ) ^ ((d : ℝ) / 2) * ((M_aux (n + k) / (M_aux n * B n ^ k)) * (|δ (n + k) - δ n| / (1 + δ n)))
            ≤ (n : ℝ) ^ ((d : ℝ) / 2) * (8 * C * (1 / 4 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hn_pos.le _)
          _ = 8 * C * ((n : ℝ) ^ ((d : ℝ) / 2) * (1 / 4 : ℝ) ^ n) := by ring
      · simpa using (tendsto_rpow_mul_inv_four_pow d).const_mul (8 * C)
    have hrew : (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / 2) * rem' n k) =
        fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / 2) * rem n k + (n : ℝ) ^ ((d : ℝ) / 2) * (rem' n k - rem n k) := by
      ext n; ring
    rw [hrew]; simpa using (hrem_lim k hkd).add hdiff_lim
  obtain ⟨N₂, hN₂⟩ := (gorz_all_deg_eventually_hyperbolic hM'_pos hd hB_pos hexp' ha_lim hrem'_lim).2
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hj_eq : jensenPoly (fun m => ((Nat.factorial m : ℝ) / (Nat.factorial (2 * m) : ℝ)) * M' m) d n =
      jensenPoly (fun m => ((Nat.factorial m : ℝ) / (Nat.factorial (2 * m) : ℝ)) * M m) d n := by
    unfold jensenPoly
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnk : M' (n + k) = M (n + k) := by dsimp only [M']; simp only [show ¬ n + k < N₁ by lia, ↓reduceIte]
    dsimp only; rw [hnk]
  rw [← hj_eq]; exact hN₂ n hn2

private theorem hasDerivAt_piecewise_le {f g : ℝ → ℝ} {u₀ v : ℝ}
    (heq : f u₀ = g u₀) (hf : HasDerivAt f v u₀) (hg : HasDerivAt g v u₀) :
    HasDerivAt (fun u => if u ≤ u₀ then f u else g u) v u₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf hg ⊢
  rw [Metric.tendsto_nhdsWithin_nhds] at hf hg ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hf'⟩ := hf ε hε
  obtain ⟨δ₂, hδ₂, hg'⟩ := hg ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist => ?_⟩
  have h1 : dist t 0 < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : dist t 0 < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  simp only [le_refl, ↓reduceIte]
  by_cases hle : u₀ + t ≤ u₀
  · simp only [hle, ↓reduceIte]; exact hf' ht h1
  · simp only [hle, ↓reduceIte, heq]; exact hg' ht h2

/-- Helper 1: Constructs the globally `C²` log-concave glued cap `Φ_aux` agreeing with `Φ` on `[u₀, ∞)`. -/
private theorem tail_glued_cap_construct {Φ : ℝ → ℝ} {u₀ c_lo C_1 C_hi : ℝ}
    (hu₀ : 1 ≤ u₀) (hc_lo : 0 < c_lo) (hC1 : 0 < C_1) (hChi : 0 < C_hi)
    (hpos_tail : ∀ u : ℝ, u₀ ≤ u → 0 < Φ u)
    (hd1_tail : ∀ u : ℝ, u₀ ≤ u → HasDerivAt (fun t => Real.log (Φ t)) (deriv (fun t => Real.log (Φ t)) u) u)
    (hd2_tail : ∀ u : ℝ, u₀ ≤ u →
      HasDerivAt (deriv (fun t => Real.log (Φ t))) (iteratedDeriv 2 (fun t => Real.log (Φ t)) u) u)
    (hL1_np_tail : ∀ u : ℝ, u₀ ≤ u → deriv (fun t => Real.log (Φ t)) u ≤ 0)
    (hL2_lo_tail : ∀ u : ℝ, u₀ ≤ u → c_lo * Real.exp (2 * u) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) u)
    (hL1_hi_tail : ∀ u : ℝ, u₀ ≤ u → -deriv (fun t => Real.log (Φ t)) u ≤ C_1 * Real.exp (2 * u))
    (hL2_hi_tail : ∀ u : ℝ, u₀ ≤ u → -iteratedDeriv 2 (fun t => Real.log (Φ t)) u ≤ C_hi * Real.exp (2 * u))
    (hseam_lo : (1 / 3 : ℝ) * (-iteratedDeriv 2 (fun t => Real.log (Φ t)) u₀) ≤ -deriv (fun t => Real.log (Φ t)) u₀)
    (hseam_hi : -deriv (fun t => Real.log (Φ t)) u₀ ≤ (3 / 5 : ℝ) * (-iteratedDeriv 2 (fun t => Real.log (Φ t)) u₀)) :
    ∃ (Φ_aux : ℝ → ℝ) (c_lo' C_1' C_hi' : ℝ),
      0 < c_lo' ∧ 0 < C_1' ∧ 0 < C_hi' ∧
      (∀ u : ℝ, 0 < Φ_aux u) ∧ Continuous Φ_aux ∧ AntitoneOn Φ_aux (Set.Ici 0) ∧
      (∀ u : ℝ, u₀ ≤ u → Φ u = Φ_aux u) ∧
      (∀ u : ℝ, 0 ≤ u → HasDerivAt (fun t => Real.log (Φ_aux t)) (deriv (fun t => Real.log (Φ_aux t)) u) u) ∧
      (∀ u : ℝ, 0 ≤ u → HasDerivAt (deriv (fun t => Real.log (Φ_aux t))) (iteratedDeriv 2 (fun t => Real.log (Φ_aux t)) u) u) ∧
      deriv (fun t => Real.log (Φ_aux t)) 0 = 0 ∧
      (∀ u : ℝ, 0 ≤ u → deriv (fun t => Real.log (Φ_aux t)) u ≤ 0) ∧
      (∀ u : ℝ, 0 ≤ u → c_lo' * Real.exp (2 * u) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ_aux t)) u) ∧
      (∀ u : ℝ, 0 ≤ u → -deriv (fun t => Real.log (Φ_aux t)) u ≤ C_1' * Real.exp (2 * u)) ∧
      (∀ u : ℝ, 0 ≤ u → -iteratedDeriv 2 (fun t => Real.log (Φ_aux t)) u ≤ C_hi' * Real.exp (2 * u)) := by
  let L : ℝ → ℝ := fun t => Real.log (Φ t)
  set β : ℝ := -iteratedDeriv 2 L u₀
  set γ₀ : ℝ := -deriv L u₀
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity : 0 < c_lo * Real.exp (2 * u₀)) (hL2_lo_tail u₀ le_rfl)
  have hγ₀_pos : 0 < γ₀ := by linarith
  set r : ℝ := (1 / 4 : ℝ) * (1 - Real.exp (-4 * u₀))
  have hr_pos : 0 < r := by
    dsimp only [r]; have : Real.exp (-4 * u₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  have hr_lt : r < 1 / 4 := by dsimp only [r]; linarith [Real.exp_pos (-4 * u₀)]
  have hden_pos : 0 < u₀ - r := by linarith
  set A : ℝ := (γ₀ - r * β) / (u₀ - r)
  set B : ℝ := (u₀ * β - γ₀) / (u₀ - r)
  have hA_pos : 0 < A := div_pos (by nlinarith) hden_pos
  have hB_pos : 0 < B := div_pos (by nlinarith) hden_pos
  have hAB_eq : A + B = β := by dsimp only [A, B]; field_simp [hden_pos.ne']; ring
  have hAuBr_eq : A * u₀ + B * r = γ₀ := by dsimp only [A, B]; field_simp [hden_pos.ne']; ring
  let L_left : ℝ → ℝ := fun u =>
    L u₀ + (A / 2) * (u₀ ^ 2 - u ^ 2) + (B / 16) * (1 - Real.exp (4 * (u - u₀))) -
      (B / 4) * Real.exp (-4 * u₀) * (u₀ - u)
  let L1_left : ℝ → ℝ := fun u => -A * u - (B / 4) * (Real.exp (4 * (u - u₀)) - Real.exp (-4 * u₀))
  let L2_left : ℝ → ℝ := fun u => -(A + B * Real.exp (4 * (u - u₀)))
  have hL_left_d1 : ∀ u : ℝ, HasDerivAt L_left (L1_left u) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => (A / 2) * (u₀ ^ 2 - t ^ 2)) (-A * u) u :=
      (((hasDerivAt_pow 2 u).const_sub (u₀ ^ 2)).const_mul (A / 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => (B / 16) * (1 - Real.exp (4 * (t - u₀))))
        (-(B / 4) * Real.exp (4 * (u - u₀))) u := by
      have ha : HasDerivAt (fun t : ℝ => 4 * (t - u₀)) 4 u := by
        simpa using ((hasDerivAt_id u).sub_const u₀).const_mul 4
      exact ((ha.exp.const_sub 1).const_mul (B / 16)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => (B / 4) * Real.exp (-4 * u₀) * (u₀ - t))
        (-(B / 4) * Real.exp (-4 * u₀)) u :=
      (((hasDerivAt_id u).const_sub u₀).const_mul ((B / 4) * Real.exp (-4 * u₀))).congr_deriv (by ring)
    exact (((h1.const_add (L u₀)).add h2).sub h3).congr_deriv (by dsimp only [L1_left]; ring)
  have hL1_left_d2 : ∀ u : ℝ, HasDerivAt L1_left (L2_left u) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => -A * t) (-A) u := by simpa using (hasDerivAt_id u).const_mul (-A)
    have ha : HasDerivAt (fun t : ℝ => 4 * (t - u₀)) 4 u := by
      simpa using ((hasDerivAt_id u).sub_const u₀).const_mul 4
    have h2 : HasDerivAt (fun t : ℝ => (B / 4) * (Real.exp (4 * (t - u₀)) - Real.exp (-4 * u₀)))
        (B * Real.exp (4 * (u - u₀))) u :=
      ((ha.exp.sub_const _).const_mul (B / 4)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by dsimp only [L2_left]; ring)
  have hL_left_u0 : L_left u₀ = L u₀ := by dsimp only [L_left]; simp
  have hL1_left_u0 : L1_left u₀ = deriv L u₀ := by
    dsimp only [L1_left]; simp only [sub_self, mul_zero, Real.exp_zero]
    have hr' : 1 - Real.exp (-4 * u₀) = 4 * r := by dsimp only [r]; ring
    rw [hr']; linarith [hAuBr_eq]
  have hL2_left_u0 : L2_left u₀ = iteratedDeriv 2 L u₀ := by
    dsimp only [L2_left]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith [hAB_eq]
  let L_aux : ℝ → ℝ := fun u => if u ≤ u₀ then L_left u else L u
  let L1_aux : ℝ → ℝ := fun u => if u ≤ u₀ then L1_left u else deriv L u
  let L2_aux : ℝ → ℝ := fun u => if u ≤ u₀ then L2_left u else iteratedDeriv 2 L u
  let Φ_aux : ℝ → ℝ := fun u => Real.exp (L_aux u)
  have hL_aux_eq_log : (fun t => Real.log (Φ_aux t)) = L_aux := funext fun t => Real.log_exp _
  have hd1_aux : ∀ u : ℝ, HasDerivAt L_aux (L1_aux u) u := fun u => by
    rcases lt_trichotomy u u₀ with hlt | heq | hgt
    · have hev : L_aux =ᶠ[𝓝 u] L_left :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht => by dsimp only [L_aux]; simp only [le_of_lt ht, ↓reduceIte]
      have h1 : L1_aux u = L1_left u := by dsimp only [L1_aux]; simp only [hlt.le, ↓reduceIte]
      rw [h1]; exact (hL_left_d1 u).congr_of_eventuallyEq hev
    · rw [heq]
      have h1 : L1_aux u₀ = deriv L u₀ := by dsimp only [L1_aux]; simp only [le_rfl, ↓reduceIte, hL1_left_u0]
      rw [h1]; exact hasDerivAt_piecewise_le hL_left_u0 (hL1_left_u0 ▸ hL_left_d1 u₀) (hd1_tail u₀ le_rfl)
    · have hev : L_aux =ᶠ[𝓝 u] L :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => by dsimp only [L_aux]; simp only [not_le.mpr ht, ↓reduceIte]
      have h1 : L1_aux u = deriv L u := by dsimp only [L1_aux]; simp only [not_le.mpr hgt, ↓reduceIte]
      rw [h1]; exact (hd1_tail u hgt.le).congr_of_eventuallyEq hev
  have hderiv_aux_eq : deriv L_aux = L1_aux := funext fun u => (hd1_aux u).deriv
  have hd2_aux : ∀ u : ℝ, HasDerivAt L1_aux (L2_aux u) u := fun u => by
    rcases lt_trichotomy u u₀ with hlt | heq | hgt
    · have hev : L1_aux =ᶠ[𝓝 u] L1_left :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht => by dsimp only [L1_aux]; simp only [le_of_lt ht, ↓reduceIte]
      have h1 : L2_aux u = L2_left u := by dsimp only [L2_aux]; simp only [hlt.le, ↓reduceIte]
      rw [h1]; exact (hL1_left_d2 u).congr_of_eventuallyEq hev
    · rw [heq]
      have h1 : L2_aux u₀ = iteratedDeriv 2 L u₀ := by dsimp only [L2_aux]; simp only [le_rfl, ↓reduceIte, hL2_left_u0]
      rw [h1]; exact hasDerivAt_piecewise_le hL1_left_u0 (hL2_left_u0 ▸ hL1_left_d2 u₀) (hd2_tail u₀ le_rfl)
    · have hev : L1_aux =ᶠ[𝓝 u] deriv L :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => by dsimp only [L1_aux]; simp only [not_le.mpr ht, ↓reduceIte]
      have h1 : L2_aux u = iteratedDeriv 2 L u := by dsimp only [L2_aux]; simp only [not_le.mpr hgt, ↓reduceIte]
      rw [h1]; exact (hd2_tail u hgt.le).congr_of_eventuallyEq hev
  have hiter2_aux_eq : iteratedDeriv 2 L_aux = L2_aux := funext fun u => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hderiv_aux_eq]; exact (hd2_aux u).deriv
  set c_lo' : ℝ := min c_lo (A * Real.exp (-2 * u₀))
  set C_1' : ℝ := max C_1 γ₀
  set C_hi' : ℝ := max C_hi β
  have hL1_aux_np : ∀ u : ℝ, 0 ≤ u → L1_aux u ≤ 0 := fun u hu => by
    dsimp only [L1_aux]; split_ifs with hle
    · dsimp only [L1_left]
      have he : Real.exp (-4 * u₀) ≤ Real.exp (4 * (u - u₀)) := Real.exp_le_exp.mpr (by linarith)
      nlinarith
    · exact hL1_np_tail u (le_of_not_ge hle)
  have hΦ_aux_cont : Continuous Φ_aux :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun u => (hd1_aux u).continuousAt)
  have hΦ_aux_anti : AntitoneOn Φ_aux (Set.Ici 0) := by
    have hL_anti : AntitoneOn L_aux (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (continuousOn_of_forall_continuousAt fun u _ => (hd1_aux u).continuousAt)
        (fun u _ => (hd1_aux u).differentiableAt.differentiableWithinAt)
        fun u hu => by rw [hderiv_aux_eq]; exact hL1_aux_np u (le_of_lt (by simpa [interior_Ici] using hu))
    exact fun x hx y hy hxy => Real.exp_le_exp.mpr (hL_anti hx hy hxy)
  refine ⟨Φ_aux, c_lo', C_1', C_hi', lt_min hc_lo (by positivity), lt_of_lt_of_le hC1 (le_max_left _ _),
    lt_of_lt_of_le hChi (le_max_left _ _), fun _ => Real.exp_pos _, hΦ_aux_cont, hΦ_aux_anti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; dsimp only [Φ_aux, L_aux]
    rcases eq_or_lt_of_le hu with rfl | hgt
    · simp only [le_rfl, ↓reduceIte, hL_left_u0]; exact (Real.exp_log (hpos_tail u₀ le_rfl)).symm
    · simp only [not_le.mpr hgt, ↓reduceIte]; exact (Real.exp_log (hpos_tail u hu)).symm
  · intro u _; rw [hL_aux_eq_log, hderiv_aux_eq]; exact hd1_aux u
  · intro u _; rw [hL_aux_eq_log, hderiv_aux_eq, hiter2_aux_eq]; exact hd2_aux u
  · rw [hL_aux_eq_log, hderiv_aux_eq]; dsimp only [L1_aux, L1_left]
    simp only [show (0 : ℝ) ≤ u₀ by linarith, ↓reduceIte]; simp
  · intro u hu; rw [hL_aux_eq_log, hderiv_aux_eq]; exact hL1_aux_np u hu
  · intro u hu; rw [hL_aux_eq_log, hiter2_aux_eq]; dsimp only [L2_aux]; split_ifs with hle
    · dsimp only [L2_left]
      have he : Real.exp (-2 * u₀) * Real.exp (2 * u) ≤ 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
      have h1 : c_lo' * Real.exp (2 * u) ≤ A * (Real.exp (-2 * u₀) * Real.exp (2 * u)) := by
        dsimp only [c_lo']
        have := mul_le_mul_of_nonneg_right (min_le_right c_lo (A * Real.exp (-2 * u₀))) (Real.exp_pos (2 * u)).le
        linarith
      nlinarith [Real.exp_pos (4 * (u - u₀))]
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
        (hL2_lo_tail u (le_of_not_ge hle))
  · intro u hu; rw [hL_aux_eq_log, hderiv_aux_eq]; dsimp only [L1_aux]; split_ifs with hle
    · dsimp only [L1_left]
      have he : Real.exp (4 * (u - u₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1 : A * u + (B / 4) * (Real.exp (4 * (u - u₀)) - Real.exp (-4 * u₀)) ≤ γ₀ := by
        have hr' : (1 / 4 : ℝ) * (1 - Real.exp (-4 * u₀)) = r := rfl
        have hAu : A * u ≤ A * u₀ := mul_le_mul_of_nonneg_left hle hA_pos.le
        nlinarith [hAuBr_eq, hr']
      have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
      have hC : γ₀ ≤ C_1' := le_max_right _ _
      nlinarith
    · exact (hL1_hi_tail u (le_of_not_ge hle)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · intro u hu; rw [hL_aux_eq_log, hiter2_aux_eq]; dsimp only [L2_aux]; split_ifs with hle
    · dsimp only [L2_left]
      have he : Real.exp (4 * (u - u₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1 : A + B * Real.exp (4 * (u - u₀)) ≤ β := by nlinarith [hAB_eq]
      have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
      have hC : β ≤ C_hi' := le_max_right _ _
      nlinarith
    · exact (hL2_hi_tail u (le_of_not_ge hle)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Helper 2: Proves the uniform `4^{-n}` moment perturbation bound for any glued pair `(Φ, Φ_aux)`. -/
private theorem tail_glued_perturbation_bound {Φ Φ_aux : ℝ → ℝ} {u₀ c_lo' C_1' : ℝ}
    (hu₀ : 1 ≤ u₀) (hc_lo' : 0 < c_lo') (hC_1' : 0 < C_1')
    (hcont_pre : ContinuousOn Φ (Set.Icc 0 u₀))
    (hpos_aux : ∀ u : ℝ, 0 < Φ_aux u) (hcont_aux : Continuous Φ_aux)
    (hanti_aux : AntitoneOn Φ_aux (Set.Ici 0)) (heq_tail : ∀ u : ℝ, u₀ ≤ u → Φ u = Φ_aux u)
    (hd1_aux : ∀ u : ℝ, 0 ≤ u → HasDerivAt (fun t => Real.log (Φ_aux t)) (deriv (fun t => Real.log (Φ_aux t)) u) u)
    (hd2_aux : ∀ u : ℝ, 0 ≤ u → HasDerivAt (deriv (fun t => Real.log (Φ_aux t))) (iteratedDeriv 2 (fun t => Real.log (Φ_aux t)) u) u)
    (hL1_0 : deriv (fun t => Real.log (Φ_aux t)) 0 = 0)
    (hL1_np : ∀ u : ℝ, 0 ≤ u → deriv (fun t => Real.log (Φ_aux t)) u ≤ 0)
    (hL2_lo : ∀ u : ℝ, 0 ≤ u → c_lo' * Real.exp (2 * u) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ_aux t)) u)
    (hL1_hi : ∀ u : ℝ, 0 ≤ u → -deriv (fun t => Real.log (Φ_aux t)) u ≤ C_1' * Real.exp (2 * u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u) - (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ_aux u)| ≤
        C * (1 / 4 : ℝ) ^ n * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ_aux u) := by
  let L_aux : ℝ → ℝ := fun t => Real.log (Φ_aux t)
  have hL1_lo' := (logConcave_kernel_cov_and_mode hc_lo' hC_1' (fun u _ => hpos_aux u)
    hd1_aux hd2_aux hL1_0 hL1_np hL2_lo hL1_hi).1
  have hΦ_aux_int : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * n) * Φ_aux u) (Set.Ioi (0 : ℝ)) := by
    intro n
    have hL_sq : ∀ u : ℝ, 0 ≤ u → L_aux u ≤ L_aux 0 - (c_lo' / 2) * u ^ 2 := fun u hu => by
      have hanti : AntitoneOn (fun t => L_aux t + (c_lo' / 2) * t ^ 2) (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (continuousOn_of_forall_continuousAt fun t ht =>
            ((hd1_aux t (Set.mem_Ici.mp ht)).add ((hasDerivAt_pow 2 t).const_mul (c_lo' / 2))).continuousAt)
          (fun t ht => ((hd1_aux t (le_of_lt (by simpa [interior_Ici] using ht))).add
            ((hasDerivAt_pow 2 t).const_mul (c_lo' / 2))).differentiableAt.differentiableWithinAt)
          fun t ht => by
            have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
            have hd : HasDerivAt (fun s => L_aux s + (c_lo' / 2) * s ^ 2) (deriv L_aux t + c_lo' * t) t :=
              ((hd1_aux t ht0).add ((hasDerivAt_pow 2 t).const_mul (c_lo' / 2))).congr_deriv (by ring)
            rw [hd.deriv]
            have h1 := hL1_lo' t ht0
            have he : 2 * t ≤ Real.exp (2 * t) - 1 := by linarith [Real.add_one_le_exp (2 * t)]
            nlinarith
      have h0 := hanti le_rfl hu hu; dsimp only at h0; ring_nf at h0 ⊢; linarith
    have hdom_int : IntegrableOn (fun u : ℝ => (Φ_aux 0 * Real.exp (1 / 2)) *
        (|u| ^ (2 * n) * Real.exp (-Real.sqrt (c_lo' / 2) * |u|))) (Set.Ioi (0 : ℝ)) :=
      ((integrable_and_integral_abs_pow_exp_neg (2 * n) (Real.sqrt_pos.mpr (by positivity))).2.2.1.const_mul _).integrableOn
    refine hdom_int.mono' (((continuous_pow (2 * n)).mul hcont_aux).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 _) (hpos_aux u).le), abs_of_nonneg hu0]
    have h1 : Φ_aux u ≤ Φ_aux 0 * Real.exp (-(c_lo' / 2) * u ^ 2) := by
      have h2 := Real.exp_le_exp.mpr (hL_sq u hu0)
      rw [Real.exp_log (hpos_aux u), Real.exp_sub, Real.exp_log (hpos_aux 0), div_eq_mul_inv, ← Real.exp_neg] at h2
      simpa [neg_mul] using h2
    have h2 : Real.exp (-(c_lo' / 2) * u ^ 2) ≤ Real.exp (1 / 2) * Real.exp (-Real.sqrt (c_lo' / 2) * u) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (Real.sqrt (c_lo' / 2) * u - 1) ^ 2 := sq_nonneg _
      have hsr : (Real.sqrt (c_lo' / 2)) ^ 2 = c_lo' / 2 := Real.sq_sqrt (by positivity)
      nlinarith
    calc u ^ (2 * n) * Φ_aux u
        ≤ u ^ (2 * n) * (Φ_aux 0 * (Real.exp (1 / 2) * Real.exp (-Real.sqrt (c_lo' / 2) * u))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (hpos_aux 0).le)) (pow_nonneg hu0 _)
      _ = Φ_aux 0 * Real.exp (1 / 2) * (u ^ (2 * n) * Real.exp (-Real.sqrt (c_lo' / 2) * u)) := by ring
  obtain ⟨K₀, hK₀_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_pre.sub hcont_aux.continuousOn)
  set K_pre : ℝ := max K₀ 0
  set C_pert : ℝ := (K_pre * u₀) / Φ_aux (2 * u₀ + 1)
  have hC_pert_nn : 0 ≤ C_pert := div_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (hpos_aux _).le
  refine ⟨C_pert, hC_pert_nn, fun n => ?_⟩
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 u₀ ∪ Set.Ioi u₀ := (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) u₀) (Set.Ioi u₀) := Set.Ioc_disjoint_Ioi_same
  have h_aux_ioc : IntegrableOn (fun u : ℝ => u ^ (2 * n) * Φ_aux u) (Set.Ioc 0 u₀) :=
    ((continuous_pow (2 * n)).mul hcont_aux).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h_aux_ioi : IntegrableOn (fun u : ℝ => u ^ (2 * n) * Φ_aux u) (Set.Ioi u₀) :=
    (hΦ_aux_int n).mono_set (Set.Ioi_subset_Ioi (by linarith))
  have h_phi_ioc : IntegrableOn (fun u : ℝ => u ^ (2 * n) * Φ u) (Set.Ioc 0 u₀) :=
    ((continuous_pow (2 * n)).continuousOn.mul hcont_pre).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h_phi_ioi : IntegrableOn (fun u : ℝ => u ^ (2 * n) * Φ u) (Set.Ioi u₀) :=
    h_aux_ioi.congr_fun (fun u hu => by rw [heq_tail u (Set.mem_Ioi.mp hu).le]) measurableSet_Ioi
  have hM_split := setIntegral_union hdisj measurableSet_Ioi h_phi_ioc h_phi_ioi
  have hMaux_split := setIntegral_union hdisj measurableSet_Ioi h_aux_ioc h_aux_ioi
  rw [← hunion] at hM_split hMaux_split
  have htail_eq : (∫ u in Set.Ioi u₀, u ^ (2 * n) * Φ u) = ∫ u in Set.Ioi u₀, u ^ (2 * n) * Φ_aux u :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [heq_tail u (Set.mem_Ioi.mp hu).le]
  have hsub_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u) - (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ_aux u) =
      ∫ u in Set.Ioc 0 u₀, u ^ (2 * n) * (Φ u - Φ_aux u) := by
    rw [hM_split, hMaux_split, htail_eq, add_sub_add_right_eq_sub, ← integral_sub h_phi_ioc h_aux_ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => by ring
  have hdiff_ub : |(∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u) - (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ_aux u)| ≤
      (K_pre * u₀) * u₀ ^ (2 * n) := by
    rw [hsub_eq, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) u₀, ‖u ^ (2 * n) * (Φ u - Φ_aux u)‖ ≤ K_pre * u₀ ^ (2 * n) := fun u hu => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu.1.le _)]
      have hK := (hK₀_bd u ⟨hu.1.le, hu.2⟩).trans (le_max_left K₀ 0)
      have hup : u ^ (2 * n) ≤ u₀ ^ (2 * n) := pow_le_pow_left₀ hu.1.le hu.2 (2 * n)
      calc u ^ (2 * n) * ‖Φ u - Φ_aux u‖ ≤ u₀ ^ (2 * n) * K_pre :=
            mul_le_mul hup hK (norm_nonneg _) (by positivity)
        _ = K_pre * u₀ ^ (2 * n) := by ring
    have hmono := setIntegral_mono_on (h_phi_ioc.sub h_aux_ioc).norm
      (integrableOn_const (C := K_pre * u₀ ^ (2 * n)) (by simp))
      measurableSet_Ioc fun u hu => by
        change ‖u ^ (2 * n) * Φ u - u ^ (2 * n) * Φ_aux u‖ ≤ K_pre * u₀ ^ (2 * n)
        rw [← mul_sub]; exact hpt u hu
    have hrew : (∫ u in Set.Ioc (0 : ℝ) u₀, ‖u ^ (2 * n) * (Φ u - Φ_aux u)‖) =
        ∫ u in Set.Ioc (0 : ℝ) u₀, ‖((fun x => x ^ (2 * n) * Φ x) - fun x => x ^ (2 * n) * Φ_aux x) u‖ :=
      setIntegral_congr_fun measurableSet_Ioc fun u _ => by
        change ‖u ^ (2 * n) * (Φ u - Φ_aux u)‖ = ‖u ^ (2 * n) * Φ u - u ^ (2 * n) * Φ_aux u‖
        rw [mul_sub]
    rw [hrew]; refine hmono.trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
  have hMaux_lb : Φ_aux (2 * u₀ + 1) * ((4 : ℝ) ^ n * u₀ ^ (2 * n)) ≤
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ_aux u := by
    have hsub_set : Set.Icc (2 * u₀) (2 * u₀ + 1) ⊆ Set.Ioi (0 : ℝ) := fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1])
    have hpt : ∀ u ∈ Set.Icc (2 * u₀) (2 * u₀ + 1),
        Φ_aux (2 * u₀ + 1) * (2 * u₀) ^ (2 * n) ≤ u ^ (2 * n) * Φ_aux u := fun u hu => by
      have h1 : (2 * u₀) ^ (2 * n) ≤ u ^ (2 * n) := pow_le_pow_left₀ (by linarith) hu.1 (2 * n)
      have h2 : Φ_aux (2 * u₀ + 1) ≤ Φ_aux u :=
        hanti_aux (Set.mem_Ici.mpr (by linarith [hu.1])) (Set.mem_Ici.mpr (by linarith)) hu.2
      calc Φ_aux (2 * u₀ + 1) * (2 * u₀) ^ (2 * n)
          = (2 * u₀) ^ (2 * n) * Φ_aux (2 * u₀ + 1) := by ring
        _ ≤ u ^ (2 * n) * Φ_aux u := mul_le_mul h1 h2 (hpos_aux _).le (pow_nonneg (by linarith [hu.1]) _)
    have h2u : (2 * u₀) ^ (2 * n) = (4 : ℝ) ^ n * u₀ ^ (2 * n) := by rw [mul_pow, pow_mul]; norm_num
    calc Φ_aux (2 * u₀ + 1) * ((4 : ℝ) ^ n * u₀ ^ (2 * n))
        = ((2 * u₀ + 1) - 2 * u₀) * (Φ_aux (2 * u₀ + 1) * (2 * u₀) ^ (2 * n)) := by rw [h2u]; ring
      _ = ∫ _u in Set.Icc (2 * u₀) (2 * u₀ + 1), Φ_aux (2 * u₀ + 1) * (2 * u₀) ^ (2 * n) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      _ ≤ ∫ u in Set.Icc (2 * u₀) (2 * u₀ + 1), u ^ (2 * n) * Φ_aux u :=
          setIntegral_mono_on (integrableOn_const (by simp)) ((hΦ_aux_int n).mono_set hsub_set) measurableSet_Icc hpt
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ_aux u := setIntegral_mono_set (hΦ_aux_int n)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos_aux u).le)
          (Eventually.of_forall hsub_set)
  have h4cancel : (1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hstep : C_pert * (1 / 4 : ℝ) ^ n * (Φ_aux (2 * u₀ + 1) * ((4 : ℝ) ^ n * u₀ ^ (2 * n))) =
      (K_pre * u₀) * u₀ ^ (2 * n) := by
    dsimp only [C_pert]
    calc (K_pre * u₀ / Φ_aux (2 * u₀ + 1)) * (1 / 4 : ℝ) ^ n * (Φ_aux (2 * u₀ + 1) * ((4 : ℝ) ^ n * u₀ ^ (2 * n)))
        = (K_pre * u₀ / Φ_aux (2 * u₀ + 1) * Φ_aux (2 * u₀ + 1)) * ((1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n) * u₀ ^ (2 * n) := by ring
      _ = (K_pre * u₀) * u₀ ^ (2 * n) := by rw [div_mul_cancel₀ _ (hpos_aux _).ne', h4cancel, mul_one]
  exact hdiff_ub.trans (hstep ▸ mul_le_mul_of_nonneg_left hMaux_lb (by positivity))

/-- **`GRH20a.2` (Universal Tail-Glued Log-Concave All-Degree GORZ Theorem):**
    For ANY kernel `Φ : ℝ → ℝ` continuous on `[0, u₀]` (`u₀ ≥ 1`, sign unrestricted on `[0, u₀]`!)
    and strictly positive `C²` on `[u₀, ∞)` satisfying the two-sided exponential curvature bounds
    and seam ratio `(1/3)(-L''(u₀)) ≤ -L'(u₀) ≤ (3/5)(-L''(u₀))`:
    its Pólya–Jensen sequence `γ n = (n! / (2n)!) * ∫_{u > 0} u^{2n} Φ(u) du` satisfies
    `∀ d ≥ 1, ∃ N₀ : ℕ, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly γ d n)`! -/
theorem tail_logConcave_expCurvature_kernel_gorz {Φ : ℝ → ℝ} {u₀ c_lo C_1 C_hi : ℝ}
    (hu₀ : 1 ≤ u₀) (hc_lo : 0 < c_lo) (hC1 : 0 < C_1) (hChi : 0 < C_hi)
    (hcont_pre : ContinuousOn Φ (Set.Icc 0 u₀))
    (hpos_tail : ∀ u : ℝ, u₀ ≤ u → 0 < Φ u)
    (hd1_tail : ∀ u : ℝ, u₀ ≤ u → HasDerivAt (fun t => Real.log (Φ t)) (deriv (fun t => Real.log (Φ t)) u) u)
    (hd2_tail : ∀ u : ℝ, u₀ ≤ u →
      HasDerivAt (deriv (fun t => Real.log (Φ t))) (iteratedDeriv 2 (fun t => Real.log (Φ t)) u) u)
    (hL1_np_tail : ∀ u : ℝ, u₀ ≤ u → deriv (fun t => Real.log (Φ t)) u ≤ 0)
    (hL2_lo_tail : ∀ u : ℝ, u₀ ≤ u → c_lo * Real.exp (2 * u) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) u)
    (hL1_hi_tail : ∀ u : ℝ, u₀ ≤ u → -deriv (fun t => Real.log (Φ t)) u ≤ C_1 * Real.exp (2 * u))
    (hL2_hi_tail : ∀ u : ℝ, u₀ ≤ u → -iteratedDeriv 2 (fun t => Real.log (Φ t)) u ≤ C_hi * Real.exp (2 * u))
    (hseam_lo : (1 / 3 : ℝ) * (-iteratedDeriv 2 (fun t => Real.log (Φ t)) u₀) ≤ -deriv (fun t => Real.log (Φ t)) u₀)
    (hseam_hi : -deriv (fun t => Real.log (Φ t)) u₀ ≤ (3 / 5 : ℝ) * (-iteratedDeriv 2 (fun t => Real.log (Φ t)) u₀)) :
    let γ : ℕ → ℝ := fun n =>
      ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u
    ∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly γ d n) := by
  dsimp only
  obtain ⟨Φ_aux, c_lo', C_1', C_hi', hc_lo', hC_1', hC_hi', hpos_aux, hcont_aux, hanti_aux,
    heq_tail, hd1_aux, hd2_aux, hL1_0, hL1_np, hL2_lo, hL1_hi, hL2_hi⟩ :=
    tail_glued_cap_construct hu₀ hc_lo hC1 hChi hpos_tail hd1_tail hd2_tail hL1_np_tail
      hL2_lo_tail hL1_hi_tail hL2_hi_tail hseam_lo hseam_hi
  obtain ⟨C_pert, hC_pert_nn, hpert⟩ :=
    tail_glued_perturbation_bound hu₀ hc_lo' hC_1' hcont_pre hpos_aux hcont_aux hanti_aux
      heq_tail hd1_aux hd2_aux hL1_0 hL1_np hL2_lo hL1_hi
  intro d hd
  obtain ⟨B_seq, a_seq, rem_seq, hMaux_pos, hB_seq_pos, hexp, ha_lim, hrem_lim⟩ :=
    logConcave_expCurvature_kernel_gorz_data hc_lo' hC_1' hC_hi' (fun u _ => hpos_aux u)
      hd1_aux hd2_aux hL1_0 hL1_np hL2_lo hL1_hi hL2_hi d hd
  exact (exp_perturbed_gorz_eventually_hyperbolic hd hMaux_pos hB_seq_pos hexp ha_lim hrem_lim hC_pert_nn hpert).2

end

#print axioms exp_perturbed_gorz_eventually_hyperbolic
#print axioms tail_logConcave_expCurvature_kernel_gorz

end ExactFlickerTheorem.RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine
