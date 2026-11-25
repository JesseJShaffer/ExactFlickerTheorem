module

public import RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteLimitGORZBridge

open Complex Polynomial Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine

@[expose] public section

/-!
# `GRH19b.1b` (Option A): Universal All-Degree (`∀ d ≥ 1`) GORZ Hermite-Limit Hyperbolicity Bridge

Proves `gorz_all_deg_eventually_hyperbolic`: any positive moment sequence `M` whose
mode-rescaled moment ratios `M (n + k) / (M n * B n ^ k)` have a `o(n^{-r/2})` polynomial
expansion up to degree `d` has rescaled degree-`d` Jensen polynomials converging
coefficient-by-coefficient to `hermiteProbPoly d` and therefore unconditionally hyperbolic
for all sufficiently large `n`.
-/

-- ============================================================================
-- SECTION 3: UNIVERSAL ALL-DEGREE GORZ HERMITE-LIMIT HYPERBOLICITY THEOREM
-- ============================================================================

private theorem tendsto_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem rpow_mul_div_pow {x : ℝ} (hx : 0 < x) (a : ℝ) (m : ℕ) (c : ℝ) :
    x ^ a * (c / x ^ m) = c * x ^ (a - (m : ℝ)) := by
  rw [← Real.rpow_natCast x m, Real.rpow_sub hx]; ring

private theorem coeff_finset_sum_poly' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

private theorem natDegree_finset_sum_le_of_forall' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (B : ℕ)
    (hB : ∀ i ∈ s, (f i).natDegree ≤ B) : (∑ i ∈ s, f i).natDegree ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hB a (Finset.mem_cons_self _ _)) (ih fun i hi => hB i (Finset.mem_cons_of_mem hi)))

/-- Rescaled degree-`d` Jensen polynomial `Ĵ^{d,n}(X) = n^{d/2} * γ_n^{-1} * J^{d,n}((X/√n - 1) / A_n)`. -/
noncomputable def rescaledJensenPoly (γ A : ℕ → ℝ) (d n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C ((n : ℝ) ^ ((d : ℝ) / 2) * (d.choose k : ℝ) * (γ (n + k) / (γ n * A n ^ k))) *
      (Polynomial.C (1 / Real.sqrt (n : ℝ)) * Polynomial.X - 1) ^ k

/-- Real-affine invariance of `IsHyperbolicRealPoly`: if `rescaledJensenPoly γ A d n` is hyperbolic
    (with `0 < γ n`, `0 < A n`, `1 ≤ n`), then `jensenPoly γ d n` is hyperbolic! -/
private theorem isHyperbolic_jensen_of_rescaled {γ A : ℕ → ℝ} {d n : ℕ}
    (hn : 1 ≤ n) (hγ : 0 < γ n) (hA : 0 < A n)
    (hhyp : IsHyperbolicRealPoly (rescaledJensenPoly γ A d n)) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  intro z hz
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  set w : ℂ := ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * (((A n : ℝ) : ℂ) * z + 1)
  have hlin : ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * w - 1 = ((A n : ℝ) : ℂ) * z := by
    dsimp only [w]; push_cast; field_simp [hsn_pos.ne']; ring
  have haev : Polynomial.aeval w (rescaledJensenPoly γ A d n) =
      (((n : ℝ) ^ ((d : ℝ) / 2) / γ n : ℝ) : ℂ) * Polynomial.aeval z (jensenPoly γ d n) := by
    unfold rescaledJensenPoly jensenPoly
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
      Complex.coe_algebraMap, hlin]
    rw [mul_pow]; push_cast
    have hA_ne : ((A n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    have hγ_ne : ((γ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    field_simp [hA_ne, hγ_ne]
  have hw0 : Polynomial.aeval w (rescaledJensenPoly γ A d n) = 0 := by rw [haev, hz, mul_zero]
  have hw_im : w.im = 0 := hhyp w hw0
  dsimp only [w] at hw_im
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.one_im,
    add_zero, zero_mul, Complex.add_re, Complex.one_re] at hw_im
  have hprod : Real.sqrt (n : ℝ) * (A n * z.im) = 0 := by linarith
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hsn_pos.ne')).resolve_left hA.ne')

private theorem rpow_half_nat_eq_sqrt_pow (n k : ℕ) (_hn : 1 ≤ n) :
    (n : ℝ) ^ ((k : ℝ) / 2) = (Real.sqrt (n : ℝ)) ^ k := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; congr 1; ring

private theorem tendsto_zero_of_rpow_neg {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_neg_atTop hα
  exact h1.comp tendsto_natCast_atTop_atTop

/-- **`GRH19b.2` (Universal All-Degree GORZ Coefficient Convergence & Eventual Hyperbolicity):**
    Let `M : ℕ → ℝ` be positive (`∀ n, 0 < M n`) and `γ n = (n! / (2n)!) * M n`.
    Fix ANY degree `d ≥ 1`. Suppose there exist `B : ℕ → ℝ` (`0 < B n`), `a : ℕ → ℕ → ℝ`, and
    `rem : ℕ → ℕ → ℝ` such that:
    1. For every `n ≥ 1` and `k ≤ d`:
       `M (n + k) / (M n * B n ^ k) = 1 + ∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r + rem n k`;
    2. For every `r ∈ Finset.Icc 1 d`: `Tendsto (fun n => (n : ℝ) ^ ((r : ℝ) / 2) * a n r) atTop (𝓝 0)`;
    3. For every `k ≤ d`: `Tendsto (fun n => (n : ℝ) ^ ((d : ℝ) / 2) * rem n k) atTop (𝓝 0)`.
    **THEN** (with `A n = B n / (4n)`):
    - Every coefficient `j ≤ d` of `rescaledJensenPoly γ A d n` converges to `(hermiteProbPoly d).coeff j`;
    - **Unconditional Eventual Hyperbolicity:** `∃ N₀ : ℕ, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly γ d n)`! -/
theorem gorz_all_deg_eventually_hyperbolic {M : ℕ → ℝ} (hM_pos : ∀ n : ℕ, 0 < M n)
    {d : ℕ} (hd : 1 ≤ d) {B : ℕ → ℝ} (hB_pos : ∀ n : ℕ, 0 < B n)
    {a rem : ℕ → ℕ → ℝ}
    (hexp : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ d →
      M (n + k) / (M n * B n ^ k) = 1 + (∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r) + rem n k)
    (ha_lim : ∀ r ∈ Finset.Icc 1 d, Tendsto (fun n : ℕ => (n : ℝ) ^ ((r : ℝ) / 2) * a n r) atTop (𝓝 0))
    (hrem_lim : ∀ k : ℕ, k ≤ d → Tendsto (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / 2) * rem n k) atTop (𝓝 0)) :
    let γ : ℕ → ℝ := fun m => (Nat.factorial m : ℝ) / (Nat.factorial (2 * m) : ℝ) * M m
    let A : ℕ → ℝ := fun n => B n / (4 * (n : ℝ))
    (∀ j : ℕ, j ≤ d → Tendsto (fun n : ℕ => (rescaledJensenPoly γ A d n).coeff j) atTop
      (𝓝 ((hermiteProbPoly d).coeff j))) ∧
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly γ d n) := by
  dsimp only
  set γ : ℕ → ℝ := fun m => (Nat.factorial m : ℝ) / (Nat.factorial (2 * m) : ℝ) * M m
  set A : ℕ → ℝ := fun n => B n / (4 * (n : ℝ))
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n =>
    mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (hM_pos n)
  obtain ⟨hPoly, hP0, hPdeg, hfact_bd⟩ := factRatio_hPoly_expansion d
  -- Coefficient `j ≤ d` of `rescaledJensenPoly γ A d n`
  have hcoeff_formula : ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, j ≤ d →
      (rescaledJensenPoly γ A d n).coeff j =
        (n : ℝ) ^ (((d - j : ℕ) : ℝ) / 2) *
          ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
            (factRatio n k * (M (n + k) / (M n * B n ^ k))) := by
    intro n hn j hjd
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hratio : ∀ k : ℕ, γ (n + k) / (γ n * A n ^ k) = factRatio n k * (M (n + k) / (M n * B n ^ k)) := fun k => by
      have h1 := gamma_ratio_eq_factRatio_mul_momentRatio M n k hn (hM_pos n).ne'
      dsimp only [γ, A] at h1 ⊢
      have hBk : (B n / (4 * (n : ℝ))) ^ k = (1 / (4 * (n : ℝ))) ^ k * B n ^ k := by rw [div_pow, one_div, inv_pow]; ring
      rw [hBk, ← mul_assoc, ← div_div, h1]; field_simp [(hB_pos n).ne', (hM_pos n).ne']
    unfold rescaledJensenPoly
    rw [coeff_finset_sum_poly']
    have hterm : ∀ k ∈ Finset.range (d + 1),
        (Polynomial.C ((n : ℝ) ^ ((d : ℝ) / 2) * (d.choose k : ℝ) * (γ (n + k) / (γ n * A n ^ k))) *
          (Polynomial.C (1 / Real.sqrt (n : ℝ)) * Polynomial.X - 1) ^ k).coeff j =
        if j ≤ k then
          (n : ℝ) ^ (((d - j : ℕ) : ℝ) / 2) * ((d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
            (factRatio n k * (M (n + k) / (M n * B n ^ k))))
        else 0 := fun k _ => by
      rw [Polynomial.coeff_C_mul, sub_eq_add_neg, add_pow, coeff_finset_sum_poly']
      have hinner : ∑ x ∈ Finset.range (k + 1),
          ((Polynomial.C (1 / Real.sqrt (n : ℝ)) * Polynomial.X) ^ x * (-1 : Polynomial ℝ) ^ (k - x) *
            ((k.choose x : ℕ) : Polynomial ℝ)).coeff j =
          if j ≤ k then (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) / (Real.sqrt (n : ℝ)) ^ j else 0 := by
        have hpt : ∀ x ∈ Finset.range (k + 1),
            ((Polynomial.C (1 / Real.sqrt (n : ℝ)) * Polynomial.X) ^ x * (-1 : Polynomial ℝ) ^ (k - x) *
              ((k.choose x : ℕ) : Polynomial ℝ)).coeff j =
            if x = j then (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) / (Real.sqrt (n : ℝ)) ^ j else 0 := fun x _ => by
          rw [mul_pow, ← Polynomial.C_pow, show (-1 : Polynomial ℝ) ^ (k - x) = Polynomial.C ((-1 : ℝ) ^ (k - x)) by simp,
            ← Polynomial.C_eq_natCast]
          have hrew : Polynomial.C ((1 / Real.sqrt (n : ℝ)) ^ x) * Polynomial.X ^ x *
              Polynomial.C ((-1 : ℝ) ^ (k - x)) * Polynomial.C (k.choose x : ℝ) =
              Polynomial.C ((k.choose x : ℝ) * (-1 : ℝ) ^ (k - x) * (1 / Real.sqrt (n : ℝ)) ^ x) * Polynomial.X ^ x := by
            simp only [map_mul]; ring
          rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hxj : x = j
          · subst hxj; simp [inv_pow, div_eq_mul_inv]
          · simp [hxj, Ne.symm hxj]
        rw [Finset.sum_congr rfl hpt]
        by_cases hjk : j ≤ k
        · simp only [hjk, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [hbj]
          · intro hjm; exact absurd (Finset.mem_range.mpr (by lia)) hjm
        · simp only [hjk, ↓reduceIte]
          exact Finset.sum_eq_zero fun b hb => by simp [show b ≠ j by have := Finset.mem_range.mp hb; lia]
      rw [hinner]
      split_ifs with hjk
      · rw [hratio k, rpow_half_nat_eq_sqrt_pow n d hn, rpow_half_nat_eq_sqrt_pow n (d - j) hn]
        have hpow : (Real.sqrt (n : ℝ)) ^ d = (Real.sqrt (n : ℝ)) ^ (d - j) * (Real.sqrt (n : ℝ)) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjd]
        rw [hpow]; field_simp [(pow_pos hsn_pos j).ne']
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    have hfilt : (Finset.range (d + 1)).filter (fun k => j ≤ k) = Finset.Icc j d := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; lia
    rw [hfilt]
  -- Prove coefficient convergence for every `j ≤ d`
  have hcoeff_lim : ∀ j : ℕ, j ≤ d →
      Tendsto (fun n : ℕ => (rescaledJensenPoly γ A d n).coeff j) atTop (𝓝 ((hermiteProbPoly d).coeff j)) := by
    intro j hjd
    set s := d - j
    -- Expand `factRatio n k * (M(n+k)/(M n B_n^k))` cleanly into:
    --   (1) Main polynomial in `k`: `∑_{m=0}^d (-1)^m (hPoly m)(k) / n^m`
    --   (2) Cross polynomial in `k`: `∑_{m=0}^d ∑_{r=1}^d (-1)^m (hPoly m)(k) * a_r(n) * k^r / n^m`
    --   (3) Remainder `R_tot n k` with `n^{s/2} * R_tot n k → 0`
    let fMain : ℕ → ℕ → ℝ := fun n k =>
      ∑ m ∈ Finset.range (d + 1), (-1 : ℝ) ^ m * (hPoly m).eval (k : ℝ) / (n : ℝ) ^ m
    let fCross : ℕ → ℕ → ℝ := fun n k =>
      ∑ m ∈ Finset.range (d + 1), ∑ r ∈ Finset.Icc 1 d,
        ((-1 : ℝ) ^ m * (hPoly m).eval (k : ℝ) / (n : ℝ) ^ m) * (a n r * (k : ℝ) ^ r)
    let fRem : ℕ → ℕ → ℝ := fun n k =>
      (factRatio n k - fMain n k) * (M (n + k) / (M n * B n ^ k)) + fMain n k * rem n k
    have hsplit_prod : ∀ n : ℕ, 1 ≤ n → ∀ k ≤ d,
        factRatio n k * (M (n + k) / (M n * B n ^ k)) = fMain n k + fCross n k + fRem n k := fun n hn k hk => by
      dsimp only [fRem, fCross]
      rw [hexp n hn k hk]
      have h1 : fMain n k * (∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r) =
          ∑ m ∈ Finset.range (d + 1), ∑ r ∈ Finset.Icc 1 d,
            ((-1 : ℝ) ^ m * (hPoly m).eval (k : ℝ) / (n : ℝ) ^ m) * (a n r * (k : ℝ) ^ r) := by
        dsimp only [fMain]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
      rw [← h1]; ring
    -- Helper: for any fixed `p : ℕ` and any sequence `c : ℕ → ℝ` with `n^{p/2} c n → 0`,
    -- weighted sum `n^{s/2} * ∑_{k ∈ Icc j d} w_k * c n * k^p` → `0` whenever `p < s` (identically `0`!) or `p ≥ s` (since `n^{(s-p)/2} ≤ 1`)!
    have hpoly_term_lim : ∀ (p : ℕ) (c : ℕ → ℝ),
        Tendsto (fun n : ℕ => (n : ℝ) ^ ((p : ℝ) / 2) * c n) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ) ^ ((s : ℝ) / 2) *
          ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (c n * (k : ℝ) ^ p))
          atTop (𝓝 0) := by
      intro p c hc
      by_cases hps : p < s
      · have hz : ∀ n : ℕ, (n : ℝ) ^ ((s : ℝ) / 2) *
            ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (c n * (k : ℝ) ^ p) = 0 := fun n => by
          have hpull : ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (c n * (k : ℝ) ^ p) =
              c n * ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (k : ℝ) ^ p := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull, (shifted_choose_pow_sum d j p hjd).1 hps, mul_zero, mul_zero]
        simp_rw [hz]; exact tendsto_const_nhds
      · set W : ℝ := ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (k : ℝ) ^ p
        have hrew : ∀ᶠ n : ℕ in atTop,
            (n : ℝ) ^ ((s : ℝ) / 2) *
              ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (c n * (k : ℝ) ^ p) =
            W * ((n : ℝ) ^ (((s : ℝ) - (p : ℝ)) / 2) * ((n : ℝ) ^ ((p : ℝ) / 2) * c n)) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hpull : ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (c n * (k : ℝ) ^ p) =
              c n * W := by dsimp only [W]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull]
          calc (n : ℝ) ^ ((s : ℝ) / 2) * (c n * W)
              = W * ((n : ℝ) ^ ((s : ℝ) / 2) * c n) := by ring
            _ = W * (((n : ℝ) ^ (((s : ℝ) - (p : ℝ)) / 2) * (n : ℝ) ^ ((p : ℝ) / 2)) * c n) := by
                rw [← Real.rpow_add hn_pos]; congr 3; ring
            _ = W * ((n : ℝ) ^ (((s : ℝ) - (p : ℝ)) / 2) * ((n : ℝ) ^ ((p : ℝ) / 2) * c n)) := by ring
        refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
        have hbd_pow : Tendsto (fun n : ℕ => (n : ℝ) ^ (((s : ℝ) - (p : ℝ)) / 2) * ((n : ℝ) ^ ((p : ℝ) / 2) * c n))
            atTop (𝓝 0) := by
          by_cases heq : p = s
          · subst heq; simp only [sub_self, zero_div, Real.rpow_zero, one_mul]; exact hc
          · have hlt : (0 : ℝ) < ((p : ℝ) - (s : ℝ)) / 2 := by
              have : (s : ℝ) < (p : ℝ) := by exact_mod_cast (show s < p by lia)
              linarith
            have h1 := tendsto_zero_of_rpow_neg hlt
            have h2 := h1.mul hc
            simpa [show -(((p : ℝ) - (s : ℝ)) / 2) = ((s : ℝ) - (p : ℝ)) / 2 by ring] using h2
        simpa using hbd_pow.const_mul W
    -- (1) Main sum `fMain` converges to `hermiteProbCoeff d j`!
    have hMain_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((s : ℝ) / 2) *
        ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * fMain n k)
        atTop (𝓝 (hermiteProbCoeff d j)) := by
      have hterm_m : ∀ m ∈ Finset.range (d + 1),
          Tendsto (fun n : ℕ => (n : ℝ) ^ ((s : ℝ) / 2) *
            ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
              ((-1 : ℝ) ^ m * (hPoly m).eval (k : ℝ) / (n : ℝ) ^ m))
            atTop (𝓝 (if 2 * m = s then hermiteProbCoeff d j else 0)) := fun m _ => by
        -- Expand `(hPoly m).eval k = ∑_{p ≤ 2m} (hPoly m).coeff p * k^p`
        have hexp_m : ∀ n : ℕ, (n : ℝ) ^ ((s : ℝ) / 2) *
            ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
              ((-1 : ℝ) ^ m * (hPoly m).eval (k : ℝ) / (n : ℝ) ^ m) =
            ∑ p ∈ Finset.range (2 * m + 1), (n : ℝ) ^ ((s : ℝ) / 2) *
              ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                (((-1 : ℝ) ^ m * (hPoly m).coeff p / (n : ℝ) ^ m) * (k : ℝ) ^ p) := fun n => by
          rw [← Finset.mul_sum]; congr 1
          have h1 : ∀ k ∈ Finset.Icc j d,
              (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                ((-1 : ℝ) ^ m * (hPoly m).eval (k : ℝ) / (n : ℝ) ^ m) =
              ∑ p ∈ Finset.range (2 * m + 1),
                (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                  (((-1 : ℝ) ^ m * (hPoly m).coeff p / (n : ℝ) ^ m) * (k : ℝ) ^ p) := fun k _ => by
            rw [Polynomial.eval_eq_sum_range, (hPdeg m).1, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ => by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        simp_rw [hexp_m, Finset.sum_range_succ]
        have hlow_zero : Tendsto (fun n : ℕ => ∑ p ∈ Finset.range (2 * m), (n : ℝ) ^ ((s : ℝ) / 2) *
            ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
              (((-1 : ℝ) ^ m * (hPoly m).coeff p / (n : ℝ) ^ m) * (k : ℝ) ^ p)) atTop (𝓝 0) := by
          have h0 : (0 : ℝ) = ∑ _p ∈ Finset.range (2 * m), (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_finset_sum' _ _ _ fun p hp => hpoly_term_lim p _ ?_
          have hlt : (0 : ℝ) < (m : ℝ) - (p : ℝ) / 2 := by
            have : (p : ℝ) < 2 * (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hp
            linarith
          have hrew : ∀ᶠ n : ℕ in atTop,
              (n : ℝ) ^ ((p : ℝ) / 2) * ((-1 : ℝ) ^ m * (hPoly m).coeff p / (n : ℝ) ^ m) =
              ((-1 : ℝ) ^ m * (hPoly m).coeff p) * (n : ℝ) ^ (-((m : ℝ) - (p : ℝ) / 2)) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [rpow_mul_div_pow hn_pos ((p : ℝ) / 2) m ((-1 : ℝ) ^ m * (hPoly m).coeff p)]
            congr 2; ring
          refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
          simpa using (tendsto_zero_of_rpow_neg hlt).const_mul ((-1 : ℝ) ^ m * (hPoly m).coeff p)
        have htop_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((s : ℝ) / 2) *
            ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
              (((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) / (n : ℝ) ^ m) * (k : ℝ) ^ (2 * m)))
            atTop (𝓝 (if 2 * m = s then hermiteProbCoeff d j else 0)) := by
          by_cases h2m_lt : 2 * m < s
          · simp only [show ¬ 2 * m = s by lia, ↓reduceIte]
            have hz : ∀ n : ℕ, (n : ℝ) ^ ((s : ℝ) / 2) *
                ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                  (((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) / (n : ℝ) ^ m) * (k : ℝ) ^ (2 * m)) = 0 := fun n => by
              have hpull : ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                  (((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) / (n : ℝ) ^ m) * (k : ℝ) ^ (2 * m)) =
                  ((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) / (n : ℝ) ^ m) *
                    ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (k : ℝ) ^ (2 * m) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              rw [hpull, (shifted_choose_pow_sum d j (2 * m) hjd).1 h2m_lt, mul_zero, mul_zero]
            simp_rw [hz]; exact tendsto_const_nhds
          · by_cases h2m_eq : 2 * m = s
            · simp only [h2m_eq, ↓reduceIte]
              have hconst : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((s : ℝ) / 2) *
                  ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                    (((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) / (n : ℝ) ^ m) * (k : ℝ) ^ (2 * m)) =
                  hermiteProbCoeff d j := by
                filter_upwards [eventually_ge_atTop 1] with n hn
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                have hpull : ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                    (((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) / (n : ℝ) ^ m) * (k : ℝ) ^ (2 * m)) =
                    ((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) / (n : ℝ) ^ m) *
                      ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (k : ℝ) ^ (2 * m) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                rw [hpull, (shifted_choose_pow_sum d j (2 * m) hjd).2 h2m_eq, (hPdeg m).2]
                have hpow_eq : (n : ℝ) ^ ((s : ℝ) / 2) = (n : ℝ) ^ m := by
                  have hsm : (s : ℝ) = 2 * (m : ℝ) := by exact_mod_cast h2m_eq.symm
                  rw [show (s : ℝ) / 2 = (m : ℝ) by linarith, Real.rpow_natCast]
                have hpar : (d - j) % 2 = 0 := by lia
                have hdiv2 : (d - j) / 2 = m := by lia
                have hsign : (-1 : ℝ) ^ (d - j) = 1 := by
                  rw [show d - j = 2 * m by lia, pow_mul, neg_one_sq, one_pow]
                have hch_fact : (d.choose j : ℝ) * (Nat.factorial (d - j) : ℝ) * (Nat.factorial j : ℝ) = (Nat.factorial d : ℝ) := by
                  exact_mod_cast (by rw [mul_assoc, mul_comm (Nat.factorial (d - j)), ← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hjd)
                rw [hpow_eq, hsign, one_mul]
                unfold hermiteProbCoeff
                simp only [hjd, hpar, and_self, ↓reduceIte, hdiv2]
                have hnm : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m hn_pos.ne'
                have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
                have hfj : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
                have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
                field_simp [hnm, hfm, hfj, h2m_ne]
                rw [← hch_fact]
              simp_rw [h2m_eq] at hconst
              exact Tendsto.congr' (hconst.mono fun _ h => h.symm) tendsto_const_nhds
            · simp only [h2m_eq, ↓reduceIte]
              have hlt : (0 : ℝ) < (m : ℝ) - (s : ℝ) / 2 := by
                have : (s : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (show s < 2 * m by lia)
                linarith
              set W := ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (k : ℝ) ^ (2 * m)
              have hrew : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((s : ℝ) / 2) *
                  ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                    (((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) / (n : ℝ) ^ m) * (k : ℝ) ^ (2 * m)) =
                  ((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) * W) * (n : ℝ) ^ (-((m : ℝ) - (s : ℝ) / 2)) := by
                filter_upwards [eventually_ge_atTop 1] with n hn
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
                have hpull : ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                    (((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) / (n : ℝ) ^ m) * (k : ℝ) ^ (2 * m)) =
                    ((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) * W) / (n : ℝ) ^ m := by
                  dsimp only [W]; rw [Finset.mul_sum, Finset.sum_div]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                rw [hpull, rpow_mul_div_pow hn_pos ((s : ℝ) / 2) m ((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) * W)]
                congr 2; ring
              refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
              simpa using (tendsto_zero_of_rpow_neg hlt).const_mul ((-1 : ℝ) ^ m * (hPoly m).coeff (2 * m) * W)
        simpa using hlow_zero.add htop_lim
      have hsum_eq : (∑ m ∈ Finset.range (d + 1), if 2 * m = s then hermiteProbCoeff d j else 0) =
          hermiteProbCoeff d j := by
        by_cases hpar : s % 2 = 0
        · rw [Finset.sum_eq_single (s / 2)]
          · simp only [show 2 * (s / 2) = s by lia, ↓reduceIte]
          · intro b _ hne; simp only [show 2 * b ≠ s by lia, ↓reduceIte]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by lia)) hmem
        · rw [Finset.sum_eq_zero fun b _ => by simp only [show 2 * b ≠ s by lia, ↓reduceIte]]
          dsimp only [s] at hpar; unfold hermiteProbCoeff; simp only [hpar, and_false, ↓reduceIte]
      have hrew_all : ∀ n : ℕ, (n : ℝ) ^ ((s : ℝ) / 2) *
          ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * fMain n k =
          ∑ m ∈ Finset.range (d + 1), (n : ℝ) ^ ((s : ℝ) / 2) *
            ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
              ((-1 : ℝ) ^ m * (hPoly m).eval (k : ℝ) / (n : ℝ) ^ m) := fun n => by
        rw [← Finset.mul_sum]; congr 1
        simp_rw [fMain, Finset.mul_sum]; exact Finset.sum_comm
      simp_rw [hrew_all]; rw [← hsum_eq]
      exact tendsto_finset_sum' _ _ _ hterm_m
    -- (2) Cross sum `fCross` → 0!
    have hCross_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((s : ℝ) / 2) *
        ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * fCross n k)
        atTop (𝓝 0) := by
      have hrew_c : ∀ n : ℕ, (n : ℝ) ^ ((s : ℝ) / 2) *
          ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * fCross n k =
          ∑ m ∈ Finset.range (d + 1), ∑ r ∈ Finset.Icc 1 d, ∑ q ∈ Finset.range (2 * m + 1),
            (n : ℝ) ^ ((s : ℝ) / 2) * ∑ k ∈ Finset.Icc j d,
              (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                ((((-1 : ℝ) ^ m * (hPoly m).coeff q / (n : ℝ) ^ m) * a n r) * (k : ℝ) ^ (q + r)) := fun n => by
        simp_rw [← Finset.mul_sum]; congr 1
        have h1 : ∀ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * fCross n k =
            ∑ m ∈ Finset.range (d + 1), ∑ r ∈ Finset.Icc 1 d, ∑ q ∈ Finset.range (2 * m + 1),
              (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
                ((((-1 : ℝ) ^ m * (hPoly m).coeff q / (n : ℝ) ^ m) * a n r) * (k : ℝ) ^ (q + r)) := fun k _ => by
          dsimp only [fCross]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Polynomial.eval_eq_sum_range, (hPdeg m).1, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by rw [pow_add]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      simp_rw [hrew_c]
      have h0 : (0 : ℝ) = ∑ _m ∈ Finset.range (d + 1), ∑ _r ∈ Finset.Icc 1 d, ∑ _q ∈ Finset.range (2 * _m + 1), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum' _ _ _ fun m _ => tendsto_finset_sum' _ _ _ fun r hr => tendsto_finset_sum' _ _ _ fun q hq => ?_
      refine hpoly_term_lim (q + r) _ ?_
      have hq_le : (q : ℝ) / 2 ≤ (m : ℝ) := by
        have : (q : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show q ≤ 2 * m by have := Finset.mem_range.mp hq; lia)
        linarith
      have hrew : ∀ᶠ n : ℕ in atTop,
          (n : ℝ) ^ (((q + r : ℕ) : ℝ) / 2) * (((-1 : ℝ) ^ m * (hPoly m).coeff q / (n : ℝ) ^ m) * a n r) =
          ((-1 : ℝ) ^ m * (hPoly m).coeff q) * ((n : ℝ) ^ ((q : ℝ) / 2 - (m : ℝ)) * ((n : ℝ) ^ ((r : ℝ) / 2) * a n r)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [show ((q + r : ℕ) : ℝ) / 2 = (q : ℝ) / 2 + (r : ℝ) / 2 by push_cast; ring, Real.rpow_add hn_pos]
        calc (n : ℝ) ^ ((q : ℝ) / 2) * (n : ℝ) ^ ((r : ℝ) / 2) *
              ((-1 : ℝ) ^ m * (hPoly m).coeff q / (n : ℝ) ^ m * a n r)
            = ((n : ℝ) ^ ((q : ℝ) / 2) * (((-1 : ℝ) ^ m * (hPoly m).coeff q) / (n : ℝ) ^ m)) *
                ((n : ℝ) ^ ((r : ℝ) / 2) * a n r) := by ring
          _ = ((-1 : ℝ) ^ m * (hPoly m).coeff q * (n : ℝ) ^ ((q : ℝ) / 2 - (m : ℝ))) *
                ((n : ℝ) ^ ((r : ℝ) / 2) * a n r) := by rw [rpow_mul_div_pow hn_pos]
          _ = _ := by ring
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      have hmid : Tendsto (fun n : ℕ => (n : ℝ) ^ ((q : ℝ) / 2 - (m : ℝ)) * ((n : ℝ) ^ ((r : ℝ) / 2) * a n r))
          atTop (𝓝 0) := by
        rcases eq_or_lt_of_le hq_le with heq | hlt
        · simp only [heq, sub_self, Real.rpow_zero, one_mul]; exact ha_lim r hr
        · have h1 := tendsto_zero_of_rpow_neg (show 0 < (m : ℝ) - (q : ℝ) / 2 by linarith)
          simpa [show -((m : ℝ) - (q : ℝ) / 2) = (q : ℝ) / 2 - (m : ℝ) by ring] using h1.mul (ha_lim r hr)
      simpa using hmid.const_mul ((-1 : ℝ) ^ m * (hPoly m).coeff q)
    -- (3) Remainder `fRem` → 0!
    have hRem_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((s : ℝ) / 2) *
        ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * fRem n k)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _k ∈ Finset.Icc j d, (0 : ℝ) := by simp
      rw [h0]; simp_rw [Finset.mul_sum]
      refine tendsto_finset_sum' _ _ _ fun k hk => ?_
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      have hM_lim1 : Tendsto (fun n : ℕ => M (n + k) / (M n * B n ^ k)) atTop (𝓝 1) := by
        have hsum0 : Tendsto (fun n : ℕ => ∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r) atTop (𝓝 0) := by
          have hz0 : (0 : ℝ) = ∑ _r ∈ Finset.Icc 1 d, (0 : ℝ) := by simp
          rw [hz0]; refine tendsto_finset_sum' _ _ _ fun r hr => ?_
          have hr1 : (0 : ℝ) < (r : ℝ) / 2 := by have := (Finset.mem_Icc.mp hr).1; positivity
          have hrew : ∀ᶠ n : ℕ in atTop, a n r * (k : ℝ) ^ r =
              (k : ℝ) ^ r * ((n : ℝ) ^ (-((r : ℝ) / 2)) * ((n : ℝ) ^ ((r : ℝ) / 2) * a n r)) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            calc a n r * (k : ℝ) ^ r = (k : ℝ) ^ r * (1 * a n r) := by ring
              _ = (k : ℝ) ^ r * (((n : ℝ) ^ (-((r : ℝ) / 2)) * (n : ℝ) ^ ((r : ℝ) / 2)) * a n r) := by
                  rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
              _ = _ := by ring
          refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
          simpa using ((tendsto_zero_of_rpow_neg hr1).mul (ha_lim r hr)).const_mul ((k : ℝ) ^ r)
        have hr0 : Tendsto (fun n : ℕ => rem n k) atTop (𝓝 0) := by
          have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
          have hrew : ∀ᶠ n : ℕ in atTop, rem n k = (n : ℝ) ^ (-((d : ℝ) / 2)) * ((n : ℝ) ^ ((d : ℝ) / 2) * rem n k) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
          refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
          simpa using (tendsto_zero_of_rpow_neg hd_pos).mul (hrem_lim k hkd)
        refine Tendsto.congr' ((eventually_ge_atTop 1).mono fun n hn => (hexp n hn k hkd).symm) ?_
        simpa using (tendsto_const_nhds.add hsum0).add hr0
      have hfMain_lim1 : Tendsto (fun n : ℕ => fMain n k) atTop (𝓝 1) := by
        have hrew : ∀ n : ℕ, fMain n k = 1 + ∑ m ∈ Finset.range d,
            (-1 : ℝ) ^ (m + 1) * (hPoly (m + 1)).eval (k : ℝ) / (n : ℝ) ^ (m + 1) := fun n => by
          dsimp only [fMain]; rw [Finset.sum_range_succ', pow_zero, pow_zero, div_one, one_mul, hP0 k, add_comm]
        simp_rw [hrew]
        have htail : Tendsto (fun n : ℕ => ∑ m ∈ Finset.range d,
            (-1 : ℝ) ^ (m + 1) * (hPoly (m + 1)).eval (k : ℝ) / (n : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
          have hz0 : (0 : ℝ) = ∑ _m ∈ Finset.range d, (0 : ℝ) := by simp
          rw [hz0]; refine tendsto_finset_sum' _ _ _ fun m _ => ?_
          have hrew2 : ∀ᶠ n : ℕ in atTop, (-1 : ℝ) ^ (m + 1) * (hPoly (m + 1)).eval (k : ℝ) / (n : ℝ) ^ (m + 1) =
              ((-1 : ℝ) ^ (m + 1) * (hPoly (m + 1)).eval (k : ℝ)) * (n : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [div_eq_mul_inv, ← Real.rpow_natCast (n : ℝ) (m + 1), ← Real.rpow_neg hn_pos.le]
          refine Tendsto.congr' (hrew2.mono fun _ h => h.symm) ?_
          simpa using (tendsto_zero_of_rpow_neg (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).const_mul _
        simpa using tendsto_const_nhds.add htail
      have hdiff_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((s : ℝ) / 2) * (factRatio n k - fMain n k)) atTop (𝓝 0) := by
        obtain ⟨Ck, hCk_nn, hCk⟩ := hfact_bd k
        refine squeeze_zero_norm' (a := fun n : ℕ => Ck * (n : ℝ) ^ ((s : ℝ) / 2 - ((d + 1 : ℕ) : ℝ))) ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
          calc (n : ℝ) ^ ((s : ℝ) / 2) * |factRatio n k - fMain n k|
              ≤ (n : ℝ) ^ ((s : ℝ) / 2) * (Ck / (n : ℝ) ^ (d + 1)) :=
                mul_le_mul_of_nonneg_left (hCk n hn) (Real.rpow_nonneg hn_pos.le _)
            _ = Ck * (n : ℝ) ^ ((s : ℝ) / 2 - ((d + 1 : ℕ) : ℝ)) := rpow_mul_div_pow hn_pos _ _ _
        · have hpos_e : 0 < ((d + 1 : ℕ) : ℝ) - (s : ℝ) / 2 := by
            have : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show s ≤ d by lia)
            push_cast; linarith
          simpa [show -(((d + 1 : ℕ) : ℝ) - (s : ℝ) / 2) = (s : ℝ) / 2 - ((d + 1 : ℕ) : ℝ) by ring] using
            (tendsto_zero_of_rpow_neg hpos_e).const_mul Ck
      have hrem_s : Tendsto (fun n : ℕ => (n : ℝ) ^ ((s : ℝ) / 2) * rem n k) atTop (𝓝 0) := by
        have hrew : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((s : ℝ) / 2) * rem n k =
            (n : ℝ) ^ (-((j : ℝ) / 2)) * ((n : ℝ) ^ ((d : ℝ) / 2) * rem n k) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          rw [← mul_assoc, ← Real.rpow_add hn_pos,
            show -((j : ℝ) / 2) + (d : ℝ) / 2 = (s : ℝ) / 2 by
              have : (s : ℝ) + (j : ℝ) = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hjd
              linarith]
        refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
        by_cases hj0 : j = 0
        · subst hj0; simpa using hrem_lim k hkd
        · simpa using (tendsto_zero_of_rpow_neg (by positivity : (0 : ℝ) < (j : ℝ) / 2)).mul (hrem_lim k hkd)
      have hprod_rem : Tendsto (fun n : ℕ => (n : ℝ) ^ ((s : ℝ) / 2) * fRem n k) atTop (𝓝 0) := by
        have hrew : ∀ n : ℕ, (n : ℝ) ^ ((s : ℝ) / 2) * fRem n k =
            ((n : ℝ) ^ ((s : ℝ) / 2) * (factRatio n k - fMain n k)) * (M (n + k) / (M n * B n ^ k)) +
            fMain n k * ((n : ℝ) ^ ((s : ℝ) / 2) * rem n k) := fun n => by dsimp only [fRem]; ring
        simp_rw [hrew]
        simpa using (hdiff_lim.mul hM_lim1).add (hfMain_lim1.mul hrem_s)
      have hpull_w : ∀ n : ℕ, (n : ℝ) ^ ((s : ℝ) / 2) * ((d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * fRem n k) =
          ((d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * ((n : ℝ) ^ ((s : ℝ) / 2) * fRem n k) := fun _ => by ring
      simp_rw [hpull_w]
      simpa using hprod_rem.const_mul _
    -- Combine (1) + (2) + (3)
    have hcomb := (hMain_lim.add hCross_lim).add hRem_lim
    rw [add_zero, add_zero, ← hermiteProbPoly_coeff_eq d j] at hcomb
    refine hcomb.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    dsimp only; rw [hcoeff_formula n hn j hjd]
    have hpt : ∀ k ∈ Finset.Icc j d,
        (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (factRatio n k * (M (n + k) / (M n * B n ^ k))) =
        (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * fMain n k +
        (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * fCross n k +
        (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * fRem n k := fun k hk => by
      rw [hsplit_prod n hn k (Finset.mem_Icc.mp hk).2]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  -- Deduce eventual hyperbolicity directly via `hermiteProbPoly_exists_strict_sign_alternation` + `GRH12a`!
  refine ⟨hcoeff_lim, ?_⟩
  obtain ⟨x, hx_mono, hx_sign⟩ := hermiteProbPoly_exists_strict_sign_alternation d hd
  have hdeg_le : ∀ n : ℕ, (rescaledJensenPoly γ A d n).natDegree ≤ d := fun n => by
    unfold rescaledJensenPoly
    refine natDegree_finset_sum_le_of_forall' _ _ d fun k hk => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_pow_le).trans (by
        have h1 : (Polynomial.C (1 / Real.sqrt (n : ℝ)) * Polynomial.X - 1).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        nlinarith))
  have hev_lim : ∀ j : ℕ, j ≤ d →
      Tendsto (fun n : ℕ => (rescaledJensenPoly γ A d n).eval (x j)) atTop
        (𝓝 ((hermiteProbPoly d).eval (x j))) := fun j _ => by
    have hP_ev : ∀ n : ℕ, (rescaledJensenPoly γ A d n).eval (x j) =
        ∑ m ∈ Finset.range (d + 1), (rescaledJensenPoly γ A d n).coeff m * (x j) ^ m := fun n =>
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg_le n)) (x j)
    have hH_ev : (hermiteProbPoly d).eval (x j) =
        ∑ m ∈ Finset.range (d + 1), (hermiteProbPoly d).coeff m * (x j) ^ m := by
      rw [Polynomial.eval_eq_sum_range, (hermiteProbPoly_monic_and_natDegree d).2]
    simp_rw [hP_ev]; rw [hH_ev]
    exact tendsto_finset_sum' _ _ _ fun m hm =>
      (hcoeff_lim m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).mul_const ((x j) ^ m)
  have hev_sign : ∀ j ∈ Finset.range (d + 1), ∀ᶠ n : ℕ in atTop,
      ((d - j) % 2 = 0 → 0 < (rescaledJensenPoly γ A d n).eval (x j)) ∧
      ((d - j) % 2 ≠ 0 → (rescaledJensenPoly γ A d n).eval (x j) < 0) := fun j hj => by
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Nat.mod_two_eq_zero_or_one (d - j) with hev | hodd
    · have hpos := (hev_lim j hjd).eventually (Ioi_mem_nhds ((hx_sign j hjd).1 hev))
      exact hpos.mono fun n hn => ⟨fun _ => hn, fun h => absurd hev h⟩
    · have hneg := (hev_lim j hjd).eventually (Iio_mem_nhds ((hx_sign j hjd).2 (by lia)))
      exact hneg.mono fun n hn => ⟨fun h => by lia, fun _ => hn⟩
  have hlead_pos : ∀ᶠ n : ℕ in atTop, 0 < (rescaledJensenPoly γ A d n).coeff d := by
    have hcd1 : (hermiteProbPoly d).coeff d = 1 := by
      have hdeg := (hermiteProbPoly_monic_and_natDegree d).2
      have hlead := (hermiteProbPoly_monic_and_natDegree d).1.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg] at hlead; exact hlead
    have hl := hcoeff_lim d le_rfl; rw [hcd1] at hl
    exact hl.eventually (Ioi_mem_nhds zero_lt_one)
  have hall := ((Filter.eventually_all_finset (Finset.range (d + 1))).mpr hev_sign).and
    (hlead_pos.and (eventually_ge_atTop 1))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hsign_n, hcd_pos, hn1⟩ := hN₀ n hn
  have hP_ne : rescaledJensenPoly γ A d n ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hcd_pos; linarith
  have hP_deg : (rescaledJensenPoly γ A d n).natDegree = d :=
    le_antisymm (hdeg_le n) (Polynomial.le_natDegree_of_ne_zero hcd_pos.ne')
  have hhyp_res : IsHyperbolicRealPoly (rescaledJensenPoly γ A d n) :=
    isHyperbolicRealPoly_of_strict_sign_alternation hP_ne hP_deg x hx_mono
      fun j hjd => hsign_n j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd))
  exact isHyperbolic_jensen_of_rescaled hn1 (hγ_pos n) (div_pos (hB_pos n) (by positivity)) hhyp_res

end

#print axioms gorz_all_deg_eventually_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteLimitGORZBridge
