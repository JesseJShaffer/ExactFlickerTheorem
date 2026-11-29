module

public import Topologies.Domains.NaturalNumbers
public import Topologies.EuclideanFractionSignatures
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WheelOrthogonalSplitEngine

@[expose] public section

open scoped BigOperators

/-!
# `G2.65` — Generalized Pure-`ℤ`/`ℚ` Wheel Orthogonal Split & `nuAdmWheel` CRT Multiplicativity

Pure discrete (`ℕ / ℤ / ℚ`, `LAW-4` and `LAW-5` clean) orthogonal projection and finite
additive convolution engine for arbitrary modulus `W : ℕ` and complete wave count `T : ℕ`:
1. Cleared-denominator `W`-periodic projection `wheelProjZ` and zero-sum orthogonal residual `wheelResidZ`.
2. Exact class-sum annihilation, periodic orthogonality, and `W`-rough support preservation.
3. Exact bilinear additive convolution orthogonal split in both `ℤ` and `ℚ`, plus direct
   specialization to the canonical `W`-rough prime indicator `primeRoughIndZ`.
4. Exact closed-form baseline formula on wheel multiples `E = K * W`.
5. Prime-power evaluation (including `p = 2`) and CRT multiplicativity of `nuAdmWheel`.
-/

-- ============================================================================
-- SECTION 1: DEFINITIONS (`ℕ / ℤ / ℚ`, UNDERFLOW-FREE)
-- ============================================================================

/-- Class sum of `f` on residue `a (mod W)` across `T` complete `W`-blocks in `[0, T * W)`. -/
def wheelClassSumZ (f : ℕ → ℤ) (W T a : ℕ) : ℤ :=
  ∑ k ∈ Finset.range T, f (k * W + a)

/-- Cleared-denominator `W`-periodic projection `U(n) = T * u_W(n) = S_f(W, T, n % W)`. -/
def wheelProjZ (f : ℕ → ℤ) (W T n : ℕ) : ℤ :=
  wheelClassSumZ f W T (n % W)

/-- Cleared-denominator orthogonal residual `R(n) = T * f(n) - U(n)`. -/
def wheelResidZ (f : ℕ → ℤ) (W T n : ℕ) : ℤ :=
  (T : ℤ) * f n - wheelProjZ f W T n

/-- Rational projection `u_W(n) = U(n) / T`. -/
def wheelProjQ (f : ℕ → ℤ) (W T n : ℕ) : ℚ :=
  (wheelProjZ f W T n : ℚ) / (T : ℚ)

/-- Rational orthogonal residual `r_W(n) = f(n) - u_W(n)`. -/
def wheelResidQ (f : ℕ → ℤ) (W T n : ℕ) : ℚ :=
  (f n : ℚ) - wheelProjQ f W T n

/-- Exact finite additive convolution `(g * h)(E) = ∑_{n=0}^{E} g(n) * h(E - n)` over `ℤ`. -/
def finiteConvZ (g h : ℕ → ℤ) (E : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (E + 1), g n * h (E - n)

/-- Exact finite additive convolution `(g * h)(E) = ∑_{n=0}^{E} g(n) * h(E - n)` over `ℚ`. -/
def finiteConvQ (g h : ℕ → ℚ) (E : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (E + 1), g n * h (E - n)

/-- Canonical `W`-rough prime indicator in `ℤ`: `1` if `Nat.Prime n ∧ Nat.Coprime n W`, else `0`. -/
def primeRoughIndZ (W n : ℕ) : ℤ :=
  if Nat.Prime n ∧ Nat.Coprime n W then 1 else 0

/-- Admissible coprime residue pair count `ν_adm(W, E)` on `U_W × U_W` (underflow-free in `ℕ`). -/
def nuAdmWheel (W E : ℕ) : ℕ :=
  ((Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime ((E + W - a) % W) W)).card

-- ============================================================================
-- SECTION 2: CLASS-SUM ANNIHILATION, PERIODIC ORTHOGONALITY & SUPPORT LOCK
-- ============================================================================

private theorem mul_right_add_mod {k W a : ℕ} (ha : a < W) : (k * W + a) % W = a := by
  rw [mul_comm k W, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

private theorem mul_right_add_div {q p r : ℕ} (hp : 0 < p) (hr : r < p) : (q * p + r) / p = q := by
  rw [mul_comm q p, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]

private theorem sum_range_mul_eq_double_sum (h : ℕ → ℤ) (W T : ℕ) (hW : 0 < W) :
    ∑ n ∈ Finset.range (T * W), h n =
      ∑ a ∈ Finset.range W, ∑ k ∈ Finset.range T, h (k * W + a) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.2 * W + p.1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    nlinarith
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have hk : p₁.2 = p₂.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : p₁.2 + 1 ≤ p₂.2 := hlt
        nlinarith
      · have hle : p₂.2 + 1 ≤ p₁.2 := hgt
        nlinarith
    have ha : p₁.1 = p₂.1 := by nlinarith
    exact Prod.ext ha hk
  · intro n hn
    rw [Finset.mem_range] at hn
    refine ⟨(n % W, n / W), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.mod_lt n hW, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    · dsimp only
      rw [mul_comm, Nat.div_add_mod]
  · intro _ _; rfl

/-- **Class-Sum Annihilation:** `wheelResidZ` sums to `0` on every residue class `a < W`. -/
theorem wheelResidZ_class_sum_eq_zero (f : ℕ → ℤ) (W T a : ℕ) (ha : a < W) :
    ∑ k ∈ Finset.range T, wheelResidZ f W T (k * W + a) = 0 := by
  have hproj : ∀ k : ℕ, wheelProjZ f W T (k * W + a) = wheelClassSumZ f W T a := fun k => by
    unfold wheelProjZ
    rw [mul_right_add_mod ha]
  unfold wheelResidZ
  simp_rw [hproj]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change (T : ℤ) * wheelClassSumZ f W T a - (T : ℤ) * wheelClassSumZ f W T a = 0
  ring

/-- **Periodic Orthogonality:** Any `W`-periodic function `g` is orthogonal to `wheelResidZ` over `[0, T*W)`. -/
theorem wheelResidZ_orthogonal_periodic (f g : ℕ → ℤ) (W T : ℕ) (hW : 0 < W)
    (hg : ∀ k a, a < W → g (k * W + a) = g a) :
    ∑ n ∈ Finset.range (T * W), g n * wheelResidZ f W T n = 0 := by
  rw [sum_range_mul_eq_double_sum (fun n => g n * wheelResidZ f W T n) W T hW]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mem_range] at ha
  have hg_a : ∀ k ∈ Finset.range T, g (k * W + a) * wheelResidZ f W T (k * W + a) =
      g a * wheelResidZ f W T (k * W + a) := fun k _ => by rw [hg k a ha]
  rw [Finset.sum_congr rfl hg_a, ← Finset.mul_sum, wheelResidZ_class_sum_eq_zero f W T a ha, mul_zero]

/-- **Projection-Residual Orthogonality:** `wheelProjZ` is orthogonal to `wheelResidZ` over `[0, T*W)`. -/
theorem wheelProjZ_orthogonal_wheelResidZ (f : ℕ → ℤ) (W T : ℕ) (hW : 0 < W) :
    ∑ n ∈ Finset.range (T * W), wheelProjZ f W T n * wheelResidZ f W T n = 0 := by
  refine wheelResidZ_orthogonal_periodic f (wheelProjZ f W T) W T hW fun k a ha => ?_
  unfold wheelProjZ
  rw [mul_right_add_mod ha, Nat.mod_eq_of_lt ha]

private theorem coprime_mul_add_self_iff (W k n : ℕ) :
    Nat.Coprime (k * W + n) W ↔ Nat.Coprime n W := by
  conv_lhs => rw [Nat.coprime_comm, mul_comm k W, Nat.coprime_mul_left_add_right, Nat.coprime_comm]

private theorem coprime_mod_iff_left (n W : ℕ) :
    Nat.Coprime (n % W) W ↔ Nat.Coprime n W := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm n W, Nat.gcd_rec W n]

/-- **`W`-Rough Support Lock (`wheelProjZ`):** If `f` vanishes off coprime inputs, so does `wheelProjZ`. -/
theorem wheelProjZ_eq_zero_of_not_coprime (f : ℕ → ℤ) (W T n : ℕ)
    (hf : ∀ x, ¬ Nat.Coprime x W → f x = 0) (hn : ¬ Nat.Coprime n W) :
    wheelProjZ f W T n = 0 := by
  unfold wheelProjZ wheelClassSumZ
  refine Finset.sum_eq_zero fun k _ => hf _ ?_
  rw [coprime_mul_add_self_iff, coprime_mod_iff_left]
  exact hn

/-- **`W`-Rough Support Lock (`wheelResidZ`):** If `f` vanishes off coprime inputs, so does `wheelResidZ`. -/
theorem wheelResidZ_eq_zero_of_not_coprime (f : ℕ → ℤ) (W T n : ℕ)
    (hf : ∀ x, ¬ Nat.Coprime x W → f x = 0) (hn : ¬ Nat.Coprime n W) :
    wheelResidZ f W T n = 0 := by
  unfold wheelResidZ
  rw [hf n hn, wheelProjZ_eq_zero_of_not_coprime f W T n hf hn]
  ring

-- ============================================================================
-- SECTION 3: BILINEAR CONVOLUTION SYMMETRY & ORTHOGONAL SPLIT (`ℤ` AND `ℚ`)
-- ============================================================================

/-- Finite additive convolution is symmetric: `finiteConvZ g h E = finiteConvZ h g E`. -/
theorem finiteConvZ_comm (g h : ℕ → ℤ) (E : ℕ) :
    finiteConvZ g h E = finiteConvZ h g E := by
  unfold finiteConvZ
  rw [← Finset.sum_range_reflect (fun n => h n * g (E - n)) (E + 1)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  have hle : n ≤ E := Nat.le_of_lt_succ hn
  have href : E + 1 - 1 - n = E - n := rfl
  rw [href, Nat.sub_sub_self hle, mul_comm]

/-- Finite additive convolution is symmetric over `ℚ`. -/
theorem finiteConvQ_comm (g h : ℕ → ℚ) (E : ℕ) :
    finiteConvQ g h E = finiteConvQ h g E := by
  unfold finiteConvQ
  rw [← Finset.sum_range_reflect (fun n => h n * g (E - n)) (E + 1)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  have hle : n ≤ E := Nat.le_of_lt_succ hn
  have href : E + 1 - 1 - n = E - n := rfl
  rw [href, Nat.sub_sub_self hle, mul_comm]

/-- **Exact Integer Orthogonal Split:**
    `T^2 * (f * f)(E) = (U * U)(E) + 2 * (U * R)(E) + (R * R)(E)`. -/
theorem goldbach_wheel_orthogonal_split_int (f : ℕ → ℤ) (W T E : ℕ) :
    ((T : ℤ) ^ 2) * finiteConvZ f f E =
      finiteConvZ (wheelProjZ f W T) (wheelProjZ f W T) E +
        2 * finiteConvZ (wheelProjZ f W T) (wheelResidZ f W T) E +
        finiteConvZ (wheelResidZ f W T) (wheelResidZ f W T) E := by
  set U := wheelProjZ f W T
  set R := wheelResidZ f W T
  have hdec : ∀ n : ℕ, (T : ℤ) * f n = U n + R n := fun n => by
    dsimp only [U, R]
    unfold wheelResidZ
    ring
  have hlhs : ((T : ℤ) ^ 2) * finiteConvZ f f E =
      ∑ n ∈ Finset.range (E + 1), (U n + R n) * (U (E - n) + R (E - n)) := by
    unfold finiteConvZ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← hdec n, ← hdec (E - n)]
    ring
  have hexp : ∀ n : ℕ, (U n + R n) * (U (E - n) + R (E - n)) =
      U n * U (E - n) + U n * R (E - n) + R n * U (E - n) + R n * R (E - n) := fun n => by ring
  rw [hlhs]
  simp_rw [hexp, Finset.sum_add_distrib]
  have hcomm : ∑ n ∈ Finset.range (E + 1), R n * U (E - n) =
      ∑ n ∈ Finset.range (E + 1), U n * R (E - n) :=
    finiteConvZ_comm R U E
  change finiteConvZ U U E + finiteConvZ U R E +
      (∑ n ∈ Finset.range (E + 1), R n * U (E - n)) + finiteConvZ R R E =
    finiteConvZ U U E + 2 * finiteConvZ U R E + finiteConvZ R R E
  change ∑ n ∈ Finset.range (E + 1), R n * U (E - n) = finiteConvZ U R E at hcomm
  rw [hcomm]
  ring

/-- **Exact Rational Orthogonal Split (`0 < T`):**
    `(f * f)(E) = (u_W * u_W)(E) + 2 * (u_W * r_W)(E) + (r_W * r_W)(E)`. -/
theorem goldbach_wheel_orthogonal_split (f : ℕ → ℤ) (W T E : ℕ) (hT : 0 < T) :
    finiteConvQ (fun n => (f n : ℚ)) (fun n => (f n : ℚ)) E =
      finiteConvQ (wheelProjQ f W T) (wheelProjQ f W T) E +
        2 * finiteConvQ (wheelProjQ f W T) (wheelResidQ f W T) E +
        finiteConvQ (wheelResidQ f W T) (wheelResidQ f W T) E := by
  have hTq : (T : ℚ) ≠ 0 := by exact_mod_cast hT.ne'
  have hT2 : ((T : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 hTq
  have hint : ((T : ℚ) ^ 2) * (finiteConvZ f f E : ℚ) =
      (finiteConvZ (wheelProjZ f W T) (wheelProjZ f W T) E : ℚ) +
        2 * (finiteConvZ (wheelProjZ f W T) (wheelResidZ f W T) E : ℚ) +
        (finiteConvZ (wheelResidZ f W T) (wheelResidZ f W T) E : ℚ) := by
    have := congrArg (Int.cast (R := ℚ)) (goldbach_wheel_orthogonal_split_int f W T E)
    push_cast at this
    exact this
  have hcast : ∀ g h : ℕ → ℤ, (finiteConvZ g h E : ℚ) =
      finiteConvQ (fun n => (g n : ℚ)) (fun n => (h n : ℚ)) E := fun g h => by
    unfold finiteConvZ finiteConvQ
    push_cast
    rfl
  have hproj_rel : ∀ n : ℕ, wheelProjQ f W T n = (wheelProjZ f W T n : ℚ) / (T : ℚ) :=
    fun _ => rfl
  have hresid_rel : ∀ n : ℕ, wheelResidQ f W T n = (wheelResidZ f W T n : ℚ) / (T : ℚ) := by
    intro n
    unfold wheelResidQ wheelProjQ wheelResidZ
    push_cast
    field_simp
  have hconv_scale : ∀ (g h : ℕ → ℤ) (gQ hQ : ℕ → ℚ),
      (∀ n, gQ n = (g n : ℚ) / (T : ℚ)) →
      (∀ n, hQ n = (h n : ℚ) / (T : ℚ)) →
      ((T : ℚ) ^ 2) * finiteConvQ gQ hQ E = (finiteConvZ g h E : ℚ) := by
    intro g h gQ hQ hg hh
    unfold finiteConvQ finiteConvZ
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hg n, hh (E - n)]
    field_simp
  apply mul_left_cancel₀ hT2
  rw [← hcast f f, hint]
  rw [mul_add, mul_add, mul_left_comm ((T : ℚ) ^ 2) 2 _]
  rw [hconv_scale (wheelProjZ f W T) (wheelProjZ f W T) _ _ hproj_rel hproj_rel,
      hconv_scale (wheelProjZ f W T) (wheelResidZ f W T) _ _ hproj_rel hresid_rel,
      hconv_scale (wheelResidZ f W T) (wheelResidZ f W T) _ _ hresid_rel hresid_rel]

/-- **Goldbach `W`-Rough Orthogonal Split:** Specialization of `goldbach_wheel_orthogonal_split` to `primeRoughIndZ W`. -/
theorem goldbach_wheel_orthogonal_split_primeRough (W T E : ℕ) (hT : 0 < T) :
    finiteConvQ (fun n => (primeRoughIndZ W n : ℚ)) (fun n => (primeRoughIndZ W n : ℚ)) E =
      finiteConvQ (wheelProjQ (primeRoughIndZ W) W T) (wheelProjQ (primeRoughIndZ W) W T) E +
        2 * finiteConvQ (wheelProjQ (primeRoughIndZ W) W T) (wheelResidQ (primeRoughIndZ W) W T) E +
        finiteConvQ (wheelResidQ (primeRoughIndZ W) W T) (wheelResidQ (primeRoughIndZ W) W T) E :=
  goldbach_wheel_orthogonal_split (primeRoughIndZ W) W T E hT

-- ============================================================================
-- SECTION 4: EXACT WHEEL-MULTIPLE BASELINE CLOSED FORM (`E = K * W`)
-- ============================================================================

/-- **Exact Wheel-Multiple Baseline Closed Form (`E = K * W`, `0 < W`):**
    `(U * U)(K * W) = (K + 1) * S_f(0)^2 + K * ∑_{a=1}^{W-1} S_f(a) * S_f(W - a)`. -/
theorem finiteConvZ_wheelProjZ_mul (f : ℕ → ℤ) (W T K : ℕ) (hW : 0 < W) :
    finiteConvZ (wheelProjZ f W T) (wheelProjZ f W T) (K * W) =
      ((K : ℤ) + 1) * (wheelClassSumZ f W T 0) ^ 2 +
        (K : ℤ) * ∑ a ∈ Finset.Ico 1 W, wheelClassSumZ f W T a * wheelClassSumZ f W T (W - a) := by
  set U := wheelClassSumZ f W T
  unfold finiteConvZ
  rw [Finset.sum_range_succ]
  have htop : wheelProjZ f W T (K * W) * wheelProjZ f W T (K * W - K * W) = U 0 ^ 2 := by
    unfold wheelProjZ
    rw [Nat.sub_self, Nat.zero_mod, Nat.mul_mod_left]
    change U 0 * U 0 = U 0 ^ 2
    ring
  rw [htop]
  rw [sum_range_mul_eq_double_sum
    (fun n => wheelProjZ f W T n * wheelProjZ f W T (K * W - n)) W K hW]
  have hIco : Finset.range W = insert 0 (Finset.Ico 1 W) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    constructor
    · intro ha
      by_cases h0 : a = 0
      · exact Or.inl h0
      · exact Or.inr ⟨Nat.pos_of_ne_zero h0, ha⟩
    · rintro (rfl | ⟨_, ha⟩)
      · exact hW
      · exact ha
  have hnot0 : (0 : ℕ) ∉ Finset.Ico 1 W := by simp
  rw [hIco, Finset.sum_insert hnot0]
  have hzero_term :
      ∑ k ∈ Finset.range K, wheelProjZ f W T (k * W + 0) * wheelProjZ f W T (K * W - (k * W + 0)) =
        (K : ℤ) * U 0 ^ 2 := by
    have hinner : ∀ k ∈ Finset.range K,
        wheelProjZ f W T (k * W + 0) * wheelProjZ f W T (K * W - (k * W + 0)) = U 0 ^ 2 := by
      intro k hk
      rw [Finset.mem_range] at hk
      unfold wheelProjZ
      rw [Nat.add_zero, Nat.mul_mod_left, ← Nat.sub_mul, Nat.mul_mod_left]
      change U 0 * U 0 = U 0 ^ 2
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hico_term :
      ∑ a ∈ Finset.Ico 1 W,
        ∑ k ∈ Finset.range K, wheelProjZ f W T (k * W + a) * wheelProjZ f W T (K * W - (k * W + a)) =
      (K : ℤ) * ∑ a ∈ Finset.Ico 1 W, U a * U (W - a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    have hinner : ∀ k ∈ Finset.range K,
        wheelProjZ f W T (k * W + a) * wheelProjZ f W T (K * W - (k * W + a)) = U a * U (W - a) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hsub : K * W - (k * W + a) = (K - 1 - k) * W + (W - a) := by
        have hk1 : k + 1 ≤ K := hk
        have haW : a ≤ W := Nat.le_of_lt ha.2
        have hK1 : 1 ≤ K := le_trans (Nat.le_add_left 1 k) hk1
        have hk_sub : k ≤ K - 1 := Nat.le_sub_one_of_lt hk
        have hk_eq : (K - 1 - k) + k + 1 = K := by
          have h2 : K - 1 - k + k = K - 1 := Nat.sub_add_cancel hk_sub
          rw [h2, Nat.sub_add_cancel hK1]
        have heq : ((K - 1 - k) * W + (W - a)) + (k * W + a) = K * W := by
          calc ((K - 1 - k) * W + (W - a)) + (k * W + a)
              = (K - 1 - k + k) * W + ((W - a) + a) := by ring
            _ = (K - 1 - k + k) * W + W := by rw [Nat.sub_add_cancel haW]
            _ = ((K - 1 - k) + k + 1) * W := by ring
            _ = K * W := by rw [hk_eq]
        exact (Nat.sub_eq_of_eq_add heq.symm)
      have hWa_lt : W - a < W := Nat.sub_lt (lt_of_lt_of_le ha.1 ha.2.le) ha.1
      unfold wheelProjZ
      rw [hsub, mul_right_add_mod ha.2, mul_right_add_mod hWa_lt]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hzero_term, hico_term]
  ring

-- ============================================================================
-- SECTION 5: ADMISSIBLE PAIR COUNT `nuAdmWheel` (PRIME-POWER & CRT)
-- ============================================================================

private theorem coprime_prime_pow_iff {p e a : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    Nat.Coprime a (p ^ e) ↔ ¬ p ∣ a := by
  rw [Nat.coprime_comm, Nat.coprime_pow_left_iff he, hp.coprime_iff_not_dvd]

private theorem dvd_mod_prime_pow_sub_iff {p e E a : ℕ} (he : 1 ≤ e) (ha : a < p ^ e) :
    p ∣ ((E + p ^ e - a) % p ^ e) ↔ a % p = E % p := by
  have hp_dvd : p ∣ p ^ e := dvd_pow_self p (Nat.ne_of_gt he)
  rw [Nat.dvd_mod_iff hp_dvd]
  have ha_le : a ≤ E + p ^ e := le_trans ha.le (Nat.le_add_left _ _)
  have hsub_z : ((E + p ^ e - a : ℕ) : ℤ) = (E : ℤ) + (p ^ e : ℤ) - (a : ℤ) := by
    have := Int.ofNat_sub ha_le
    push_cast at this
    exact this
  have hpe_z : (p : ℤ) ∣ (p ^ e : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd
  constructor
  · intro hd
    have hzd : (p : ℤ) ∣ (E : ℤ) + (p ^ e : ℤ) - (a : ℤ) := by
      rw [← hsub_z]; exact Int.natCast_dvd_natCast.mpr hd
    have hEa : (p : ℤ) ∣ (E : ℤ) - (a : ℤ) := by
      have heq : (E : ℤ) - (a : ℤ) = ((E : ℤ) + (p ^ e : ℤ) - (a : ℤ)) - (p ^ e : ℤ) := by ring
      rw [heq]; exact dvd_sub hzd hpe_z
    have hmod_z : (a : ℤ) % (p : ℤ) = (E : ℤ) % (p : ℤ) :=
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hEa)).symm
    exact_mod_cast hmod_z
  · intro hmod
    have hmod_z : (E : ℤ) % (p : ℤ) = (a : ℤ) % (p : ℤ) := by exact_mod_cast hmod.symm
    have hEa : (p : ℤ) ∣ (E : ℤ) - (a : ℤ) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_z)
    have hzd : (p : ℤ) ∣ ((E + p ^ e - a : ℕ) : ℤ) := by
      rw [hsub_z]
      have heq : (E : ℤ) + (p ^ e : ℤ) - (a : ℤ) = ((E : ℤ) - (a : ℤ)) + (p ^ e : ℤ) := by ring
      rw [heq]; exact dvd_add hEa hpe_z
    exact Int.natCast_dvd.mp hzd

/-- **Prime-Power Formula (`nuAdmWheel`):**
    `ν_adm(p^e, E) = p^{e-1} * (if p ∣ E then p - 1 else p - 2)` for every prime `p` (incl. `p = 2`) and `e ≥ 1`. -/
theorem nuAdmWheel_prime_pow (p e E : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e) :
    nuAdmWheel (p ^ e) E = p ^ (e - 1) * (if p ∣ E then p - 1 else p - 2) := by
  unfold nuAdmWheel
  set R_p := (Finset.range p).filter (fun r => r ≠ 0 ∧ r ≠ E % p)
  have hbij : ((Finset.range (p ^ e)).filter
      (fun a => Nat.Coprime a (p ^ e) ∧ Nat.Coprime ((E + p ^ e - a) % p ^ e) (p ^ e))).card =
      (Finset.range (p ^ (e - 1)) ×ˢ R_p).card := by
    refine Finset.card_bij (fun a _ => (a / p, a % p)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rcases ha with ⟨ha_lt, hcop1, hcop2⟩
      rw [coprime_prime_pow_iff hp he] at hcop1 hcop2
      rw [dvd_mod_prime_pow_sub_iff he ha_lt] at hcop2
      simp only [Finset.mem_product, Finset.mem_range, R_p, Finset.mem_filter]
      have hdiv_lt : a / p < p ^ (e - 1) := by
        apply Nat.div_lt_of_lt_mul
        rw [mul_comm p, ← pow_succ, Nat.sub_add_cancel he]
        exact ha_lt
      have hr0 : a % p ≠ 0 := fun h0 => hcop1 (Nat.dvd_of_mod_eq_zero h0)
      exact ⟨hdiv_lt, Nat.mod_lt a hp.pos, hr0, fun heq => hcop2 heq⟩
    · intro a₁ _ a₂ _ heq
      have hq : a₁ / p = a₂ / p := congrArg Prod.fst heq
      have hr : a₁ % p = a₂ % p := congrArg Prod.snd heq
      rw [← Nat.div_add_mod a₁ p, ← Nat.div_add_mod a₂ p, hq, hr]
    · rintro ⟨q, r⟩ hqr
      simp only [Finset.mem_product, Finset.mem_range, R_p, Finset.mem_filter] at hqr
      rcases hqr with ⟨hq_lt, hr_lt, hr0, hrE⟩
      refine ⟨q * p + r, ?_, ?_⟩
      · have hlt : q * p + r < p ^ e := by
          have hpe : p ^ e = p ^ (e - 1) * p := by
            rw [← pow_succ, Nat.sub_add_cancel he]
          rw [hpe]
          nlinarith
        have hmod : (q * p + r) % p = r := mul_right_add_mod hr_lt
        have hcop1 : Nat.Coprime (q * p + r) (p ^ e) := by
          rw [coprime_prime_pow_iff hp he, Nat.dvd_iff_mod_eq_zero, hmod]
          exact hr0
        have hcop2 : Nat.Coprime ((E + p ^ e - (q * p + r)) % p ^ e) (p ^ e) := by
          rw [coprime_prime_pow_iff hp he, dvd_mod_prime_pow_sub_iff he hlt, hmod]
          exact hrE
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop1, hcop2⟩
      · ext
        · dsimp only
          exact mul_right_add_div hp.pos hr_lt
        · dsimp only
          exact mul_right_add_mod hr_lt
  rw [hbij, Finset.card_product, Finset.card_range]
  congr 1
  have hRsdiff : R_p = Finset.range p \ insert (E % p) {0} := by
    ext r
    simp only [R_p, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hsub : insert (E % p) ({0} : Finset ℕ) ⊆ Finset.range p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
    rcases hx with rfl | rfl
    · exact Nat.mod_lt E hp.pos
    · exact hp.pos
  rw [hRsdiff, Finset.card_sdiff_of_subset hsub, Finset.card_range]
  by_cases hdvd : p ∣ E
  · have hE0 : E % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp only [hdvd, ↓reduceIte, hE0, Finset.insert_eq_self.mpr (Finset.mem_singleton_self 0),
      Finset.card_singleton]
  · have hEne : E % p ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hnot_mem : E % p ∉ ({0} : Finset ℕ) := by simpa using hEne
    simp only [hdvd, ↓reduceIte, Finset.card_insert_of_notMem hnot_mem, Finset.card_singleton]

private theorem coprime_sub_mod_of_dvd_mul {W₁ W₂ E a : ℕ}
    (hW1 : 0 < W₁) (hW2 : 0 < W₂) (ha : a < W₁ * W₂) :
    ((E + W₁ * W₂ - a) % (W₁ * W₂)) % W₁ = (E + W₁ - (a % W₁)) % W₁ ∧
    ((E + W₁ * W₂ - a) % (W₁ * W₂)) % W₂ = (E + W₂ - (a % W₂)) % W₂ := by
  have helper : ∀ M K : ℕ, 0 < M → M ∣ K → a < K →
      ((E + K - a) % K) % M = (E + M - (a % M)) % M := by
    intro M K hM hMK haK
    rw [Nat.mod_mod_of_dvd _ hMK]
    have haM : a % M < M := Nat.mod_lt a hM
    have ha_le : a ≤ E + K := le_trans haK.le (Nat.le_add_left _ _)
    have ham_le : a % M ≤ E + M := le_trans haM.le (Nat.le_add_left _ _)
    have hmod_z : (((E + K - a : ℕ) : ℤ) % (M : ℤ)) =
        (((E + M - (a % M) : ℕ) : ℤ) % (M : ℤ)) := by
      have hz1 : ((E + K - a : ℕ) : ℤ) = (E : ℤ) + (K : ℤ) - (a : ℤ) := by
        have := Int.ofNat_sub ha_le; push_cast at this; exact this
      have hz2 : ((E + M - (a % M) : ℕ) : ℤ) = (E : ℤ) + (M : ℤ) - ((a % M : ℕ) : ℤ) := by
        have := Int.ofNat_sub ham_le; push_cast at this; exact this
      rw [hz1, hz2, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      rcases hMK with ⟨t, rfl⟩
      have hdiv_z : (M : ℤ) ∣ (M : ℤ) * (t : ℤ) - (M : ℤ) - ((a : ℤ) - ((a % M : ℕ) : ℤ)) := by
        refine dvd_sub (dvd_sub (dvd_mul_right _ _) (dvd_refl _)) ?_
        have hda : M * (a / M) + a % M = a := Nat.div_add_mod a M
        have hz_div : (a : ℤ) - ((a % M : ℕ) : ℤ) = (M : ℤ) * ((a / M : ℕ) : ℤ) := by
          have : (a : ℤ) = (M : ℤ) * ((a / M : ℕ) : ℤ) + ((a % M : ℕ) : ℤ) := by
            exact_mod_cast hda.symm
          linarith
        rw [hz_div]
        exact dvd_mul_right _ _
      have heq : ((E : ℤ) + ((M * t : ℕ) : ℤ) - (a : ℤ)) -
          ((E : ℤ) + (M : ℤ) - ((a % M : ℕ) : ℤ)) =
          (M : ℤ) * (t : ℤ) - (M : ℤ) - ((a : ℤ) - ((a % M : ℕ) : ℤ)) := by
        push_cast; ring
      rw [heq]
      exact Int.emod_eq_zero_of_dvd hdiv_z
    exact_mod_cast hmod_z
  exact ⟨helper W₁ (W₁ * W₂) hW1 (dvd_mul_right W₁ W₂) ha,
         helper W₂ (W₁ * W₂) hW2 (dvd_mul_left W₂ W₁) ha⟩

private theorem coprime_mul_split_mod {a W₁ W₂ : ℕ} :
    Nat.Coprime a (W₁ * W₂) ↔ Nat.Coprime (a % W₁) W₁ ∧ Nat.Coprime (a % W₂) W₂ := by
  rw [Nat.coprime_mul_iff_right, coprime_mod_iff_left, coprime_mod_iff_left]

/-- **CRT Multiplicativity (`nuAdmWheel`):**
    For coprime wheels `W₁, W₂`, `ν_adm(W₁ * W₂, E) = ν_adm(W₁, E) * ν_adm(W₂, E)`. -/
theorem nuAdmWheel_mul_of_coprime (W₁ W₂ E : ℕ) (hcop : Nat.Coprime W₁ W₂) :
    nuAdmWheel (W₁ * W₂) E = nuAdmWheel W₁ E * nuAdmWheel W₂ E := by
  by_cases hW1 : W₁ = 0
  · subst hW1; simp [nuAdmWheel]
  by_cases hW2 : W₂ = 0
  · subst hW2; simp [nuAdmWheel]
  have hpos1 : 0 < W₁ := Nat.pos_of_ne_zero hW1
  have hpos2 : 0 < W₂ := Nat.pos_of_ne_zero hW2
  have hpos12 : 0 < W₁ * W₂ := Nat.mul_pos hpos1 hpos2
  unfold nuAdmWheel
  set S12 := (Finset.range (W₁ * W₂)).filter
    (fun a => Nat.Coprime a (W₁ * W₂) ∧ Nat.Coprime ((E + W₁ * W₂ - a) % (W₁ * W₂)) (W₁ * W₂))
  set S1 := (Finset.range W₁).filter (fun a => Nat.Coprime a W₁ ∧ Nat.Coprime ((E + W₁ - a) % W₁) W₁)
  set S2 := (Finset.range W₂).filter (fun a => Nat.Coprime a W₂ ∧ Nat.Coprime ((E + W₂ - a) % W₂) W₂)
  rw [← Finset.card_product]
  refine Finset.card_bij (fun a _ => (a % W₁, a % W₂)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rcases ha with ⟨ha_lt, hcop1, hcop2⟩
    have hc1 := coprime_mul_split_mod.mp hcop1
    have hc2 := coprime_mul_split_mod.mp hcop2
    have hsub := coprime_sub_mod_of_dvd_mul (E := E) hpos1 hpos2 ha_lt
    rw [hsub.1] at hc2
    rw [hsub.2] at hc2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, S1, S2]
    exact ⟨⟨Nat.mod_lt a hpos1, hc1.1, hc2.1⟩, ⟨Nat.mod_lt a hpos2, hc1.2, hc2.2⟩⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have hm1 : a₁ ≡ a₂ [MOD W₁] := congrArg Prod.fst heq
    have hm2 : a₁ ≡ a₂ [MOD W₂] := congrArg Prod.snd heq
    have hm12 : a₁ ≡ a₂ [MOD W₁ * W₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
    change a₁ % (W₁ * W₂) = a₂ % (W₁ * W₂) at hm12
    rwa [Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] at hm12
  · rintro ⟨r₁, r₂⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, S1, S2] at hmem
    rcases hmem with ⟨⟨hr1_lt, hr1_c1, hr1_c2⟩, ⟨hr2_lt, hr2_c1, hr2_c2⟩⟩
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop r₁ r₂
    set a := k % (W₁ * W₂)
    have ha_lt : a < W₁ * W₂ := Nat.mod_lt k hpos12
    have ha1 : a % W₁ = r₁ := by
      have h1 : k % (W₁ * W₂) % W₁ = k % W₁ := Nat.mod_mod_of_dvd k (dvd_mul_right W₁ W₂)
      change k % W₁ = r₁ % W₁ at hk1
      rw [h1, hk1, Nat.mod_eq_of_lt hr1_lt]
    have ha2 : a % W₂ = r₂ := by
      have h2 : k % (W₁ * W₂) % W₂ = k % W₂ := Nat.mod_mod_of_dvd k (dvd_mul_left W₂ W₁)
      change k % W₂ = r₂ % W₂ at hk2
      rw [h2, hk2, Nat.mod_eq_of_lt hr2_lt]
    have hcop_a : Nat.Coprime a (W₁ * W₂) :=
      coprime_mul_split_mod.mpr ⟨ha1 ▸ hr1_c1, ha2 ▸ hr2_c1⟩
    have hsub := coprime_sub_mod_of_dvd_mul (E := E) hpos1 hpos2 ha_lt
    have hcop_sub : Nat.Coprime ((E + W₁ * W₂ - a) % (W₁ * W₂)) (W₁ * W₂) := by
      refine coprime_mul_split_mod.mpr ⟨?_, ?_⟩
      · rw [hsub.1, ha1]; exact hr1_c2
      · rw [hsub.2, ha2]; exact hr2_c2
    refine ⟨a, ?_, Prod.ext ha1 ha2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, hcop_a, hcop_sub⟩

end


end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WheelOrthogonalSplitEngine
