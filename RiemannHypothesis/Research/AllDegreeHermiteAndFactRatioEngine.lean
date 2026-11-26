module

public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine

open Complex Polynomial Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge

@[expose] public section

/-!
# `GRH19b.1a` (Option A): All-Degree Hermite Interlacing & `hPoly` Factorial Ratio Engine
1. Probabilist's Hermite `hermiteProbPoly d`: `Monic`, `natDegree = d`, exact `hermiteProbCoeff`, & strict sign-alternation interlacing.
2. Finite-difference vanishing `finDiff_poly_eval`, `shifted_choose_pow_sum`, `hPoly` complete-homogeneous polynomials, & exact `O(n^{-(d+1)})` expansion of `factRatio n k` (zero logs).
-/

-- SECTION 1: PROBABILIST'S HERMITE POLYNOMIALS & STRICT SIGN ALTERNATION

/-- Probabilist's Hermite polynomial `H_d(X)` via `H_0 = 1`, `H_1 = X`, `H_{d+2} = X H_{d+1} - (d+1) H_d`. -/
noncomputable def hermiteProbPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | d + 2 => Polynomial.X * hermiteProbPoly (d + 1) -
      Polynomial.C ((d + 1 : ℕ) : ℝ) * hermiteProbPoly d

/-- Closed-form coefficient of `X^j` in `hermiteProbPoly d`. -/
noncomputable def hermiteProbCoeff (d j : ℕ) : ℝ :=
  if j ≤ d ∧ (d - j) % 2 = 0 then
    let m := (d - j) / 2
    ((-1 : ℝ) ^ m) * (Nat.factorial d : ℝ) /
      ((Nat.factorial m : ℝ) * (Nat.factorial j : ℝ) * (2 : ℝ) ^ m)
  else 0

theorem hermiteProbPoly_monic_and_natDegree (d : ℕ) :
    (hermiteProbPoly d).Monic ∧ (hermiteProbPoly d).natDegree = d := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    | 1 => exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    | k + 2 =>
      have ih1 := ih (k + 1) (by lia)
      have ih0 := ih k (by lia)
      have hX_mon : (Polynomial.X * hermiteProbPoly (k + 1)).Monic := Polynomial.monic_X.mul ih1.1
      have hX_deg : (Polynomial.X * hermiteProbPoly (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.monic_X.natDegree_mul' ih1.1.ne_zero, Polynomial.natDegree_X, ih1.2]; ring
      have hsub_deg : (Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteProbPoly k).natDegree <
          (Polynomial.X * hermiteProbPoly (k + 1)).natDegree := by
        rw [hX_deg]; exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [ih0.2]; lia)
      change (Polynomial.X * hermiteProbPoly (k + 1) -
        Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteProbPoly k).Monic ∧
        (Polynomial.X * hermiteProbPoly (k + 1) -
        Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteProbPoly k).natDegree = k + 2
      refine ⟨hX_mon.sub_of_left (Polynomial.degree_lt_degree hsub_deg), ?_⟩
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hsub_deg, hX_deg]

private theorem hermiteProbCoeff_succ_recurrence (k j : ℕ) :
    hermiteProbCoeff (k + 2) j =
      (if 1 ≤ j then hermiteProbCoeff (k + 1) (j - 1) else 0) -
        ((k + 1 : ℕ) : ℝ) * hermiteProbCoeff k j := by
  unfold hermiteProbCoeff
  by_cases hj0 : j = 0
  · subst hj0
    simp only [show ¬ 1 ≤ 0 by lia, ↓reduceIte, zero_sub, Nat.zero_le, true_and, Nat.sub_zero]
    by_cases hpar : (k + 2) % 2 = 0
    · have hk_par : k % 2 = 0 := by lia
      have hm : (k + 2) / 2 = k / 2 + 1 := by lia
      simp only [hpar, hk_par, ↓reduceIte, hm, Nat.factorial_zero, Nat.cast_one]
      set m := k / 2
      have hfm : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfk2 : ((Nat.factorial (k + 2) : ℕ) : ℝ) =
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hk2_eq : ((k + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : k + 2 = 2 * (m + 1))
      rw [pow_succ, pow_succ, hfm, hfk2, hk2_eq]
      have hfm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hfm_ne, hm1_ne, h2m_ne]
    · simp only [hpar, show k % 2 ≠ 0 by lia, ↓reduceIte, mul_zero, neg_zero]
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    simp only [hj1, ↓reduceIte]
    by_cases hle2 : j ≤ k + 2
    · by_cases hpar : (k + 2 - j) % 2 = 0
      · have hle1 : j - 1 ≤ k + 1 := by lia
        have hdiff1 : k + 1 - (j - 1) = k + 2 - j := by lia
        by_cases hlek : j ≤ k
        · have hpark : (k - j) % 2 = 0 := by lia
          have hmk : (k + 2 - j) / 2 = (k - j) / 2 + 1 := by lia
          simp only [hle2, hpar, hle1, hlek, hpark, and_self, ↓reduceIte, hdiff1, hmk]
          set m := (k - j) / 2
          have hfm1 : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hfk2 : ((Nat.factorial (k + 2) : ℕ) : ℝ) =
              ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
          have hfk1 : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hfj : ((Nat.factorial j : ℕ) : ℝ) = (j : ℝ) * (Nat.factorial (j - 1) : ℝ) := by
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
            rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
          have hlin : ((k + 2 : ℕ) : ℝ) = (j : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by lia : k + 2 = j + 2 * (m + 1))
          rw [pow_succ, pow_succ, hfm1, hfk2, hfk1, hfj, hlin]
          have hfm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hfj1_ne : (Nat.factorial (j - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hj_ne : (j : ℝ) ≠ 0 := by positivity
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hfm_ne, hfj1_ne, hj_ne, hm1_ne, h2m_ne]; ring
        · have hj_eq : j = k + 2 := by lia
          subst hj_eq
          have hsub1 : k + 2 - 1 = k + 1 := by lia
          simp only [hsub1, le_refl, Nat.sub_self, Nat.zero_mod, and_self, ↓reduceIte,
            show ¬ k + 2 ≤ k by lia, false_and, mul_zero, sub_zero, Nat.zero_div, pow_zero,
            Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
          rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 2))),
            div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1)))]
      · simp only [hle2, hpar, show (k + 1 - (j - 1)) % 2 ≠ 0 by lia,
          show ¬ (j ≤ k ∧ (k - j) % 2 = 0) from fun ⟨h1, h2⟩ => hpar (by lia),
          and_false, ↓reduceIte, mul_zero, sub_zero]
    · simp only [hle2, show ¬ j - 1 ≤ k + 1 by lia, show ¬ j ≤ k by lia,
        false_and, ↓reduceIte, mul_zero, sub_zero]

theorem hermiteProbPoly_coeff_eq (d j : ℕ) :
    (hermiteProbPoly d).coeff j = hermiteProbCoeff d j := by
  induction d using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    match n with
    | 0 =>
      unfold hermiteProbPoly hermiteProbCoeff
      by_cases hj : j = 0
      · subst hj; simp
      · simp [Polynomial.coeff_one, hj, show ¬ j ≤ 0 by lia]
    | 1 =>
      unfold hermiteProbPoly hermiteProbCoeff
      by_cases hj1 : j = 1
      · subst hj1; simp
      · simp [Polynomial.coeff_X, Ne.symm hj1, show ¬ (j ≤ 1 ∧ (1 - j) % 2 = 0) from fun ⟨_, _⟩ => by lia]
    | k + 2 =>
      change (Polynomial.X * hermiteProbPoly (k + 1) -
        Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteProbPoly k).coeff j = hermiteProbCoeff (k + 2) j
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hermiteProbCoeff_succ_recurrence k j]
      cases j with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, ih k (by lia) 0]
        simp
      | succ j' =>
        rw [Polynomial.coeff_X_mul, ih (k + 1) (by lia) j', ih k (by lia) (j' + 1)]
        simp

/-- Direct elementary large-`|x|` sign lemma for any monic polynomial `P : Polynomial ℝ` of degree `d ≥ 1`. -/
private theorem exists_large_sign_of_monic {P : Polynomial ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hmon : P.Monic) (hdeg : P.natDegree = d) (M : ℝ) :
    (∃ R : ℝ, M < R ∧ 0 < P.eval R) ∧
    (∃ L : ℝ, L < -M ∧ (d % 2 = 0 → 0 < P.eval L) ∧ (d % 2 ≠ 0 → P.eval L < 0)) := by
  set C : ℝ := ∑ j ∈ Finset.range d, |P.coeff j|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set R : ℝ := max (max (|M| + 1) 1) (C + 2)
  have hR_gt_M : M < R := lt_of_le_of_lt (le_abs_self M) (lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _)))
  have hR_gt_negM : -M < R := lt_of_le_of_lt (neg_le_abs M) (lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _)))
  have hR1 : 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRC : C + 2 ≤ R := le_max_right _ _
  have heval_split : ∀ x : ℝ, P.eval x = x ^ d + ∑ j ∈ Finset.range d, P.coeff j * x ^ j := fun x => by
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm]
    have hcd : P.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    rw [hcd, one_mul]
  have hrem_bd : ∀ x : ℝ, |x| = R → |∑ j ∈ Finset.range d, P.coeff j * x ^ j| ≤ C * R ^ (d - 1) := fun x hx => by
    calc |∑ j ∈ Finset.range d, P.coeff j * x ^ j|
        ≤ ∑ j ∈ Finset.range d, |P.coeff j * x ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range d, |P.coeff j| * R ^ (d - 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_pow, hx]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by have := Finset.mem_range.mp hj; lia)) (abs_nonneg _)
      _ = C * R ^ (d - 1) := by rw [← Finset.sum_mul]
  have hdom : C * R ^ (d - 1) < R ^ d := by
    have hRd : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by lia, pow_succ, mul_comm]
    rw [hRd]; exact mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
  refine ⟨⟨R, hR_gt_M, ?_⟩, ⟨-R, by linarith, ?_, ?_⟩⟩
  · rw [heval_split R]
    have h1 := (abs_le.mp (hrem_bd R (abs_of_pos (by linarith)))).1
    linarith
  · intro hev
    rw [heval_split (-R)]
    have hpow : (-R) ^ d = R ^ d := by
      obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m := ⟨d / 2, by lia⟩
      rw [pow_mul, neg_sq, ← pow_mul]
    rw [hpow]
    have h1 := (abs_le.mp (hrem_bd (-R) (by rw [abs_neg, abs_of_pos (by linarith)]))).1
    linarith
  · intro hodd
    rw [heval_split (-R)]
    have hpow : (-R) ^ d = -(R ^ d) := by
      obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m + 1 := ⟨d / 2, by lia⟩
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    rw [hpow]
    have h1 := (abs_le.mp (hrem_bd (-R) (by rw [abs_neg, abs_of_pos (by linarith)]))).2
    linarith

/-- Elementary real factoring of a monic degree-`d` polynomial with `d` strictly increasing roots. -/
private theorem monic_eq_prod_of_strict_roots {P : Polynomial ℝ} {d : ℕ}
    (hmon : P.Monic) (hdeg : P.natDegree = d) (r : ℕ → ℝ)
    (hmono : ∀ i j : ℕ, i < j → j < d → r i < r j)
    (hroots : ∀ i : ℕ, i < d → P.eval (r i) = 0) :
    P = ∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (r j)) := by
  have hdvd : ∀ k : ℕ, (∀ i j, i < j → j < k → r i < r j) → (∀ i < k, P.eval (r i) = 0) →
      (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (r j))) ∣ P := by
    intro k; induction k with
    | zero => intros; simp
    | succ m ih =>
      intro hm hr
      obtain ⟨R, hPR⟩ := ih (fun i j h1 h2 => hm i j h1 (Nat.lt_succ_of_lt h2))
        (fun i hi => hr i (Nat.lt_succ_of_lt hi))
      have hrk := hr m (Nat.lt_succ_self m)
      rw [hPR, Polynomial.eval_mul, Polynomial.eval_prod] at hrk
      have hp_ne : (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (r j)).eval (r m)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro j hj
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        linarith [hm j m (Finset.mem_range.mp hj) (Nat.lt_succ_self m)]
      obtain ⟨S, hRS⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp hrk).resolve_left hp_ne)
      exact ⟨S, by rw [Finset.prod_range_succ, mul_assoc, ← hRS, hPR]⟩
  obtain ⟨Q, hPQ⟩ := hdvd d hmono hroots
  have hpmon : (∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (r j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hpdeg : (∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (r j))).natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]; simp
  have hQ_ne : Q ≠ 0 := fun h0 => hmon.ne_zero (by rw [hPQ, h0, mul_zero])
  have hQ_deg0 : Q.natDegree = 0 := by
    have := hpmon.natDegree_mul' hQ_ne; rw [← hPQ, hdeg, hpdeg] at this; lia
  have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0
  have hlead : Q.coeff 0 = 1 := by
    have h1 := hmon.leadingCoeff
    rw [hPQ, hQ_eq, Polynomial.leadingCoeff_mul, hpmon.leadingCoeff, one_mul, Polynomial.leadingCoeff_C] at h1
    exact h1
  rw [hPQ, hQ_eq, hlead, map_one, mul_one]

/-- **`GRH19b.1` (All-Degree Probabilist's Hermite Strict Interlacing & Sign-Alternation Theorem):**
    For EVERY degree `d ≥ 1`, `hermiteProbPoly d` admits `d + 1` strictly increasing sample points
    `x 0 < x 1 < ... < x d` where `(-1)^{d - j} H_d(x_j) > 0` strictly! -/
theorem hermiteProbPoly_exists_strict_sign_alternation (d : ℕ) (hd : 1 ≤ d) :
    ∃ x : ℕ → ℝ, (∀ i : ℕ, i < d → x i < x (i + 1)) ∧
      (∀ j : ℕ, j ≤ d →
        ((d - j) % 2 = 0 → 0 < (hermiteProbPoly d).eval (x j)) ∧
        ((d - j) % 2 ≠ 0 → (hermiteProbPoly d).eval (x j) < 0)) := by
  have hinter : ∀ n : ℕ, 1 ≤ n →
      ∃ r : ℕ → ℝ,
        (∀ i : ℕ, i + 1 < n → r i < r (i + 1)) ∧
        (∀ i : ℕ, i < n → (hermiteProbPoly n).eval (r i) = 0) ∧
        (∀ i : ℕ, i < n →
          ((n - 1 - i) % 2 = 0 → 0 < (hermiteProbPoly (n - 1)).eval (r i)) ∧
          ((n - 1 - i) % 2 ≠ 0 → (hermiteProbPoly (n - 1)).eval (r i) < 0)) ∧
        (∃ x : ℕ → ℝ, (∀ i : ℕ, i < n → x i < x (i + 1)) ∧
          (∀ j : ℕ, j ≤ n →
            ((n - j) % 2 = 0 → 0 < (hermiteProbPoly n).eval (x j)) ∧
            ((n - j) % 2 ≠ 0 → (hermiteProbPoly n).eval (x j) < 0))) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨fun _ => 0, fun _ hi => by lia, fun i hi => by simp [hermiteProbPoly],
        fun i hi => ⟨fun _ => by simp [hermiteProbPoly], fun h => by lia⟩,
        fun j => if j = 0 then -1 else 1, fun i hi => by dsimp only; rw [show i = 0 by lia]; norm_num,
        fun j hj => ?_⟩
      have hjc : j = 0 ∨ j = 1 := by lia
      rcases hjc with rfl | rfl <;> simp [hermiteProbPoly]
    | succ k hk ih =>
      obtain ⟨r, hr_mono, hr_zero, hr_prev, _⟩ := ih
      have hr_lt : ∀ i j : ℕ, i < j → j < k → r i < r j := fun i j hij hjk => by
        induction hij with
        | refl => exact hr_mono i hjk
        | @step m hm ih2 => exact (ih2 (Nat.lt_of_succ_lt hjk)).trans (hr_mono m hjk)
      set M : ℝ := |r 0| + |r (k - 1)| + 1
      have ⟨hmon_s, hdeg_s⟩ := hermiteProbPoly_monic_and_natDegree (k + 1)
      obtain ⟨⟨R, hR_gt, hR_pos⟩, ⟨L, hL_lt, hL_ev, hL_odd⟩⟩ :=
        exists_large_sign_of_monic (by lia) hmon_s hdeg_s M
      have hL_lt_r0 : L < r 0 := by
        have : -M ≤ r 0 := by dsimp only [M]; linarith [neg_le_abs (r 0), abs_nonneg (r (k - 1))]
        linarith
      have hrk_lt_R : r (k - 1) < R := by
        have : r (k - 1) ≤ M := by dsimp only [M]; linarith [le_abs_self (r (k - 1)), abs_nonneg (r 0)]
        linarith
      let x : ℕ → ℝ := fun j => if j = 0 then L else if j ≤ k then r (j - 1) else R
      have hx_mono : ∀ i : ℕ, i < k + 1 → x i < x (i + 1) := fun i hi => by
        by_cases hi0 : i = 0
        · subst hi0; simp [x, hk, hL_lt_r0]
        · by_cases hik : i = k
          · rw [hik]
            simp only [x, show ¬ k = 0 by lia, le_refl, ↓reduceIte, show ¬ k + 1 = 0 by lia, show ¬ k + 1 ≤ k by lia]
            exact hrk_lt_R
          · have hi1 : 1 ≤ i := by lia
            have hi_lt : i < k := by lia
            simp only [x, hi0, hi_lt.le, ↓reduceIte, show ¬ i + 1 = 0 by lia, show i + 1 ≤ k by lia, Nat.add_sub_cancel]
            have := hr_mono (i - 1) (by lia)
            rwa [Nat.sub_add_cancel hi1] at this
      have hH_rec : ∀ t : ℝ, (hermiteProbPoly (k + 1)).eval t =
          t * (hermiteProbPoly k).eval t - (k : ℝ) * (hermiteProbPoly (k - 1)).eval t := fun t => by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
        rw [Nat.add_sub_cancel]
        change (Polynomial.X * hermiteProbPoly (m + 1) -
          Polynomial.C ((m + 1 : ℕ) : ℝ) * hermiteProbPoly m).eval t = _
        simp
      have hx_sign : ∀ j : ℕ, j ≤ k + 1 →
          ((k + 1 - j) % 2 = 0 → 0 < (hermiteProbPoly (k + 1)).eval (x j)) ∧
          ((k + 1 - j) % 2 ≠ 0 → (hermiteProbPoly (k + 1)).eval (x j) < 0) := fun j hj => by
        by_cases hj0 : j = 0
        · subst hj0; simp only [x, ↓reduceIte, Nat.sub_zero]; exact ⟨hL_ev, hL_odd⟩
        · by_cases hjk : j = k + 1
          · subst hjk
            simp only [x, hj0, show ¬ k + 1 ≤ k by lia, ↓reduceIte, Nat.sub_self, Nat.zero_mod]
            exact ⟨fun _ => hR_pos, fun h => absurd rfl h⟩
          · have hle : j ≤ k := by lia
            have hj1 : j - 1 < k := by lia
            simp only [x, hj0, hle, ↓reduceIte]
            rw [hH_rec (r (j - 1)), hr_zero (j - 1) hj1, mul_zero, zero_sub]
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
            have hpr := hr_prev (j - 1) hj1
            have hpar : (k - 1 - (j - 1)) + 1 = k + 1 - j := by lia
            constructor
            · intro hev
              have hodd : (k - 1 - (j - 1)) % 2 ≠ 0 := by lia
              have := hpr.2 hodd; nlinarith
            · intro hodd
              have hev : (k - 1 - (j - 1)) % 2 = 0 := by lia
              have := hpr.1 hev; nlinarith
      -- Extract `k + 1` strictly interlacing roots `r' i ∈ (x i, x (i + 1))` via IVT
      have hex : ∀ i : ℕ, i < k + 1 → ∃ t : ℝ, x i < t ∧ t < x (i + 1) ∧ (hermiteProbPoly (k + 1)).eval t = 0 := by
        intro i hi
        have hlt := hx_mono i hi
        have hcont : ContinuousOn (fun t => (hermiteProbPoly (k + 1)).eval t) (Set.Icc (x i) (x (i + 1))) :=
          (hermiteProbPoly (k + 1)).continuous.continuousOn
        rcases Nat.mod_two_eq_zero_or_one (k + 1 - i) with hev | hodd
        · have h1 := (hx_sign i hi.le).1 hev
          have h2 := (hx_sign (i + 1) hi).2 (by lia)
          obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hlt.le hcont ⟨h2.le, h1.le⟩
          exact ⟨t, lt_of_le_of_ne ht.1 fun h => by rw [← h] at h0; linarith,
            lt_of_le_of_ne ht.2 fun h => by rw [h] at h0; linarith, h0⟩
        · have h1 := (hx_sign i hi.le).2 (by lia)
          have h2 := (hx_sign (i + 1) hi).1 (by lia)
          obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hlt.le hcont ⟨h1.le, h2.le⟩
          exact ⟨t, lt_of_le_of_ne ht.1 fun h => by rw [← h] at h0; linarith,
            lt_of_le_of_ne ht.2 fun h => by rw [h] at h0; linarith, h0⟩
      let r' : ℕ → ℝ := fun i => if h : i < k + 1 then Classical.choose (hex i h) else 0
      have hr'_spec : ∀ i < k + 1, x i < r' i ∧ r' i < x (i + 1) ∧ (hermiteProbPoly (k + 1)).eval (r' i) = 0 :=
        fun i hi => by dsimp only [r']; rw [dite_eq_left hi]; exact Classical.choose_spec (hex i hi)
      have hr'_mono : ∀ i : ℕ, i + 1 < k + 1 → r' i < r' (i + 1) := fun i hi =>
        lt_trans (hr'_spec i (by lia)).2.1 (hr'_spec (i + 1) hi).1
      -- Factor `H_k = ∏_{m < k} (X - r m)` to determine the exact strict sign of `H_k(r' i)`!
      have ⟨hmon_k, hdeg_k⟩ := hermiteProbPoly_monic_and_natDegree k
      have hfac := monic_eq_prod_of_strict_roots hmon_k hdeg_k r hr_lt hr_zero
      have hsign_prod : ∀ i : ℕ, i < k + 1 →
          ((k - i) % 2 = 0 → 0 < (hermiteProbPoly k).eval (r' i)) ∧
          ((k - i) % 2 ≠ 0 → (hermiteProbPoly k).eval (r' i) < 0) := fun i hi => by
        rw [hfac, Polynomial.eval_prod]
        have hpos_m : ∀ m : ℕ, m < k → m < i → 0 < (Polynomial.X - Polynomial.C (r m)).eval (r' i) := fun m _ hmi => by
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          have hxm : x (m + 1) = r m := by simp [x, show m + 1 ≤ k by lia]
          have hle_x : x (m + 1) ≤ x i := by
            have hstep : ∀ a b, a ≤ b → b ≤ k + 1 → x a ≤ x b := fun a b hab hb => by
              induction hab with
              | refl => exact le_rfl
              | @step q hq ihq => exact (ihq (by lia)).trans (hx_mono q (by lia)).le
            exact hstep (m + 1) i hmi hi.le
          linarith [(hr'_spec i hi).1]
        have hneg_m : ∀ m : ℕ, m < k → i ≤ m → (Polynomial.X - Polynomial.C (r m)).eval (r' i) < 0 := fun m hmk him => by
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          have hxm : x (m + 1) = r m := by simp [x, show m + 1 ≤ k by lia]
          have hle_x : x (i + 1) ≤ x (m + 1) := by
            have hstep : ∀ a b, a ≤ b → b ≤ k + 1 → x a ≤ x b := fun a b hab hb => by
              induction hab with
              | refl => exact le_rfl
              | @step q hq ihq => exact (ihq (by lia)).trans (hx_mono q (by lia)).le
            exact hstep (i + 1) (m + 1) (by lia) (by lia)
          linarith [(hr'_spec i hi).2.1]
        -- Split `range k` into `range (min i k)` (positive) and `Ico (min i k) k` (negative)
        have hprod_eq : (∏ m ∈ Finset.range k, (Polynomial.X - Polynomial.C (r m)).eval (r' i)) =
            (-1 : ℝ) ^ (k - i) * ∏ m ∈ Finset.range k, |(Polynomial.X - Polynomial.C (r m)).eval (r' i)| := by
          have hcard : ((Finset.range k).filter (fun m => i ≤ m)).card = k - i := by
            have hset : (Finset.range k).filter (fun m => i ≤ m) = Finset.Ico i k := by
              ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; lia
            rw [hset, Nat.card_Ico]
          have hpt : ∀ m ∈ Finset.range k, (Polynomial.X - Polynomial.C (r m)).eval (r' i) =
              (if i ≤ m then (-1 : ℝ) else 1) * |(Polynomial.X - Polynomial.C (r m)).eval (r' i)| := fun m hm => by
            by_cases him : i ≤ m
            · simp only [him, ↓reduceIte]; rw [abs_of_neg (hneg_m m (Finset.mem_range.mp hm) him)]; ring
            · simp only [him, ↓reduceIte]; rw [abs_of_pos (hpos_m m (Finset.mem_range.mp hm) (by lia)), one_mul]
          rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
            Finset.prod_const_one, mul_one, hcard]
        have habs_pos : 0 < ∏ m ∈ Finset.range k, |(Polynomial.X - Polynomial.C (r m)).eval (r' i)| :=
          Finset.prod_pos fun m hm => by
            by_cases him : i ≤ m
            · exact abs_pos.mpr (hneg_m m (Finset.mem_range.mp hm) him).ne
            · exact abs_pos.mpr (hpos_m m (Finset.mem_range.mp hm) (by lia)).ne'
        rw [hprod_eq]
        constructor
        · intro hev
          obtain ⟨q, hq⟩ : ∃ q, k - i = 2 * q := ⟨(k - i) / 2, by lia⟩
          rw [hq, pow_mul, neg_one_sq, one_pow, one_mul]; exact habs_pos
        · intro hodd
          obtain ⟨q, hq⟩ : ∃ q, k - i = 2 * q + 1 := ⟨(k - i) / 2, by lia⟩
          rw [hq, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]; linarith
      refine ⟨r', hr'_mono, fun i hi => (hr'_spec i hi).2.2, ?_, x, hx_mono, hx_sign⟩
      intro i hi; simpa [Nat.add_sub_cancel] using hsign_prod i hi
  exact (hinter d hd).choose_spec.2.2.2

-- ============================================================================
-- SECTION 2: FINITE-DIFFERENCE VANISHING & POLYNOMIAL `hPoly` FACTORIAL RATIO
-- ============================================================================

private theorem coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

private theorem eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.eval_add, ih]

private theorem natDegree_finset_sum_lt_of_forall {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (B : ℕ)
    (hBpos : 0 < B) (hB : ∀ i ∈ s, (f i).natDegree < B) : (∑ i ∈ s, f i).natDegree < B := by
  induction s using Finset.cons_induction with
  | empty => simpa using hBpos
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (Polynomial.natDegree_add_le _ _).trans_lt
      (max_lt (hB a (Finset.mem_cons_self _ _)) (ih fun i hi => hB i (Finset.mem_cons_of_mem hi)))

/-- Exact `m`-th forward difference of any polynomial `P` of degree `< m` vanishes,
    and for degree `m` equals `m! * P.coeff m`. -/
theorem finDiff_poly_eval (P : Polynomial ℝ) :
    ∀ m : ℕ,
      (P.natDegree < m → ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * P.eval (k : ℝ) = 0) ∧
      (P.natDegree ≤ m → ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * P.eval (k : ℝ) =
        (Nat.factorial m : ℝ) * P.coeff m) := by
  intro m
  induction m generalizing P with
  | zero =>
    refine ⟨fun h => by lia, fun h => ?_⟩
    have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by lia)
    rw [Finset.sum_range_one, hP]; simp
  | succ m ih =>
    let ΔP : Polynomial ℝ := P.comp (Polynomial.X + 1) - P
    have hstep : ∑ k ∈ Finset.range (m + 2), (-1 : ℝ) ^ (m + 1 - k) * ((m + 1).choose k : ℝ) * P.eval (k : ℝ) =
        ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * ΔP.eval (k : ℝ) := by
      have hΔ : ∀ k : ℕ, ΔP.eval (k : ℝ) = P.eval ((k + 1 : ℕ) : ℝ) - P.eval (k : ℝ) := fun k => by
        dsimp only [ΔP]; simp [Polynomial.eval_comp]
      simp_rw [hΔ, mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
        Nat.choose_zero_right, Nat.sub_zero, Nat.cast_zero]
      have hreidx : ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * P.eval ((k + 1 : ℕ) : ℝ) =
          P.eval ((m + 1 : ℕ) : ℝ) + ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * P.eval ((k + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ]; simp; ring
      have hreidx2 : ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * P.eval (k : ℝ) =
          (-1 : ℝ) ^ m * P.eval 0 + ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - (k + 1)) * (m.choose (k + 1) : ℝ) * P.eval ((k + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ']; simp; ring
      rw [hreidx, hreidx2]
      have hmid : ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : ℝ) * P.eval ((k + 1 : ℕ) : ℝ) =
          (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * P.eval ((k + 1 : ℕ) : ℝ)) -
          (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m - (k + 1)) * (m.choose (k + 1) : ℝ) * P.eval ((k + 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
        have hpow : (-1 : ℝ) ^ (m - k) = -((-1 : ℝ) ^ (m - (k + 1))) := by
          rw [show m - k = (m - (k + 1)) + 1 by lia, pow_succ]; ring
        rw [hpow]; ring
      rw [hmid, pow_succ]; ring
    have hcoeff_Δ : ∀ j : ℕ, m ≤ j → ΔP.coeff j = ((j + 1 : ℕ) : ℝ) * P.coeff (j + 1) +
        ∑ i ∈ Finset.Ioc (j + 1) P.natDegree, (i.choose j : ℝ) * P.coeff i := fun j _ => by
      have hcomp : ∀ Q : Polynomial ℝ, (Q.comp (Polynomial.X + 1)).coeff j =
          ∑ i ∈ Finset.range (Q.natDegree + 1), (i.choose j : ℝ) * Q.coeff i := fun Q => by
        conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
        rw [Polynomial.sum_comp, coeff_finset_sum_poly]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.coeff_C_mul,
          add_pow, coeff_finset_sum_poly]
        have hsum_c : (∑ r ∈ Finset.range (i + 1), (Polynomial.X ^ r * (1 : Polynomial ℝ) ^ (i - r) * ((i.choose r : ℕ) : Polynomial ℝ)).coeff j) =
            (i.choose j : ℝ) := by
          have hpt : ∀ r ∈ Finset.range (i + 1),
              (Polynomial.X ^ r * (1 : Polynomial ℝ) ^ (i - r) * ((i.choose r : ℕ) : Polynomial ℝ)).coeff j =
              if r = j then (i.choose j : ℝ) else 0 := fun r _ => by
            rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            by_cases hrj : r = j
            · subst hrj; simp
            · simp [hrj, Ne.symm hrj]
          rw [Finset.sum_congr rfl hpt]
          by_cases hji : j ≤ i
          · rw [Finset.sum_eq_single j]
            · simp
            · intro b _ hbj; simp [hbj]
            · intro hj; exact absurd (Finset.mem_range.mpr (by lia)) hj
          · rw [Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero]
            exact Finset.sum_eq_zero fun b hb => by simp [show b ≠ j by have := Finset.mem_range.mp hb; lia]
        rw [hsum_c]; ring
      dsimp only [ΔP]
      rw [Polynomial.coeff_sub, hcomp P]
      by_cases hP : j + 1 ≤ P.natDegree
      · have hsplit : Finset.range (P.natDegree + 1) =
            Finset.range j ∪ ({j, j + 1} : Finset ℕ) ∪ Finset.Ioc (j + 1) P.natDegree := by
          ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Ioc]; lia
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun a ha1 ha2 => by
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioc] at ha1 ha2; lia),
          Finset.sum_union (Finset.disjoint_left.mpr fun a ha1 ha2 => by
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at ha1 ha2; lia)]
        have hz : ∑ i ∈ Finset.range j, (i.choose j : ℝ) * P.coeff i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
        rw [hz, zero_add, Finset.sum_pair (by lia : j ≠ j + 1), Nat.choose_self, Nat.cast_one, one_mul,
          Nat.choose_succ_self_right]; ring
      · have hIoc : Finset.Ioc (j + 1) P.natDegree = ∅ := Finset.Ioc_eq_empty (by lia)
        have hPj1 : P.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by lia)
        rw [hIoc, Finset.sum_empty, hPj1, mul_zero, zero_add]
        by_cases hPj : j ≤ P.natDegree
        · have hj_eq : P.natDegree = j := by lia
          rw [hj_eq, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
          have hz : ∑ i ∈ Finset.range j, (i.choose j : ℝ) * P.coeff i = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
          rw [hz, zero_add, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by lia), sub_zero]
          exact Finset.sum_eq_zero fun i hi => by
            rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hi; lia), Nat.cast_zero, zero_mul]
    rw [hstep]
    constructor
    · intro hlt
      by_cases hm0 : m = 0
      · subst hm0
        have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by lia)
        have h0 : ΔP = 0 := by dsimp only [ΔP]; rw [hP]; simp
        simp [h0]
      · have hdegΔ : ΔP.natDegree < m := by
          by_cases hΔ0 : ΔP = 0
          · rw [hΔ0, Polynomial.natDegree_zero]; lia
          · by_contra hge
            push Not at hge
            have h1 := hcoeff_Δ ΔP.natDegree hge
            have hIoc : Finset.Ioc (ΔP.natDegree + 1) P.natDegree = ∅ := Finset.Ioc_eq_empty (by lia)
            rw [hIoc, Finset.sum_empty, Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < ΔP.natDegree + 1 by lia), mul_zero, add_zero] at h1
            exact Polynomial.leadingCoeff_ne_zero.mpr hΔ0 h1
        exact (ih ΔP).1 hdegΔ
    · intro hle
      have hdegΔ : ΔP.natDegree ≤ m := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        have h1 := hcoeff_Δ j (by lia)
        have hIoc : Finset.Ioc (j + 1) P.natDegree = ∅ := Finset.Ioc_eq_empty (by lia)
        rw [h1, hIoc, Finset.sum_empty, Polynomial.coeff_eq_zero_of_natDegree_lt (by lia), mul_zero, add_zero]
      rw [(ih ΔP).2 hdegΔ, hcoeff_Δ m le_rfl]
      have hIoc : Finset.Ioc (m + 1) P.natDegree = ∅ := Finset.Ioc_eq_empty (by lia)
      rw [hIoc, Finset.sum_empty, add_zero, Nat.factorial_succ]; push_cast; ring

/-- Exact shifted binomial power sum: vanishes for `r < d - j`, equals `(-1)^{d-j} C(d,j) (d-j)!` for `r = d - j`. -/
theorem shifted_choose_pow_sum (d j r : ℕ) (hjd : j ≤ d) :
    (r < d - j → ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (k : ℝ) ^ r = 0) ∧
    (r = d - j → ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (k : ℝ) ^ r =
      (-1 : ℝ) ^ (d - j) * (d.choose j : ℝ) * (Nat.factorial (d - j) : ℝ)) := by
  set m := d - j
  let P : Polynomial ℝ := (Polynomial.X + Polynomial.C (j : ℝ)) ^ r
  have hP_mon : P.Monic := (Polynomial.monic_X_add_C (j : ℝ)).pow r
  have hP_deg : P.natDegree = r := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  have hreidx : ∑ k ∈ Finset.Icc j d, (d.choose k : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (k : ℝ) ^ r =
      (-1 : ℝ) ^ m * (d.choose j : ℝ) *
        ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * P.eval (i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; lia)
    · intro k1 hk1 k2 hk2 heq
      have h1 := Finset.mem_Icc.mp hk1; have h2 := Finset.mem_Icc.mp hk2; lia
    · intro i hi
      refine ⟨i + j, Finset.mem_Icc.mpr ⟨by lia, by have := Finset.mem_range.mp hi; lia⟩, by lia⟩
    · intro k hk
      have hkj : j ≤ k := (Finset.mem_Icc.mp hk).1
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      have hch : d.choose k * k.choose j = d.choose j * m.choose (k - j) := by
        simpa [m] using Nat.choose_mul (n := d) hkj
      have hchR : (d.choose k : ℝ) * (k.choose j : ℝ) = (d.choose j : ℝ) * (m.choose (k - j) : ℝ) := by
        exact_mod_cast hch
      have hPev : P.eval ((k - j : ℕ) : ℝ) = (k : ℝ) ^ r := by
        dsimp only [P]; simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        rw [show ((k - j : ℕ) : ℝ) + (j : ℝ) = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel hkj]
      have hsign : (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - (k - j)) := by
        rw [← pow_add, show m + (m - (k - j)) = 2 * (m - (k - j)) + (k - j) by lia,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hPev, hchR, hsign]; ring
  rw [hreidx]
  refine ⟨fun hlt => by rw [(finDiff_poly_eval P m).1 (by rw [hP_deg]; exact hlt), mul_zero],
    fun heq => by
      rw [(finDiff_poly_eval P m).2 (by rw [hP_deg, heq]), ← heq, ← hP_deg,
        show P.coeff P.natDegree = 1 from hP_mon.leadingCoeff, mul_one]⟩

/-- Polynomial discrete antiderivative: for every `r : ℕ`, there exists a polynomial `Q` of degree
    `r + 1` with `Q.coeff (r + 1) = 1 / (r + 1)` and `Q(k) = ∑_{j < k} j^r` for all `k : ℕ`. -/
private theorem exists_pow_sum_poly (r : ℕ) :
    ∃ Q : Polynomial ℝ, Q.natDegree = r + 1 ∧ Q.coeff (r + 1) = 1 / ((r + 1 : ℕ) : ℝ) ∧
      ∀ k : ℕ, Q.eval (k : ℝ) = ∑ j ∈ Finset.range k, (j : ℝ) ^ r := by
  induction r using Nat.strong_induction_on with
  | ind n ih =>
    have hlow : ∀ m < n, ∃ Q : Polynomial ℝ, Q.natDegree = m + 1 ∧
        Q.coeff (m + 1) = 1 / ((m + 1 : ℕ) : ℝ) ∧
        ∀ k : ℕ, Q.eval (k : ℝ) = ∑ j ∈ Finset.range k, (j : ℝ) ^ m := fun m hm => ih m hm
    let Qsub : ℕ → Polynomial ℝ := fun m => if h : m < n then Classical.choose (hlow m h) else 0
    have hQsub : ∀ m (h : m < n), (Qsub m).natDegree = m + 1 ∧
        ∀ k : ℕ, (Qsub m).eval (k : ℝ) = ∑ j ∈ Finset.range k, (j : ℝ) ^ m := fun m h => by
      dsimp only [Qsub]; rw [dite_eq_left h]; exact ⟨(Classical.choose_spec (hlow m h)).1, (Classical.choose_spec (hlow m h)).2.2⟩
    let Q : Polynomial ℝ := Polynomial.C (1 / ((n + 1 : ℕ) : ℝ)) *
      (Polynomial.X ^ (n + 1) - ∑ m ∈ Finset.range n, Polynomial.C (((n + 1).choose m : ℝ)) * Qsub m)
    have hsum_deg : (∑ m ∈ Finset.range n, Polynomial.C (((n + 1).choose m : ℝ)) * Qsub m).natDegree < n + 1 :=
      natDegree_finset_sum_lt_of_forall _ _ (n + 1) (by lia) fun m hm => by
        have hmn : m < n := Finset.mem_range.mp hm
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [(hQsub m hmn).1]; lia)
    have hdiff_deg : (Polynomial.X ^ (n + 1) -
        ∑ m ∈ Finset.range n, Polynomial.C (((n + 1).choose m : ℝ)) * Qsub m).natDegree = n + 1 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hsum_deg),
        Polynomial.natDegree_X_pow]
    have hdiff_c : (Polynomial.X ^ (n + 1) -
        ∑ m ∈ Finset.range n, Polynomial.C (((n + 1).choose m : ℝ)) * Qsub m).coeff (n + 1) = 1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_eq_zero_of_natDegree_lt hsum_deg, sub_zero]
    have hinv_ne : (1 / ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    refine ⟨Q, ?_, ?_, ?_⟩
    · dsimp only [Q]; rw [Polynomial.natDegree_C_mul hinv_ne, hdiff_deg]
    · dsimp only [Q]; rw [Polynomial.coeff_C_mul, hdiff_c, mul_one]
    · intro k
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, eval_finset_sum_poly]
      have htele : (k : ℝ) ^ (n + 1) =
          ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) ^ (n + 1) - (j : ℝ) ^ (n + 1)) := by
        induction k with
        | zero => simp
        | succ k' ihk => rw [Finset.sum_range_succ, ← ihk]; ring
      have hexp : ∀ j : ℕ, (((j + 1 : ℕ) : ℝ) ^ (n + 1) - (j : ℝ) ^ (n + 1)) =
          ((n + 1 : ℕ) : ℝ) * (j : ℝ) ^ n +
            ∑ m ∈ Finset.range n, ((n + 1).choose m : ℝ) * (j : ℝ) ^ m := fun j => by
        rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring, add_pow,
          Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.sub_self, pow_zero, one_pow, mul_one, Nat.cast_one,
          Nat.choose_succ_self_right]
        have : ∑ x ∈ Finset.range n, (j : ℝ) ^ x * ((n + 1).choose x : ℝ) =
            ∑ m ∈ Finset.range n, ((n + 1).choose m : ℝ) * (j : ℝ) ^ m :=
          Finset.sum_congr rfl fun m _ => by ring
        rw [this]; ring
      have hsum_sub : ∑ m ∈ Finset.range n, (Polynomial.C (((n + 1).choose m : ℝ)) * Qsub m).eval (k : ℝ) =
          ∑ j ∈ Finset.range k, ∑ m ∈ Finset.range n, ((n + 1).choose m : ℝ) * (j : ℝ) ^ m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, (hQsub m (Finset.mem_range.mp hm)).2 k, Finset.mul_sum]
      rw [hsum_sub, htele, Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_add_distrib,
        add_sub_cancel_right, ← Finset.mul_sum]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn1]

/-- Discrete antiderivative of ANY polynomial `P` preserving exact degree `+ 1` and leading coefficient `/ (deg + 1)`. -/
private theorem exists_poly_antideriv (P : Polynomial ℝ) (hP : P ≠ 0) :
    ∃ Q : Polynomial ℝ, Q.natDegree = P.natDegree + 1 ∧
      Q.coeff (P.natDegree + 1) = P.leadingCoeff / ((P.natDegree + 1 : ℕ) : ℝ) ∧
      ∀ k : ℕ, Q.eval (k : ℝ) = ∑ j ∈ Finset.range k, P.eval (j : ℝ) := by
  let S : ℕ → Polynomial ℝ := fun r => Classical.choose (exists_pow_sum_poly r)
  have hS : ∀ r, (S r).natDegree = r + 1 ∧ (S r).coeff (r + 1) = 1 / ((r + 1 : ℕ) : ℝ) ∧
      ∀ k : ℕ, (S r).eval (k : ℝ) = ∑ j ∈ Finset.range k, (j : ℝ) ^ r :=
    fun r => Classical.choose_spec (exists_pow_sum_poly r)
  set D := P.natDegree
  let Q : Polynomial ℝ := ∑ r ∈ Finset.range (D + 1), Polynomial.C (P.coeff r) * S r
  have hQ_eval : ∀ k : ℕ, Q.eval (k : ℝ) = ∑ j ∈ Finset.range k, P.eval (j : ℝ) := fun k => by
    dsimp only [Q]; rw [eval_finset_sum_poly]
    have h1 : ∀ r ∈ Finset.range (D + 1), (Polynomial.C (P.coeff r) * S r).eval (k : ℝ) =
        ∑ j ∈ Finset.range k, P.coeff r * (j : ℝ) ^ r := fun r _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, (hS r).2.2 k, Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_eq_sum_range]
  have hlow_deg : (∑ r ∈ Finset.range D, Polynomial.C (P.coeff r) * S r).natDegree < D + 1 :=
    natDegree_finset_sum_lt_of_forall _ _ (D + 1) (by lia) fun r hr =>
      (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [(hS r).1]; have := Finset.mem_range.mp hr; lia)
  have htop_ne : P.coeff D ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have htop_deg : (Polynomial.C (P.coeff D) * S D).natDegree = D + 1 := by
    rw [Polynomial.natDegree_C_mul htop_ne, (hS D).1]
  have hQ_split : Q = (∑ r ∈ Finset.range D, Polynomial.C (P.coeff r) * S r) + Polynomial.C (P.coeff D) * S D :=
    Finset.sum_range_succ _ D
  refine ⟨Q, ?_, ?_, hQ_eval⟩
  · rw [hQ_split, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [htop_deg]; exact hlow_deg), htop_deg]
  · rw [hQ_split, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlow_deg, zero_add,
      Polynomial.coeff_C_mul, (hS D).2.1, Polynomial.leadingCoeff]; ring

/-- Complete homogeneous symmetric polynomials `hPoly m` evaluated at `(1/2, ..., k - 1/2)`:
    `deg(hPoly m) = 2m`, leading coefficient `1 / (m! 2^m)`, and exact step recurrence
    `(hPoly (m+1)).eval (k + 1) - (hPoly (m+1)).eval k = (k + 1/2) * (hPoly m).eval (k + 1)`. -/
private theorem exists_hPoly_family :
    ∃ hPoly : ℕ → Polynomial ℝ,
      (∀ k : ℕ, (hPoly 0).eval (k : ℝ) = 1) ∧
      (∀ m : ℕ, (hPoly m).natDegree = 2 * m ∧
        (hPoly m).coeff (2 * m) = 1 / ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m)) ∧
      (∀ m : ℕ, (hPoly (m + 1)).eval 0 = 0 ∧
        ∀ k : ℕ, (hPoly (m + 1)).eval ((k + 1 : ℕ) : ℝ) - (hPoly (m + 1)).eval (k : ℝ) =
          ((k : ℝ) + 1 / 2) * (hPoly m).eval ((k + 1 : ℕ) : ℝ)) := by
  have hstep : ∀ (P : Polynomial ℝ) (m : ℕ), P.natDegree = 2 * m →
      P.coeff (2 * m) = 1 / ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m) →
      ∃ Q : Polynomial ℝ, Q.natDegree = 2 * (m + 1) ∧
        Q.coeff (2 * (m + 1)) = 1 / ((Nat.factorial (m + 1) : ℝ) * (2 : ℝ) ^ (m + 1)) ∧
        Q.eval 0 = 0 ∧
        ∀ k : ℕ, Q.eval ((k + 1 : ℕ) : ℝ) - Q.eval (k : ℝ) =
          ((k : ℝ) + 1 / 2) * P.eval ((k + 1 : ℕ) : ℝ) := by
    intro P m hdeg hlead
    let R : Polynomial ℝ := (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) * P.comp (Polynomial.X + Polynomial.C 1)
    have hP_ne : P ≠ 0 := fun h0 => by
      rw [h0, Polynomial.coeff_zero] at hlead
      have : (0 : ℝ) < 1 / ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m) := by positivity
      linarith
    have hcomp_deg : (P.comp (Polynomial.X + Polynomial.C 1)).natDegree = 2 * m := by
      rw [Polynomial.natDegree_comp, hdeg, Polynomial.natDegree_X_add_C, mul_one]
    have hcomp_lead : (P.comp (Polynomial.X + Polynomial.C 1)).leadingCoeff = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; norm_num),
        (Polynomial.monic_X_add_C (1 : ℝ)).leadingCoeff, one_pow, mul_one]
    have hR_deg : R.natDegree = 2 * m + 1 := by
      dsimp only [R]
      rw [(Polynomial.monic_X_add_C (1 / 2 : ℝ)).natDegree_mul' (by
        intro h0; have := congrArg Polynomial.leadingCoeff h0
        rw [hcomp_lead, Polynomial.leadingCoeff_zero] at this
        exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne this),
        Polynomial.natDegree_X_add_C, hcomp_deg]; ring
    have hR_lead : R.leadingCoeff = P.leadingCoeff := by
      dsimp only [R]
      rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_add_C (1 / 2 : ℝ)).leadingCoeff, one_mul, hcomp_lead]
    have hR_ne : R ≠ 0 := fun h0 => by
      have := congrArg Polynomial.leadingCoeff h0
      rw [hR_lead, Polynomial.leadingCoeff_zero] at this
      exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne this
    obtain ⟨Q, hQ_deg, hQ_c, hQ_ev⟩ := exists_poly_antideriv R hR_ne
    refine ⟨Q, by rw [hQ_deg, hR_deg]; ring, ?_, ?_, ?_⟩
    · rw [show 2 * (m + 1) = R.natDegree + 1 by rw [hR_deg]; ring, hQ_c, hR_lead, hR_deg,
        Polynomial.leadingCoeff, hdeg, hlead, Nat.factorial_succ, pow_succ]
      have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hfm, h2m, hm1]; ring
    · simpa using hQ_ev 0
    · intro k
      rw [hQ_ev (k + 1), hQ_ev k, Finset.sum_range_succ, add_sub_cancel_left]
      dsimp only [R]; simp [Polynomial.eval_comp]
  let S : (m : ℕ) → Type := fun m => { P : Polynomial ℝ // P.natDegree = 2 * m ∧
      P.coeff (2 * m) = 1 / ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m) ∧
      (m = 0 → ∀ k : ℕ, P.eval (k : ℝ) = 1) }
  let build : (m : ℕ) → S m :=
    Nat.rec ⟨1, Polynomial.natDegree_one, by simp, fun _ _ => by simp⟩
      (fun m prev =>
        let h := hstep prev.1 m prev.2.1 prev.2.2.1
        ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1, fun hm => by lia⟩)
  refine ⟨fun m => (build m).1, (build 0).2.2.2 rfl, fun m => ⟨(build m).2.1, (build m).2.2.1⟩, fun m => ?_⟩
  have hspec := Classical.choose_spec (hstep (build m).1 m (build m).2.1 (build m).2.2.1)
  exact ⟨hspec.2.2.1, hspec.2.2.2⟩

/-- Universal factorial ratio `∏_{j < k} 2n / (2n + 2j + 1)`. -/
noncomputable def factRatio (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (2 * (n : ℝ)) / (2 * (n : ℝ) + 2 * (j : ℝ) + 1)

/-- Exact algebraic relation linking `γ (n + k) / γ n` to `factRatio n k` and `M (n + k) / M n`. -/
theorem gamma_ratio_eq_factRatio_mul_momentRatio (M : ℕ → ℝ) (n k : ℕ) (hn : 1 ≤ n) (hMn : M n ≠ 0) :
    let γ : ℕ → ℝ := fun m => (Nat.factorial m : ℝ) / (Nat.factorial (2 * m) : ℝ) * M m
    γ (n + k) / (γ n * ((1 / (4 * (n : ℝ))) ^ k)) = factRatio n k * (M (n + k) / M n) := by
  dsimp only
  have hfac : ((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) /
      (((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) * (1 / (4 * (n : ℝ))) ^ k) = factRatio n k := by
    induction k with
    | zero =>
      simp only [Nat.add_zero, pow_zero, mul_one, factRatio, Finset.prod_range_zero]
      have h1 : (Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact div_self h1
    | succ k ih =>
      unfold factRatio at ih ⊢
      rw [Finset.prod_range_succ, ← ih, pow_succ]
      have h2k : 2 * (n + (k + 1)) = (2 * (n + k) + 1) + 1 := by ring
      have hfn1 : (Nat.factorial (n + (k + 1)) : ℝ) = ((n + k + 1 : ℕ) : ℝ) * (Nat.factorial (n + k) : ℝ) := by
        rw [show n + (k + 1) = (n + k) + 1 by ring, Nat.factorial_succ]; push_cast; ring
      have hf2 : (Nat.factorial (2 * (n + (k + 1))) : ℝ) =
          ((2 * (n + k) + 2 : ℕ) : ℝ) * ((2 * (n + k) + 1 : ℕ) : ℝ) * (Nat.factorial (2 * (n + k)) : ℝ) := by
        rw [h2k, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [hfn1, hf2]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hden1 : ((2 * (n + k) + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hden2 : ((2 * (n + k) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hden3 : 2 * (n : ℝ) + 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have hf_ne1 : (Nat.factorial (2 * (n + k)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf_ne2 : (Nat.factorial (2 * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf_ne3 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2eq : ((2 * (n + k) + 2 : ℕ) : ℝ) = 2 * ((n + k + 1 : ℕ) : ℝ) := by push_cast; ring
      have h1eq : ((2 * (n + k) + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [h2eq, h1eq]
      have hnk1 : ((n + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne, hnk1, hden3, hf_ne1, hf_ne2, hf_ne3]; ring
  rw [← hfac]; field_simp [hMn]

/-- Exact `O(n^{-(d+1)})` expansion of `factRatio n k` via `hPoly` (zero `log`/`exp` needed!). -/
theorem factRatio_hPoly_expansion (d : ℕ) :
    ∃ (hPoly : ℕ → Polynomial ℝ),
      (∀ k : ℕ, (hPoly 0).eval (k : ℝ) = 1) ∧
      (∀ m : ℕ, (hPoly m).natDegree = 2 * m ∧
        (hPoly m).coeff (2 * m) = 1 / ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m)) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        |factRatio n k - ∑ m ∈ Finset.range (d + 1), (-1 : ℝ) ^ m * (hPoly m).eval (k : ℝ) / (n : ℝ) ^ m| ≤
          C / (n : ℝ) ^ (d + 1)) := by
  obtain ⟨hPoly, h0, hdeg, hrec⟩ := exists_hPoly_family
  refine ⟨hPoly, h0, hdeg, fun k => ?_⟩
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun n _ => ?_⟩
    rw [Finset.sum_range_succ', Nat.cast_zero]
    have hz : ∑ m ∈ Finset.range d, (-1 : ℝ) ^ (m + 1) * (hPoly (m + 1)).eval 0 / (n : ℝ) ^ (m + 1) = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [(hrec m).1, mul_zero, zero_div]
    rw [hz, zero_add, factRatio, Finset.prod_range_zero, pow_zero, pow_zero, div_one, one_mul,
      show (hPoly 0).eval 0 = 1 by simpa using h0 0, sub_self, abs_zero]
    simp
  | succ k ih =>
    obtain ⟨C_k, hCk_nn, hbd_k⟩ := ih
    let C_step : ℝ := ((k : ℝ) + 1 / 2) * |(hPoly d).eval ((k + 1 : ℕ) : ℝ)|
    refine ⟨C_k + C_step, by positivity, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set u : ℝ := 1 / (n : ℝ)
    set α : ℝ := ((k : ℝ) + 1 / 2) * u
    have hα_nn : 0 ≤ α := by positivity
    have h1α_ge1 : 1 ≤ 1 + α := by linarith
    set S_k : ℝ := ∑ m ∈ Finset.range (d + 1), (-1 : ℝ) ^ m * (hPoly m).eval (k : ℝ) * u ^ m
    set S_k1 : ℝ := ∑ m ∈ Finset.range (d + 1), (-1 : ℝ) ^ m * (hPoly m).eval ((k + 1 : ℕ) : ℝ) * u ^ m
    have hSk_eq : S_k = ∑ m ∈ Finset.range (d + 1), (-1 : ℝ) ^ m * (hPoly m).eval (k : ℝ) / (n : ℝ) ^ m :=
      Finset.sum_congr rfl fun m _ => by dsimp only [u]; rw [one_div, inv_pow, div_eq_mul_inv]
    have hSk1_eq : S_k1 = ∑ m ∈ Finset.range (d + 1), (-1 : ℝ) ^ m * (hPoly m).eval ((k + 1 : ℕ) : ℝ) / (n : ℝ) ^ m :=
      Finset.sum_congr rfl fun m _ => by dsimp only [u]; rw [one_div, inv_pow, div_eq_mul_inv]
    have hfac_step : factRatio n (k + 1) = factRatio n k / (1 + α) := by
      unfold factRatio; rw [Finset.prod_range_succ]; dsimp only [α, u]
      have hden : 2 * (n : ℝ) + 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn_pos.ne', hden]; ring
    have hpoly_step : S_k1 * (1 + α) - S_k = (-1 : ℝ) ^ d * ((k : ℝ) + 1 / 2) * (hPoly d).eval ((k + 1 : ℕ) : ℝ) * u ^ (d + 1) := by
      rw [mul_add, mul_one]
      have hshift : S_k1 * α =
          ∑ m ∈ Finset.range d, (-1 : ℝ) ^ m * (hPoly m).eval ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1 / 2) * u ^ (m + 1) +
          (-1 : ℝ) ^ d * ((k : ℝ) + 1 / 2) * (hPoly d).eval ((k + 1 : ℕ) : ℝ) * u ^ (d + 1) := by
        dsimp only [S_k1]; rw [Finset.sum_mul, Finset.sum_range_succ]; congr 1
        · exact Finset.sum_congr rfl fun m _ => by dsimp only [α]; rw [pow_succ]; ring
        · dsimp only [α]; rw [pow_succ]; ring
      have hdiff_S : S_k1 - S_k =
          ∑ m ∈ Finset.range d, (-1 : ℝ) ^ (m + 1) * ((hPoly (m + 1)).eval ((k + 1 : ℕ) : ℝ) -
            (hPoly (m + 1)).eval (k : ℝ)) * u ^ (m + 1) := by
        dsimp only [S_k1, S_k]; rw [Finset.sum_range_succ', Finset.sum_range_succ', h0 (k + 1), h0 k]
        simp only [pow_zero, mul_one, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      have hcancel : (S_k1 - S_k) + ∑ m ∈ Finset.range d,
          (-1 : ℝ) ^ m * (hPoly m).eval ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1 / 2) * u ^ (m + 1) = 0 := by
        rw [hdiff_S, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [(hrec m).2 k, pow_succ]; ring
      linarith
    have hsplit_err : factRatio n (k + 1) - S_k1 =
        (factRatio n k - S_k) / (1 + α) - (S_k1 * (1 + α) - S_k) / (1 + α) := by
      rw [hfac_step]; field_simp [(by linarith : 1 + α ≠ 0)]; ring
    rw [← hSk1_eq, hsplit_err]
    calc |(factRatio n k - S_k) / (1 + α) - (S_k1 * (1 + α) - S_k) / (1 + α)|
        ≤ |(factRatio n k - S_k) / (1 + α)| + |(S_k1 * (1 + α) - S_k) / (1 + α)| := abs_sub _ _
      _ ≤ |factRatio n k - S_k| + |S_k1 * (1 + α) - S_k| := by
          rw [abs_div, abs_div, abs_of_pos (by linarith : 0 < 1 + α)]
          exact add_le_add (div_le_self (abs_nonneg _) h1α_ge1) (div_le_self (abs_nonneg _) h1α_ge1)
      _ ≤ C_k / (n : ℝ) ^ (d + 1) + C_step / (n : ℝ) ^ (d + 1) := by
          refine add_le_add (by rw [hSk_eq]; exact hbd_k n hn) ?_
          rw [hpoly_step, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (by positivity : 0 < (k : ℝ) + 1 / 2), abs_pow, abs_of_pos (by positivity : 0 < u)]
          dsimp only [C_step, u]; rw [div_pow, one_pow, mul_one_div]
      _ = (C_k + C_step) / (n : ℝ) ^ (d + 1) := by rw [add_div]


end

#print axioms hermiteProbPoly_monic_and_natDegree
#print axioms hermiteProbPoly_coeff_eq
#print axioms hermiteProbPoly_exists_strict_sign_alternation
#print axioms finDiff_poly_eval
#print axioms shifted_choose_pow_sum
#print axioms gamma_ratio_eq_factRatio_mul_momentRatio
#print axioms factRatio_hPoly_expansion

end ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
