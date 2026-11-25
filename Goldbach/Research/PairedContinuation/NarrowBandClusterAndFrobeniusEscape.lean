import Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NarrowBandClusterAndFrobeniusEscape

open scoped BigOperators

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.38b` — Narrow-Band Disjoint Matching, Antitone Center-Drop Pincer, Primitive Cap,
  Pure-`ℚ` Cluster-Convexity High-Order Escape, Frobenius Pair Escape & Tight Ternary Escape

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean, zero `ℝ`/`ℂ`/`Analysis` imports,
zero forbidden tactics or kernel overrides), formalizing the all-scale combinatorial &
number-theoretic theorems from `5UP_v13`–`v16` and `v20`–`v21`:

1. **Narrow-Band Disjoint Support & Antitone Center-Drop Pincer (`v13/v14`):**
   - `narrow_band_disjoint_support_and_antitone_center_drop`: width `< 2z` forces pairwise
     disjoint factor supports, antitone witnessed center `p' + g' ≤ p + g`, exact displacement
     `x' - x = (p' - p)(g - p') - p' κ`, unique admissible even `κ`, and constant-center `≥ (p' - p)^2`.
2. **Primitive Donor At-Most-One Cap & Pure-`ℚ` Cluster-Convexity Escape (`v16`):**
   - `primitive_donor_at_most_one_of_two_sq_gt`: at most one odd prime `a ≥ z` divides even `E < 2z^2`.
   - `cluster_jensen_high_order_moment_escape`: pure-`ℚ` discrete power convexity + pure-`ℕ`
     `2^s (n - C) > n * J - C` high-order moment escape without subset enumeration.
3. **Frobenius Inherited-Pair Escape, Maximal-Cofactor Turnover & Tight Ternary Escape (`v20/v21`):**
   - `frobenius_inherited_pair_escape`, `maximal_neighbor_inherited_strike_forces_earlier_source`,
     and `ternary_tight_interval_inherited_escape`.
-/

-- ============================================================================
-- Section 1: Narrow-Band Disjoint Matching, Antitone Center Drop, Primitive Cap
--            & Pure-`ℚ` Cluster-Convexity Escape (`v13/v14/v16`)
-- ============================================================================

/-- **Narrow-Band Disjoint Factor Support & Antitone Center-Drop Pincer (`v13 §§1–2` + `v14 §2`):**
    On any interval `[L, U]` of width `U - L < 2 * z`, let `x = p * g` and `x' = p' * g'` be two
    products of odd primes with `z ≤ p ≤ g`, `z ≤ p' ≤ g'`, `x, x' ∈ [L, U]`:
    1. If `x ≠ x'`, their factor pairs `{p, g}` and `{p', g'}` are strictly disjoint!
    2. If `p < p'`, then `g' < g`, `p' - p ≤ g - g'` (witnessed center `p' + g' ≤ p + g` is antitone!),
       `κ = (p + g) - (p' + g')` is even, and in `ℤ`:
       `x' - x = (p' - p) * (g - p') - p' * κ`;
    3. For fixed `(p, g, p')`, at most ONE even `κ` places `x'` inside `[L, U]`;
    4. On a constant-center step (`p' + g' = p + g`), `x' - x = (p' - p) * (g - p') ≥ (p' - p)^2`! -/
theorem narrow_band_disjoint_support_and_antitone_center_drop
    {L U z p g p' g' : ℕ} (hwidth : U - L < 2 * z)
    (hp_odd : p % 2 = 1) (hg_odd : g % 2 = 1) (hp'_odd : p' % 2 = 1) (hg'_odd : g' % 2 = 1)
    (hzp : z ≤ p) (hpg : p ≤ g) (hzp' : z ≤ p') (hp'g' : p' ≤ g')
    (hxL : L ≤ p * g) (hxU : p * g ≤ U) (hx'L : L ≤ p' * g') (hx'U : p' * g' ≤ U) :
    (p * g ≠ p' * g' → p ≠ p' ∧ p ≠ g' ∧ g ≠ p' ∧ g ≠ g') ∧
    (p < p' →
      g' < g ∧
      p' - p ≤ g - g' ∧
      p' + g' ≤ p + g ∧
      ((p + g) - (p' + g')) % 2 = 0 ∧
      ((p' * g' : ℕ) : ℤ) - ((p * g : ℕ) : ℤ) =
        ((p' - p : ℕ) : ℤ) * ((g : ℤ) - (p' : ℤ)) -
          (p' : ℤ) * (((p + g) - (p' + g') : ℕ) : ℤ) ∧
      (∀ g'' : ℕ, g'' % 2 = 1 → p' ≤ g'' → L ≤ p' * g'' → p' * g'' ≤ U → g'' = g') ∧
      (p' + g' = p + g → (p' - p) ^ 2 ≤ p' * g' - p * g)) := by
  have hsame_fac : ∀ a b₁ b₂ : ℕ, z ≤ a → b₁ % 2 = 1 → b₂ % 2 = 1 →
      L ≤ a * b₁ → a * b₁ ≤ U → L ≤ a * b₂ → a * b₂ ≤ U → b₁ = b₂ := by
    intro a b₁ b₂ hza hb1 hb2 h1L h1U h2L h2U
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : b₁ + 2 ≤ b₂ := by lia
      have hdiff : a * b₁ + 2 * z ≤ a * b₂ := by nlinarith
      lia
    · have h2 : b₂ + 2 ≤ b₁ := by lia
      have hdiff : a * b₂ + 2 * z ≤ a * b₁ := by nlinarith
      lia
  constructor
  · intro hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hne (congrArg (p * ·) (hsame_fac p g g' hzp hg_odd hg'_odd hxL hxU hx'L hx'U))
    · rintro rfl; exact hne (by
        have heq := hsame_fac p g p' hzp hg_odd hp'_odd hxL hxU (by rw [mul_comm]; exact hx'L) (by rw [mul_comm]; exact hx'U)
        rw [heq, mul_comm])
    · rintro rfl; exact hne (by
        have heq := hsame_fac g p g' (hzp.trans hpg) hp_odd hg'_odd (by rw [mul_comm]; exact hxL) (by rw [mul_comm]; exact hxU) hx'L hx'U
        rw [heq, mul_comm])
    · rintro rfl; exact hne (by
        have heq := hsame_fac g p p' (hzp.trans hpg) hp_odd hp'_odd (by rw [mul_comm]; exact hxL) (by rw [mul_comm]; exact hxU) (by rw [mul_comm]; exact hx'L) (by rw [mul_comm]; exact hx'U)
        rw [heq])
  · intro hpp'
    have hdp2 : p + 2 ≤ p' := by lia
    have hg'_lt : g' < g := by
      by_contra hge
      have h1 : g ≤ g' := Nat.le_of_not_gt hge
      have hmul : p * g + 2 * z ≤ p' * g' := by nlinarith
      lia
    have hdg_ge_dp : p' - p ≤ g - g' := by
      by_contra hlt
      set dp := p' - p
      set dg := g - g'
      have hdp : p + dp = p' := by lia
      have hdg : g' + dg = g := by lia
      have h1 : dg + 2 ≤ dp := by lia
      have hmul : p * g + 2 * z ≤ p' * g' := by nlinarith
      lia
    have hsum_le : p' + g' ≤ p + g := by lia
    have hkap_even : ((p + g) - (p' + g')) % 2 = 0 := by lia
    have hid : ((p' * g' : ℕ) : ℤ) - ((p * g : ℕ) : ℤ) =
        ((p' - p : ℕ) : ℤ) * ((g : ℤ) - (p' : ℤ)) -
          (p' : ℤ) * (((p + g) - (p' + g') : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpp'.le, Nat.cast_sub hsum_le]
      push_cast; ring
    refine ⟨hg'_lt, hdg_ge_dp, hsum_le, hkap_even, hid, ?_, ?_⟩
    · intro g'' hg''_odd _ hg''L hg''U
      exact hsame_fac p' g'' g' hzp' hg''_odd hg'_odd hg''L hg''U hx'L hx'U
    · intro hconst
      have hgp' : p' - p ≤ g - p' := by lia
      have hge_mul : p * g + (p' - p) ^ 2 ≤ p' * g' := by
        have hZ : ((p' * g' : ℕ) : ℤ) - ((p * g : ℕ) : ℤ) =
            ((p' - p : ℕ) : ℤ) * ((g : ℤ) - (p' : ℤ)) := by
          rw [hid, hconst, Nat.sub_self, Nat.cast_zero, mul_zero, sub_zero]
        have h1 : ((p' - p : ℕ) : ℤ) ^ 2 ≤ ((p' - p : ℕ) : ℤ) * ((g : ℤ) - (p' : ℤ)) := by
          have : ((p' - p : ℕ) : ℤ) ≤ (g : ℤ) - (p' : ℤ) := by lia
          have hnn : (0 : ℤ) ≤ ((p' - p : ℕ) : ℤ) := Nat.cast_nonneg _
          nlinarith
        have h2 : (((p' - p) ^ 2 : ℕ) : ℤ) ≤ ((p' * g' : ℕ) : ℤ) - ((p * g : ℕ) : ℤ) := by
          rw [Nat.cast_pow, hZ]; exact h1
        lia
      lia

/-- **Primitive Donor At-Most-One Cap (`v16 §1`):**
    If `E` is even and `2 * z^2 > E`, then at most ONE odd prime `a ≥ z` can divide `E`
    (any two distinct odd primes `a, b ≥ z` dividing `E` would force `2 * a * b ∣ E`, contradicting `2 z^2 > E`). -/
theorem primitive_donor_at_most_one_of_two_sq_gt {E z a b : ℕ}
    (hE_pos : 0 < E) (hE_even : 2 ∣ E) (h2z : E < 2 * z ^ 2)
    (ha_pr : a.Prime) (hb_pr : b.Prime) (ha_odd : a ≠ 2) (hb_odd : b ≠ 2)
    (haz : z ≤ a) (hbz : z ≤ b) (haE : a ∣ E) (hbE : b ∣ E) : a = b := by
  by_contra hne
  have h2a : Nat.Coprime 2 a := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h =>
    ha_odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two ha_pr).mp h).symm)
  have h2b : Nat.Coprime 2 b := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h =>
    hb_odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hb_pr).mp h).symm)
  have hab : Nat.Coprime a b := (ha_pr.coprime_iff_not_dvd).mpr (fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq ha_pr hb_pr).mp h))
  have h2ab : 2 * a * b ∣ E := by
    have h2a_dvd : 2 * a ∣ E := h2a.mul_dvd_of_dvd_of_dvd hE_even haE
    exact (h2b.mul_left hab).mul_dvd_of_dvd_of_dvd h2a_dvd hbE
  have hle : 2 * a * b ≤ E := Nat.le_of_dvd hE_pos h2ab
  have hsq : 2 * z ^ 2 ≤ 2 * a * b := by rw [sq]; nlinarith
  lia

private theorem nat_choose_mul_pow_le (D n k : ℕ) (hDn : D ≤ n) :
    D.choose k * n ^ k ≤ n.choose k * D ^ k := by
  induction k with
  | zero => simp
  | succ r ih =>
    by_cases hrD : r < D
    · have hr1 : 0 < r + 1 := Nat.succ_pos r
      have hmul : (D.choose (r + 1) * n ^ (r + 1)) * (r + 1) ≤
          (n.choose (r + 1) * D ^ (r + 1)) * (r + 1) := by
        have h1 : D.choose (r + 1) * (r + 1) = D.choose r * (D - r) :=
          Nat.choose_succ_right_eq D r
        have h2 : n.choose (r + 1) * (r + 1) = n.choose r * (n - r) :=
          Nat.choose_succ_right_eq n r
        have h3 : (D - r) * n ≤ (n - r) * D := by
          have : (D - r) * n + r * n = D * n := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hrD.le]
          have : (n - r) * D + r * D = n * D := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by lia)]
          have : r * D ≤ r * n := Nat.mul_le_mul_left r hDn
          nlinarith
        calc (D.choose (r + 1) * n ^ (r + 1)) * (r + 1)
            = (D.choose (r + 1) * (r + 1)) * (n ^ r * n) := by rw [pow_succ]; ring
          _ = (D.choose r * n ^ r) * ((D - r) * n) := by rw [h1]; ring
          _ ≤ (n.choose r * D ^ r) * ((n - r) * D) := Nat.mul_le_mul ih h3
          _ = (n.choose (r + 1) * (r + 1)) * (D ^ r * D) := by rw [h2]; ring
          _ = (n.choose (r + 1) * D ^ (r + 1)) * (r + 1) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_right hmul hr1
    · rw [Nat.choose_eq_zero_of_lt (by lia), Nat.zero_mul]; exact Nat.zero_le _

private theorem two_mul_pred_pow_le_pow {b : ℕ} (hb : 1 ≤ b) : 2 * (b - 1) ^ b ≤ b ^ b := by
  have hbern : ∀ m n : ℕ, 1 ≤ n → m ^ n + n * m ^ (n - 1) ≤ (m + 1) ^ n := by
    intro m n hn
    induction n with
    | zero => lia
    | succ r ih =>
      cases r with
      | zero => simp
      | succ s =>
        have hstep : m ^ (s + 1) + (s + 1) * m ^ s ≤ (m + 1) ^ (s + 1) := ih (Nat.succ_pos s)
        calc m ^ (s + 2) + (s + 2) * m ^ (s + 1)
            = m * m ^ (s + 1) + (s + 2) * m ^ (s + 1) := by rw [pow_succ']
          _ ≤ m * m ^ (s + 1) + (s + 2) * m ^ (s + 1) + (s + 1) * m ^ s := Nat.le_add_right _ _
          _ = (m + 1) * (m ^ (s + 1) + (s + 1) * m ^ s) := by rw [pow_succ' m s]; ring
          _ ≤ (m + 1) * (m + 1) ^ (s + 1) := Nat.mul_le_mul_left _ hstep
          _ = (m + 1) ^ (s + 2) := (pow_succ' _ _).symm
  have h1 := hbern (b - 1) b hb
  rw [Nat.sub_add_cancel hb] at h1
  have h2 : 2 * (b - 1) ^ b ≤ (b - 1) ^ b + b * (b - 1) ^ (b - 1) := by
    have hpow : (b - 1) ^ b = (b - 1) * (b - 1) ^ (b - 1) := by
      nth_rw 2 [← Nat.sub_add_cancel hb]; exact pow_succ' (b - 1) (b - 1)
    have hle : (b - 1) ^ b ≤ b * (b - 1) ^ (b - 1) := by
      rw [hpow]; exact Nat.mul_le_mul_right _ (Nat.sub_le b 1)
    linarith
  exact h2.trans h1

private theorem pow_convex_two_Q (k : ℕ) {x y t : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * x + t * y) ^ k ≤ (1 - t) * x ^ k + t * y ^ k := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hm_nn : 0 ≤ (1 - t) * x + t * y := by nlinarith
    have h1 : ((1 - t) * x + t * y) ^ (r + 1) ≤
        ((1 - t) * x + t * y) * ((1 - t) * x ^ r + t * y ^ r) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih hm_nn
    have hsign : 0 ≤ (x - y) * (x ^ r - y ^ r) := by
      rcases le_or_gt x y with hle | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (pow_le_pow_left₀ hx hle r))
      · exact mul_nonneg (by linarith) (sub_nonneg.mpr (pow_le_pow_left₀ hy hgt.le r))
    have hdiff : ((1 - t) * x ^ (r + 1) + t * y ^ (r + 1)) -
        ((1 - t) * x + t * y) * ((1 - t) * x ^ r + t * y ^ r) =
        t * (1 - t) * ((x - y) * (x ^ r - y ^ r)) := by
      rw [pow_succ', pow_succ']; ring
    have h2 : 0 ≤ t * (1 - t) * ((x - y) * (x ^ r - y ^ r)) :=
      mul_nonneg (mul_nonneg ht0 (by linarith)) hsign
    linarith

private theorem finset_weighted_pow_jensen_Q {α : Type*} (s : Finset α) (w x : α → ℚ) (k : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) (hW : 0 < ∑ i ∈ s, w i) :
    ((∑ i ∈ s, w i * x i) / (∑ i ∈ s, w i)) ^ k ≤
      (∑ i ∈ s, w i * x i ^ k) / (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simp at hW
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha] at hW
    simp only [Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s')
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s')
    have hWs' : 0 ≤ ∑ i ∈ s', w i := Finset.sum_nonneg fun i hi => hw i (Finset.mem_insert_of_mem hi)
    rcases eq_or_lt_of_le hWs' with hzero | hpos
    · have hzero_all : ∀ i ∈ s', w i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hw j (Finset.mem_insert_of_mem hj))).mp hzero.symm i hi
      have h1 : (∑ i ∈ s', w i * x i) = 0 := Finset.sum_eq_zero fun i hi => by rw [hzero_all i hi, zero_mul]
      have h2 : (∑ i ∈ s', w i * x i ^ k) = 0 := Finset.sum_eq_zero fun i hi => by rw [hzero_all i hi, zero_mul]
      rw [← hzero, h1, h2, add_zero, add_zero, add_zero]
      have hwa_pos : 0 < w a := by linarith
      rw [mul_div_cancel_left₀ _ hwa_pos.ne', mul_div_cancel_left₀ _ hwa_pos.ne']
    · set Wtot := w a + ∑ i ∈ s', w i
      set t := w a / Wtot
      have ht0 : 0 ≤ t := div_nonneg hwa hW.le
      have ht1 : t ≤ 1 := (div_le_one hW).mpr (by dsimp only [Wtot]; linarith)
      have h1mt : 1 - t = (∑ i ∈ s', w i) / Wtot := by
        dsimp only [t, Wtot]; field_simp [hW.ne']; ring
      set y := (∑ i ∈ s', w i * x i) / (∑ i ∈ s', w i)
      have hy0 : 0 ≤ y := div_nonneg
        (Finset.sum_nonneg fun i hi => mul_nonneg (hw i (Finset.mem_insert_of_mem hi)) (hx i (Finset.mem_insert_of_mem hi)))
        hpos.le
      have hcomb : (w a * x a + ∑ i ∈ s', w i * x i) / Wtot = (1 - t) * y + t * x a := by
        rw [h1mt]; dsimp only [t, y]; field_simp [hW.ne', hpos.ne']; ring
      have hconv := pow_convex_two_Q k hy0 hxa ht0 ht1
      have hih := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
        (fun i hi => hx i (Finset.mem_insert_of_mem hi)) hpos
      have hstep : (1 - t) * y ^ k + t * x a ^ k ≤
          (w a * x a ^ k + ∑ i ∈ s', w i * x i ^ k) / Wtot := by
        rw [h1mt]
        have hm := mul_le_mul_of_nonneg_left hih (div_nonneg hpos.le hW.le)
        have heq : (∑ i ∈ s', w i) / Wtot * ((∑ i ∈ s', w i * x i ^ k) / (∑ i ∈ s', w i)) +
            t * x a ^ k = (w a * x a ^ k + ∑ i ∈ s', w i * x i ^ k) / Wtot := by
          dsimp only [t]; field_simp [hW.ne', hpos.ne']; ring
        linarith
      rw [hcomb]; exact hconv.trans hstep

/-- **Cluster-Convexity High-Order Moment & Pure-Integer Escape (`v16 §3`):**
    Partition `n = ∑_{i ∈ I} b_i` donors into nonempty clusters `i ∈ I` of sizes `1 ≤ b_i ≤ b`.
    Let `D_i t ≤ b_i` be failed donors in cluster `i` at lag `t < J`, `D t = ∑_{i ∈ I} D_i t`,
    `M_k = ∑_{t < J} (D t).choose k`, and `C = ∑_{i ∈ I} b_i * c_i` where `c_i ≥ |{t < J | D_i t = b_i}|`.
    Then:
    1. For every `1 ≤ k ≤ n`, `M_k / n.choose k ≤ (C + (n * J - C) * (1 - 1 / b)^k) / n`;
    2. For `k = b * s ≤ n` (`s ≥ 1`), the pure-integer condition `C < n ∧ n * J - C < 2^s * (n - C)`
       certifies BOTH `M_{b*s} < n.choose (b*s)` AND `∀ t < J, D t < n`! -/
theorem cluster_jensen_high_order_moment_escape {α : Type*} (I : Finset α)
    (b_sz c_fail : α → ℕ) (D_cl : α → ℕ → ℕ) {J b : ℕ}
    (hIne : I.Nonempty) (hb1 : 1 ≤ b)
    (hb_pos : ∀ i ∈ I, 1 ≤ b_sz i ∧ b_sz i ≤ b)
    (hD_le : ∀ i ∈ I, ∀ t < J, D_cl i t ≤ b_sz i)
    (hc_ge : ∀ i ∈ I, ((Finset.range J).filter (fun t => D_cl i t = b_sz i)).card ≤ c_fail i)
    (hc_le : ∀ i ∈ I, c_fail i ≤ J) :
    let n : ℕ := ∑ i ∈ I, b_sz i
    let C : ℕ := ∑ i ∈ I, b_sz i * c_fail i
    let D : ℕ → ℕ := fun t => ∑ i ∈ I, D_cl i t
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      ((∑ t ∈ Finset.range J, (D t).choose k : ℕ) : ℚ) / (n.choose k : ℚ) ≤
        ((C : ℚ) + ((n * J - C : ℕ) : ℚ) * (1 - 1 / (b : ℚ)) ^ k) / (n : ℚ)) ∧
    (∀ s : ℕ, 1 ≤ s → b * s ≤ n → C < n → n * J - C < 2 ^ s * (n - C) →
      (∑ t ∈ Finset.range J, (D t).choose (b * s)) < n.choose (b * s) ∧
      ∀ t < J, D t < n) := by
  intro n C D
  have hn_pos : 0 < n := by
    obtain ⟨i₀, hi₀⟩ := hIne
    have h1 := Finset.single_le_sum (f := b_sz) (fun _ _ => Nat.zero_le _) hi₀
    have := (hb_pos i₀ hi₀).1; lia
  have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
  have hC_le_nJ : C ≤ n * J := by
    dsimp only [C, n]; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hc_le i hi)
  have hmain : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ((∑ t ∈ Finset.range J, (D t).choose k : ℕ) : ℚ) / (n.choose k : ℚ) ≤
        ((C : ℚ) + ((n * J - C : ℕ) : ℚ) * (1 - 1 / (b : ℚ)) ^ k) / (n : ℚ) := by
    intro k hk1 hkn
    have hch_pos : (0 : ℚ) < (n.choose k : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have h1 : ∀ t < J, ((D t).choose k : ℚ) / (n.choose k : ℚ) ≤
        (∑ i ∈ I, (b_sz i : ℚ) * ((D_cl i t : ℚ) / (b_sz i : ℚ)) ^ k) / (n : ℚ) := fun t ht => by
      have hDt_le : D t ≤ n := Finset.sum_le_sum fun i hi => hD_le i hi t ht
      have hrat : ((D t).choose k : ℚ) / (n.choose k : ℚ) ≤ ((D t : ℚ) / (n : ℚ)) ^ k := by
        rw [div_pow, div_le_div_iff₀ hch_pos (pow_pos hnQ k), mul_comm ((D t : ℚ) ^ k)]
        exact_mod_cast nat_choose_mul_pow_le (D t) n k hDt_le
      have hjens := finset_weighted_pow_jensen_Q I (fun i => (b_sz i : ℚ))
        (fun i => (D_cl i t : ℚ) / (b_sz i : ℚ)) k
        (fun i _ => Nat.cast_nonneg _)
        (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (by have : (∑ i ∈ I, (b_sz i : ℚ)) = (n : ℚ) := by dsimp only [n]; push_cast; rfl
            rw [this]; exact hnQ)
      have hsum_w : (∑ i ∈ I, (b_sz i : ℚ)) = (n : ℚ) := by dsimp only [n]; push_cast; rfl
      have hsum_wx : (∑ i ∈ I, (b_sz i : ℚ) * ((D_cl i t : ℚ) / (b_sz i : ℚ))) = (D t : ℚ) := by
        have hpt : ∀ i ∈ I, (b_sz i : ℚ) * ((D_cl i t : ℚ) / (b_sz i : ℚ)) = (D_cl i t : ℚ) := fun i hi => by
          have hb_ne : (b_sz i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (hb_pos i hi).1; lia)
          field_simp [hb_ne]
        rw [Finset.sum_congr rfl hpt]; dsimp only [D]; push_cast; rfl
      rw [hsum_w, hsum_wx] at hjens
      exact hrat.trans hjens
    have h2 : ∀ i ∈ I, ∀ t < J, ((D_cl i t : ℚ) / (b_sz i : ℚ)) ^ k ≤
        if D_cl i t = b_sz i then (1 : ℚ) else (1 - 1 / (b : ℚ)) ^ k := fun i hi t ht => by
      have hbi_pos : (0 : ℚ) < (b_sz i : ℚ) := Nat.cast_pos.mpr (by have := (hb_pos i hi).1; lia)
      by_cases hfull : D_cl i t = b_sz i
      · simp [hfull, div_self hbi_pos.ne']
      · simp only [hfull, ↓reduceIte]
        have hlt : D_cl i t + 1 ≤ b_sz i := by have := hD_le i hi t ht; lia
        have hfrac : (D_cl i t : ℚ) / (b_sz i : ℚ) ≤ 1 - 1 / (b : ℚ) := by
          have h1b : (D_cl i t : ℚ) / (b_sz i : ℚ) ≤ 1 - 1 / (b_sz i : ℚ) := by
            rw [sub_eq_iff_eq_add.mpr (show (1 : ℚ) = ((b_sz i : ℚ) - 1) / (b_sz i : ℚ) + 1 / (b_sz i : ℚ) by
              field_simp [hbi_pos.ne']; ring)]
            rw [div_le_div_iff_of_pos_right hbi_pos]
            have : (D_cl i t : ℚ) + 1 ≤ (b_sz i : ℚ) := by exact_mod_cast hlt
            linarith
          have h2b : 1 / (b : ℚ) ≤ 1 / (b_sz i : ℚ) :=
            one_div_le_one_div_of_le hbi_pos (by exact_mod_cast (hb_pos i hi).2)
          linarith
        exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hbi_pos.le) hfrac k
    have hsum_t : ((∑ t ∈ Finset.range J, (D t).choose k : ℕ) : ℚ) / (n.choose k : ℚ) ≤
        (∑ i ∈ I, (b_sz i : ℚ) * ∑ t ∈ Finset.range J,
          (if D_cl i t = b_sz i then (1 : ℚ) else (1 - 1 / (b : ℚ)) ^ k)) / (n : ℚ) := by
      rw [Nat.cast_sum, Finset.sum_div]
      calc (∑ t ∈ Finset.range J, ((D t).choose k : ℚ) / (n.choose k : ℚ))
          ≤ ∑ t ∈ Finset.range J, (∑ i ∈ I, (b_sz i : ℚ) * ((D_cl i t : ℚ) / (b_sz i : ℚ)) ^ k) / (n : ℚ) :=
            Finset.sum_le_sum fun t ht => h1 t (Finset.mem_range.mp ht)
        _ = (∑ t ∈ Finset.range J, ∑ i ∈ I, (b_sz i : ℚ) * ((D_cl i t : ℚ) / (b_sz i : ℚ)) ^ k) / (n : ℚ) :=
            (Finset.sum_div _ _ _).symm
        _ = (∑ i ∈ I, ∑ t ∈ Finset.range J, (b_sz i : ℚ) * ((D_cl i t : ℚ) / (b_sz i : ℚ)) ^ k) / (n : ℚ) := by
            rw [Finset.sum_comm]
        _ ≤ (∑ i ∈ I, (b_sz i : ℚ) * ∑ t ∈ Finset.range J,
              (if D_cl i t = b_sz i then (1 : ℚ) else (1 - 1 / (b : ℚ)) ^ k)) / (n : ℚ) := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi => ?_) hnQ.le
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun t ht =>
              mul_le_mul_of_nonneg_left (h2 i hi t (Finset.mem_range.mp ht)) (Nat.cast_nonneg _)
    set q : ℚ := (1 - 1 / (b : ℚ)) ^ k
    have hq_le1 : q ≤ 1 := by
      have hbQ : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb1
      have h0 : 0 ≤ 1 - 1 / (b : ℚ) := by
        have : 1 / (b : ℚ) ≤ 1 := (div_le_one (by linarith)).mpr hbQ; linarith
      have h1' : 1 - 1 / (b : ℚ) ≤ 1 := by
        have : 0 ≤ 1 / (b : ℚ) := div_nonneg zero_le_one (by linarith); linarith
      exact pow_le_one₀ h0 h1'
    have hinner : ∀ i ∈ I, (∑ t ∈ Finset.range J, (if D_cl i t = b_sz i then (1 : ℚ) else q)) ≤
        (c_fail i : ℚ) + ((J : ℚ) - (c_fail i : ℚ)) * q := fun i hi => by
      set f_cnt := ((Finset.range J).filter (fun t => D_cl i t = b_sz i)).card
      have hsum_eq : (∑ t ∈ Finset.range J, (if D_cl i t = b_sz i then (1 : ℚ) else q)) =
          (f_cnt : ℚ) + ((J : ℚ) - (f_cnt : ℚ)) * q := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun t => D_cl i t = b_sz i)]
        have hA : (∑ t ∈ (Finset.range J).filter (fun t => D_cl i t = b_sz i),
            (if D_cl i t = b_sz i then (1 : ℚ) else q)) = (f_cnt : ℚ) := by
          rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ)) fun t ht => by simp [(Finset.mem_filter.mp ht).2]]
          simp [f_cnt]
        have hB : (∑ t ∈ (Finset.range J).filter (fun t => ¬ D_cl i t = b_sz i),
            (if D_cl i t = b_sz i then (1 : ℚ) else q)) = ((J : ℚ) - (f_cnt : ℚ)) * q := by
          rw [Finset.sum_congr rfl (g := fun _ => q) fun t ht => by simp [(Finset.mem_filter.mp ht).2]]
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range J) (fun t => D_cl i t = b_sz i)
          rw [Finset.card_range] at hcard
          have hcast : (((Finset.range J).filter (fun t => ¬ D_cl i t = b_sz i)).card : ℚ) =
              (J : ℚ) - (f_cnt : ℚ) := by
            have : (f_cnt : ℚ) + (((Finset.range J).filter (fun t => ¬ D_cl i t = b_sz i)).card : ℚ) = (J : ℚ) := by
              exact_mod_cast hcard
            linarith
          rw [hcast]
        rw [hA, hB]
      rw [hsum_eq]
      have hfc : (f_cnt : ℚ) ≤ (c_fail i : ℚ) := by exact_mod_cast hc_ge i hi
      nlinarith
    refine hsum_t.trans (div_le_div_of_nonneg_right ?_ hnQ.le)
    calc (∑ i ∈ I, (b_sz i : ℚ) * ∑ t ∈ Finset.range J, (if D_cl i t = b_sz i then (1 : ℚ) else q))
        ≤ ∑ i ∈ I, (b_sz i : ℚ) * ((c_fail i : ℚ) + ((J : ℚ) - (c_fail i : ℚ)) * q) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hinner i hi) (Nat.cast_nonneg _)
      _ = (C : ℚ) + ((n * J - C : ℕ) : ℚ) * q := by
          have hexp : ∀ i ∈ I, (b_sz i : ℚ) * ((c_fail i : ℚ) + ((J : ℚ) - (c_fail i : ℚ)) * q) =
              ((b_sz i * c_fail i : ℕ) : ℚ) + (((b_sz i : ℚ) * (J : ℚ) - ((b_sz i * c_fail i : ℕ) : ℚ)) * q) := by
            intro i _; push_cast; ring
          rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul,
            Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sub hC_le_nJ]
          dsimp only [C, n]; push_cast; rfl
  refine ⟨hmain, fun s hs1 hbs hCn hint => ?_⟩
  have hk1 : 1 ≤ b * s := Nat.mul_pos hb1 hs1
  have h1 := hmain (b * s) hk1 hbs
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb1
  have hpow_half : (1 - 1 / (b : ℚ)) ^ (b * s) ≤ (1 / 2 : ℚ) ^ s := by
    rw [pow_mul]
    have hbase : (1 - 1 / (b : ℚ)) ^ b ≤ 1 / 2 := by
      have hrew : 1 - 1 / (b : ℚ) = ((b - 1 : ℕ) : ℚ) / (b : ℚ) := by
        rw [Nat.cast_sub hb1]; push_cast; field_simp [hbQ.ne']
      rw [hrew, div_pow, div_le_div_iff₀ (pow_pos hbQ b) (by norm_num)]
      have hnat := two_mul_pred_pow_le_pow hb1
      have hQ : 2 * (((b - 1 : ℕ) : ℚ) ^ b) ≤ (b : ℚ) ^ b := by exact_mod_cast hnat
      linarith
    have hnn : 0 ≤ (1 - 1 / (b : ℚ)) ^ b := by
      have h1b : 1 / (b : ℚ) ≤ 1 := (div_le_one hbQ).mpr (by exact_mod_cast hb1)
      exact pow_nonneg (by linarith) b
    exact pow_le_pow_left₀ hnn hbase s
  have hlt1 : ((∑ t ∈ Finset.range J, (D t).choose (b * s) : ℕ) : ℚ) / (n.choose (b * s) : ℚ) < 1 := by
    have h2s : (0 : ℚ) < (2 : ℚ) ^ s := pow_pos (by norm_num) s
    have hmul := mul_le_mul_of_nonneg_left hpow_half (Nat.cast_nonneg (α := ℚ) (n * J - C))
    have hnum_lt : (C : ℚ) + ((n * J - C : ℕ) : ℚ) * (1 / 2 : ℚ) ^ s < (n : ℚ) := by
      have hintQ : ((n * J - C : ℕ) : ℚ) < (2 : ℚ) ^ s * ((n : ℚ) - (C : ℚ)) := by
        have hsub : ((n - C : ℕ) : ℚ) = (n : ℚ) - (C : ℚ) := by exact_mod_cast Nat.cast_sub hCn.le
        rw [← hsub]; exact_mod_cast hint
      have h12 : (1 / 2 : ℚ) ^ s = 1 / (2 : ℚ) ^ s := by rw [one_div_pow]
      rw [h12]
      have hdiv : ((n * J - C : ℕ) : ℚ) * (1 / (2 : ℚ) ^ s) < (n : ℚ) - (C : ℚ) := by
        rw [mul_one_div, div_lt_iff₀ h2s]; linarith
      linarith
    have hstep : ((C : ℚ) + ((n * J - C : ℕ) : ℚ) * (1 - 1 / (b : ℚ)) ^ (b * s)) / (n : ℚ) < 1 :=
      (div_lt_one hnQ).mpr (lt_of_le_of_lt (by linarith) hnum_lt)
    exact lt_of_le_of_lt h1 hstep
  have hch_pos : (0 : ℚ) < (n.choose (b * s) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hbs)
  have hM_lt : (∑ t ∈ Finset.range J, (D t).choose (b * s)) < n.choose (b * s) := by
    exact_mod_cast (div_lt_one hch_pos).mp hlt1
  refine ⟨hM_lt, fun t ht => ?_⟩
  by_contra hge
  have hDt_eq : D t = n := le_antisymm (Finset.sum_le_sum fun i hi => hD_le i hi t ht) (Nat.le_of_not_gt hge)
  have hsingle := Finset.single_le_sum (f := fun u => (D u).choose (b * s))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
  rw [hDt_eq] at hsingle
  lia

-- ============================================================================
-- Section 5: Frobenius Inherited-Pair Escape, Maximal-Cofactor Turnover &
--            Tight-Interval Ternary Escape (`v20 §§1–2` + `v21 §3`)
-- ============================================================================

/-- **Frobenius Inherited-Pair Escape (`v20 §1`):**
    For distinct odd primes `p, q` and even `E` with `p + q < E < 2 * p * q`, the two returned
    arms `E - p` and `E - q` CANNOT BOTH suffer an inherited strike from `{p, q}`
    (including primitive self-strikes; sharp because `E = 2 * p * q` hits both!). -/
theorem frobenius_inherited_pair_escape {p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1)
    (hne : p ≠ q) (hE_even : 2 ∣ E) (hlo : p + q < E) (hhi : E < 2 * p * q) :
    ¬ ((p ∣ (E - p) ∨ q ∣ (E - p)) ∧ (p ∣ (E - q) ∨ q ∣ (E - q))) := by
  have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hcop_2pq : Nat.Coprime 2 (p * q) := by
    have h2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd h; lia
    have h2q : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have : q % 2 = 0 := Nat.mod_eq_zero_of_dvd h; lia
    exact h2p.mul_right h2q
  have hp_dvd_Ep : p ∣ (E - p) → p ∣ E := fun h => by
    have : (E - p) + p = E := Nat.sub_add_cancel (by lia)
    exact this ▸ dvd_add h (dvd_refl p)
  have hq_dvd_Eq : q ∣ (E - q) → q ∣ E := fun h => by
    have : (E - q) + q = E := Nat.sub_add_cancel (by lia)
    exact this ▸ dvd_add h (dvd_refl q)
  rintro ⟨h1 | h1, h2 | h2⟩
  · -- `p ∣ E` and `p ∣ (E - q)` ⇒ `p ∣ q`, contradiction!
    have hpE := hp_dvd_Ep h1
    have hpq : p ∣ q := by
      have hsum : (E - q) + q = E := Nat.sub_add_cancel (by lia)
      exact (Nat.dvd_add_right h2).mp (hsum.symm ▸ hpE)
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
  · -- `p ∣ E` and `q ∣ E` with `2 ∣ E` ⇒ `2 * p * q ∣ E`, contradicting `0 < E < 2 * p * q`!
    have hpqE : p * q ∣ E := hcop_pq.mul_dvd_of_dvd_of_dvd (hp_dvd_Ep h1) (hq_dvd_Eq h2)
    have h2pqE : 2 * (p * q) ∣ E := hcop_2pq.mul_dvd_of_dvd_of_dvd hE_even hpqE
    have hle := Nat.le_of_dvd (by lia) h2pqE
    nlinarith
  · -- `q ∣ (E - p)` and `p ∣ (E - q)` ⇒ `p * q ∣ (E - (p + q))`, and `E - (p + q)` is positive even!
    have hp_sub : p ∣ E - (p + q) := by
      have hsum : E - (p + q) + p = E - q := by lia
      exact (Nat.dvd_add_left (dvd_refl p)).mp (hsum.symm ▸ h2)
    have hq_sub : q ∣ E - (p + q) := by
      have hsum : E - (p + q) + q = E - p := by lia
      exact (Nat.dvd_add_left (dvd_refl q)).mp (hsum.symm ▸ h1)
    have h2_sub : 2 ∣ E - (p + q) := by
      obtain ⟨k, rfl⟩ := hE_even; use k - (p + q) / 2; lia
    have h2pq_sub : 2 * (p * q) ∣ E - (p + q) :=
      hcop_2pq.mul_dvd_of_dvd_of_dvd h2_sub (hcop_pq.mul_dvd_of_dvd_of_dvd hp_sub hq_sub)
    have hle := Nat.le_of_dvd (by lia) h2pq_sub
    have hleE : E - (p + q) ≤ E := Nat.sub_le _ _
    have hassoc : 2 * (p * q) = 2 * p * q := (Nat.mul_assoc 2 p q).symm
    lia
  · -- `q ∣ E` and `q ∣ (E - p)` ⇒ `q ∣ p`, contradiction!
    have hqE := hq_dvd_Eq h2
    have hqp : q ∣ p := by
      have hsum : (E - p) + p = E := Nat.sub_add_cancel (by lia)
      exact (Nat.dvd_add_right h1).mp (hsum.symm ▸ hqE)
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm

/-- **Maximal-Neighbor Inherited Strike Forces an Earlier Source `< z` (`v20 §2`):**
    Let `E = a + p * q` with odd primes `p, q ≥ z ≥ 3`, odd `a` coprime to `E`, `a < E / 2`,
    and `a + q < 2 * z + 2 * q` (here `a < p * q` and `q < 2 * z` suffices when `a < q` fails).
    Specifically, if `p ∣ (E - q)` and `q < 2 * z`:
    1. `q < a`, `g := (E - q) / p` satisfies `p * g = E - q` and `q < g`;
    2. If `g` is composite and `g < z^2`, then `g` has a prime divisor strictly `< z`! -/
theorem maximal_neighbor_inherited_strike_forces_earlier_source {E z p q a : ℕ}
    (hE : E = a + p * q) (hzp : z ≤ p) (hq_lt : q < 2 * z)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (ha_odd : a % 2 = 1)
    (ha_cop : Nat.Coprime a E) (hp_pr : p.Prime) (hq_pr : q.Prime)
    (hdvd : p ∣ E - q) :
    let g := (E - q) / p
    q < a ∧ p * g = E - q ∧ q < g ∧
    (¬ g.Prime → g < z ^ 2 → ∃ r : ℕ, r.Prime ∧ r < z ∧ r ∣ g) := by
  intro g
  have hpq_ge : q ≤ p * q := Nat.le_mul_of_pos_left q hp_pr.pos
  have ha_ne_q : a ≠ q := by
    intro haq
    rw [haq] at hE ha_cop
    have hqE : q ∣ E := by rw [hE]; exact dvd_add (dvd_refl q) (dvd_mul_left q p)
    have hq1 : q ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl q) hqE; rwa [ha_cop] at this
    have := Nat.le_of_dvd (by norm_num) hq1
    have := hq_pr.two_le; lia
  have hqa : q < a := by
    by_contra hle
    have ha_lt_q : a < q := by lia
    have hp_sub : p ∣ q - a := by
      have h1 : E - q + (q - a) = p * q := by lia
      exact (Nat.dvd_add_right hdvd).mp (h1.symm ▸ dvd_mul_right p q)
    have h2_sub : 2 ∣ q - a := by lia
    have h2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd h; lia
    have h2p_dvd : 2 * p ∣ q - a := h2p.mul_dvd_of_dvd_of_dvd h2_sub hp_sub
    have hle_qa := Nat.le_of_dvd (by lia) h2p_dvd
    lia
  have hpg : p * g = E - q := Nat.mul_div_cancel' hdvd
  have hq_lt_g : q < g := by
    have hlt : p * q < p * g := by lia
    exact Nat.lt_of_mul_lt_mul_left hlt
  refine ⟨hqa, hpg, hq_lt_g, fun hcomp hgz2 => ?_⟩
  have hg2 : 2 ≤ g := le_trans hq_pr.two_le hq_lt_g.le
  set r := g.minFac
  have hr_pr : r.Prime := Nat.minFac_prime (by lia)
  have hr_dvd : r ∣ g := Nat.minFac_dvd g
  have hr_sq : r ^ 2 ≤ g := Nat.minFac_sq_le_self (by lia) hcomp
  have hr_lt_z : r < z := by
    by_contra hge
    have : z ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_gt hge) 2
    lia
  exact ⟨r, hr_pr, hr_lt_z, hr_dvd⟩

/-- **Tight-Interval Ternary Inherited-Source Escape (`v21 §3`):**
    Given distinct odd primes `p, q` and three distinct odd numbers `u, v, w ∈ [lo, hi]` with
    `hi - lo < 2 * min p q`, at least one of `{u, v, w}` clears BOTH `p` and `q` on `E - t`! -/
theorem ternary_tight_interval_inherited_escape {E p q lo hi u v w : ℕ}
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1)
    (hwidth : hi - lo < 2 * min p q)
    (hu_odd : u % 2 = 1) (hv_odd : v % 2 = 1) (hw_odd : w % 2 = 1)
    (hu_lo : lo ≤ u) (hu_hi : u ≤ hi) (hv_lo : lo ≤ v) (hv_hi : v ≤ hi)
    (hw_lo : lo ≤ w) (hw_hi : w ≤ hi)
    (huE : u ≤ E) (hvE : v ≤ E) (hwE : w ≤ E)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (¬ p ∣ (E - u) ∧ ¬ q ∣ (E - u)) ∨
    (¬ p ∣ (E - v) ∧ ¬ q ∣ (E - v)) ∨
    (¬ p ∣ (E - w) ∧ ¬ q ∣ (E - w)) := by
  have hat_most_one : ∀ s x y : ℕ, s % 2 = 1 → hi - lo < 2 * s →
      x % 2 = 1 → y % 2 = 1 → lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi →
      x ≤ E → y ≤ E → s ∣ (E - x) → s ∣ (E - y) → x = y := by
    intro s x y hs hw hx hy hxL hxU hyL hyU hxE hyE hdx hdy
    by_contra hne
    have h2s : Nat.Coprime 2 s := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have : s % 2 = 0 := Nat.mod_eq_zero_of_dvd h; lia
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs_sub : s ∣ y - x := by
        have h1 : (E - y) + (y - x) = E - x := by lia
        exact (Nat.dvd_add_right hdy).mp (h1.symm ▸ hdx)
      have h2_sub : 2 ∣ y - x := by lia
      have hle := Nat.le_of_dvd (by lia) (h2s.mul_dvd_of_dvd_of_dvd h2_sub hs_sub)
      lia
    · have hs_sub : s ∣ x - y := by
        have h1 : (E - x) + (x - y) = E - y := by lia
        exact (Nat.dvd_add_right hdx).mp (h1.symm ▸ hdy)
      have h2_sub : 2 ∣ x - y := by lia
      have hle := Nat.le_of_dvd (by lia) (h2s.mul_dvd_of_dvd_of_dvd h2_sub hs_sub)
      lia
  have hwp : hi - lo < 2 * p := lt_of_lt_of_le hwidth (Nat.mul_le_mul_left 2 (min_le_left p q))
  have hwq : hi - lo < 2 * q := lt_of_lt_of_le hwidth (Nat.mul_le_mul_left 2 (min_le_right p q))
  by_contra hnone
  push Not at hnone
  obtain ⟨h1, h2, h3⟩ := hnone
  by_cases hpu : p ∣ (E - u)
  · have hnpv : ¬ p ∣ (E - v) := fun hpv => huv (hat_most_one p u v hp_odd hwp hu_odd hv_odd hu_lo hu_hi hv_lo hv_hi huE hvE hpu hpv)
    have hnpw : ¬ p ∣ (E - w) := fun hpw => huw (hat_most_one p u w hp_odd hwp hu_odd hw_odd hu_lo hu_hi hw_lo hw_hi huE hwE hpu hpw)
    have hqv : q ∣ (E - v) := h2 hnpv
    have hqw : q ∣ (E - w) := h3 hnpw
    exact hvw (hat_most_one q v w hq_odd hwq hv_odd hw_odd hv_lo hv_hi hw_lo hw_hi hvE hwE hqv hqw)
  · have hqu : q ∣ (E - u) := h1 hpu
    have hnqv : ¬ q ∣ (E - v) := fun hqv => huv (hat_most_one q u v hq_odd hwq hu_odd hv_odd hu_lo hu_hi hv_lo hv_hi huE hvE hqu hqv)
    have hnqw : ¬ q ∣ (E - w) := fun hqw => huw (hat_most_one q u w hq_odd hwq hu_odd hw_odd hu_lo hu_hi hw_lo hw_hi huE hwE hqu hqw)
    have hpv : p ∣ (E - v) := by by_contra hnpv; exact hnqv (h2 hnpv)
    have hpw : p ∣ (E - w) := by by_contra hnpw; exact hnqw (h3 hnpw)
    exact hvw (hat_most_one p v w hp_odd hwp hv_odd hw_odd hv_lo hv_hi hw_lo hw_hi hvE hwE hpv hpw)

#print axioms narrow_band_disjoint_support_and_antitone_center_drop
#print axioms primitive_donor_at_most_one_of_two_sq_gt
#print axioms cluster_jensen_high_order_moment_escape
#print axioms frobenius_inherited_pair_escape
#print axioms maximal_neighbor_inherited_strike_forces_earlier_source
#print axioms ternary_tight_interval_inherited_escape

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NarrowBandClusterAndFrobeniusEscape
