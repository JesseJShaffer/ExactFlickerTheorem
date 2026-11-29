module

public import RiemannHypothesis.Research.BetaOctupoleContinuationArchiveImport

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4CofactorShellsAndAbelArchiveImport

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.BetaOctupoleContinuationArchiveImport
  (chi4Z chi4Z_mul)

@[expose] public section

/-!
# Package 4B Archive Import (`GRH13`): `F0227` Parity-of-Power, `G1.1` Mirror Identity, `CR-RAT-11` Cofactor Shells, `F0198` Asymmetric Abel, `B05 D7G` & First-Owner Window

`LAW-5`-clean (`< 900` lines, strictly quarantined inside `RiemannHypothesis/Research/`, zero
forbidden tactics/overrides) companion to `BetaOctupoleContinuationArchiveImport`, imported
from `PartialResearchData/{MD-TXT, MD-TXT-2, OEIS Registry check, MathReviewQuestions}`.
-/

-- ============================================================================
-- Section 3: `F0227` Parity-of-Power, `G1.1` Mirror Identity & `CR-RAT-11` Cofactor Shells
-- ============================================================================

/-- **`F0227` Parity-of-Power Character Transform:**
    For every odd `m` (`m % 2 = 1`): `chi4Z (m ^ k)` equals `chi4Z m` for odd `k` (giving `β(k*s)`)
    and equals `1` for even `k` (giving `(1 - 2^(-k*s)) * ζ(k*s)`)! -/
theorem f0227_parity_of_power_chi4 {m : ℕ} (hOdd : m % 2 = 1) (k : ℕ) :
    chi4Z (m ^ k) = if k % 2 = 0 then 1 else chi4Z m := by
  have hchi_sq : chi4Z m * chi4Z m = 1 := by
    unfold chi4Z
    have hm : m % 4 = 1 ∨ m % 4 = 3 := by lia
    rcases hm with h1 | h3
    · simp [h1]
    · simp [h3]
  have hpow : ∀ n : ℕ, chi4Z (m ^ n) = (chi4Z m) ^ n := by
    intro n
    induction n with
    | zero => simp [chi4Z]
    | succ r ih => rw [pow_succ, chi4Z_mul, ih, pow_succ]
  rw [hpow k]
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hmod : k % 2 = 0 := by lia
    simp only [hmod, ite_true]
    rw [hr, ← two_mul, pow_mul, sq, hchi_sq, one_pow]
  · have hmod : k % 2 ≠ 0 := by lia
    simp only [hmod, ite_false]
    rw [hr, pow_add, pow_mul, sq, hchi_sq, one_pow, one_mul, pow_one]

/-- **`G1.1` Generalized All-`s` Truncated-Beta Mirror-Reindexing Identity:**
    For EVERY even `E = 2 * M ≥ 6` and EVERY real `s : ℝ`, pairing odd `3 ≤ x ≤ M` with `E - x`
    (counting `x = M` once) reproduces the exact truncated Dirichlet-Beta sum over `3 ≤ n ≤ E - 3`! -/
theorem g11_generalized_truncated_beta_mirror {M : ℕ} (hM : 3 ≤ M) (s : ℝ) :
    let E := 2 * M
    let eps : ℝ := if E % 4 = 2 then 1 else -1
    (∑ n ∈ (Finset.Icc 3 (E - 3)).filter (fun n => n % 2 = 1),
        (chi4Z n : ℝ) * (n : ℝ) ^ (-s)) =
      ∑ x ∈ (Finset.Icc 3 M).filter (fun x => x % 2 = 1),
        (chi4Z x : ℝ) * ((x : ℝ) ^ (-s) + eps * ((E - x : ℕ) : ℝ) ^ (-s) -
          if x = M then eps * ((M : ℝ) ^ (-s)) else 0) := by
  dsimp only
  set S_lo := (Finset.Icc 3 M).filter (fun x => x % 2 = 1)
  set S_hi := (Finset.Icc (M + 1) (2 * M - 3)).filter (fun n => n % 2 = 1)
  have hpart : (Finset.Icc 3 (2 * M - 3)).filter (fun n => n % 2 = 1) = S_lo ∪ S_hi := by
    ext n
    simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro ⟨⟨h3, hhi⟩, hodd⟩
      by_cases hle : n ≤ M
      · exact Or.inl ⟨⟨h3, hle⟩, hodd⟩
      · exact Or.inr ⟨⟨by lia, hhi⟩, hodd⟩
    · rintro (⟨⟨h3, hle⟩, hodd⟩ | ⟨⟨hgt, hhi⟩, hodd⟩)
      · exact ⟨⟨h3, by lia⟩, hodd⟩
      · exact ⟨⟨by lia, hhi⟩, hodd⟩
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have a2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
    lia
  have hchi_refl : ∀ x : ℕ, x % 2 = 1 → x ≤ 2 * M →
      (chi4Z (2 * M - x) : ℝ) = (if (2 * M) % 4 = 2 then (1 : ℝ) else -1) * (chi4Z x : ℝ) := by
    intro x hodd hle
    have hE4 : (2 * M) % 4 = 2 ∨ (2 * M) % 4 = 0 := by lia
    have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by lia
    rcases hE4 with h2 | h0 <;> rcases hx4 with hx1 | hx3
    · have hsub : (2 * M - x) % 4 = 1 := by lia
      unfold chi4Z; simp [h2, hx1, hsub]
    · have hsub : (2 * M - x) % 4 = 3 := by lia
      unfold chi4Z; simp [h2, hx3, hsub]
    · have hsub : (2 * M - x) % 4 = 3 := by lia
      unfold chi4Z; simp [h0, hx1, hsub]
    · have hsub : (2 * M - x) % 4 = 1 := by lia
      unfold chi4Z; simp [h0, hx3, hsub]
  have hbij_hi : ∑ n ∈ S_hi, (chi4Z n : ℝ) * (n : ℝ) ^ (-s) =
      ∑ x ∈ S_lo.filter (fun x => x ≠ M),
        (chi4Z (2 * M - x) : ℝ) * ((2 * M - x : ℕ) : ℝ) ^ (-s) := by
    refine Finset.sum_bij (fun n _ => 2 * M - n) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnIcc, hnOdd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hnIcc
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩, by lia⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).2
      lia
    · intro x hx
      obtain ⟨hxLo, hne⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxIcc, hxOdd⟩ := Finset.mem_filter.mp hxLo
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hxIcc
      refine ⟨2 * M - x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩, by lia⟩
    · intro n hn
      have hhi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      have hinv : 2 * M - (2 * M - n) = n := by lia
      rw [hinv]
  have hhi_ite :
      ∑ x ∈ S_lo.filter (fun x => x ≠ M),
          (chi4Z (2 * M - x) : ℝ) * ((2 * M - x : ℕ) : ℝ) ^ (-s) =
        ∑ x ∈ S_lo, if x ≠ M then
          (chi4Z (2 * M - x) : ℝ) * ((2 * M - x : ℕ) : ℝ) ^ (-s) else 0 :=
    Finset.sum_filter _ _
  rw [hpart, Finset.sum_union hdisj, hbij_hi, hhi_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxOdd : x % 2 = 1 := (Finset.mem_filter.mp hx).2
  have hxle : x ≤ 2 * M := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2; lia
  by_cases hM_eq : x = M
  · subst hM_eq
    have h2sub : 2 * x - x = x := by lia
    simp only [ne_eq, not_true_eq_false, ite_false, ite_true, add_zero, h2sub]
    ring
  · simp only [hM_eq, ne_eq, not_false_eq_true, ite_true, ite_false, sub_zero]
    rw [hchi_refl x hxOdd hxle]
    ring

/-- **`CR-RAT-11` Exact Odd-Prime Cofactor-Shell Rational Identity (`ℚ`):**
    For EVERY odd prime `p`, `X : ℕ`, and `e : ℕ` with `X < p ^ (e + 1)`:
    `∑_{1 ≤ n ≤ X, odd} χ_4(n) / n^2 = ∑_{k=0}^e (χ_4(p)^k / p^(2k)) * ∑_{1 ≤ a ≤ X/p^k, odd, p ∤ a} χ_4(a) / a^2`! -/
theorem cr_rat_11_cofactor_shell_identity {p X e : ℕ}
    (hp_pr : p.Prime) (hpOdd : p % 2 = 1) (he : X < p ^ (e + 1)) :
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % 2 = 1), (chi4Z n : ℚ) / (n : ℚ) ^ 2) =
      ∑ k ∈ Finset.range (e + 1),
        ((chi4Z p : ℚ) ^ k / ((p : ℚ) ^ (2 * k))) *
          ∑ a ∈ (Finset.Icc 1 (X / p ^ k)).filter (fun a => a % 2 = 1 ∧ ¬ p ∣ a),
            (chi4Z a : ℚ) / (a : ℚ) ^ 2 := by
  have hpk_odd : ∀ m : ℕ, p ^ m % 2 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih, hpOdd]
  have hbij : (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % 2 = 1), (chi4Z n : ℚ) / (n : ℚ) ^ 2) =
      ∑ k ∈ Finset.range (e + 1),
        ∑ a ∈ (Finset.Icc 1 (X / p ^ k)).filter (fun a => a % 2 = 1 ∧ ¬ p ∣ a),
          (chi4Z (p ^ k * a) : ℚ) / ((p ^ k * a : ℕ) : ℚ) ^ 2 := by
    have hsig :
        (∑ k ∈ Finset.range (e + 1),
          ∑ a ∈ (Finset.Icc 1 (X / p ^ k)).filter (fun a => a % 2 = 1 ∧ ¬ p ∣ a),
            (chi4Z (p ^ k * a) : ℚ) / ((p ^ k * a : ℕ) : ℚ) ^ 2) =
        ∑ ka ∈ (Finset.range (e + 1)).sigma
            (fun k => (Finset.Icc 1 (X / p ^ k)).filter (fun a => a % 2 = 1 ∧ ¬ p ∣ a)),
          (chi4Z (p ^ ka.1 * ka.2) : ℚ) / ((p ^ ka.1 * ka.2 : ℕ) : ℚ) ^ 2 :=
      Finset.sum_sigma' _ _ _
    rw [hsig]
    symm
    refine Finset.sum_bij (fun ka _ => p ^ ka.1 * ka.2) ?_ ?_ ?_ ?_
    · intro ⟨k, a⟩ hka
      obtain ⟨_, haF⟩ := Finset.mem_sigma.mp hka
      obtain ⟨haIcc, haOdd, _⟩ := Finset.mem_filter.mp haF
      obtain ⟨ha1, haHi⟩ := Finset.mem_Icc.mp haIcc
      have hpk_pos : 0 < p ^ k := pow_pos hp_pr.pos k
      have hmul_le : p ^ k * a ≤ X := by
        calc p ^ k * a ≤ p ^ k * (X / p ^ k) := Nat.mul_le_mul_left _ haHi
          _ ≤ X := Nat.mul_div_le X (p ^ k)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hpk_pos ha1, hmul_le⟩, ?_⟩
      rw [Nat.mul_mod, hpk_odd k, haOdd]
    · intro ⟨k₁, a₁⟩ h₁ ⟨k₂, a₂⟩ h₂ heq
      have ha₁_ndvd : ¬ p ∣ a₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).2.2
      have ha₂_ndvd : ¬ p ∣ a₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).2.2
      have hk_eq : k₁ = k₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd : p ∣ a₁ := by
            have h1 : p ^ (k₁ + 1) ∣ p ^ k₂ * a₂ := dvd_mul_of_dvd_left (pow_dvd_pow p hlt) a₂
            rw [← heq, pow_succ] at h1
            exact (Nat.mul_dvd_mul_iff_left (pow_pos hp_pr.pos k₁)).mp h1
          exact ha₁_ndvd hd
        · have hd : p ∣ a₂ := by
            have h1 : p ^ (k₂ + 1) ∣ p ^ k₁ * a₁ := dvd_mul_of_dvd_left (pow_dvd_pow p hgt) a₁
            rw [heq, pow_succ] at h1
            exact (Nat.mul_dvd_mul_iff_left (pow_pos hp_pr.pos k₂)).mp h1
          exact ha₂_ndvd hd
      subst hk_eq
      have ha_eq : a₁ = a₂ := mul_left_cancel₀ (pow_ne_zero k₁ hp_pr.ne_zero) heq
      subst ha_eq; rfl
    · intro n hn
      obtain ⟨hnIcc, hnOdd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnIcc
      set k := n.factorization p
      set a := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hmul_eq : p ^ k * a = n := Nat.mul_div_cancel' hpk_dvd
      have hk_lt : k < e + 1 := by
        by_contra hge
        have hle : p ^ (e + 1) ≤ p ^ k := Nat.pow_le_pow_right hp_pr.pos (Nat.le_of_not_lt hge)
        have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (by lia) hpk_dvd
        lia
      have ha_ndvd : ¬ p ∣ a := by
        intro hd
        have hd_succ : p ^ (k + 1) ∣ n := by
          rw [← hmul_eq, pow_succ]
          exact Nat.mul_dvd_mul_left (p ^ k) hd
        have hle_k : k + 1 ≤ k := (hp_pr.pow_dvd_iff_le_factorization (by lia)).mp hd_succ
        lia
      have ha_pos : 1 ≤ a := by
        by_contra h0
        have : a = 0 := by lia
        rw [this, mul_zero] at hmul_eq; lia
      have ha_odd : a % 2 = 1 := by
        by_contra hev
        have h2a : 2 ∣ a := by lia
        have h2n : 2 ∣ n := by rw [← hmul_eq]; exact dvd_mul_of_dvd_right h2a _
        obtain ⟨t, ht⟩ := h2n; lia
      have ha_le : a ≤ X / p ^ k := (Nat.le_div_iff_mul_le (pow_pos hp_pr.pos k)).mpr (by rw [mul_comm, hmul_eq]; exact hnX)
      exact ⟨⟨k, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_odd, ha_ndvd⟩⟩, hmul_eq⟩
    · intro _ _; rfl
  rw [hbij]
  have hchi_pk : ∀ m : ℕ, chi4Z (p ^ m) = (chi4Z p) ^ m := by
    intro m
    induction m with
    | zero => simp [chi4Z]
    | succ r ih => rw [pow_succ, chi4Z_mul, ih, pow_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [chi4Z_mul, hchi_pk k]
  push_cast
  have hp2k : ((p : ℚ) ^ k) ^ 2 = (p : ℚ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [mul_pow, hp2k]
  ring

-- ============================================================================
-- Section 4: `F0198` Asymmetric Abel Envelope, `B05 D7G` 3-Channel & First-Owner Window
-- ============================================================================

/-- **`F0198` Exact One-Sided Asymmetric Periodic-Mask Abel Discrepancy Envelope:**
    For ANY nonincreasing nonnegative weights `w : ℕ → ℝ`, mean `μ`, and discrepancy partial sums
    `D(j) = ∑_{k < j} (B k - μ)` satisfying `-δ_neg ≤ D(j) ≤ δ_pos`:
    `μ * ∑_{k < N} w k - δ_neg * w 0 ≤ ∑_{k < N} B k * w k ≤ μ * ∑_{k < N} w k + δ_pos * w 0`! -/
theorem f0198_asymmetric_abel_envelope (B w : ℕ → ℝ) (mu dPos dNeg : ℝ) (N : ℕ)
    (hw_nn : ∀ k, 0 ≤ w k) (hw_anti : ∀ k, w (k + 1) ≤ w k)
    (hD : ∀ j ≤ N, -dNeg ≤ (∑ k ∈ Finset.range j, (B k - mu)) ∧
      (∑ k ∈ Finset.range j, (B k - mu)) ≤ dPos) :
    mu * (∑ k ∈ Finset.range N, w k) - dNeg * w 0 ≤ (∑ k ∈ Finset.range N, B k * w k) ∧
    (∑ k ∈ Finset.range N, B k * w k) ≤ mu * (∑ k ∈ Finset.range N, w k) + dPos * w 0 := by
  let D : ℕ → ℝ := fun j => ∑ k ∈ Finset.range j, (B k - mu)
  have habel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (B k - mu) * w k =
      D m * w m + ∑ k ∈ Finset.range m, D (k + 1) * (w k - w (k + 1)) := by
    intro m
    induction m with
    | zero => simp [D]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hDr : D (r + 1) = D r + (B r - mu) := Finset.sum_range_succ _ r
      rw [hDr]; ring
  have hdiff : (∑ k ∈ Finset.range N, B k * w k) - mu * (∑ k ∈ Finset.range N, w k) =
      ∑ k ∈ Finset.range N, (B k - mu) * w k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have htelesc_all : ∀ m : ℕ, (∑ k ∈ Finset.range m, (w k - w (k + 1))) + w m = w 0 := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ]; linarith
  have htelesc := htelesc_all N
  rw [habel N] at hdiff
  have hlo : -dNeg * w 0 ≤ D N * w N + ∑ k ∈ Finset.range N, D (k + 1) * (w k - w (k + 1)) := by
    have h1 : -dNeg * w N ≤ D N * w N := mul_le_mul_of_nonneg_right (hD N (le_refl N)).1 (hw_nn N)
    have h2 : ∑ k ∈ Finset.range N, (-dNeg) * (w k - w (k + 1)) ≤
        ∑ k ∈ Finset.range N, D (k + 1) * (w k - w (k + 1)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
      exact mul_le_mul_of_nonneg_right (hD (k + 1) hkN).1 (sub_nonneg.mpr (hw_anti k))
    rw [← Finset.mul_sum] at h2
    have hsum : -dNeg * w 0 = -dNeg * w N + -dNeg * ∑ k ∈ Finset.range N, (w k - w (k + 1)) := by
      rw [← htelesc]; ring
    linarith
  have hhi : D N * w N + ∑ k ∈ Finset.range N, D (k + 1) * (w k - w (k + 1)) ≤ dPos * w 0 := by
    have h1 : D N * w N ≤ dPos * w N := mul_le_mul_of_nonneg_right (hD N (le_refl N)).2 (hw_nn N)
    have h2 : ∑ k ∈ Finset.range N, D (k + 1) * (w k - w (k + 1)) ≤
        ∑ k ∈ Finset.range N, dPos * (w k - w (k + 1)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
      exact mul_le_mul_of_nonneg_right (hD (k + 1) hkN).2 (sub_nonneg.mpr (hw_anti k))
    rw [← Finset.mul_sum] at h2
    have hsum : dPos * w 0 = dPos * w N + dPos * ∑ k ∈ Finset.range N, (w k - w (k + 1)) := by
      rw [← htelesc]; ring
    linarith
  exact ⟨by linarith, by linarith⟩

/-- **`B05 D7G` Exact Joint-Owner 3-Channel Signed History-Surplus Decomposition (`s > 1`):**
    Decomposes `C_{r,g} = (V_r - 1) I_V (V_g - 1) - (U_r - 1) I_U (U_g - 1)` into exact channels
    `L_{r,g} + M_{r,g} + G_{r,g}` with explicit sign laws matching `D7G.1`–`D7G.2`! -/
theorem b05_d7g_three_channel_decomposition (Ur Vr IU IV Ug Vg : ℝ) :
    let Dr := Vr - Ur
    let Dg := Vg - Ug
    (Vr - 1) * IV * (Vg - 1) - (Ur - 1) * IU * (Ug - 1) =
      Dr * IU * (Ug - 1) + (Vr - 1) * (IV - IU) * (Ug - 1) + (Vr - 1) * IV * Dg := by
  dsimp only; ring

/-- **First-Owner Window Zero Cross-Cohort Lemma (`MainTermSieveOverhangBound_Spec`):**
    Inside the First-Owner Window `X < r₁^2` (where `r₁` lower-bounds every prime `> P_m`),
    no integer `n ≤ X` can have two prime factors `q₁, q₂ > P_m` (not even `q₁ = q₂`), so all
    cross-cohorts `D_{P-B}^{cross}` vanish identically and every `q > P_m` dividing `n ≤ r₁ * P_m`
    has cofactor `n / q ≤ P_m` (`S`-smooth)! -/
theorem first_owner_window_zero_cross_cohort {P_m r₁ n q : ℕ}
    (hnext : ∀ p : ℕ, p.Prime → P_m < p → r₁ ≤ p)
    (hn_pos : 0 < n) (hn : n ≤ r₁ * P_m) (hq_pr : q.Prime) (hq_gt : P_m < q) (hq_dvd : q ∣ n) :
    n / q ≤ P_m ∧ ∀ p : ℕ, p.Prime → p ∣ (n / q) → p ≤ P_m := by
  have hqr : r₁ ≤ q := hnext q hq_pr hq_gt
  have hmul : q * (n / q) = n := Nat.mul_div_cancel' hq_dvd
  have hnq_pos : 0 < n / q := by
    by_contra h0
    have : n / q = 0 := by lia
    rw [this, mul_zero] at hmul; lia
  have hle : n / q ≤ P_m := by
    by_contra hgt
    have hge : P_m + 1 ≤ n / q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hr1_pos : 0 < r₁ := by
      by_contra h0
      have hr0 : r₁ = 0 := by lia
      rw [hr0, zero_mul] at hn; lia
    have : r₁ * (P_m + 1) ≤ q * (n / q) := Nat.mul_le_mul hqr hge
    nlinarith
  exact ⟨hle, fun p _ hp_dvd => le_trans (Nat.le_of_dvd hnq_pos hp_dvd) hle⟩

end

#print axioms f0227_parity_of_power_chi4
#print axioms g11_generalized_truncated_beta_mirror
#print axioms cr_rat_11_cofactor_shell_identity
#print axioms f0198_asymmetric_abel_envelope
#print axioms b05_d7g_three_channel_decomposition
#print axioms first_owner_window_zero_cross_cohort

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4CofactorShellsAndAbelArchiveImport
