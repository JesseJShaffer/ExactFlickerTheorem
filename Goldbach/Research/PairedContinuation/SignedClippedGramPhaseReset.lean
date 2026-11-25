import Goldbach.Research.PairedContinuation.ExtremisResetGuardedMomentTransfer

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SignedClippedGramPhaseReset

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExtremisResetGuardedMomentTransfer
  (guardedBipIndicator extremisGuardedBipSum extremisWitnessCount
   extremis_reset_clip_and_guarded_bipartite_bridge hasGoldbachPair_of_extremisWitnessCount_pos)

attribute [local instance 10] Classical.propDecidable

/-!
# `H4b` — Signed Clipped Gram Bilinear Algebra, Lag-Free Box-Sum Exchange,
  Integer Square-Root Floor Equivalence & Finite Phase-Partition Reset Transfer

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`, zero forbidden tokens or overrides):
1. **Lag-Free Clipped Box-Sum Exchange & Carry-Free Packing Bound (`B2-T1`):**
   Exact finite sum exchange for both first moment `S` and second moment `Q` over any donor bank `D`
   and target progression `E_0 + s * j`, plus the exact coefficient-packing radix ceiling
   `∑ a_i * b_j ≤ min L₁ L₂ * M₁ * M₂`.
2. **Exact Pure-`ℤ` Bilinear Signed Gram Algebra (`gramBilin`, `gramDiag`):**
   Proves `0 ≤ gramDiag S X`, exact centered-variance scaling `|S| * gramDiag S X = ∑ (|S| X_i - ∑ X)^2`,
   exact multi-conductor bilinear expansion `gramDiag S (∑ P_d + B) = ∑ D(P_d) + ∑_{d≠e} D(P_d, P_e) + D(B) + 2 D(∑ P_d, B)`,
   and pure-`ℤ` Cauchy–Schwarz `(gramBilin S X Y)^2 ≤ gramDiag S X * gramDiag S Y`!
3. **Exact Integer Laguerre–Samuelson Floor & `Nat.sqrt` Ceiling Equivalence (`B2-T1`):**
   Proves `∀ i ∈ S, k < M i` whenever `S_lo > N * k` and `(N - 1) * V_hi < (S_lo - N * k)^2`
   (covering singleton cells `N = 1` cleanly), and proves exact equivalence of replacing `√((N-1) V_hi)`
   with `Nat.sqrt ((N - 1) * V_hi)` before integer ceiling!
4. **Finite Phase-Partition Reset Transfer (`Mod-5` / `Mod-35` / `Mod-385`, `B2-T1`):**
   If a target family `Targets` is covered by phase children `Phases` (e.g. Mod-5, Mod-35, Mod-385)
   each certified with a nonnegative floor `k ≥ 0` on `extremisGuardedBipSum`, then EVERY target
   `E ∈ Targets` satisfies `HasGoldbachPair E` (with quantitative witness floor `≥ k + 1`)!
-/

-- ============================================================================
-- Section 1: Lag-Free Clipped Box-Sum Exchange & Carry-Free Packing Bound
-- ============================================================================

/-- Clipped donor-box sum `M(E) = ∑_{a ∈ D} I(E - a)` for any pointwise integer weight `I`. -/
def boxTargetSum (D : Finset ℕ) (I : ℕ → ℤ) (E : ℕ) : ℤ :=
  ∑ a ∈ D, I (E - a)

/-- **Exact Lag-Free First-Moment Sum Exchange (`B2-T1`):**
    Swaps summation over targets `E_0 + s * j` (`j < N`) and lower donors `a ∈ D`. -/
theorem box_first_moment_sum_exchange (D : Finset ℕ) (I : ℕ → ℤ) (E₀ s N : ℕ) :
    (∑ j ∈ Finset.range N, boxTargetSum D I (E₀ + s * j)) =
      ∑ a ∈ D, ∑ j ∈ Finset.range N, I (E₀ + s * j - a) := by
  unfold boxTargetSum
  exact Finset.sum_comm

/-- **Exact Lag-Free Second-Moment Sum Exchange (`B2-T1`):**
    Expands `∑_{j < N} M_j^2` directly into paired donor-offset sums across `D × D`. -/
theorem box_second_moment_sum_exchange (D : Finset ℕ) (I : ℕ → ℤ) (E₀ s N : ℕ) :
    (∑ j ∈ Finset.range N, (boxTargetSum D I (E₀ + s * j)) ^ 2) =
      ∑ a ∈ D, ∑ a' ∈ D, ∑ j ∈ Finset.range N, I (E₀ + s * j - a) * I (E₀ + s * j - a') := by
  have hsq : ∀ j : ℕ, (boxTargetSum D I (E₀ + s * j)) ^ 2 =
      ∑ a ∈ D, ∑ a' ∈ D, I (E₀ + s * j - a) * I (E₀ + s * j - a') := by
    intro j
    unfold boxTargetSum
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- **Exact Nonnegative Convolution Coefficient Ceiling (Carry-Free Packing Radix Bound):**
    Every convolution coefficient `∑_{i < L₁, j < L₂, i+j=k} A(i)*B(j)` is bounded above by
    `min L₁ L₂ * M₁ * M₂`, certifying carry-free integer packing for any radix `> min L₁ L₂ * M₁ * M₂`. -/
theorem nonnegative_convolution_coeff_le_packing_bound {L₁ L₂ M₁ M₂ k : ℕ}
    {A B : ℕ → ℕ}
    (hA : ∀ i < L₁, A i ≤ M₁) (hB : ∀ j < L₂, B j ≤ M₂) :
    (∑ p ∈ (Finset.range L₁ ×ˢ Finset.range L₂).filter (fun p => p.1 + p.2 = k), A p.1 * B p.2) ≤
      min L₁ L₂ * M₁ * M₂ := by
  set S := (Finset.range L₁ ×ˢ Finset.range L₂).filter (fun p => p.1 + p.2 = k)
  have hterm : ∀ p ∈ S, A p.1 * B p.2 ≤ M₁ * M₂ := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have hp1 : p.1 < L₁ := Finset.mem_range.mp (Finset.mem_product.mp hmem).1
    have hp2 : p.2 < L₂ := Finset.mem_range.mp (Finset.mem_product.mp hmem).2
    exact Nat.mul_le_mul (hA p.1 hp1) (hB p.2 hp2)
  have hsum_le : (∑ p ∈ S, A p.1 * B p.2) ≤ S.card * (M₁ * M₂) := by
    calc (∑ p ∈ S, A p.1 * B p.2) ≤ ∑ _p ∈ S, (M₁ * M₂) := Finset.sum_le_sum hterm
      _ = S.card * (M₁ * M₂) := by rw [Finset.sum_const, smul_eq_mul]
  have hcard1 : S.card ≤ L₁ := by
    have hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
      intro p hp q hq hfst
      have hp_eq := (Finset.mem_filter.mp hp).2
      have hq_eq := (Finset.mem_filter.mp hq).2
      exact Prod.ext hfst (by lia)
    have hsub : S.image Prod.fst ⊆ Finset.range L₁ := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range L₁).card := Finset.card_le_card hsub
      _ = L₁ := Finset.card_range L₁
  have hcard2 : S.card ≤ L₂ := by
    have hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) := by
      intro p hp q hq hsnd
      have hp_eq := (Finset.mem_filter.mp hp).2
      have hq_eq := (Finset.mem_filter.mp hq).2
      exact Prod.ext (by lia) hsnd
    have hsub : S.image Prod.snd ⊆ Finset.range L₂ := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    calc S.card = (S.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range L₂).card := Finset.card_le_card hsub
      _ = L₂ := Finset.card_range L₂
  have hcard : S.card ≤ min L₁ L₂ := le_min hcard1 hcard2
  calc (∑ p ∈ S, A p.1 * B p.2) ≤ S.card * (M₁ * M₂) := hsum_le
    _ ≤ min L₁ L₂ * (M₁ * M₂) := Nat.mul_le_mul_right _ hcard
    _ = min L₁ L₂ * M₁ * M₂ := by ring

-- ============================================================================
-- Section 2: Exact Pure-`ℤ` Bilinear Signed Gram Algebra & Cauchy–Schwarz
-- ============================================================================

/-- Exact integer-scaled bilinear Gram covariance `D(X, Y) = N ∑ X_i Y_i - (∑ X_i)(∑ Y_i)`. -/
def gramBilin {ι : Type*} (S : Finset ι) (X Y : ι → ℤ) : ℤ :=
  (S.card : ℤ) * (∑ i ∈ S, X i * Y i) - (∑ i ∈ S, X i) * (∑ i ∈ S, Y i)

/-- Exact integer-scaled Gram variance `D(X) = D(X, X) = N ∑ X_i^2 - (∑ X_i)^2`. -/
def gramDiag {ι : Type*} (S : Finset ι) (X : ι → ℤ) : ℤ :=
  gramBilin S X X

/-- Symmetry of the bilinear Gram form. -/
theorem gramBilin_symm {ι : Type*} (S : Finset ι) (X Y : ι → ℤ) :
    gramBilin S X Y = gramBilin S Y X := by
  unfold gramBilin
  have hmul : (∑ i ∈ S, X i * Y i) = ∑ i ∈ S, Y i * X i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hmul, mul_comm (∑ i ∈ S, X i)]

/-- Exact additivity in the left argument of `gramBilin`. -/
theorem gramBilin_add_left {ι : Type*} (S : Finset ι) (X₁ X₂ Y : ι → ℤ) :
    gramBilin S (fun i => X₁ i + X₂ i) Y = gramBilin S X₁ Y + gramBilin S X₂ Y := by
  unfold gramBilin
  have h1 : (∑ i ∈ S, (X₁ i + X₂ i) * Y i) =
      (∑ i ∈ S, X₁ i * Y i) + (∑ i ∈ S, X₂ i * Y i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
  rw [h1, Finset.sum_add_distrib]; ring

/-- Exact additivity in the right argument of `gramBilin`. -/
theorem gramBilin_add_right {ι : Type*} (S : Finset ι) (X Y₁ Y₂ : ι → ℤ) :
    gramBilin S X (fun i => Y₁ i + Y₂ i) = gramBilin S X Y₁ + gramBilin S X Y₂ := by
  rw [gramBilin_symm, gramBilin_add_left, gramBilin_symm S Y₁ X, gramBilin_symm S Y₂ X]

/-- Exact scalar homogeneity of `gramBilin`. -/
theorem gramBilin_const_mul {ι : Type*} (S : Finset ι) (c : ℤ) (X Y : ι → ℤ) :
    gramBilin S (fun i => c * X i) Y = c * gramBilin S X Y ∧
    gramBilin S X (fun i => c * Y i) = c * gramBilin S X Y := by
  constructor
  · unfold gramBilin
    have h1 : (∑ i ∈ S, c * X i * Y i) = c * ∑ i ∈ S, X i * Y i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← Finset.mul_sum]; ring
  · rw [gramBilin_symm]
    unfold gramBilin
    have h1 : (∑ i ∈ S, c * Y i * X i) = c * ∑ i ∈ S, Y i * X i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i ∈ S, Y i * X i) = ∑ i ∈ S, X i * Y i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, h2, ← Finset.mul_sum]; ring

/-- Exact signed two-term variance identity `D(P + B) = D(P) + D(B) + 2 D(P, B)`. -/
theorem gramDiag_add {ι : Type*} (S : Finset ι) (P B : ι → ℤ) :
    gramDiag S (fun i => P i + B i) =
      gramDiag S P + gramDiag S B + 2 * gramBilin S P B := by
  unfold gramDiag
  rw [gramBilin_add_left, gramBilin_add_right, gramBilin_add_right, gramBilin_symm S B P]
  ring

/-- Exact finite-sum bilinearity in the left argument of `gramBilin`. -/
theorem gramBilin_sum_left {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (K : Finset κ)
    (P : κ → ι → ℤ) (Y : ι → ℤ) :
    gramBilin S (fun i => ∑ d ∈ K, P d i) Y = ∑ d ∈ K, gramBilin S (P d) Y := by
  induction K using Finset.induction_on with
  | empty => simp [gramBilin]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [gramBilin_add_left, ih]

/-- **Exact Multi-Conductor Signed Gram Expansion (`B2-T1`):**
    For `M = ∑_{d ∈ K} P_d + B`, decomposes `D(M)` exactly into diagonal conductor variances,
    off-diagonal conductor cross-covariances, residual variance `D(B)`, and signed covariance `2 D(P, B)`! -/
theorem gramDiag_multi_conductor_expansion {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (K : Finset κ) (P : κ → ι → ℤ) (B : ι → ℤ) :
    let Ptot : ι → ℤ := fun i => ∑ d ∈ K, P d i
    gramDiag S (fun i => Ptot i + B i) =
      (∑ d ∈ K, gramDiag S (P d)) +
      (∑ d ∈ K, ∑ e ∈ K.erase d, gramBilin S (P d) (P e)) +
      gramDiag S B + 2 * gramBilin S Ptot B := by
  intro Ptot
  rw [gramDiag_add S Ptot B]
  have hP : gramDiag S Ptot =
      (∑ d ∈ K, gramDiag S (P d)) + (∑ d ∈ K, ∑ e ∈ K.erase d, gramBilin S (P d) (P e)) := by
    unfold gramDiag
    rw [gramBilin_sum_left]
    have hsplit : ∀ d ∈ K, gramBilin S (P d) Ptot =
        gramBilin S (P d) (P d) + ∑ e ∈ K.erase d, gramBilin S (P d) (P e) := by
      intro d hd
      rw [gramBilin_symm, gramBilin_sum_left]
      have hcomm : (∑ e ∈ K, gramBilin S (P e) (P d)) = ∑ e ∈ K, gramBilin S (P d) (P e) :=
        Finset.sum_congr rfl fun e _ => gramBilin_symm S _ _
      rw [hcomm, ← Finset.add_sum_erase _ _ hd]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  rw [hP]

/-- **Exact Centered-Variance Identity:**
    `N * D(X) = ∑_{i ∈ S} (N X_i - ∑ X)^2`, proving `0 ≤ D(X)` for every finite `S`. -/
theorem card_mul_gramDiag_eq_sum_centered_sq {ι : Type*} (S : Finset ι) (X : ι → ℤ) :
    (S.card : ℤ) * gramDiag S X =
      ∑ i ∈ S, ((S.card : ℤ) * X i - ∑ j ∈ S, X j) ^ 2 := by
  set N : ℤ := (S.card : ℤ)
  set sumX : ℤ := ∑ j ∈ S, X j
  have hexp : ∀ i ∈ S, (N * X i - sumX) ^ 2 =
      N ^ 2 * (X i * X i) - 2 * N * sumX * X i + sumX ^ 2 := fun i _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  change N * (N * (∑ i ∈ S, X i * X i) - sumX * sumX) =
    N ^ 2 * (∑ i ∈ S, X i * X i) - 2 * N * sumX * sumX + N * sumX ^ 2
  ring

/-- Nonnegativity of `gramDiag S X` for every finite carrier `S`. -/
theorem gramDiag_nonneg {ι : Type*} (S : Finset ι) (X : ι → ℤ) :
    0 ≤ gramDiag S X := by
  by_cases hE : S.Nonempty
  · have hNpos : (0 : ℤ) < (S.card : ℤ) := Int.natCast_pos.mpr hE.card_pos
    have hsq : 0 ≤ (S.card : ℤ) * gramDiag S X := by
      rw [card_mul_gramDiag_eq_sum_centered_sq]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    by_contra hlt
    have hneg : gramDiag S X < 0 := lt_of_not_ge hlt
    have : (S.card : ℤ) * gramDiag S X < 0 := mul_neg_of_pos_of_neg hNpos hneg
    lia
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE]
    simp [gramDiag, gramBilin]

/-- **Pure-`ℤ` Cauchy–Schwarz on Signed Gram Covariance (`B2-T1`):**
    `(D(X, Y))^2 ≤ D(X) * D(Y)` unconditionally over `ℤ`, certifying the conservative
    Cauchy–Schwarz upper bound when discarding the sign of `D(P, B)`. -/
theorem gramBilin_sq_le_mul_gramDiag {ι : Type*} (S : Finset ι) (X Y : ι → ℤ) :
    (gramBilin S X Y) ^ 2 ≤ gramDiag S X * gramDiag S Y := by
  have hY0 : 0 ≤ gramDiag S Y := gramDiag_nonneg S Y
  rcases eq_or_lt_of_le hY0 with hYeq | hYpos
  · -- If D(Y) = 0, then either S is empty or Y is constant on S, so D(X, Y) = 0!
    by_cases hE : S.Nonempty
    · have hNpos : (0 : ℤ) < (S.card : ℤ) := Int.natCast_pos.mpr hE.card_pos
      have hsum0 : (∑ i ∈ S, ((S.card : ℤ) * Y i - ∑ j ∈ S, Y j) ^ 2) = 0 := by
        rw [← card_mul_gramDiag_eq_sum_centered_sq, ← hYeq, mul_zero]
      have hconst : ∀ i ∈ S, (S.card : ℤ) * Y i = ∑ j ∈ S, Y j := by
        intro i hi
        have hsq0 : ((S.card : ℤ) * Y i - ∑ j ∈ S, Y j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i hi
        have hsub0 : (S.card : ℤ) * Y i - ∑ j ∈ S, Y j = 0 := sq_eq_zero_iff.mp hsq0
        lia
      have hbilin0 : (S.card : ℤ) * gramBilin S X Y = 0 := by
        unfold gramBilin
        have hsum : (S.card : ℤ) * ∑ i ∈ S, X i * Y i =
            (∑ i ∈ S, X i) * (∑ j ∈ S, Y j) := by
          rw [Finset.mul_sum]
          have hstep : ∀ i ∈ S, (S.card : ℤ) * (X i * Y i) = X i * (∑ j ∈ S, Y j) := by
            intro i hi
            calc (S.card : ℤ) * (X i * Y i) = X i * ((S.card : ℤ) * Y i) := by ring
              _ = X i * (∑ j ∈ S, Y j) := by rw [hconst i hi]
          rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
        rw [mul_sub, ← mul_assoc, mul_comm (S.card : ℤ) (S.card : ℤ), mul_assoc, hsum]
        ring
      have hxy0 : gramBilin S X Y = 0 := (mul_eq_zero.mp hbilin0).resolve_left (ne_of_gt hNpos)
      rw [hxy0, ← hYeq]; norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE]
      simp [gramDiag, gramBilin]
  · -- When D(Y) > 0, evaluate D(D(Y) • X - D(X, Y) • Y) ≥ 0!
    set a := gramDiag S Y
    set b := -gramBilin S X Y
    have hnn : 0 ≤ gramDiag S (fun i => a * X i + b * Y i) := gramDiag_nonneg S _
    have hexp : gramDiag S (fun i => a * X i + b * Y i) =
        a * (a * gramDiag S X - (gramBilin S X Y) ^ 2) := by
      rw [gramDiag_add]
      dsimp only [gramDiag]
      rw [(gramBilin_const_mul S a X _).1, (gramBilin_const_mul S a X X).2,
        (gramBilin_const_mul S b Y _).1, (gramBilin_const_mul S b Y Y).2,
        (gramBilin_const_mul S a X _).1, (gramBilin_const_mul S b X Y).2]
      dsimp only [a, b, gramDiag]
      ring
    rw [hexp] at hnn
    have hinner : 0 ≤ a * gramDiag S X - (gramBilin S X Y) ^ 2 := by
      by_contra hlt
      have : a * (a * gramDiag S X - (gramBilin S X Y) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hYpos (lt_of_not_ge hlt)
      lia
    dsimp only [a] at hinner
    linarith

-- ============================================================================
-- Section 3: Exact Integer Laguerre–Samuelson Floor & `Nat.sqrt` Equivalence
-- ============================================================================

/-- **Sharp Integer Laguerre–Samuelson Pointwise Floor (`B2-T1`):**
    For any nonempty finite cell `S` (`N = |S|`), if `S_lo ≤ ∑ M`, `gramDiag S M ≤ V_hi`,
    `N * k < S_lo`, and `(N - 1) * V_hi < (S_lo - N * k)^2`, then EVERY entry satisfies `k + 1 ≤ M i`!
    (Handles singleton cells `N = 1` automatically: `0 < (S_lo - k)^2` gives `k + 1 ≤ M i`!) -/
theorem gram_int_floor_forall_of_sq_margin {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {M : ι → ℤ} {S_lo V_hi k : ℤ}
    (hNe : S.Nonempty) (hSlo : S_lo ≤ ∑ i ∈ S, M i) (hVhi : gramDiag S M ≤ V_hi)
    (hMean : (S.card : ℤ) * k < S_lo)
    (hMargin : ((S.card - 1 : ℕ) : ℤ) * V_hi < (S_lo - (S.card : ℤ) * k) ^ 2) :
    ∀ i ∈ S, k + 1 ≤ M i := by
  set N := S.card
  have hN1 : 1 ≤ N := hNe.card_pos
  have hN_cast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
  intro i hi
  by_contra hlt
  have hMi_le : M i ≤ k := by lia
  set sumM := ∑ j ∈ S, M j
  have hdiff_ge : S_lo - (N : ℤ) * k ≤ sumM - (N : ℤ) * M i := by
    have : (N : ℤ) * M i ≤ (N : ℤ) * k :=
      mul_le_mul_of_nonneg_left hMi_le (Int.natCast_nonneg N)
    linarith
  have hpos_lhs : 0 < S_lo - (N : ℤ) * k := by linarith
  -- Cauchy–Schwarz on S.erase i gives: (N M_i - sumM)^2 ≤ (N - 1) * ∑_{j ∈ S.erase i} (N M_j - sumM)^2
  set rest := S.erase i
  have hrest_card : rest.card = N - 1 := Finset.card_erase_of_mem hi
  have hsum_zero : (∑ j ∈ S, ((N : ℤ) * M j - sumM)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum_rest : (∑ j ∈ rest, ((N : ℤ) * M j - sumM)) = sumM - (N : ℤ) * M i := by
    have hsplit := Finset.add_sum_erase S (fun j => (N : ℤ) * M j - sumM) hi
    rw [hsum_zero] at hsplit
    linarith
  have hcs_rest : (∑ j ∈ rest, ((N : ℤ) * M j - sumM)) ^ 2 ≤
      (rest.card : ℤ) * ∑ j ∈ rest, ((N : ℤ) * M j - sumM) ^ 2 := by
    have hnn := gramDiag_nonneg rest (fun j => (N : ℤ) * M j - sumM)
    unfold gramDiag gramBilin at hnn
    have hsq : (∑ j ∈ rest, ((N : ℤ) * M j - sumM) * ((N : ℤ) * M j - sumM)) =
        ∑ j ∈ rest, ((N : ℤ) * M j - sumM) ^ 2 := Finset.sum_congr rfl fun _ _ => (sq _).symm
    rw [hsq] at hnn
    linarith
  rw [hsum_rest, hrest_card] at hcs_rest
  have htot : ((N : ℤ) * M i - sumM) ^ 2 + ∑ j ∈ rest, ((N : ℤ) * M j - sumM) ^ 2 =
      (N : ℤ) * gramDiag S M := by
    rw [Finset.add_sum_erase S (fun j => ((N : ℤ) * M j - sumM) ^ 2) hi,
      ← card_mul_gramDiag_eq_sum_centered_sq]
  -- Combine: N * (sumM - N M_i)^2 = (sumM - N M_i)^2 + (N - 1) * (sumM - N M_i)^2
  -- ≤ (N - 1) * [ (N M_i - sumM)^2 + ∑_{rest} ... ] = (N - 1) * N * gramDiag S M!
  have hchain : (N : ℤ) * (sumM - (N : ℤ) * M i) ^ 2 ≤
      ((N - 1 : ℕ) : ℤ) * ((N : ℤ) * gramDiag S M) := by
    have heq1 : ((N : ℤ) * M i - sumM) ^ 2 = (sumM - (N : ℤ) * M i) ^ 2 := by ring
    have h1 : (sumM - (N : ℤ) * M i) ^ 2 +
        ((N - 1 : ℕ) : ℤ) * ((N : ℤ) * M i - sumM) ^ 2 =
        (N : ℤ) * (sumM - (N : ℤ) * M i) ^ 2 := by
      rw [heq1, hN_cast]; ring
    have h2 : (sumM - (N : ℤ) * M i) ^ 2 +
        ((N - 1 : ℕ) : ℤ) * ((N : ℤ) * M i - sumM) ^ 2 ≤
        ((N - 1 : ℕ) : ℤ) * ((N : ℤ) * M i - sumM) ^ 2 +
        ((N - 1 : ℕ) : ℤ) * ∑ j ∈ rest, ((N : ℤ) * M j - sumM) ^ 2 := by
      linarith
    rw [← mul_add, htot] at h2
    linarith
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hNe.card_pos
  have hbound : (sumM - (N : ℤ) * M i) ^ 2 ≤ ((N - 1 : ℕ) : ℤ) * gramDiag S M := by
    have h' : (N : ℤ) * (sumM - (N : ℤ) * M i) ^ 2 ≤ (N : ℤ) * (((N - 1 : ℕ) : ℤ) * gramDiag S M) := by
      linarith
    exact le_of_mul_le_mul_left h' hNpos
  have hsq_mono : (S_lo - (N : ℤ) * k) ^ 2 ≤ (sumM - (N : ℤ) * M i) ^ 2 := by
    nlinarith
  have hV_mono : ((N - 1 : ℕ) : ℤ) * gramDiag S M ≤ ((N - 1 : ℕ) : ℤ) * V_hi :=
    mul_le_mul_of_nonneg_left hVhi (Int.natCast_nonneg _)
  linarith

/-- **Exact Integer-`Nat.sqrt` Ceiling Equivalence (`B2-T1`):**
    When `V_hi : ℕ` is a nonnegative integer variance ceiling and `t = Nat.sqrt ((N - 1) * V_hi)`,
    any integer `k` with `N * k < S_lo - t` automatically satisfies `(N - 1) * V_hi < (S_lo - N * k)^2`!
    This proves that replacing `√((N - 1) V_hi)` by its integer floor `t` before taking the outer ceiling
    yields the exact same certified integer lower bound! -/
theorem nat_sqrt_floor_implies_exact_gram_sq_margin {N V_hi : ℕ} {S_lo k : ℤ}
    (hstep : (N : ℤ) * k < S_lo - (Nat.sqrt ((N - 1) * V_hi) : ℤ)) :
    ((N - 1 : ℕ) : ℤ) * (V_hi : ℤ) < (S_lo - (N : ℤ) * k) ^ 2 := by
  set t := Nat.sqrt ((N - 1) * V_hi)
  have ht_lt : (N - 1) * V_hi < (t + 1) * (t + 1) := Nat.lt_succ_sqrt ((N - 1) * V_hi)
  have ht_ltZ : ((N - 1 : ℕ) : ℤ) * (V_hi : ℤ) < ((t : ℤ) + 1) ^ 2 := by
    have hZ : (((N - 1) * V_hi : ℕ) : ℤ) < (((t + 1) * (t + 1) : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr ht_lt
    push_cast at hZ
    linarith [show ((t : ℤ) + 1) ^ 2 = ((t : ℤ) + 1) * ((t : ℤ) + 1) by ring]
  have hge : (t : ℤ) + 1 ≤ S_lo - (N : ℤ) * k := by lia
  have hsq : ((t : ℤ) + 1) ^ 2 ≤ (S_lo - (N : ℤ) * k) ^ 2 := by
    have hpos : (0 : ℤ) ≤ (t : ℤ) + 1 := by lia
    nlinarith
  linarith

-- ============================================================================
-- Section 4: Finite Phase-Partition Extremis Reset Transfer (`Mod-5`/`35`/`385`)
-- ============================================================================

/-- **Phase-Partitioned Guarded-Bipartite Gram Floor Certifies All Extremis Targets (`H4b`):**
    If every target `E ∈ Targets` belongs to some finite phase child `Cell r`
    (e.g. Mod-5, Mod-35, Mod-385 residue subfamilies from `B2-T1`) whose guarded-bipartite sum
    `M(E) = extremisGuardedBipSum z c B_max D E` satisfies the integer `Nat.sqrt` Gram floor
    at `k ≥ 0`, then EVERY `E ∈ Targets` has at least `k + 1` Goldbach pairs (`HasGoldbachPair E`)! -/
theorem extremis_phase_partition_gram_floor_certifies_goldbach
    {Phase : Type*} [DecidableEq Phase]
    {H W_ext Δ z c B_max : ℕ} {D Targets : Finset ℕ} {Phases : Finset Phase}
    {Cell : Phase → Finset ℕ} {S_lo : Phase → ℤ} {V_hi : Phase → ℕ} {k : Phase → ℤ}
    (hW_le_H : W_ext ≤ H) (hW_lo : 3 * Δ + 2 ≤ W_ext)
    (hB : H + Δ ≤ B_max) (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hD : ∀ a ∈ D, 2 * Δ + 1 ≤ a ∧ a ≤ W_ext - Δ - 1 ∧ a.Prime)
    (hTargets_range : ∀ E ∈ Targets, H + 2 ≤ E ∧ E ≤ H + Δ)
    (hCover : ∀ E ∈ Targets, ∃ r ∈ Phases, E ∈ Cell r)
    (hCell_cert : ∀ r ∈ Phases, (Cell r).Nonempty →
      let M : ℕ → ℤ := extremisGuardedBipSum z c B_max D
      S_lo r ≤ ∑ E ∈ Cell r, M E ∧
      gramDiag (Cell r) M ≤ (V_hi r : ℤ) ∧
      0 ≤ k r ∧
      ((Cell r).card : ℤ) * k r < S_lo r - (Nat.sqrt (((Cell r).card - 1) * V_hi r) : ℤ)) :
    ∀ E ∈ Targets, HasGoldbachPair E := by
  intro E hE
  obtain ⟨r, hr, hECell⟩ := hCover E hE
  have hNe : (Cell r).Nonempty := ⟨E, hECell⟩
  obtain ⟨hSlo, hVhi, hk0, hStep⟩ := hCell_cert r hr hNe
  have hMargin := nat_sqrt_floor_implies_exact_gram_sq_margin hStep
  have hMean : ((Cell r).card : ℤ) * k r < S_lo r := by
    have hnn : (0 : ℤ) ≤ (Nat.sqrt (((Cell r).card - 1) * V_hi r) : ℤ) := Int.natCast_nonneg _
    linarith
  have hFloor := gram_int_floor_forall_of_sq_margin hNe hSlo hVhi hMean hMargin E hECell
  have hPosM : 0 < extremisGuardedBipSum z c B_max D E := by linarith
  have ⟨hE_lo, hE_hi⟩ := hTargets_range E hE
  have hLeW := (extremis_reset_clip_and_guarded_bipartite_bridge D hW_le_H hW_lo hE_lo hE_hi
    hB hz_le hc_le hz4 hD).2.1
  have hWpos : 0 < extremisWitnessCount D E := by
    have hZ : (0 : ℤ) < (extremisWitnessCount D E : ℤ) := lt_of_lt_of_le hPosM hLeW
    exact Int.ofNat_lt.mp hZ
  exact hasGoldbachPair_of_extremisWitnessCount_pos
    (fun a ha => let ⟨_, ha_hi, ha_pr⟩ := hD a ha; ⟨by lia, ha_pr⟩) hWpos

-- ============================================================================
-- Section 5: Exact Integer `M4` Fourth-Root Floor & General Signed Phase Cover
-- ============================================================================

/-- Exact integer-scaled centered 4th moment `Q₄(S, M) = ∑_{i ∈ S} (N M_i - ∑ M)^4`. -/
def quarticCentralMoment {ι : Type*} (S : Finset ι) (M : ι → ℤ) : ℤ :=
  ∑ i ∈ S, ((S.card : ℤ) * M i - ∑ j ∈ S, M j) ^ 4

/-- Exact pure-`ℕ` integer fourth root `⌊q^{1/4}⌋ = Nat.sqrt (Nat.sqrt q)`. -/
def natFourthRoot (q : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt q)

/-- Exact strict upper bound `q < (natFourthRoot q + 1)^4` for every `q : ℕ`. -/
theorem lt_succ_natFourthRoot_pow4 (q : ℕ) :
    q < (natFourthRoot q + 1) ^ 4 := by
  set s := Nat.sqrt q
  set t := Nat.sqrt s
  have h1 : q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt q
  have h2 : s < (t + 1) * (t + 1) := Nat.lt_succ_sqrt s
  have hs_le : s + 1 ≤ (t + 1) * (t + 1) := Nat.succ_le_of_lt h2
  have hmul : (s + 1) * (s + 1) ≤ ((t + 1) * (t + 1)) * ((t + 1) * (t + 1)) :=
    Nat.mul_le_mul hs_le hs_le
  have hpow : ((t + 1) * (t + 1)) * ((t + 1) * (t + 1)) = (t + 1) ^ 4 := by ring
  exact lt_of_lt_of_le h1 (hpow ▸ hmul)

/-- **Exact Integer `M4` Fourth-Moment Pointwise Floor (`B3-T1`/`B3-T2`):**
    For any finite cell `S` and arbitrary signed sequence `M : ι → ℤ` (covering BOTH `H1` Legendre/Goldbach
    counts AND `BS-2` `R`-cap sequences!), if `S_lo ≤ ∑ M`, `Q₄(S, M) ≤ Q4_hi`, `N * k < S_lo`, and
    `Q4_hi < (S_lo - N * k)^4`, then EVERY entry obeys `k + 1 ≤ M i`! -/
theorem m4_int_floor_forall_of_fourth_margin {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {M : ι → ℤ} {S_lo Q4_hi k : ℤ}
    (hSlo : S_lo ≤ ∑ i ∈ S, M i) (hQ4 : quarticCentralMoment S M ≤ Q4_hi)
    (hMean : (S.card : ℤ) * k < S_lo)
    (hMargin : Q4_hi < (S_lo - (S.card : ℤ) * k) ^ 4) :
    ∀ i ∈ S, k + 1 ≤ M i := by
  intro i hi
  by_contra hlt
  have hMi_le : M i ≤ k := by lia
  set N : ℤ := (S.card : ℤ)
  set sumM : ℤ := ∑ j ∈ S, M j
  have hdiff_ge : S_lo - N * k ≤ sumM - N * M i := by
    have : N * M i ≤ N * k := mul_le_mul_of_nonneg_left hMi_le (Int.natCast_nonneg _)
    linarith
  have hpos : 0 < S_lo - N * k := by linarith
  have hsq : (S_lo - N * k) ^ 2 ≤ (sumM - N * M i) ^ 2 := by nlinarith
  have hpow4 : (S_lo - N * k) ^ 4 ≤ (N * M i - sumM) ^ 4 := by
    have h4 : (S_lo - N * k) ^ 4 ≤ (sumM - N * M i) ^ 4 := by
      have hnn : 0 ≤ (S_lo - N * k) ^ 2 := sq_nonneg _
      have heq1 : (S_lo - N * k) ^ 4 = ((S_lo - N * k) ^ 2) ^ 2 := by ring
      have heq2 : (sumM - N * M i) ^ 4 = ((sumM - N * M i) ^ 2) ^ 2 := by ring
      rw [heq1, heq2]; nlinarith
    have hsym : (sumM - N * M i) ^ 4 = (N * M i - sumM) ^ 4 := by ring
    rwa [hsym] at h4
  have hsingle : (N * M i - sumM) ^ 4 ≤ quarticCentralMoment S M := by
    unfold quarticCentralMoment
    change (N * M i - sumM) ^ 4 ≤ ∑ j ∈ S, (N * M j - sumM) ^ 4
    refine Finset.single_le_sum (f := fun j => (N * M j - sumM) ^ 4) (fun j _ => ?_) hi
    have : (N * M j - sumM) ^ 4 = ((N * M j - sumM) ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  linarith

/-- **Exact Integer Fourth-Root Ceiling Equivalence (`B3-T2`):**
    Replacing `Q4_hi^{1/4}` with `natFourthRoot Q4_hi` before integer ceiling preserves the exact
    certified integer floor: `N * k < S_lo - ⌊Q4_hi^{1/4}⌋ ⇒ Q4_hi < (S_lo - N * k)^4`! -/
theorem nat_fourthRoot_floor_implies_exact_m4_margin {N Q4_hi : ℕ} {S_lo k : ℤ}
    (hstep : (N : ℤ) * k < S_lo - (natFourthRoot Q4_hi : ℤ)) :
    (Q4_hi : ℤ) < (S_lo - (N : ℤ) * k) ^ 4 := by
  set t := natFourthRoot Q4_hi
  have hlt : (Q4_hi : ℤ) < ((t : ℤ) + 1) ^ 4 := by
    have hZ : (Q4_hi : ℤ) < (((t + 1) ^ 4 : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr (lt_succ_natFourthRoot_pow4 Q4_hi)
    push_cast at hZ; exact hZ
  have hge : (t : ℤ) + 1 ≤ S_lo - (N : ℤ) * k := by lia
  have hpos : (0 : ℤ) ≤ (t : ℤ) + 1 := by lia
  have hsq : ((t : ℤ) + 1) ^ 2 ≤ (S_lo - (N : ℤ) * k) ^ 2 := by nlinarith
  have hpow4 : ((t : ℤ) + 1) ^ 4 ≤ (S_lo - (N : ℤ) * k) ^ 4 := by
    have h1 : ((t : ℤ) + 1) ^ 4 = (((t : ℤ) + 1) ^ 2) ^ 2 := by ring
    have h2 : (S_lo - (N : ℤ) * k) ^ 4 = ((S_lo - (N : ℤ) * k) ^ 2) ^ 2 := by ring
    have hnn : 0 ≤ ((t : ℤ) + 1) ^ 2 := sq_nonneg _
    rw [h1, h2]; nlinarith
  linarith

/-- **General Signed Phase-Partition `LS2`/`M4` Transfer (`B3-T1`/`B3-T2`):**
    Works uniformly on ANY signed integer sequence `M` (including `H1` Legendre whole-shell counts
    at `S = 10^7` AND `BS-2` `R`-cap numerators `R(|F|-U) + 2*P₂` at `13!` Mod-385!):
    if every phase child passes EITHER the integer `Nat.sqrt` LS2 floor OR the `natFourthRoot` M4 floor
    at threshold `k r`, then EVERY `E ∈ Targets` satisfies `k r + 1 ≤ M E`! -/
theorem signed_phase_partition_ls2_or_m4_floor {Phase : Type*} [DecidableEq Phase]
    {Targets : Finset ℕ} {Phases : Finset Phase} {Cell : Phase → Finset ℕ}
    {M : ℕ → ℤ} {S_lo k : Phase → ℤ} {V_hi Q4_hi : Phase → ℕ}
    (hCover : ∀ E ∈ Targets, ∃ r ∈ Phases, E ∈ Cell r)
    (hCert : ∀ r ∈ Phases, (Cell r).Nonempty →
      S_lo r ≤ ∑ E ∈ Cell r, M E ∧
      ((gramDiag (Cell r) M ≤ (V_hi r : ℤ) ∧
        ((Cell r).card : ℤ) * k r < S_lo r - (Nat.sqrt (((Cell r).card - 1) * V_hi r) : ℤ)) ∨
       (quarticCentralMoment (Cell r) M ≤ (Q4_hi r : ℤ) ∧
        ((Cell r).card : ℤ) * k r < S_lo r - (natFourthRoot (Q4_hi r) : ℤ)))) :
    ∀ E ∈ Targets, ∃ r ∈ Phases, k r + 1 ≤ M E := by
  intro E hE
  obtain ⟨r, hr, hECell⟩ := hCover E hE
  obtain ⟨hSlo, hbranch⟩ := hCert r hr ⟨E, hECell⟩
  refine ⟨r, hr, ?_⟩
  rcases hbranch with ⟨hVhi, hStep⟩ | ⟨hQ4, hStep⟩
  · have hMargin := nat_sqrt_floor_implies_exact_gram_sq_margin hStep
    have hMean : ((Cell r).card : ℤ) * k r < S_lo r := by
      have : (0 : ℤ) ≤ (Nat.sqrt (((Cell r).card - 1) * V_hi r) : ℤ) := Int.natCast_nonneg _
      linarith
    exact gram_int_floor_forall_of_sq_margin ⟨E, hECell⟩ hSlo hVhi hMean hMargin E hECell
  · have hMargin := nat_fourthRoot_floor_implies_exact_m4_margin hStep
    have hMean : ((Cell r).card : ℤ) * k r < S_lo r := by
      have : (0 : ℤ) ≤ (natFourthRoot (Q4_hi r) : ℤ) := Int.natCast_nonneg _
      linarith
    exact m4_int_floor_forall_of_fourth_margin hSlo hQ4 hMean hMargin E hECell

/-- **Jesse's Bijective 4-Line Anchor MUR Ratchet Offset (`0, 2, 6, 4, 8, 12, 10, ...`):**
    Start on `E₀ = N!` (`E00`/`E12`), forward 1 (`+2`), then repeat `(+4, -2, +4)` per 6-block,
    hitting every 4-line anchor `E00`/`E06` (`4/4` prime rails active!) and its exact `±2` neighbors! -/
def jesseRatchetOffset (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 =>
    match n' % 3 with
    | 0 => 2 * (n' + 1)
    | 1 => 2 * (n' + 1) + 2
    | _ => 2 * (n' + 1) - 2

/-- Inverse index of `2 * m` in Jesse's 4-line anchor MUR ratchet (`n ↦ jesseRatchetOffset n / 2`). -/
def jesseRatchetInv (m : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | m' + 1 =>
    match m' % 3 with
    | 0 => m' + 1
    | 1 => m' + 2
    | _ => m'

/-- **Exact Bijection, Step-Size (`+2, +4, -2`) & Zero External-LPF Persistence of Jesse's Ratchet:**
    1. `jesseRatchetOffset` is an exact bijection from `ℕ` onto all even offsets `2 * m`;
    2. Every step has exact difference `Δ ∈ {2, 4}` (`|E_{n+1} - E_n| ∈ {2, 4}`);
    3. Hence **ZERO** external prime owners `q ≥ 5` can divide both consecutive upper arms
       `E_n - a` and `E_{n+1} - a`! -/
theorem jesseRatchet_bijective_and_zero_persistence :
    (∀ m : ℕ, jesseRatchetOffset (jesseRatchetInv m) = 2 * m) ∧
    (∀ n : ℕ, jesseRatchetInv (jesseRatchetOffset n / 2) = n) ∧
    (∀ n : ℕ, (jesseRatchetOffset (n + 1) = jesseRatchetOffset n + 2 ∨
               jesseRatchetOffset (n + 1) = jesseRatchetOffset n + 4 ∨
               jesseRatchetOffset n = jesseRatchetOffset (n + 1) + 2)) ∧
    (∀ E₀ n a q : ℕ, q.Prime → 5 ≤ q → a ≤ E₀ →
      q ∣ E₀ + jesseRatchetOffset n - a →
      ¬ q ∣ E₀ + jesseRatchetOffset (n + 1) - a) := by
  have hbi1 : ∀ m : ℕ, jesseRatchetOffset (jesseRatchetInv m) = 2 * m := by
    intro m
    cases m with
    | zero => rfl
    | succ m' =>
      have hmod : m' % 3 = 0 ∨ m' % 3 = 1 ∨ m' % 3 = 2 := by lia
      rcases hmod with h0 | h1 | h2
      · simp [jesseRatchetInv, jesseRatchetOffset, h0]
      · simp only [jesseRatchetInv, h1, jesseRatchetOffset]
        have hm1 : (m' + 1) % 3 = 2 := by lia
        simp [hm1]; lia
      · simp only [jesseRatchetInv, h2]
        cases m' with
        | zero => lia
        | succ m'' =>
          have hm2 : m'' % 3 = 1 := by lia
          simp [jesseRatchetOffset, hm2]; lia
  have hbi2 : ∀ n : ℕ, jesseRatchetInv (jesseRatchetOffset n / 2) = n := by
    intro n
    cases n with
    | zero => rfl
    | succ n' =>
      have hmod : n' % 3 = 0 ∨ n' % 3 = 1 ∨ n' % 3 = 2 := by lia
      rcases hmod with h0 | h1 | h2
      · simp [jesseRatchetOffset, h0, jesseRatchetInv]
      · simp only [jesseRatchetOffset, h1]
        have hdiv : (2 * (n' + 1) + 2) / 2 = n' + 2 := by lia
        have hm : (n' + 1) % 3 = 2 := by lia
        rw [hdiv]; simp [jesseRatchetInv, hm]
      · simp only [jesseRatchetOffset, h2]
        have hdiv : (2 * (n' + 1) - 2) / 2 = n' := by lia
        rw [hdiv]
        cases n' with
        | zero => lia
        | succ n'' =>
          have hm : n'' % 3 = 1 := by lia
          simp [jesseRatchetInv, hm]
  have hstep : ∀ n : ℕ, (jesseRatchetOffset (n + 1) = jesseRatchetOffset n + 2 ∨
      jesseRatchetOffset (n + 1) = jesseRatchetOffset n + 4 ∨
      jesseRatchetOffset n = jesseRatchetOffset (n + 1) + 2) := by
    intro n
    cases n with
    | zero => left; rfl
    | succ n' =>
      have hmod : n' % 3 = 0 ∨ n' % 3 = 1 ∨ n' % 3 = 2 := by lia
      rcases hmod with h0 | h1 | h2
      · right; left
        have h1' : (n' + 1) % 3 = 1 := by lia
        simp [jesseRatchetOffset, h0, h1']; lia
      · right; right
        have h2' : (n' + 1) % 3 = 2 := by lia
        simp [jesseRatchetOffset, h1, h2']; lia
      · right; left
        have h0' : (n' + 1) % 3 = 0 := by lia
        simp [jesseRatchetOffset, h2, h0']; lia
  refine ⟨hbi1, hbi2, hstep, ?_⟩
  intro E₀ n a q _ hq5 ha hd1 hd2
  rcases hstep n with h2 | h4 | hm2
  · have hsub : (E₀ + jesseRatchetOffset (n + 1) - a) - (E₀ + jesseRatchetOffset n - a) = 2 := by lia
    have hq2 : q ∣ 2 := hsub ▸ Nat.dvd_sub hd2 hd1
    have : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2; lia
  · have hsub : (E₀ + jesseRatchetOffset (n + 1) - a) - (E₀ + jesseRatchetOffset n - a) = 4 := by lia
    have hq4 : q ∣ 4 := hsub ▸ Nat.dvd_sub hd2 hd1
    have : q ≤ 4 := Nat.le_of_dvd (by norm_num) hq4; lia
  · have hsub : (E₀ + jesseRatchetOffset n - a) - (E₀ + jesseRatchetOffset (n + 1) - a) = 2 := by lia
    have hq2 : q ∣ 2 := hsub ▸ Nat.dvd_sub hd1 hd2
    have : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2; lia

#print axioms box_first_moment_sum_exchange
#print axioms box_second_moment_sum_exchange
#print axioms nonnegative_convolution_coeff_le_packing_bound
#print axioms gramDiag_add
#print axioms gramDiag_multi_conductor_expansion
#print axioms card_mul_gramDiag_eq_sum_centered_sq
#print axioms gramDiag_nonneg
#print axioms gramBilin_sq_le_mul_gramDiag
#print axioms gram_int_floor_forall_of_sq_margin
#print axioms nat_sqrt_floor_implies_exact_gram_sq_margin
#print axioms extremis_phase_partition_gram_floor_certifies_goldbach
#print axioms lt_succ_natFourthRoot_pow4
#print axioms m4_int_floor_forall_of_fourth_margin
#print axioms nat_fourthRoot_floor_implies_exact_m4_margin
#print axioms signed_phase_partition_ls2_or_m4_floor
#print axioms jesseRatchet_bijective_and_zero_persistence

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SignedClippedGramPhaseReset
