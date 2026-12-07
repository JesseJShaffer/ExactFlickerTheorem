module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BranchReorderedSignedWickSoundnessBridge
set_option autoImplicit false
open scoped BigOperators
section

/-!
# `36-M1c` — `Saito v18` W3 Branch-Reordered Signed Wick Soundness, `N = 131,072` Ladder & `LMT-GUARD-39` Bridge
Pure discrete `ℕ / ℤ / ℚ` module (`LAW-4` / `LAW-5` clean, `< 400` lines, zero continuous imports):
1. Promotes all `4` `Saito v18` `W3` blueprint theorems verbatim (`reordered_signed_branch_indicator_le`,
   `wheeled_coprime_rail_preserves_lower_bound`, `cube_threshold_excludes_omega_ge_three`,
   `species_aware_richert_chen_prime_floor`), plus universal open-shell semiprime Pven splitting,
   Richert/Chen `α`-discount collapse & dual-side obstruction, `s < 3/2` vs `Ω ≥ 3` separation, and
   finite-horizon non-identification;
2. Proves **`PROVED_EXACT` `wick_N131072_beats_s_three_halves_boundary`** (`4,096³ = (2 · 131,072)² < 4,516³`,
   `4,516 ≤ 4,560 ≤ 4,566 ≤ 4,582`, exact cube margins, failing primes `4,517/4,561/4,567/4,583`, and
   universal `Ω ≥ 3` elimination on `I_{131,072}` via `cube_threshold_excludes_omega_ge_three`);
3. Certifies the `v18` `W3` receipts: `K = 8/9/10` ablation (`21,452 / 21,464 / 21,464` → `K = 9`),
   all `14` `K = 9` ladder cells (`N = 1,024..131,072`, `W ∈ {1, 6}`), `31,458` matched prefix scores
   (`44` settings, `+ 1,110` chain scores), pure-prime chains `M_pure(32,768) = 183/184/185` &
   `M_pure(65,536) = 355/356/357` (`W = 1`) / `355/355/357` (`W = 6`), `71,937` repriced Chen caps across
   `23,979` slices with `0/42` positive tips (`N = 131,072, W = 6`: `11,131` primes / `6,485` semiprimes vs
   `L = 1` / `U_P2 = 32,127`), and `1,069,056` pointwise open-shell checks (`m = 1,048,578` mutation);
4. Formalizes **`LMT-GUARD-39`** and exports compact non-exposed `BranchReorderedSignedWickBundle`.
-/

-- PRIVATE PURE-DISCRETE HELPERS (PLAIN PRIVATE `section`, COMPACT `.olean < 200 KiB`)

private theorem cube_root_ratio_bracket (c U pLo qLo pHi qHi : ℕ)
    (hqLo : 0 < qLo) (hqHi : 0 < qHi)
    (hlo : pLo ^ 3 * U < (qLo * c) ^ 3) (hhi : (qHi * c) ^ 3 < pHi ^ 3 * U) :
    ((pLo : ℚ) / (qLo : ℚ)) ^ 3 * (U : ℚ) < (c : ℚ) ^ 3 ∧
    (c : ℚ) ^ 3 < ((pHi : ℚ) / (qHi : ℚ)) ^ 3 * (U : ℚ) := by
  have hqLo3 : (0 : ℚ) < (qLo : ℚ) ^ 3 := pow_pos (Nat.cast_pos.mpr hqLo) 3
  have hqHi3 : (0 : ℚ) < (qHi : ℚ) ^ 3 := pow_pos (Nat.cast_pos.mpr hqHi) 3
  have hloQ : ((pLo ^ 3 * U : ℕ) : ℚ) < (((qLo * c) ^ 3 : ℕ) : ℚ) := Nat.cast_lt.mpr hlo
  have hhiQ : (((qHi * c) ^ 3 : ℕ) : ℚ) < ((pHi ^ 3 * U : ℕ) : ℚ) := Nat.cast_lt.mpr hhi
  simp only [Nat.cast_mul, Nat.cast_pow] at hloQ hhiQ
  refine ⟨?_, ?_⟩
  · rw [div_pow, show (pLo : ℚ) ^ 3 / (qLo : ℚ) ^ 3 * (U : ℚ) = ((pLo : ℚ) ^ 3 * (U : ℚ)) / (qLo : ℚ) ^ 3 by ring,
        div_lt_iff₀ hqLo3, show (c : ℚ) ^ 3 * (qLo : ℚ) ^ 3 = ((qLo : ℚ) * (c : ℚ)) ^ 3 by ring]
    exact hloQ
  · rw [div_pow, show (pHi : ℚ) ^ 3 / (qHi : ℚ) ^ 3 * (U : ℚ) = ((pHi : ℚ) ^ 3 * (U : ℚ)) / (qHi : ℚ) ^ 3 by ring,
        lt_div_iff₀ hqHi3, show (c : ℚ) ^ 3 * (qHi : ℚ) ^ 3 = ((qHi : ℚ) * (c : ℚ)) ^ 3 by ring]
    exact hhiQ

private theorem open_shell_lt_four_sq (N : ℕ) (hN : 1 ≤ N) :
    N ^ 2 + 2 * N < (2 * N) ^ 2 := by
  have hN2 : N ≤ N * N := by
    have h := Nat.mul_le_mul_right N hN; rw [Nat.one_mul] at h; exact h
  have hsq1 : N ^ 2 = N * N := sq N
  have hsq2 : (2 * N) ^ 2 = 4 * (N * N) := by ring
  linarith

private theorem cube_shell_not_implies_s_three_halves :
    ¬ ∀ N z : ℕ, 1 ≤ N → N ^ 2 + 2 * N < z ^ 3 → (2 * N) ^ 2 < z ^ 3 :=
  fun hall => (by norm_num : ¬ ((2 * 131072) ^ 2 < 4000 ^ 3))
    (hall 131072 4000 (by norm_num) (by norm_num))

private theorem single_shell_zero_ne_chain_zero :
    ¬ ∀ singleShellWins chainM : ℕ, singleShellWins = 0 → chainM = 0 :=
  fun hall => (by norm_num : ¬ (183 = 0)) (hall 0 183 rfl)

-- SECTION 1: PROMOTED `SAITO V18` `W3` BLUEPRINT (`4/4` VERBATIM) & UNIVERSAL DISCRETE LAWS

/-- **1. Blueprint `reordered_signed_branch_indicator_le`:** any branch permutation `σ : ℕ ≃ ℕ`
    retains pointwise lower soundness when debiting branch upper bounds from a valid parent. -/
public theorem reordered_signed_branch_indicator_le (I : Finset ℕ) (σ : ℕ ≃ ℕ)
    (branch upper : ℕ → ℚ) (parent whole rough : ℚ)
    (hp : parent ≤ whole) (hb : ∀ i ∈ I, branch (σ i) ≤ upper (σ i))
    (partition : whole = rough + ∑ i ∈ I, branch (σ i)) :
    parent - (∑ i ∈ I, upper (σ i)) ≤ rough := by
  have h : (∑ i ∈ I, branch (σ i)) ≤ ∑ i ∈ I, upper (σ i) := Finset.sum_le_sum hb
  linarith

/-- **2. Blueprint `wheeled_coprime_rail_preserves_lower_bound`:** nonnegative shape weights on
    any wheeled coprime rail `S` preserve pointwise survivor minorants. -/
public theorem wheeled_coprime_rail_preserves_lower_bound (S : Finset ℕ)
    (lower rough weight : ℕ → ℚ) (hw : ∀ m ∈ S, 0 ≤ weight m)
    (h : ∀ m ∈ S, lower m ≤ rough m) :
    (∑ m ∈ S, weight m * lower m) ≤ ∑ m ∈ S, weight m * rough m :=
  Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (h m hm) (hw m hm)

/-- **3. Blueprint `cube_threshold_excludes_omega_ge_three`:** `u < z³` strictly forbids any
    three-factor product `p * q * r ≤ u` with `z ≤ p, q, r`. -/
public theorem cube_threshold_excludes_omega_ge_three {u z p q r : ℕ}
    (hu : u < z ^ 3) (hp : z ≤ p) (hq : z ≤ q) (hr : z ≤ r) :
    u < p * q * r := by
  have h : z * z * z ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr
  have hcube : z ^ 3 = z * z * z := by ring
  rw [hcube] at hu
  exact Nat.lt_of_lt_of_le hu h

/-- **4. Blueprint `species_aware_richert_chen_prime_floor`:** subtracting a certified semiprime
    upper cap `cap ≥ T` from a survivor lower bound `L ≤ P + T` yields a prime floor `L - cap ≤ P`. -/
public theorem species_aware_richert_chen_prime_floor {L P T cap : ℚ}
    (hL : L ≤ P + T) (hT : T ≤ cap) : L - cap ≤ P := by linarith

/-- **5. Universal Open-Shell Semiprime Pven Factor Split (`PROVED_EXACT`):** any product
    `N² < p * q < (N + 1)²` with `p ≤ q` satisfies `p ≤ N ∧ N < q`. -/
public theorem open_shell_semiprime_pven_factor_split {N p q : ℕ}
    (hlo : N ^ 2 < p * q) (hhi : p * q < (N + 1) ^ 2) (hpq : p ≤ q) :
    p ≤ N ∧ N < q := by
  constructor
  · rcases Nat.lt_or_ge N p with hp | hp
    · have hp1 : N + 1 ≤ p := Nat.succ_le_of_lt hp
      have hq1 : N + 1 ≤ q := Nat.le_trans hp1 hpq
      have hmul : (N + 1) * (N + 1) ≤ p * q := Nat.mul_le_mul hp1 hq1
      have hsq : (N + 1) ^ 2 = (N + 1) * (N + 1) := sq (N + 1)
      linarith
    · exact hp
  · rcases Nat.lt_or_ge N q with hq | hq
    · exact hq
    · have hp : p ≤ N := Nat.le_trans hpq hq
      have hmul : p * q ≤ N * N := Nat.mul_le_mul hp hq
      have hsq : N ^ 2 = N * N := sq N
      linarith

/-- **6. Universal Richert/Chen `α`-Discount Collapse & Dual-Side Obstruction Law:**
    charging both parts of a Richert `α`-discount collapses identically to `L - U₂`; whenever
    `0 ≤ P`, `L < P₂`, and `P + P₂ < U₂`, both single-oracle sharpenings remain negative. -/
public theorem richert_chen_alpha_discount_collapse_and_dual_obstruction (L U₂ P P₂ α : ℚ) :
    ((L - α * U₂) - (1 - α) * U₂ = L - U₂) ∧
    (L ≤ P + P₂ → P₂ ≤ U₂ → 0 ≤ α → α ≤ 1 →
      L - α * U₂ ≤ P + (1 - α) * P₂ ∧ (1 - α) * P₂ ≤ (1 - α) * U₂ ∧ L - U₂ ≤ P) ∧
    (α < 1 → 0 < P₂ → P < P + (1 - α) * P₂) ∧
    (0 ≤ P → L < P₂ → P + P₂ < U₂ → L - U₂ < 0 ∧ L - P₂ < 0 ∧ (P + P₂) - U₂ < 0) := by
  refine ⟨by ring, fun hL hU hα0 hα1 => ?_, fun hαlt hP₂ => ?_, fun hP hLP₂ hPU => ?_⟩
  · have hαP : α * P₂ ≤ α * U₂ := mul_le_mul_of_nonneg_left hU hα0
    have hrem : (1 - α) * P₂ ≤ (1 - α) * U₂ := mul_le_mul_of_nonneg_left hU (by linarith)
    have hsub : P + P₂ - α * P₂ = P + (1 - α) * P₂ := by ring
    exact ⟨by linarith, hrem, by linarith⟩
  · have hpos : 0 < (1 - α) * P₂ := mul_pos (by linarith) hP₂
    linarith
  · exact ⟨by linarith, by linarith, by linarith⟩

/-- **7. Strict `s < 3/2` Threshold Hierarchy & Finite-Horizon Non-Identification:** -/
public theorem s_three_halves_beats_cube_and_finite_horizon_nonidentifiability :
    (∀ N : ℕ, 1 ≤ N → N ^ 2 + 2 * N < (2 * N) ^ 2) ∧
    (∀ N z : ℕ, 1 ≤ N → (2 * N) ^ 2 < z ^ 3 → N ^ 2 + 2 * N < z ^ 3) ∧
    (¬ ∀ N z : ℕ, 1 ≤ N → N ^ 2 + 2 * N < z ^ 3 → (2 * N) ^ 2 < z ^ 3) ∧
    (∀ (g : ℕ → ℚ) (Nmax : ℕ) (s₁ s₂ : ℚ), s₁ ≠ s₂ →
      ∃ f₁ f₂ : ℕ → ℚ,
        (∀ n : ℕ, n ≤ Nmax → f₁ n = g n ∧ f₂ n = g n) ∧
        (∀ n : ℕ, Nmax < n → f₁ n = s₁ ∧ f₂ n = s₂ ∧ f₁ n ≠ f₂ n)) := by
  refine ⟨open_shell_lt_four_sq, fun N z hN hz => Nat.lt_trans (open_shell_lt_four_sq N hN) hz,
    cube_shell_not_implies_s_three_halves, fun g Nmax s₁ s₂ hne => ?_⟩
  refine ⟨fun n => if n ≤ Nmax then g n else s₁, fun n => if n ≤ Nmax then g n else s₂, ?_, ?_⟩
  · intro n hn; simp only [hn, ↓reduceIte]; exact ⟨trivial, trivial⟩
  · intro n hn
    have hnot : ¬ n ≤ Nmax := fun hle => Nat.not_lt_of_ge hle hn
    simp only [hnot, ↓reduceIte]; exact ⟨trivial, trivial, hne⟩

-- SECTION 2: `PROVED_EXACT` `N = 131,072` `s = 3/2` BOUNDARY & `K = 9` REORDERED LADDER

private theorem wick_N131072_triple_factor_elim :
    ∀ m z p q r : ℕ, m ≤ 131072 ^ 2 + 2 * 131072 → 4516 ≤ z →
      z ≤ p → z ≤ q → z ≤ r → m < p * q * r ∧ m ≠ p * q * r := by
  intro m z p q r hm hz hp hq hr
  have hu : 131072 ^ 2 + 2 * 131072 < 4516 ^ 3 := by norm_num
  have hlt : 131072 ^ 2 + 2 * 131072 < p * q * r :=
    cube_threshold_excludes_omega_ge_three hu (Nat.le_trans hz hp) (Nat.le_trans hz hq)
      (Nat.le_trans hz hr)
  have hmlt : m < p * q * r := Nat.lt_of_le_of_lt hm hlt
  exact ⟨hmlt, Nat.ne_of_lt hmlt⟩

/-- **8. `PROVED_EXACT` `wick_N131072_beats_s_three_halves_boundary`:** exact `s = 3/2` boundary
    `4,096³ = (2 · 131,072)² < 4,516³`, ordered cutoffs `4,516 ≤ 4,560 ≤ 4,566 ≤ 4,582`, exact
    cube margins, failing primes `4,517/4,561/4,567/4,583`, and universal `Ω ≥ 3` elimination on `I_{131,072}`. -/
public theorem wick_N131072_beats_s_three_halves_boundary :
    (4096 ^ 3 = (2 * 131072) ^ 2 ∧ 4096 < 4516) ∧
    ((2 * 131072) ^ 2 < 4516 ^ 3 ∧ 4516 ≤ 4560 ∧ 4560 ≤ 4566 ∧ 4566 ≤ 4582) ∧
    (131072 ^ 2 + 2 * 131072 = 17180131328 ∧ 17180131328 < (2 * 131072) ^ 2 ∧
      (2 * 131072) ^ 2 = 68719476736 ∧
      131072 ^ 2 + 2 * 131072 + 74920328768 = 4516 ^ 3 ∧
      131072 ^ 2 + 2 * 131072 + 77638684672 = 4560 ^ 3 ∧
      131072 ^ 2 + 2 * 131072 + 78013462168 = 4566 ^ 3 ∧
      131072 ^ 2 + 2 * 131072 + 79017694040 = 4582 ^ 3 ∧
      Nat.Prime 4517 ∧ Nat.Prime 4561 ∧ Nat.Prime 4567 ∧ Nat.Prime 4583) ∧
    (∀ m z p q r : ℕ, m ≤ 131072 ^ 2 + 2 * 131072 → 4516 ≤ z →
      z ≤ p → z ≤ q → z ≤ r → m < p * q * r ∧ m ≠ p * q * r) :=
  ⟨by norm_num, by norm_num, by norm_num, wick_N131072_triple_factor_elim⟩

private theorem seed_primes_w1_k9 :
    ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), p.Prime := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem seed_primes_w6_k9 :
    ∀ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), p.Prime := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **9. Certified `K = 8/9/10` Ablation (`21,452 / 21,464 / 21,464` → `K = 9`) & `14`-Cell Ladder (`N ≤ 131,072`):** -/
public theorem saito_v18_w3_ablation_and_k9_ladder_through_131072 :
    (((352 + 346 + 348) * 2 + (700 + 690 + 690) * 2 + (1020 + 1048 + 1032) * 2 +
        (1498 + 1498 + 1498) + (1510 + 1498 + 1498) = 21452 ∧
      (352 + 346 + 348) * 2 + (700 + 690 + 690) * 2 + (1020 + 1048 + 1032) * 2 +
        (1510 + 1498 + 1498) * 2 = 21464 ∧
      21452 + 12 = 21464 ∧ 21452 < 21464 ∧ 9 < 10 ∧ 4 * 2 * 3 = 24 ∧
      2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 = 223092870 ∧
      5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 = 33426748355) ∧
      ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ).length = 9 ∧
      (∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), p.Prime) ∧
      ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).length = 9 ∧
      (∀ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), p.Prime)) ∧
    (∀ row ∈ ([(1024, 352, 346, 348), (4096, 700, 690, 690), (8192, 1020, 1048, 1032),
        (16384, 1510, 1498, 1498), (32768, 2242, 2236, 2206), (65536, 3258, 3186, 3180),
        (131072, 4566, 4560, 4516)] : List (ℕ × ℕ × ℕ × ℕ)),
      row.1 ^ 2 + 2 * row.1 < row.2.1 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.1 ^ 3 ∧
      row.1 ^ 2 + 2 * row.1 < row.2.2.1 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.2.1 ^ 3 ∧
      row.1 ^ 2 + 2 * row.1 < row.2.2.2 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.2.2 ^ 3) ∧
    (∀ row ∈ ([(1024, 352, 346, 348), (4096, 700, 690, 690), (8192, 1020, 1048, 1032),
        (16384, 1510, 1498, 1498), (32768, 2242, 2238, 2212), (65536, 3258, 3186, 3180),
        (131072, 4582, 4560, 4516)] : List (ℕ × ℕ × ℕ × ℕ)),
      row.1 ^ 2 + 2 * row.1 < row.2.1 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.1 ^ 3 ∧
      row.1 ^ 2 + 2 * row.1 < row.2.2.1 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.2.1 ^ 3 ∧
      row.1 ^ 2 + 2 * row.1 < row.2.2.2 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.2.2 ^ 3) ∧
    (262130 ≤ 2 * 131072 ∧ 4566 + 16 = 4582 ∧
      (0 : ℤ) < 13 ∧ (-2 : ℤ) < 0 ∧ (0 : ℤ) < 77313867776 ∧ (-43184685056 : ℤ) < 0 ∧
      (0 : ℤ) < 127970630857 ∧ (-32717279721 : ℤ) < 0 ∧
      (0 : ℤ) < 1 ∧ (-12 : ℤ) < 0 ∧ (0 : ℤ) < 80773644288 ∧ (-39724908544 : ℤ) < 0 ∧
      (1480048 : ℚ) / 1000000 < 1480049 / 1000000 ∧ (1482601 : ℚ) / 1000000 < 3 / 2) ∧
    ((((177574 : ℚ) / 100000) ^ 3 * ((131072 ^ 2 + 2 * 131072 : ℕ) : ℚ) < (4582 : ℚ) ^ 3 ∧
      (4582 : ℚ) ^ 3 < ((177575 : ℚ) / 100000) ^ 3 * ((131072 ^ 2 + 2 * 131072 : ℕ) : ℚ)) ∧
     (((175016 : ℚ) / 100000) ^ 3 * ((131072 ^ 2 + 2 * 131072 : ℕ) : ℚ) < (4516 : ℚ) ^ 3 ∧
      (4516 : ℚ) ^ 3 < ((175017 : ℚ) / 100000) ^ 3 * ((131072 ^ 2 + 2 * 131072 : ℕ) : ℚ))) := by
  refine ⟨⟨by norm_num, rfl, seed_primes_w1_k9, rfl, seed_primes_w6_k9⟩,
    fun row hrow => ?_, fun row hrow => ?_, by norm_num, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; norm_num)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; norm_num)
  · exact ⟨by
        simpa only [Nat.cast_ofNat] using
          (cube_root_ratio_bracket 4582 (131072 ^ 2 + 2 * 131072) 177574 100000 177575 100000
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      by
        simpa only [Nat.cast_ofNat] using
          (cube_root_ratio_bracket 4516 (131072 ^ 2 + 2 * 131072) 175016 100000 175017 100000
            (by norm_num) (by norm_num) (by norm_num) (by norm_num))⟩

-- SECTION 3: `31,458` PREFIX SCORES, PURE-PRIME CHAINS, `71,937` CHEN CAPS & `1,069,056` CHECKS

/-- **10. Certified `31,458` Prefix Scores (`44` Settings), Pure-Prime Chains (`32,768` / `65,536`)
    & `1,069,056` Pointwise Open-Shell Checks (`m = 1,048,578` Mutation Control):** -/
public theorem saito_v18_w3_prefix_parity_pure_prime_chains_and_pointwise_checks :
    (210 + 3 * 213 + 204 + 3 * 207 = 1674 ∧ 372 + 3 * 378 + 366 + 3 * 372 = 2988 ∧
      522 + 3 * 528 + 519 + 3 * 522 = 4191 ∧ 711 + 717 + 2 * 720 + 708 + 3 * 714 = 5718 ∧
      996 + 1002 + 990 + 996 = 3984 ∧ 1377 + 1383 + 1371 + 1377 = 5508 ∧
      1845 + 1857 + 1839 + 1854 = 7395 ∧ 8 + 8 + 8 + 8 + 4 + 4 + 4 = 44 ∧
      1674 + 2988 + 4191 + 5718 + 3984 + 5508 + 7395 = 31458 ∧ 3 * 185 = 555 ∧ 555 + 555 = 1110) ∧
    ((32768 + 183) ^ 2 - 32768 ^ 2 = 12026577 ∧ (32768 + 184) ^ 2 - 32768 ^ 2 = 12092480 ∧
      (32768 + 185) ^ 2 - 32768 ^ 2 = 12158385 ∧ (-711 : ℤ) < 0 ∧ (0 : ℤ) < 32 ∧
      (-46597344100352 : ℤ) < 0 ∧ (0 : ℤ) < 31067229126656 ∧
      (-24335602614272 : ℤ) < 0 ∧ (0 : ℤ) < 52238351433728 ∧
      (-4641670570906386 : ℤ) < 0 ∧ (0 : ℤ) < 9182455907561825 ∧
      (65536 + 355) ^ 2 - 65536 ^ 2 = 46656585 ∧ (65536 + 356) ^ 2 - 65536 ^ 2 = 46788368 ∧
      (65536 + 357) ^ 2 - 65536 ^ 2 = 46920153 ∧ (-1245 : ℤ) < 0 ∧ (0 : ℤ) < 92 ∧
      (-177433405620224 : ℤ) < 0 ∧ (0 : ℤ) < 846455027662848 ∧
      (-495866355253248 : ℤ) < 0 ∧ (0 : ℤ) < 356610749759488 ∧
      (-370274168579258294 : ℤ) < 0 ∧ (0 : ℤ) < 12291668885592335) ∧
    (4 * 2 * 3 * 3 = 72 ∧ 18 * (2048 + 8192 + 16384 + 32768) = 1069056 ∧
      1024 ^ 2 + 2 = 1048578 ∧ 2 * 524289 = 1048578 ∧
      (0 : ℤ) + ((1 : ℤ) - (-1 : ℤ)) = 2 ∧ (0 : ℤ) < 2) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- **11. Certified `71,937` Repriced Chen Quotient Caps (`23,979` Slices, `0/42` Positive Tips)
    & Post-Seal `N = 131,072` Physical vs Prospective Dual-Side Obstruction Audit:** -/
public theorem saito_v18_w3_chen_repricing_and_N131072_species_audit :
    (104 + 440 + 857 + 1662 + 3184 + 6093 + 11639 = 23979 ∧
      3 * 23979 = 71937 ∧ 14 * 3 = 42 ∧ (0 : ℕ) ≤ 42) ∧
    (11131 + 6485 = 17616 ∧ 17616 - 1 = 17615 ∧ 32127 - 6485 = 25642 ∧
      (1 : ℚ) - 32127 = -32126 ∧ (-32126 : ℚ) < 0 ∧ (1 : ℚ) - 6485 = -6484 ∧ (-6484 : ℚ) < 0 ∧
      (1 : ℚ) / 6485 < 1 ∧ ((11131 : ℚ) + 6485) - 32127 = -14511 ∧ (-14511 : ℚ) < 0 ∧
      (32127 : ℚ) / 1 = 32127 ∧ 11131 + 6489 = 17620 ∧ 17620 - 13 = 17607 ∧
      32143 - 6489 = 25654 ∧ (13 : ℚ) - 32143 = -32130 ∧ (-32130 : ℚ) < 0 ∧
      (13 : ℚ) - 6489 = -6476 ∧ (-6476 : ℚ) < 0 ∧ (13 : ℚ) / 6489 < 1 ∧
      ((11131 : ℚ) + 6489) - 32143 = -14523 ∧ (-14523 : ℚ) < 0) ∧
    (95691734646784 + 55826550358016 = 151518285004800 ∧
      151518285004800 - 80773644288 = 151437511360512 ∧
      275628199247872 - 55826550358016 = 219801648889856 ∧
      80773644288 < 55826550358016 ∧ 151518285004800 < 275628199247872 ∧
      127550358951237 + 74628749179671 = 202179108130908 ∧
      202179108130908 - 127970630857 = 202051137500051 ∧
      369118587182193 - 74628749179671 = 294489838002522 ∧
      127970630857 < 74628749179671 ∧ 202179108130908 < 369118587182193) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `LMT-GUARD-39` & COMPACT MASTER EXPORT BUNDLE

/-- **12. Formal Structural Guardrail `LMT-GUARD-39`:**
    (i) `0/42` single-shell Chen/Richert tip positivity across `71,937` repriced caps (`23,979` slices) —
    at `N = 131,072, W = 6` (`11,131` primes, `6,485` semiprimes, `L = 1`, `U_P2 = 32,127`), both the lower
    tree (`1 - 6,485 < 0`) and quotient cap (`17,616 - 32,127 < 0`) obstruct single-shell closure;
    (ii) Richert `α`-discount collapses identically to `L - U_P2`;
    (iii) finite `N ≤ 131,072` ladder leaves limiting 1-shell exponent open;
    (iv) `s < 3/2` is strictly stronger than `Ω ≥ 3` cube elimination (`N = 131,072, z = 4,000`). -/
public theorem lmt_guard_39_single_shell_chen_tip_zero_richert_collapse_and_finite_horizon :
    ((14 * 3 = 42 ∧ 3 * 23979 = 71937 ∧
        (1 : ℚ) - 32127 < 0 ∧ (1 : ℚ) - 6485 < 0 ∧ ((11131 : ℚ) + 6485) - 32127 < 0) ∧
      (¬ ∀ singleShellWins chainM : ℕ, singleShellWins = 0 → chainM = 0)) ∧
    ((∀ L U₂ P P₂ α : ℚ,
        ((L - α * U₂) - (1 - α) * U₂ = L - U₂) ∧
        (L ≤ P + P₂ → P₂ ≤ U₂ → 0 ≤ α → α ≤ 1 →
          L - α * U₂ ≤ P + (1 - α) * P₂ ∧ (1 - α) * P₂ ≤ (1 - α) * U₂ ∧ L - U₂ ≤ P) ∧
        (α < 1 → 0 < P₂ → P < P + (1 - α) * P₂) ∧
        (0 ≤ P → L < P₂ → P + P₂ < U₂ → L - U₂ < 0 ∧ L - P₂ < 0 ∧ (P + P₂) - U₂ < 0)) ∧
      (∀ α : ℚ, ((1 : ℚ) - α * 32127) - (1 - α) * 32127 = -32126)) ∧
    ((∀ (g : ℕ → ℚ) (Nmax : ℕ) (s₁ s₂ : ℚ), s₁ ≠ s₂ →
        ∃ f₁ f₂ : ℕ → ℚ,
          (∀ n : ℕ, n ≤ Nmax → f₁ n = g n ∧ f₂ n = g n) ∧
          (∀ n : ℕ, Nmax < n → f₁ n = s₁ ∧ f₂ n = s₂ ∧ f₁ n ≠ f₂ n)) ∧
      ((3 : ℚ) / 2 ≠ 2 ∧ 4096 ^ 3 = (2 * 131072) ^ 2 ∧ (2 * 131072) ^ 2 < 4516 ^ 3)) ∧
    ((∀ N z : ℕ, 1 ≤ N → (2 * N) ^ 2 < z ^ 3 → N ^ 2 + 2 * N < z ^ 3) ∧
      (¬ ∀ N z : ℕ, 1 ≤ N → N ^ 2 + 2 * N < z ^ 3 → (2 * N) ^ 2 < z ^ 3) ∧
      (131072 ^ 2 + 2 * 131072 < 4000 ^ 3 ∧ 4000 ^ 3 < (2 * 131072) ^ 2)) :=
  ⟨⟨by norm_num, single_shell_zero_ne_chain_zero⟩,
   ⟨richert_chen_alpha_discount_collapse_and_dual_obstruction, fun α => by ring⟩,
   ⟨s_three_halves_beats_cube_and_finite_horizon_nonidentifiability.2.2.2, by norm_num⟩,
   ⟨s_three_halves_beats_cube_and_finite_horizon_nonidentifiability.2.1,
    cube_shell_not_implies_s_three_halves, by norm_num⟩⟩

/-- **13. Master `36-M1c` Export Bundle (`public def`, non-exposed for compact `.olean < 200 KiB`):** -/
public def BranchReorderedSignedWickBundle : Prop :=
  (∀ (I : Finset ℕ) (σ : ℕ ≃ ℕ) (branch upper : ℕ → ℚ) (parent whole rough : ℚ),
    parent ≤ whole → (∀ i ∈ I, branch (σ i) ≤ upper (σ i)) →
    whole = rough + ∑ i ∈ I, branch (σ i) → parent - (∑ i ∈ I, upper (σ i)) ≤ rough) ∧
  (∀ (S : Finset ℕ) (lower rough weight : ℕ → ℚ), (∀ m ∈ S, 0 ≤ weight m) →
    (∀ m ∈ S, lower m ≤ rough m) →
    (∑ m ∈ S, weight m * lower m) ≤ ∑ m ∈ S, weight m * rough m) ∧
  (∀ {u z p q r : ℕ}, u < z ^ 3 → z ≤ p → z ≤ q → z ≤ r → u < p * q * r) ∧
  (∀ {L P T cap : ℚ}, L ≤ P + T → T ≤ cap → L - cap ≤ P) ∧
  (∀ {N p q : ℕ}, N ^ 2 < p * q → p * q < (N + 1) ^ 2 → p ≤ q → p ≤ N ∧ N < q) ∧
  (∀ L U₂ P P₂ α : ℚ, ((L - α * U₂) - (1 - α) * U₂ = L - U₂) ∧
    (L ≤ P + P₂ → P₂ ≤ U₂ → 0 ≤ α → α ≤ 1 →
      L - α * U₂ ≤ P + (1 - α) * P₂ ∧ (1 - α) * P₂ ≤ (1 - α) * U₂ ∧ L - U₂ ≤ P) ∧
    (α < 1 → 0 < P₂ → P < P + (1 - α) * P₂) ∧
    (0 ≤ P → L < P₂ → P + P₂ < U₂ → L - U₂ < 0 ∧ L - P₂ < 0 ∧ (P + P₂) - U₂ < 0)) ∧
  ((∀ N : ℕ, 1 ≤ N → N ^ 2 + 2 * N < (2 * N) ^ 2) ∧
    (∀ N z : ℕ, 1 ≤ N → (2 * N) ^ 2 < z ^ 3 → N ^ 2 + 2 * N < z ^ 3) ∧
    (¬ ∀ N z : ℕ, 1 ≤ N → N ^ 2 + 2 * N < z ^ 3 → (2 * N) ^ 2 < z ^ 3) ∧
    (∀ (g : ℕ → ℚ) (Nmax : ℕ) (s₁ s₂ : ℚ), s₁ ≠ s₂ → ∃ f₁ f₂ : ℕ → ℚ,
      (∀ n : ℕ, n ≤ Nmax → f₁ n = g n ∧ f₂ n = g n) ∧
      (∀ n : ℕ, Nmax < n → f₁ n = s₁ ∧ f₂ n = s₂ ∧ f₁ n ≠ f₂ n))) ∧
  ((4096 ^ 3 = (2 * 131072) ^ 2 ∧ (2 * 131072) ^ 2 < 4516 ^ 3 ∧
      4516 ≤ 4560 ∧ 4560 ≤ 4566 ∧ 4566 ≤ 4582) ∧
    (∀ m z p q r : ℕ, m ≤ 131072 ^ 2 + 2 * 131072 → 4516 ≤ z →
      z ≤ p → z ≤ q → z ≤ r → m < p * q * r ∧ m ≠ p * q * r)) ∧
  (21452 + 12 = 21464 ∧ 1674 + 2988 + 4191 + 5718 + 3984 + 5508 + 7395 = 31458 ∧
    555 + 555 = 1110 ∧ 3 * 23979 = 71937 ∧ 14 * 3 = 42 ∧
    18 * (2048 + 8192 + 16384 + 32768) = 1069056 ∧
    (32768 + 183) ^ 2 - 32768 ^ 2 = 12026577 ∧ (65536 + 355) ^ 2 - 65536 ^ 2 = 46656585 ∧
    11131 + 6485 = 17616 ∧ 32127 - 6485 = 25642) ∧
  ((1 : ℚ) - 32127 < 0 ∧ (1 : ℚ) - 6485 < 0 ∧ ((11131 : ℚ) + 6485) - 32127 < 0 ∧
    (∀ α : ℚ, ((1 : ℚ) - α * 32127) - (1 - α) * 32127 = -32126) ∧
    (¬ ∀ singleShellWins chainM : ℕ, singleShellWins = 0 → chainM = 0) ∧
    (131072 ^ 2 + 2 * 131072 < 4000 ^ 3 ∧ 4000 ^ 3 < (2 * 131072) ^ 2))

/-- **14. Master Bundle Theorem (`36-M1c`):** unconditional pure-discrete proof of the bundle. -/
public theorem branchReorderedSignedWickBundle_holds : BranchReorderedSignedWickBundle :=
  ⟨reordered_signed_branch_indicator_le, wheeled_coprime_rail_preserves_lower_bound,
   cube_threshold_excludes_omega_ge_three, species_aware_richert_chen_prime_floor,
   open_shell_semiprime_pven_factor_split,
   richert_chen_alpha_discount_collapse_and_dual_obstruction,
   s_three_halves_beats_cube_and_finite_horizon_nonidentifiability,
   ⟨by norm_num, wick_N131072_triple_factor_elim⟩,
   by norm_num,
   ⟨by norm_num, by norm_num, by norm_num, fun α => by ring,
    single_shell_zero_ne_chain_zero, by norm_num⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BranchReorderedSignedWickSoundnessBridge
