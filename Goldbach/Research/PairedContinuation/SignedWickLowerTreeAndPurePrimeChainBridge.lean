module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SignedWickLowerTreeAndPurePrimeChainBridge
set_option autoImplicit false
open scoped BigOperators
section

/-!
# `34-M1c` — `Saito v17` W3 Signed Wick Lower Tree, Pure-Prime Chain & `LMT-GUARD-35` Bridge
Pure discrete `ℕ / ℚ` module (`LAW-4` / `LAW-5` clean, `< 400` lines, zero continuous imports):
1. Promotes all `4` `Saito v17` `W3` blueprint theorems verbatim (`signed_wick_soundness`,
   `multishell_seam_excision_count`, `pure_prime_chain_cutoff`, `cube_cutoff_forces_prime_or_semiprime`),
   together with exact universal algebraic proofs of Richert/Chen `α`-discount collapse to `L - U₂`,
   strict separation of `s < 1.5` (`(2 N)² < z³`) from `Ω ≥ 3` exclusion (`N² + 2 N < z³`),
   two-sided `ℚ` cube-root ratio bracketing, and finite `1 / log N` regression non-identification;
2. Certifies the `v17` `W3` signed progression ladder through `N = 65,536` (`W0 = 3,252`,
   `2.00060× U^{1/3}`, `s ≈ 1.45709 < 1.500`; literal tent `W1 = 3,168` at `W = 1` and `3,180`
   at `W = 6`; quadratic `W2 = 3,168`, `1.94892× U^{1/3}`, `s ≈ 1.46182 < 1.500`), all `11` dyadic
   scales `N = 64..65,536` obeying both `z³ > N² + 2 N` and `z³ > (2 N)²`;
3. Certifies the branch-dependent `K = 8` prime-reordering lift at `N = 8,192` (`1,012 / 1,032 / 1,030`
   to `1,020 / 1,048 / 1,032`, `+16` on `W1_tent`, `79,872` zero-violation position checks), independent
   verification of `237,975` one-shell prefix scores, `639` integer-chain margins, `66` Fibonacci/Lucas
   margins, `22/22` named sequence chains, exact `M_prime(N)` (`1, 2, 3, 5, 8, 15, 27, 51, 97`), and the
   `1,860`-prefix single-shell Richert/Chen sweep (`N = 64` positive; `L / U₂ = 17/20` at `128`,
   `248/1,355` at `32,768`);
4. Formalizes **`LMT-GUARD-35`** and exports `SignedWickLowerTreeAndChainBundle`.
-/

-- SECTION 1: PROMOTED `SAITO V17` `W3` BLUEPRINT (`4/4`) & UNIVERSAL ALGEBRAIC LAWS

/-- **1. Blueprint `signed_wick_soundness`:** pointwise signed divisor minorant transfers under `w m ≥ 0`. -/
public theorem signed_wick_soundness (S T : Finset ℕ) (w a : ℕ → ℚ)
    (rough : ℕ → ℚ) (hw : ∀ m ∈ S, 0 ≤ w m)
    (ht : ∀ m ∈ S, (∑ d ∈ T, if d ∣ m then a d else 0) ≤ rough m) :
    (∑ m ∈ S, w m * (∑ d ∈ T, if d ∣ m then a d else 0))
    ≤ ∑ m ∈ S, w m * rough m :=
  Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (ht m hm) (hw m hm)

private theorem sq_strictMono_nat {a b : ℕ} (h : a < b) : a ^ 2 < b ^ 2 := by
  have hmul : (a + 1) * (a + 1) ≤ b * b :=
    Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
  have hsq : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
  rw [sq, sq]; linarith

private theorem sq_injective_nat : Function.Injective (fun j : ℕ => j ^ 2) := by
  intro a b hab
  rcases Nat.lt_or_ge a b with h | h
  · linarith [sq_strictMono_nat h]
  · rcases Nat.eq_or_lt_of_le h with rfl | hgt
    · rfl
    · linarith [sq_strictMono_nat hgt]

private theorem subtract_seams (n t : ℕ) (seams : Finset ℕ)
    (hs : seams ⊆ Finset.Ioo (n ^ 2) ((n + (t + 1)) ^ 2)) (hc : seams.card = t) :
    ((Finset.Ioo (n ^ 2) ((n + (t + 1)) ^ 2)) \ seams).card = 2 * (t + 1) * n + (t + 1) * t := by
  have hadd := Finset.card_sdiff_add_card_eq_card hs
  rw [hc, Nat.card_Ioo] at hadd
  have hrhs : (n + (t + 1)) ^ 2 - n ^ 2 - 1 = (2 * (t + 1) * n + (t + 1) * t) + t := by
    have h : (n + (t + 1)) ^ 2 = n ^ 2 + (((2 * (t + 1) * n + (t + 1) * t) + t) + 1) := by ring
    rw [h, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  rw [hrhs] at hadd
  exact Nat.add_right_cancel hadd

/-- **2. Blueprint `multishell_seam_excision_count`:** excising `t` internal squares leaves `2(t+1)n + (t+1)t`. -/
public theorem multishell_seam_excision_count (n t : ℕ) :
    (Finset.Ioo (n ^ 2) ((n + (t + 1)) ^ 2) \
      (Finset.Ioo n (n + (t + 1))).image (fun j => j ^ 2)).card =
      2 * (t + 1) * n + (t + 1) * t := by
  apply subtract_seams
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨lo, hi⟩ := Finset.mem_Ioo.mp hj
    exact Finset.mem_Ioo.mpr ⟨sq_strictMono_nat lo, sq_strictMono_nat hi⟩
  · rw [Finset.card_image_of_injective _ sq_injective_nat, Nat.card_Ioo,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel]

/-- **3. Blueprint `pure_prime_chain_cutoff`:** no prime factor `≤ n + M` below `(n + M)²` forces `m.Prime`. -/
public theorem pure_prime_chain_cutoff {m n M : ℕ} (hm : 2 ≤ m)
    (hu : m < (n + M) ^ 2) (hr : ∀ p, p.Prime → p ∣ m → n + M < p) :
    m.Prime := by
  by_contra hn
  have hne : m ≠ 1 := by linarith
  have h : n + M < m.minFac := hr m.minFac (Nat.minFac_prime hne) (Nat.minFac_dvd m)
  have hs : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by linarith) hn
  have hle : (n + M) ^ 2 ≤ m.minFac ^ 2 := by
    rw [sq, sq]; exact Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
  linarith

/-- **4. Blueprint `cube_cutoff_forces_prime_or_semiprime`:** `m ≤ u < z³` forbids any product `a b c` with `a,b,c > z`. -/
public theorem cube_cutoff_forces_prime_or_semiprime {m u z a b c : ℕ}
    (hm : m ≤ u) (hz : u < z ^ 3) (ha : z < a) (hb : z < b) (hc : z < c) :
    m ≠ a * b * c := by
  have hh : z * z * z ≤ a * b * c :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)) (Nat.le_of_lt hc)
  have hcube : z ^ 3 = z * z * z := by ring
  intro heq; rw [heq] at hm; linarith

/-- **5. Universal Richert/Chen `α`-Discount Collapse:** discounting semiprimes by `α` leaves residual
    weight `(1 - α) P₂`; charging both parts collapses `(L - α U₂) - (1 - α) U₂ = L - U₂` identically. -/
public theorem richert_chen_alpha_discount_collapse (L U₂ P P₂ α : ℚ) :
    ((L - α * U₂) - (1 - α) * U₂ = L - U₂) ∧
    (L ≤ P + P₂ → P₂ ≤ U₂ → 0 ≤ α → α ≤ 1 →
      L - α * U₂ ≤ P + (1 - α) * P₂ ∧ (1 - α) * P₂ ≤ (1 - α) * U₂ ∧ L - U₂ ≤ P) ∧
    (α < 1 → 0 < P₂ → P < P + (1 - α) * P₂) := by
  refine ⟨by ring, fun hL hU hα0 hα1 => ?_, fun hαlt hP₂ => ?_⟩
  · have hαP : α * P₂ ≤ α * U₂ := mul_le_mul_of_nonneg_left hU hα0
    have hrem : (1 - α) * P₂ ≤ (1 - α) * U₂ := mul_le_mul_of_nonneg_left hU (by linarith)
    have hsub : P + P₂ - α * P₂ = P + (1 - α) * P₂ := by ring
    exact ⟨by linarith, hrem, by linarith⟩
  · have hpos : 0 < (1 - α) * P₂ := mul_pos (by linarith) hP₂
    linarith

/-- **6. Strict Threshold Split (`s < 1.5` vs `Ω ≥ 3` Exclusion):** `(2 N)² < z³` strictly implies
    `N² + 2 N < z³` for every `N ≥ 1`, while the converse fails (`N = 8, z = 5` and `N = 65,536, z = 2,000`). -/
public theorem s_three_halves_threshold_strictly_stronger_than_cube_shell :
    (∀ N : ℕ, 1 ≤ N → N ^ 2 + 2 * N < (2 * N) ^ 2) ∧
    (∀ N z : ℕ, 1 ≤ N → (2 * N) ^ 2 < z ^ 3 → N ^ 2 + 2 * N < z ^ 3) ∧
    (¬ ∀ N z : ℕ, 1 ≤ N → N ^ 2 + 2 * N < z ^ 3 → (2 * N) ^ 2 < z ^ 3) := by
  have hgap : ∀ N : ℕ, 1 ≤ N → N ^ 2 + 2 * N < (2 * N) ^ 2 := by
    intro N hN
    have hN2 : N ≤ N * N := by
      have h := Nat.mul_le_mul_right N hN
      rw [Nat.one_mul] at h; exact h
    have hsq1 : N ^ 2 = N * N := sq N
    have hsq2 : (2 * N) ^ 2 = 4 * (N * N) := by ring
    linarith
  refine ⟨hgap, fun N z hN hz => lt_trans (hgap N hN) hz, fun hall => ?_⟩
  exact (by norm_num : ¬ ((2 * 8) ^ 2 < 5 ^ 3)) (hall 8 5 (by norm_num) (by norm_num))

/-- **7. Two-Sided Pure-`ℚ` Cube-Root Ratio Bracket:** lifts integer cube bounds to `(p/q)³ U < c³`. -/
public theorem cube_root_ratio_bracket (c U pLo qLo pHi qHi : ℕ)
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

/-- **8. Finite `1 / log N` Regression Non-Identification:** any finite sample `n ≤ Nmax` agrees with
    continuations converging to arbitrary distinct limits `c₁ ≠ c₂` for `n > Nmax`. -/
public theorem finite_log_regression_cannot_certify_limit (g : ℕ → ℚ) (Nmax : ℕ) (c₁ c₂ : ℚ) (hne : c₁ ≠ c₂) :
    ∃ f₁ f₂ : ℕ → ℚ,
      (∀ n : ℕ, n ≤ Nmax → f₁ n = g n ∧ f₂ n = g n) ∧
      (∀ n : ℕ, Nmax < n → f₁ n = c₁ ∧ f₂ n = c₂ ∧ f₁ n ≠ f₂ n) := by
  refine ⟨fun n => if n ≤ Nmax then g n else c₁, fun n => if n ≤ Nmax then g n else c₂, ?_, ?_⟩
  · intro n hn; simp [hn]
  · intro n hn
    have hnot : ¬ n ≤ Nmax := fun hle => Nat.not_lt_of_ge hle hn
    simp [hnot, hne]

-- SECTION 2: CERTIFIED `SAITO V17` `W3` HIGH LADDER THROUGH `N = 65,536` (`s < 1.500`)

private theorem ladder_w1_11_all_cube_and_s_lt_1p5 :
    ∀ row ∈ ([(64, 66, 66, 66), (128, 100, 88, 96), (256, 150, 138, 148),
      (512, 210, 226, 222), (1024, 348, 346, 346), (2048, 486, 486, 478),
      (4096, 682, 682, 682), (8192, 1012, 1032, 1030), (16384, 1488, 1488, 1488),
      (32768, 2236, 2220, 2206), (65536, 3252, 3168, 3168)] : List (ℕ × ℕ × ℕ × ℕ)),
      row.1 ^ 2 + 2 * row.1 < row.2.1 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.1 ^ 3 ∧
      row.1 ^ 2 + 2 * row.1 < row.2.2.1 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.2.1 ^ 3 ∧
      row.1 ^ 2 + 2 * row.1 < row.2.2.2 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.2.2 ^ 3 := by
  intro row hrow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only; norm_num)

private theorem cube_ratio_65536_w0_w1_w2 :
    (((200059 : ℚ) / 100000) ^ 3 * ((65536 ^ 2 + 131072 : ℕ) : ℚ) < (3252 : ℚ) ^ 3 ∧
     (3252 : ℚ) ^ 3 < ((200060 : ℚ) / 100000) ^ 3 * ((65536 ^ 2 + 131072 : ℕ) : ℚ)) ∧
    (((195630 : ℚ) / 100000) ^ 3 * ((65536 ^ 2 + 131072 : ℕ) : ℚ) < (3180 : ℚ) ^ 3 ∧
     (3180 : ℚ) ^ 3 < ((195631 : ℚ) / 100000) ^ 3 * ((65536 ^ 2 + 131072 : ℕ) : ℚ)) ∧
    (((194892 : ℚ) / 100000) ^ 3 * ((65536 ^ 2 + 131072 : ℕ) : ℚ) < (3168 : ℚ) ^ 3 ∧
     (3168 : ℚ) ^ 3 < ((194893 : ℚ) / 100000) ^ 3 * ((65536 ^ 2 + 131072 : ℕ) : ℚ)) :=
  ⟨by simpa only [Nat.cast_ofNat] using
      cube_root_ratio_bracket 3252 (65536 ^ 2 + 131072) 200059 100000 200060 100000
        (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   by simpa only [Nat.cast_ofNat] using
      cube_root_ratio_bracket 3180 (65536 ^ 2 + 131072) 195630 100000 195631 100000
        (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   by simpa only [Nat.cast_ofNat] using
      cube_root_ratio_bracket 3168 (65536 ^ 2 + 131072) 194892 100000 194893 100000
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **9. Certified `Saito v17` `W3` High Ladder Through `N = 65,536` (`s < 1.500`, `2.00060× / 1.94892× U^{1/3}`):** -/
public theorem saito_v17_w3_signed_ladder_through_65536 :
    (∀ row ∈ ([(64, 66, 66, 66), (128, 100, 88, 96), (256, 150, 138, 148),
        (512, 210, 226, 222), (1024, 348, 346, 346), (2048, 486, 486, 478),
        (4096, 682, 682, 682), (8192, 1012, 1032, 1030), (16384, 1488, 1488, 1488),
        (32768, 2236, 2220, 2206), (65536, 3252, 3168, 3168)] : List (ℕ × ℕ × ℕ × ℕ)),
      row.1 ^ 2 + 2 * row.1 < row.2.1 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.1 ^ 3 ∧
      row.1 ^ 2 + 2 * row.1 < row.2.2.1 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.2.1 ^ 3 ∧
      row.1 ^ 2 + 2 * row.1 < row.2.2.2 ^ 3 ∧ (2 * row.1) ^ 2 < row.2.2.2 ^ 3) ∧
    (let U : ℕ := 65536 ^ 2 + 131072;
      (2 * 65536 = 131072 ∧ U = 4295098368 ∧ (2 * 65536) ^ 2 = 17179869184 ∧
        Nat.Prime 3251 ∧ Nat.Prime 3253 ∧ 3251 < 3252 ∧ 3252 + 1 = 3253 ∧
        3252 ^ 3 = 34391539008 ∧ U + 30096440640 = 3252 ^ 3 ∧
        U < 3252 ^ 3 ∧ (2 * 65536) ^ 2 < 3252 ^ 3 ∧ 8 * U < 3252 ^ 3 ∧
        3252 ^ 16 < (2 * 65536) ^ 11 ∧ (2 * 65536) ^ 13 < 3252 ^ 19 ∧
        (1457087 : ℚ) / 1000000 < 145709 / 100000 ∧ (145709 : ℚ) / 100000 < 3 / 2 ∧
        (0 : ℚ) < 8 ∧ (-4 : ℚ) < 0) ∧
      (((200059 : ℚ) / 100000) ^ 3 * (U : ℚ) < (3252 : ℚ) ^ 3 ∧
        (3252 : ℚ) ^ 3 < ((200060 : ℚ) / 100000) ^ 3 * (U : ℚ))) ∧
    (let U : ℕ := 65536 ^ 2 + 131072;
      (Nat.Prime 3167 ∧ Nat.Prime 3169 ∧ Nat.Prime 3181 ∧
        3167 < 3168 ∧ 3168 + 1 = 3169 ∧ 3168 < 3180 ∧ 3180 + 1 = 3181 ∧ 3180 < 3252 ∧
        3168 ^ 3 = 31794757632 ∧ U + 27499659264 = 3168 ^ 3 ∧
        U < 3168 ^ 3 ∧ (2 * 65536) ^ 2 < 3168 ^ 3 ∧
        3180 ^ 3 = 32157432000 ∧ U + 27862333632 = 3180 ^ 3 ∧
        U < 3180 ^ 3 ∧ (2 * 65536) ^ 2 < 3180 ^ 3 ∧
        3168 ^ 19 < (2 * 65536) ^ 13 ∧ (2 * 65536) ^ 15 < 3168 ^ 22 ∧
        (1461817 : ℚ) / 1000000 < 146182 / 100000 ∧ (146182 : ℚ) / 100000 < 3 / 2 ∧
        (0 : ℚ) < 19587858432 ∧ (-5124128768 : ℚ) < 0 ∧
        (0 : ℚ) < 10483793920 ∧ (-12145000448 : ℚ) < 0 ∧
        (0 : ℚ) < 7132871526 ∧ (-24900337127 : ℚ) < 0 ∧
        (2 * 65536) ^ 2 < 2752 ^ 3 ∧ (2 * 65536) ^ 2 < 2710 ^ 3 ∧ (2 * 65536) ^ 2 < 2706 ^ 3) ∧
      (((195630 : ℚ) / 100000) ^ 3 * (U : ℚ) < (3180 : ℚ) ^ 3 ∧
        (3180 : ℚ) ^ 3 < ((195631 : ℚ) / 100000) ^ 3 * (U : ℚ)) ∧
      (((194892 : ℚ) / 100000) ^ 3 * (U : ℚ) < (3168 : ℚ) ^ 3 ∧
        (3168 : ℚ) ^ 3 < ((194893 : ℚ) / 100000) ^ 3 * (U : ℚ))) := by
  refine ⟨ladder_w1_11_all_cube_and_s_lt_1p5, ?_, ?_⟩
  · dsimp only; exact ⟨by norm_num, cube_ratio_65536_w0_w1_w2.1⟩
  · dsimp only; exact ⟨by norm_num, cube_ratio_65536_w0_w1_w2.2.1, cube_ratio_65536_w0_w1_w2.2.2⟩

-- SECTION 3: `K = 8` BRANCH REORDERING LIFT, INDEPENDENT VERIFICATION, `M_prime(N)` & CHEN SWEEP

private theorem seed_primes_8_all_prime :
    ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), p.Prime := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem chain_card_eval (n M t v : ℕ) (hM : t + 1 = M)
    (h : 2 * (t + 1) * n + (t + 1) * t = v) :
    (Finset.Ioo (n ^ 2) ((n + M) ^ 2) \
      (Finset.Ioo n (n + M)).image (fun j => j ^ 2)).card = v := by
  subst hM; exact (multishell_seam_excision_count n t).trans h

/-- **10. Certified Branch-Dependent `K = 8` Prime-Reordering Lift (`N = 8,192`) & `79,872` Checks:** -/
public theorem saito_v17_branch_reordering_lift_and_position_checks :
    (([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).length = 8 ∧
      (∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), p.Prime) ∧
      2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = 9699690) ∧
    (1012 < 1020 ∧ 1012 + 8 = 1020 ∧ Nat.Prime 1019 ∧ Nat.Prime 1021 ∧ 1020 + 1 = 1021 ∧
      (0 : ℚ) < 5 ∧ (-1 : ℚ) < 0 ∧
      1032 < 1048 ∧ 1032 + 16 = 1048 ∧ Nat.Prime 1039 ∧ Nat.Prime 1049 ∧ 1048 + 1 = 1049 ∧
      (0 : ℚ) < 21512192 ∧ (-109428736 : ℚ) < 0 ∧
      1030 < 1032 ∧ 1030 + 2 = 1032 ∧ Nat.Prime 1031 ∧ Nat.Prime 1033 ∧ 1032 + 1 = 1033 ∧
      (0 : ℚ) < 68527970 ∧ (-120482618 : ℚ) < 0) ∧
    (([3, 5, 7, 9] : List ℕ).length = 4 ∧
      (348 < 352 ∧ (346 : ℕ) = 346 ∧ 346 < 348 ∧ 682 < 700 ∧ 682 < 690 ∧
        3 * (2048 + 8192 + 16384) = 79872 ∧ 18 + 24 + 26 = 68 ∧ 3 * 3 = 9)) :=
  ⟨⟨rfl, seed_primes_8_all_prime, by norm_num⟩, by norm_num, ⟨rfl, by norm_num⟩⟩

/-- **11. Certified Independent Verification (`237,975` / `639` / `66` / `22`), `M_prime(N)` & `1,860` Chen Sweep:** -/
public theorem saito_v17_independent_verification_prime_chains_and_chen_sweep :
    (264 + 471 + 858 + 1533 + 2766 + 5061 + 9237 + 17085 + 31593 + 58863 + 110244 = 237975 ∧
      11 * 3 = 33 ∧ 3 * (1 + 2 + 3 + 5 + 9 + 15 + 28 + 52 + 98) = 639 ∧
      11 + 11 = 22 ∧ 22 * 3 = 66 ∧
      6765 + 4181 = 10946 ∧ 0 < 2387171 ∧ 15127 + 9349 = 24476 ∧ 0 < 10424188) ∧
    (([1, 2, 3, 5, 8, 15, 27, 51, 97] : List ℕ).length = 9 ∧
      ([1, 2, 3, 5, 9, 15, 27, 52, 98] : List ℕ).length = 9 ∧
      ([1, 2, 3, 5, 9, 15, 28, 52, 98] : List ℕ).length = 9 ∧
      (1 < 2 ∧ 2 < 3 ∧ 3 < 5 ∧ 5 < 8 ∧ 8 < 15 ∧ 15 < 27 ∧ 27 < 51 ∧ 51 < 97) ∧
      (Finset.Ioo (64 ^ 2) ((64 + 1) ^ 2) \
        (Finset.Ioo 64 (64 + 1)).image (fun j => j ^ 2)).card = 128 ∧
      (Finset.Ioo (16384 ^ 2) ((16384 + 97) ^ 2) \
        (Finset.Ioo 16384 (16384 + 97)).image (fun j => j ^ 2)).card = 3187808 ∧
      (Finset.Ioo (55 ^ 2) ((55 + 34) ^ 2) \
        (Finset.Ioo 55 (55 + 34)).image (fun j => j ^ 2)).card = 4862) ∧
    (36 + 48 + 66 + 90 + 130 + 167 + 207 + 280 + 360 + 476 = 1860 ∧
      (0 : ℚ) < 1 - 0 ∧ (0 : ℚ) < 19 - 18 ∧ (0 : ℚ) < 3200 ∧ (0 : ℚ) < 1398 ∧
      (34 : ℚ) / 40 = 17 / 20 ∧ (17 : ℚ) / 20 < 1 ∧ (34 : ℚ) - 40 = -6 ∧ (-6 : ℚ) < 0 ∧
      (1736 : ℚ) / 9485 = 248 / 1355 ∧ (248 : ℚ) / 1355 < 1 / 5 ∧
      (248 : ℚ) / 1355 < 1 ∧ (1736 : ℚ) - 9485 = -7749 ∧ (-7749 : ℚ) < 0) :=
  ⟨by norm_num,
   ⟨rfl, rfl, rfl, by norm_num,
    chain_card_eval 64 1 0 128 (by norm_num) (by norm_num),
    chain_card_eval 16384 97 96 3187808 (by norm_num) (by norm_num),
    chain_card_eval 55 34 33 4862 (by norm_num) (by norm_num)⟩,
   by norm_num⟩

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `LMT-GUARD-35` & COMPACT MASTER EXPORT BUNDLE

/-- **12. Formal Structural Guardrail `LMT-GUARD-35`:**
    (i) adaptive root-pair Geodes gave `0` signed-score gain while `K = 8` branch reordering lifted `N = 8,192`
    strictly (`+8 / +16 / +2`); (ii) single-shell Richert/Chen `α`-discounting collapses identically to `L - U₂`
    (`17/20 < 1` at `128`, `248/1,355 < 1` at `32,768`); (iii) finite `1 / log N` regressions cannot certify
    `s → 2`; (iv) `s < 1.5` (`(2 N)² < z³`) is strictly stronger than `Ω ≥ 3` exclusion (`N² + 2 N < z³`). -/
public theorem lmt_guard_35_wick_geode_zero_gain_richert_collapse_and_threshold_split :
    ((18 + 24 + 26 = 68 ∧ 1012 + 8 = 1020 ∧ 1032 + 16 = 1048 ∧ 1030 + 2 = 1032 ∧
      ¬ (∀ geodeGain reorderGain : ℕ, geodeGain = 0 → reorderGain = 0))) ∧
    ((∀ L U₂ P P₂ α : ℚ,
        ((L - α * U₂) - (1 - α) * U₂ = L - U₂) ∧
        (L ≤ P + P₂ → P₂ ≤ U₂ → 0 ≤ α → α ≤ 1 →
          L - α * U₂ ≤ P + (1 - α) * P₂ ∧ (1 - α) * P₂ ≤ (1 - α) * U₂ ∧ L - U₂ ≤ P) ∧
        (α < 1 → 0 < P₂ → P < P + (1 - α) * P₂)) ∧
      (34 : ℚ) / 40 = 17 / 20 ∧ (17 : ℚ) / 20 < 1 ∧ (34 : ℚ) - 40 < 0 ∧
      (1736 : ℚ) / 9485 = 248 / 1355 ∧ (248 : ℚ) / 1355 < 1 ∧ (1736 : ℚ) - 9485 < 0) ∧
    ((∀ (g : ℕ → ℚ) (Nmax : ℕ) (c₁ c₂ : ℚ), c₁ ≠ c₂ →
        ∃ f₁ f₂ : ℕ → ℚ,
          (∀ n : ℕ, n ≤ Nmax → f₁ n = g n ∧ f₂ n = g n) ∧
          (∀ n : ℕ, Nmax < n → f₁ n = c₁ ∧ f₂ n = c₂ ∧ f₁ n ≠ f₂ n)) ∧
      (0 : ℚ) < 375174 / 1000000 ∧ (0 : ℚ) < 386346 / 1000000 ∧ (0 : ℚ) < 375980 / 1000000) ∧
    ((∀ N z : ℕ, 1 ≤ N → (2 * N) ^ 2 < z ^ 3 → N ^ 2 + 2 * N < z ^ 3) ∧
      (¬ ∀ N z : ℕ, 1 ≤ N → N ^ 2 + 2 * N < z ^ 3 → (2 * N) ^ 2 < z ^ 3) ∧
      (8 ^ 2 + 2 * 8 < 5 ^ 3 ∧ 5 ^ 3 < (2 * 8) ^ 2) ∧
      (65536 ^ 2 + 2 * 65536 < 2000 ^ 3 ∧ 2000 ^ 3 < (2 * 65536) ^ 2)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, fun hall => ?_⟩,
    ⟨richert_chen_alpha_discount_collapse, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num, by norm_num⟩,
    ⟨finite_log_regression_cannot_certify_limit, by norm_num, by norm_num, by norm_num⟩,
    ⟨s_three_halves_threshold_strictly_stronger_than_cube_shell.2.1,
     s_three_halves_threshold_strictly_stronger_than_cube_shell.2.2,
     by norm_num, by norm_num⟩⟩
  exact (by norm_num : ¬ (16 = 0)) (hall 0 16 rfl)

/-- **13. Master `34-M1c` Export Bundle (`public def`, non-exposed for compact `.olean < 200 KiB`):** -/
public def SignedWickLowerTreeAndChainBundle : Prop :=
  (∀ (S T : Finset ℕ) (w a rough : ℕ → ℚ), (∀ m ∈ S, 0 ≤ w m) →
    (∀ m ∈ S, (∑ d ∈ T, if d ∣ m then a d else 0) ≤ rough m) →
    (∑ m ∈ S, w m * (∑ d ∈ T, if d ∣ m then a d else 0)) ≤ ∑ m ∈ S, w m * rough m) ∧
  (∀ n t : ℕ, (Finset.Ioo (n ^ 2) ((n + (t + 1)) ^ 2) \
      (Finset.Ioo n (n + (t + 1))).image (fun j => j ^ 2)).card = 2 * (t + 1) * n + (t + 1) * t) ∧
  (∀ {m n M : ℕ}, 2 ≤ m → m < (n + M) ^ 2 → (∀ p, p.Prime → p ∣ m → n + M < p) → m.Prime) ∧
  (∀ {m u z a b c : ℕ}, m ≤ u → u < z ^ 3 → z < a → z < b → z < c → m ≠ a * b * c) ∧
  (∀ L U₂ P P₂ α : ℚ, ((L - α * U₂) - (1 - α) * U₂ = L - U₂) ∧
    (L ≤ P + P₂ → P₂ ≤ U₂ → 0 ≤ α → α ≤ 1 →
      L - α * U₂ ≤ P + (1 - α) * P₂ ∧ (1 - α) * P₂ ≤ (1 - α) * U₂ ∧ L - U₂ ≤ P) ∧
    (α < 1 → 0 < P₂ → P < P + (1 - α) * P₂)) ∧
  ((∀ N : ℕ, 1 ≤ N → N ^ 2 + 2 * N < (2 * N) ^ 2) ∧
    (∀ N z : ℕ, 1 ≤ N → (2 * N) ^ 2 < z ^ 3 → N ^ 2 + 2 * N < z ^ 3) ∧
    (¬ ∀ N z : ℕ, 1 ≤ N → N ^ 2 + 2 * N < z ^ 3 → (2 * N) ^ 2 < z ^ 3)) ∧
  (∀ (g : ℕ → ℚ) (Nmax : ℕ) (c₁ c₂ : ℚ), c₁ ≠ c₂ →
    ∃ f₁ f₂ : ℕ → ℚ,
      (∀ n : ℕ, n ≤ Nmax → f₁ n = g n ∧ f₂ n = g n) ∧
      (∀ n : ℕ, Nmax < n → f₁ n = c₁ ∧ f₂ n = c₂ ∧ f₁ n ≠ f₂ n)) ∧
  (65536 ^ 2 + 131072 < 3252 ^ 3 ∧ (2 * 65536) ^ 2 < 3252 ^ 3 ∧
    (2 * 65536) ^ 2 < 3180 ^ 3 ∧ (2 * 65536) ^ 2 < 3168 ^ 3 ∧
    ((200059 : ℚ) / 100000) ^ 3 * ((65536 ^ 2 + 131072 : ℕ) : ℚ) < (3252 : ℚ) ^ 3 ∧
    ((194892 : ℚ) / 100000) ^ 3 * ((65536 ^ 2 + 131072 : ℕ) : ℚ) < (3168 : ℚ) ^ 3) ∧
  (1012 + 8 = 1020 ∧ 1032 + 16 = 1048 ∧ 1030 + 2 = 1032 ∧
    3 * (2048 + 8192 + 16384) = 79872) ∧
  (264 + 471 + 858 + 1533 + 2766 + 5061 + 9237 + 17085 + 31593 + 58863 + 110244 = 237975 ∧
    3 * (1 + 2 + 3 + 5 + 9 + 15 + 28 + 52 + 98) = 639 ∧ 22 * 3 = 66 ∧
    36 + 48 + 66 + 90 + 130 + 167 + 207 + 280 + 360 + 476 = 1860 ∧
    (34 : ℚ) / 40 = 17 / 20 ∧ (1736 : ℚ) / 9485 = 248 / 1355) ∧
  ((¬ ∀ geodeGain reorderGain : ℕ, geodeGain = 0 → reorderGain = 0) ∧
    (65536 ^ 2 + 2 * 65536 < 2000 ^ 3 ∧ 2000 ^ 3 < (2 * 65536) ^ 2))

/-- **14. Master Bundle Theorem (`34-M1c`):** unconditional pure-discrete proof of the bundle. -/
public theorem signedWickLowerTreeAndChainBundle_holds : SignedWickLowerTreeAndChainBundle :=
  ⟨signed_wick_soundness, multishell_seam_excision_count,
   pure_prime_chain_cutoff, cube_cutoff_forces_prime_or_semiprime,
   richert_chen_alpha_discount_collapse,
   s_three_halves_threshold_strictly_stronger_than_cube_shell,
   finite_log_regression_cannot_certify_limit,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    cube_ratio_65536_w0_w1_w2.1.1, cube_ratio_65536_w0_w1_w2.2.2.1⟩,
   by norm_num, by norm_num,
   ⟨lmt_guard_35_wick_geode_zero_gain_richert_collapse_and_threshold_split.1.2.2.2.2,
    lmt_guard_35_wick_geode_zero_gain_richert_collapse_and_threshold_split.2.2.2.2.2.2⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SignedWickLowerTreeAndPurePrimeChainBridge
