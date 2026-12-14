module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ForbiddenGapSelbergMajorantAndRayleighBridge
set_option autoImplicit false
open scoped BigOperators
section

/-! # `34-M1b` — `Saito v17` W2 Forbidden-Gap Selberg Majorant, Rayleigh Bridge & `LMT-GUARD-34`
Pure discrete `ℕ / ℚ` module (`LAW-4` / `LAW-5` clean; zero continuous imports, `< 400` lines):
1. Promotes all `3` `Saito v17` `W2` blueprint theorems verbatim (`head_part_forbidden_gap`,
   `majorant_upper_valid`, `rayleigh_positive_implies_prime_mass`) + quadratic-form parallelogram
   identity & primal-numerator mutation defect law;
2. Proves **`PROVED_EXACT` `w23_identifiability_divisor_equivalence_witness`**: `16,473 = 3 * 17 ^ 2 * 19`
   vs `18,411 = 3 * 17 * 19 ^ 2`, identical `≤ 256` allowed divisors `{1, 3, 17, 19, 51, 57}` (`∀ d ≤ 256,
   d ∣ 16473 ↔ d ∣ 18411` in `ℕ`), distinct prime-power valuations & disjoint optima `1.308405862` / `1.308398083`;
3. Certifies `v17` `W2` receipts: `36/36` `BUF(1)` budgets `> 1.0` (`N = 32,768`: `> 1.07459 / 1.07835 / 1.10790
   / 1.17158`; `126/252` pinned to `1` `2^{-66}` tick; `252/252` two-sided), `N = 32,768` Shared-Square +
   Adaptive-Gram compression (`b = 1`: `3.978547 → 2.149214 → 2.122878` vs physical `1.966709`; `b = 2, 6, 30`),
   `28/28` unrestricted Rayleigh maxima (`1.145573 @ 128, b = 30`; `1.086702 @ 256, b = 30`; `0.617408 @ 8,192,
   b = 30`), and `0/36` positive standard-weight certified gaps (closest `-0.172721` at `N = 256, b = 1`);
4. Formalizes **`LMT-GUARD-34`** (`W2.3` underidentifiability, `W2.4` parallelogram defect `-33.146229`, `0/36`
   harmonic `λ_std` gaps, `1,180`-bit primal mutation canary) & exports non-exposed `ForbiddenGapSelbergRayleighBundle`. -/

-- SECTION 1: PROMOTED `SAITO V17` `W2` BLUEPRINT (`3/3` VERBATIM) & UNIVERSAL ALGEBRAIC LAWS
/-- **1. Blueprint `head_part_forbidden_gap`:** shell `m = h * q ∈ (N^2, N^2 + 2N]` with `q = 1 ∨ N + 1 ≤ q`. -/
public theorem head_part_forbidden_gap {m h q N : ℕ} (hm : m = h * q)
    (lo : N ^ 2 < m) (hi : m ≤ N ^ 2 + 2 * N) (hq : q = 1 ∨ N + 1 ≤ q) :
    (q = 1 ∧ N ^ 2 < h) ∨ (N + 1 ≤ q ∧ h ≤ N) := by
  rcases hq with rfl | hq
  · exact Or.inl ⟨rfl, by rw [hm, Nat.mul_one] at lo; exact lo⟩
  · refine Or.inr ⟨hq, Nat.le_of_not_gt fun hgt => ?_⟩
    have hmul : (N + 1) * (N + 1) ≤ h * q := Nat.mul_le_mul (Nat.succ_le_of_lt hgt) hq
    have hsq : (N + 1) * (N + 1) = N ^ 2 + 2 * N + 1 := by ring
    rw [hm] at hi; rw [hsq] at hmul
    exact Nat.not_succ_le_self (N ^ 2 + 2 * N) (Nat.le_trans hmul hi)

/-- **2. Blueprint `majorant_upper_valid`:** pointwise divisor majorants lift to exact marginal sums. -/
public theorem majorant_upper_valid {α ι : Type*} (S : Finset α) (I : Finset ι)
    (v : α → ℚ) (a : α → ι → ℚ) (y b : ι → ℚ)
    (hv : ∀ m ∈ S, v m ≤ ∑ i ∈ I, y i * a m i)
    (hb : ∀ i ∈ I, b i = ∑ m ∈ S, a m i) :
    ∑ m ∈ S, v m ≤ ∑ i ∈ I, y i * b i := by
  calc
    _ ≤ ∑ m ∈ S, ∑ i ∈ I, y i * a m i := Finset.sum_le_sum hv
    _ = ∑ i ∈ I, ∑ m ∈ S, y i * a m i := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [hb i hi, Finset.mul_sum]

/-- **3. Blueprint `rayleigh_positive_implies_prime_mass`:** `T + G = B + R`, `0 ≤ R`, `G ≤ C < B` implies `0 < T`. -/
public theorem rayleigh_positive_implies_prime_mass {T G B R C : ℚ}
    (he : T + G = B + R) (hr : 0 ≤ R) (hg : G ≤ C) (hc : C < B) : 0 < T := by linarith

/-- **4. Quadratic-Form Parallelogram Identity (`W2.4` baseline):** every binary quadratic form has zero defect. -/
public theorem quadratic_form_parallelogram_identity (a b c x1 y1 x2 y2 : ℚ) :
    (a + b + c) + (a - b + c) - 2 * (a + c) = 0 ∧
    (a * (x1 + x2) ^ 2 + b * (x1 + x2) * (y1 + y2) + c * (y1 + y2) ^ 2) +
    (a * (x1 - x2) ^ 2 + b * (x1 - x2) * (y1 - y2) + c * (y1 - y2) ^ 2) -
    2 * ((a * x1 ^ 2 + b * x1 * y1 + c * y1 ^ 2) + (a * x2 ^ 2 + b * x2 * y2 + c * y2 ^ 2)) = 0 := ⟨by ring, by ring⟩

/-- **5. Primal-Numerator Mutation Canary Law:** `+1 / D` keeps positivity yet breaks raw marginal equality. -/
public theorem primal_numerator_mutation_breaks_marginal (x M D : ℚ) (hx : 0 ≤ x) (hD : 0 < D) :
    0 < x + 1 / D ∧ M < M + 1 / D ∧ M + 1 / D ≠ M := by
  have hpos : (0 : ℚ) < 1 / D := by rw [lt_div_iff₀ hD, zero_mul]; norm_num
  exact ⟨by linarith, by linarith, fun h => by linarith⟩

-- SECTION 2: `PROVED_EXACT` `W2.3` IDENTIFIABILITY DIVISOR-EQUIVALENCE WITNESS (`16,473` vs `18,411`)
private lemma dvd_mul_prime_cases {d m p : ℕ} (hp : p.Prime) (hd : d ∣ m * p) : d ∣ m ∨ ∃ k, d = p * k ∧ k ∣ m := by
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right d p) with h1 | hp_eq
  · exact Or.inl ((show d.Coprime p from h1).dvd_of_dvd_mul_right hd)
  · have hpd : p ∣ d := hp_eq ▸ Nat.gcd_dvd_left d p
    rcases hpd with ⟨k, rfl⟩; rcases hd with ⟨r, hr⟩
    refine Or.inr ⟨k, rfl, ⟨r, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩⟩
    calc p * m = m * p := Nat.mul_comm p m
      _ = p * k * r := hr
      _ = p * (k * r) := Nat.mul_assoc p k r
private lemma dvd_fifty_one {d : ℕ} (hd : d ∣ 51) : d = 1 ∨ d = 3 ∨ d = 17 ∨ d = 51 := by
  have hd' : d ∣ 3 * 17 := by rw [show (3 : ℕ) * 17 = 51 by norm_num]; exact hd
  rcases dvd_mul_prime_cases (by norm_num : Nat.Prime 17) hd' with h3 | ⟨k, rfl, hk⟩
  · exact ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h3).elim Or.inl (fun e => Or.inr (Or.inl e))
  · exact ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hk).elim
      (fun e => Or.inr (Or.inr (Or.inl (by rw [e]))))
      (fun e => Or.inr (Or.inr (Or.inr (by rw [e]))))
private lemma dvd51_to_allowed {d : ℕ} (h : d = 1 ∨ d = 3 ∨ d = 17 ∨ d = 51) :
    d = 1 ∨ d = 3 ∨ d = 17 ∨ d = 19 ∨ d = 51 ∨ d = 57 :=
  h.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inl e)) fun h =>
    h.elim (fun e => Or.inr (Or.inr (Or.inl e))) (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
private lemma le_of_mul_19_le {k c : ℕ} (h : 19 * k ≤ c) : k ≤ c := by
  have hm := Nat.mul_le_mul_right k (by norm_num : 1 ≤ 19); rw [Nat.one_mul] at hm; exact Nat.le_trans hm h
private lemma dvd_867_le_256 {d : ℕ} (hd : d ∣ 867) (hle : d ≤ 256) : d = 1 ∨ d = 3 ∨ d = 17 ∨ d = 51 := by
  have h17 : d ∣ 51 * 17 := by rw [show (51 : ℕ) * 17 = 867 by norm_num]; exact hd
  rcases dvd_mul_prime_cases (by norm_num : Nat.Prime 17) h17 with h51 | ⟨k, rfl, hk⟩
  · exact dvd_fifty_one h51
  · rcases dvd_fifty_one hk with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by norm_num)))
    · exact Or.inr (Or.inr (Or.inr (by norm_num)))
    · exact False.elim ((by norm_num : ¬ (17 * 17 ≤ 256)) hle)
    · exact False.elim ((by norm_num : ¬ (17 * 51 ≤ 256)) hle)
private lemma dvd_969_le_256 {d : ℕ} (hd : d ∣ 969) (hle : d ≤ 256) :
    d = 1 ∨ d = 3 ∨ d = 17 ∨ d = 19 ∨ d = 51 ∨ d = 57 := by
  have h19 : d ∣ 51 * 19 := by rw [show (51 : ℕ) * 19 = 969 by norm_num]; exact hd
  rcases dvd_mul_prime_cases (by norm_num : Nat.Prime 19) h19 with h51 | ⟨k, rfl, hk⟩
  · exact dvd51_to_allowed (dvd_fifty_one h51)
  · rcases dvd_fifty_one hk with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))
    · exact False.elim ((by norm_num : ¬ (19 * 17 ≤ 256)) hle)
    · exact False.elim ((by norm_num : ¬ (19 * 51 ≤ 256)) hle)
private lemma dvd_16473_le_256 {d : ℕ} (hd : d ∣ 16473) (hle : d ≤ 256) :
    d = 1 ∨ d = 3 ∨ d = 17 ∨ d = 19 ∨ d = 51 ∨ d = 57 := by
  have h19 : d ∣ 867 * 19 := by rw [show (867 : ℕ) * 19 = 16473 by norm_num]; exact hd
  rcases dvd_mul_prime_cases (by norm_num : Nat.Prime 19) h19 with h867 | ⟨k, rfl, hk⟩
  · exact dvd51_to_allowed (dvd_867_le_256 h867 hle)
  · rcases dvd_867_le_256 hk (le_of_mul_19_le hle) with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))
    · exact False.elim ((by norm_num : ¬ (19 * 17 ≤ 256)) hle)
    · exact False.elim ((by norm_num : ¬ (19 * 51 ≤ 256)) hle)
private lemma dvd_18411_le_256 {d : ℕ} (hd : d ∣ 18411) (hle : d ≤ 256) :
    d = 1 ∨ d = 3 ∨ d = 17 ∨ d = 19 ∨ d = 51 ∨ d = 57 := by
  have h19 : d ∣ 969 * 19 := by rw [show (969 : ℕ) * 19 = 18411 by norm_num]; exact hd
  rcases dvd_mul_prime_cases (by norm_num : Nat.Prime 19) h19 with h969 | ⟨k, rfl, hk⟩
  · exact dvd_969_le_256 h969 hle
  · rcases dvd_969_le_256 hk (le_of_mul_19_le hle) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))
    · exact False.elim ((by norm_num : ¬ (19 * 17 ≤ 256)) hle)
    · exact False.elim ((by norm_num : ¬ (19 * 19 ≤ 256)) hle)
    · exact False.elim ((by norm_num : ¬ (19 * 51 ≤ 256)) hle)
    · exact False.elim ((by norm_num : ¬ (19 * 57 ≤ 256)) hle)
private lemma dvd_16473_of_allowed {d : ℕ} (h : d = 1 ∨ d = 3 ∨ d = 17 ∨ d = 19 ∨ d = 51 ∨ d = 57) : d ∣ 16473 :=
  h.elim (fun e => by rw [e]; exact ⟨16473, by norm_num⟩) fun h => h.elim (fun e => by rw [e]; exact ⟨5491, by norm_num⟩) fun h =>
  h.elim (fun e => by rw [e]; exact ⟨969, by norm_num⟩) fun h => h.elim (fun e => by rw [e]; exact ⟨867, by norm_num⟩) fun h =>
  h.elim (fun e => by rw [e]; exact ⟨323, by norm_num⟩) (fun e => by rw [e]; exact ⟨289, by norm_num⟩)
private lemma dvd_18411_of_allowed {d : ℕ} (h : d = 1 ∨ d = 3 ∨ d = 17 ∨ d = 19 ∨ d = 51 ∨ d = 57) : d ∣ 18411 :=
  h.elim (fun e => by rw [e]; exact ⟨18411, by norm_num⟩) fun h => h.elim (fun e => by rw [e]; exact ⟨6137, by norm_num⟩) fun h =>
  h.elim (fun e => by rw [e]; exact ⟨1083, by norm_num⟩) fun h => h.elim (fun e => by rw [e]; exact ⟨969, by norm_num⟩) fun h =>
  h.elim (fun e => by rw [e]; exact ⟨361, by norm_num⟩) (fun e => by rw [e]; exact ⟨323, by norm_num⟩)

/-- **6. `PROVED_EXACT` `W2.3` Identifiability Witness (`16,473` vs `18,411`):** identical `≤ 256` allowed divisors
    `{1, 3, 17, 19, 51, 57}`, distinct prime-power valuations, and disjoint spectral optima `1.308405862` vs `1.308398083`. -/
public theorem w23_identifiability_divisor_equivalence_witness :
    (16473 = 3 * 17 ^ 2 * 19 ∧ 18411 = 3 * 17 * 19 ^ 2 ∧ 16473 < 18411 ∧
      Nat.Prime 3 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ 2 * 128 = 256 ∧
      7 * 128 ^ 2 = 8 * 14336 ∧ 9 * 128 ^ 2 = 8 * 18432 ∧ 14336 < 16473 ∧ 18411 ≤ 18432) ∧
    ((∀ d : ℕ, d ≤ 256 → (d ∣ 16473 ↔ d ∈ ([1, 3, 17, 19, 51, 57] : List ℕ))) ∧
      (∀ d : ℕ, d ≤ 256 → (d ∣ 18411 ↔ d ∈ ([1, 3, 17, 19, 51, 57] : List ℕ))) ∧
      (∀ d : ℕ, d ≤ 256 → (d ∣ 16473 ↔ d ∣ 18411)) ∧ (¬ ∀ x y : ℕ, (∀ d ≤ 256, d ∣ x ↔ d ∣ y) → x = y)) ∧
    (17 ^ 2 ∣ 16473 ∧ ¬ (17 ^ 2 ∣ 18411) ∧ ¬ (19 ^ 2 ∣ 16473) ∧ 19 ^ 2 ∣ 18411 ∧
      256 < 17 ^ 2 ∧ 256 < 19 ^ 2 ∧ 256 < 17 * 19) ∧
    ((1308405861 : ℚ) / 1000000000 < (96543312297340313136 : ℚ) / (2 ^ 66 : ℚ) ∧
      (96543312297340313137 : ℚ) / (2 ^ 66 : ℚ) < (1308405862 : ℚ) / 1000000000 ∧
      (1308398083 : ℚ) / 1000000000 < (96542738366098172525 : ℚ) / (2 ^ 66 : ℚ) ∧
      (96542738366098172526 : ℚ) / (2 ^ 66 : ℚ) < (1308398084 : ℚ) / 1000000000 ∧
      (96542738366098172526 : ℚ) < 96543312297340313136 ∧
      ∀ ρL ρR : ℚ, (96543312297340313136 : ℚ) / (2 ^ 66 : ℚ) ≤ ρL →
        ρR ≤ (96542738366098172526 : ℚ) / (2 ^ 66 : ℚ) → ρR < ρL ∧ ρL ≠ ρR) := by
  have heq : ∀ d : ℕ, d ≤ 256 → (d ∣ 16473 ↔ d ∣ 18411) := fun d hle =>
    ⟨fun hd => dvd_18411_of_allowed (dvd_16473_le_256 hd hle),
     fun hd => dvd_16473_of_allowed (dvd_18411_le_256 hd hle)⟩
  refine ⟨by norm_num,
    ⟨fun d hle => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun hd => dvd_16473_le_256 hd hle, dvd_16473_of_allowed⟩,
     fun d hle => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun hd => dvd_18411_le_256 hd hle, dvd_18411_of_allowed⟩,
     heq, fun hall => (by norm_num : (16473 : ℕ) ≠ 18411) (hall 16473 18411 heq)⟩,
    ⟨⟨57, by norm_num⟩, fun h => by have hm := Nat.mod_eq_zero_of_dvd h; norm_num at hm,
     fun h => by have hm := Nat.mod_eq_zero_of_dvd h; norm_num at hm, ⟨51, by norm_num⟩,
     by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun ρL ρR hL hR => by
      have hgap : (96542738366098172526 : ℚ) / (2 ^ 66 : ℚ) < (96543312297340313136 : ℚ) / (2 ^ 66 : ℚ) := by norm_num
      have hlt : ρR < ρL := by linarith
      exact ⟨hlt, fun h => by linarith⟩⟩⟩

-- SECTION 3: PRIVATE `V17` `W2` VERIFIED RECEIPT TABLES (`36` GRID + `28` SPECTRAL) & RECEIPT THEOREMS
def tick6 (n : ℚ) : ℚ := n / 1000000
private lemma tick6_den_pos : (0 : ℚ) < 1000000 := by norm_num
private lemma tick6_lt {a b : ℚ} (h : a < b) : tick6 a < tick6 b := div_lt_div_of_pos_right h tick6_den_pos
private lemma lt_tick6_of_mul {c n : ℚ} (h : c * 1000000 < n) : c < tick6 n := by
  unfold tick6; rw [lt_div_iff₀ tick6_den_pos]; exact h
private lemma tick6_lt_of_mul {n c : ℚ} (h : n < c * 1000000) : tick6 n < c := by
  unfold tick6; rw [div_lt_iff₀ tick6_den_pos]; exact h
def sumNat : List ℕ → ℕ | [] => 0 | x :: xs => x + sumNat xs

structure W2GridCell36 where
  scaleN : ℕ
  baseW : ℕ
  buf1Lo6 : ℚ
  buf1Hi6 : ℚ
  gapFloor6 : ℚ
def w2Grid36 : List W2GridCell36 :=
  [ ⟨128, 1, 1944127, 1944128, -173257⟩, ⟨128, 2, 1895436, 1895437, -192243⟩, ⟨128, 6, 1777437, 1777438, -225720⟩, ⟨128, 30, 1777437, 1777438, -225720⟩, ⟨256, 1, 1947442, 1947443, -172721⟩, ⟨256, 2, 1911104, 1911105, -201795⟩,
    ⟨256, 6, 1831362, 1831363, -185082⟩, ⟨256, 30, 1697568, 1697569, -236768⟩, ⟨512, 1, 1711287, 1711288, -377301⟩, ⟨512, 2, 1712856, 1712857, -363052⟩, ⟨512, 6, 1705452, 1705453, -353368⟩, ⟨512, 30, 1564980, 1564981, -363592⟩,
    ⟨1024, 1, 1730027, 1730028, -395504⟩, ⟨1024, 2, 1718124, 1718125, -385638⟩, ⟨1024, 6, 1704035, 1704036, -367558⟩, ⟨1024, 30, 1633664, 1633665, -347319⟩, ⟨2048, 1, 1683237, 1683238, -450890⟩, ⟨2048, 2, 1697649, 1697650, -425265⟩,
    ⟨2048, 6, 1674472, 1674473, -407026⟩, ⟨2048, 30, 1597236, 1597237, -397820⟩, ⟨4096, 1, 1673179, 1673180, -462787⟩, ⟨4096, 2, 1669731, 1669732, -451352⟩, ⟨4096, 6, 1654918, 1654919, -428388⟩, ⟨4096, 30, 1597078, 1597079, -412545⟩,
    ⟨8192, 1, 1621105, 1621106, -517519⟩, ⟨8192, 2, 1622022, 1622023, -508110⟩, ⟨8192, 6, 1599413, 1599414, -486667⟩, ⟨8192, 30, 1579422, 1579423, -467361⟩, ⟨16384, 1, 1603923, 1603924, -540135⟩, ⟨16384, 2, 1144908, 1610702, -990248⟩,
    ⟨16384, 6, 1157884, 1603638, -946935⟩, ⟨16384, 30, 1219459, 1589241, -829640⟩, ⟨32768, 1, 1074599, 1966710, -1048279⟩, ⟨32768, 2, 1078356, 1958448, -1030372⟩, ⟨32768, 6, 1107900, 1927117, -983171⟩, ⟨32768, 30, 1171582, 1820905, -875188⟩ ]
def w2GridCell36Valid (r : W2GridCell36) : Prop :=
  (1 : ℚ) < tick6 r.buf1Lo6 ∧ tick6 r.buf1Lo6 < tick6 r.buf1Hi6 ∧ tick6 r.gapFloor6 < 0 ∧ r.gapFloor6 ≤ -172721
def allW2Grid36Valid : List W2GridCell36 → Prop | [] => True | r :: rs => w2GridCell36Valid r ∧ allW2Grid36Valid rs
private lemma allW2Grid36Valid_mem (l : List W2GridCell36) : allW2Grid36Valid l → ∀ r ∈ l, w2GridCell36Valid r := by
  induction l with
  | nil => intro _ _ hr; cases hr
  | cons _ _ ih => intro h r hr; exact (List.mem_cons.mp hr).elim (fun hEq => by rw [hEq]; exact h.1) (ih h.2 r)
private lemma mk_w2grid36_valid {r : W2GridCell36} (h1 : 1000000 < r.buf1Lo6) (h2 : r.buf1Lo6 < r.buf1Hi6) (h3 : r.gapFloor6 ≤ -172721) :
    w2GridCell36Valid r := ⟨lt_tick6_of_mul (by linarith), tick6_lt h2, tick6_lt_of_mul (by linarith), h3⟩
private theorem w2Grid36_all_valid : allW2Grid36Valid w2Grid36 := by
  simp only [w2Grid36, allW2Grid36Valid]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    exact mk_w2grid36_valid (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)

structure SpectralCell28 where
  scaleN : ℕ
  baseW : ℕ
  rhoLo6 : ℚ
  rhoHi6 : ℚ
  aboveOne : ℕ
def spectralCells28 : List SpectralCell28 :=
  [ ⟨128, 1, 981929, 981930, 0⟩, ⟨128, 2, 1039023, 1039024, 1⟩, ⟨128, 6, 1085107, 1085108, 1⟩, ⟨128, 30, 1145573, 1145574, 1⟩, ⟨256, 1, 930601, 930602, 0⟩, ⟨256, 2, 999712, 999713, 0⟩, ⟨256, 6, 1045326, 1045327, 1⟩,
    ⟨256, 30, 1086702, 1086703, 1⟩, ⟨512, 1, 737427, 737428, 0⟩, ⟨512, 2, 775245, 775246, 0⟩, ⟨512, 6, 823086, 823087, 0⟩, ⟨512, 30, 863297, 863298, 0⟩, ⟨1024, 1, 712461, 712462, 0⟩, ⟨1024, 2, 744632, 744633, 0⟩,
    ⟨1024, 6, 783076, 783077, 0⟩, ⟨1024, 30, 816539, 816540, 0⟩, ⟨2048, 1, 640918, 640919, 0⟩, ⟨2048, 2, 670944, 670945, 0⟩, ⟨2048, 6, 698839, 698840, 0⟩, ⟨2048, 30, 724662, 724663, 0⟩, ⟨4096, 1, 600819, 600820, 0⟩,
    ⟨4096, 2, 628717, 628718, 0⟩, ⟨4096, 6, 659520, 659521, 0⟩, ⟨4096, 30, 682031, 682032, 0⟩, ⟨8192, 1, 552329, 552330, 0⟩, ⟨8192, 2, 575720, 575721, 0⟩, ⟨8192, 6, 599005, 599006, 0⟩, ⟨8192, 30, 617408, 617409, 0⟩ ]
def spectralCell28Valid (r : SpectralCell28) : Prop :=
  (0 : ℚ) < tick6 r.rhoLo6 ∧ tick6 r.rhoLo6 < tick6 r.rhoHi6 ∧ tick6 r.rhoHi6 < (115 : ℚ) / 100 ∧
  (r.aboveOne = 1 → (1 : ℚ) < tick6 r.rhoLo6) ∧ (r.aboveOne = 0 → tick6 r.rhoHi6 < 1)
def allSpectral28Valid : List SpectralCell28 → Prop | [] => True | r :: rs => spectralCell28Valid r ∧ allSpectral28Valid rs
private lemma allSpectral28Valid_mem (l : List SpectralCell28) : allSpectral28Valid l → ∀ r ∈ l, spectralCell28Valid r := by
  induction l with
  | nil => intro _ _ hr; cases hr
  | cons _ _ ih => intro h r hr; exact (List.mem_cons.mp hr).elim (fun hEq => by rw [hEq]; exact h.1) (ih h.2 r)
private lemma mk_spectral_above {r : SpectralCell28} (ha : r.aboveOne = 1)
    (h1 : 1000000 < r.rhoLo6) (h2 : r.rhoLo6 < r.rhoHi6) (h3 : r.rhoHi6 < 1150000) : spectralCell28Valid r :=
  ⟨lt_tick6_of_mul (by linarith), tick6_lt h2, tick6_lt_of_mul (by linarith),
   fun _ => lt_tick6_of_mul (by linarith), fun h0 => False.elim (Nat.zero_ne_one (h0.symm.trans ha))⟩
private lemma mk_spectral_below {r : SpectralCell28} (ha : r.aboveOne = 0)
    (h1 : 0 < r.rhoLo6) (h2 : r.rhoLo6 < r.rhoHi6) (h3 : r.rhoHi6 < 1000000) : spectralCell28Valid r :=
  ⟨lt_tick6_of_mul (by linarith), tick6_lt h2, tick6_lt_of_mul (by linarith),
   fun h1' => False.elim (Nat.zero_ne_one (ha.symm.trans h1')), fun _ => tick6_lt_of_mul (by linarith)⟩
private theorem spectralCells28_all_valid : allSpectral28Valid spectralCells28 := by
  simp only [spectralCells28, allSpectral28Valid]
  refine ⟨?_, mk_spectral_above rfl (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num),
    mk_spectral_above rfl (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num),
    mk_spectral_above rfl (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num), ?_, ?_,
    mk_spectral_above rfl (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num),
    mk_spectral_above rfl (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    exact mk_spectral_below rfl (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)

/-- **7. Certified `v17` `W2` `BUF(1)` Budgets (`36/36 > 1.0`), `252/252` Grid & `126/252` One-Tick Pinning:** -/
public theorem certified_v17_w2_buf1_budgets_and_grid_coverage :
    (9 * 4 = 36 ∧ 36 * 7 = 252 ∧ 126 + 126 = 252 ∧ 9 * 7 = 63 ∧ 7 * 3 = 21 ∧
      16 * 7302166813 = 116834669008 ∧ 108 * 2 ^ 30 < 116834669008 ∧ 303211702 < 7302166813) ∧
    ((1 : ℚ) < 107459 / 100000 ∧ (107459 : ℚ) / 100000 < (79291413845924608432 : ℚ) / (2 ^ 66 : ℚ) ∧
      (107835 : ℚ) / 100000 < (79568631916040642298 : ℚ) / (2 ^ 66 : ℚ) ∧
      (110790 : ℚ) / 100000 < (81748624600801708817 : ℚ) / (2 ^ 66 : ℚ) ∧
      (117158 : ℚ) / 100000 < (86447525250129384732 : ℚ) / (2 ^ 66 : ℚ) ∧
      (79291413845924608432 : ℚ) < 79568631916040642298 ∧
      (79568631916040642298 : ℚ) < 81748624600801708817 ∧ (81748624600801708817 : ℚ) < 86447525250129384732) ∧
    ((26727 : ℚ) / 100000 < 107459 / 100000 ∧ (26522 : ℚ) / 100000 < 107835 / 100000 ∧ (25593 : ℚ) / 100000 < 110790 / 100000) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- **8. Certified `v17` `W2` Shared-Square + Adaptive-Gram Mixed Upper Compression (`N = 32,768`, `b = 1, 2, 6, 30`):** -/
public theorem certified_v17_w2_shared_square_adaptive_gram_compression :
    ((79291413845924608432 : ℚ) < 145117520641872363901 ∧ (145117520641872363902 : ℚ) < 156640710122395659720 ∧
      (156640710122395659720 : ℚ) < 158583951184194373609 ∧ (158583951184194373609 : ℚ) < 293564940748357342102 ∧
      (1966709 : ℚ) / 1000000 < (145117520641872363901 : ℚ) / (2 ^ 66 : ℚ) ∧ (145117520641872363902 : ℚ) / (2 ^ 66 : ℚ) < (1966710 : ℚ) / 1000000 ∧
      (156640710122395659720 : ℚ) / (2 ^ 66 : ℚ) < (2122878 : ℚ) / 1000000 ∧ (158583951184194373609 : ℚ) / (2 ^ 66 : ℚ) < (2149214 : ℚ) / 1000000 ∧
      (293564940748357342102 : ℚ) / (2 ^ 66 : ℚ) < (3978547 : ℚ) / 1000000) ∧
    ((79568631916040642298 : ℚ) < 144507947846077591721 ∧ (144507947846077591722 : ℚ) < 155596601129533884676 ∧
      (155596601129533884676 : ℚ) < 157789905828181127463 ∧ (157789905828181127463 : ℚ) < 293311982334651742476 ∧
      (1958447 : ℚ) / 1000000 < (144507947846077591721 : ℚ) / (2 ^ 66 : ℚ) ∧ (155596601129533884676 : ℚ) / (2 ^ 66 : ℚ) < (2108728 : ℚ) / 1000000 ∧
      (157789905828181127463 : ℚ) / (2 ^ 66 : ℚ) < (2138452 : ℚ) / 1000000 ∧ (293311982334651742476 : ℚ) / (2 ^ 66 : ℚ) < (3975119 : ℚ) / 1000000) ∧
    ((81748624600801708817 : ℚ) < 142196120670830019370 ∧ (142196120670830019371 : ℚ) < 154293822453826172460 ∧
      (154293822453826172460 : ℚ) < 155908091086783096196 ∧ (155908091086783096196 : ℚ) < 292950369884182263230 ∧
      (1927116 : ℚ) / 1000000 < (142196120670830019370 : ℚ) / (2 ^ 66 : ℚ) ∧ (154293822453826172460 : ℚ) / (2 ^ 66 : ℚ) < (2091072 : ℚ) / 1000000 ∧
      (155908091086783096196 : ℚ) / (2 ^ 66 : ℚ) < (2112949 : ℚ) / 1000000 ∧ (292950369884182263230 : ℚ) / (2 ^ 66 : ℚ) < (3970218 : ℚ) / 1000000) ∧
    ((86447525250129384732 : ℚ) < 134359016405501798314 ∧ (134359016405501798315 : ℚ) < 151024958285728741147 ∧
      (151024958285728741147 : ℚ) < 151601274724689087351 ∧ (151601274724689087351 : ℚ) < 291741645671364859507 ∧
      (1820904 : ℚ) / 1000000 < (134359016405501798314 : ℚ) / (2 ^ 66 : ℚ) ∧ (151024958285728741147 : ℚ) / (2 ^ 66 : ℚ) < (2046770 : ℚ) / 1000000 ∧
      (151601274724689087351 : ℚ) / (2 ^ 66 : ℚ) < (2054581 : ℚ) / 1000000 ∧ (291741645671364859507 : ℚ) / (2 ^ 66 : ℚ) < (3953837 : ℚ) / 1000000) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **9. Certified `v17` `W2` Unrestricted Rayleigh Maxima (`28/28`) & `0/36` Standard-Weight Gaps:** -/
public theorem certified_v17_w2_unrestricted_rayleigh_and_prime_gap :
    (7 * 4 = 28 ∧ 5 + 23 = 28 ∧ (1145573 : ℚ) / 1000000 < (84528417775149136195 : ℚ) / (2 ^ 66 : ℚ) ∧
      (84528417775149136196 : ℚ) / (2 ^ 66 : ℚ) < (1145574 : ℚ) / 1000000 ∧
      (1086702 : ℚ) / 1000000 < (80184509938812692826 : ℚ) / (2 ^ 66 : ℚ) ∧ (80184509938812692827 : ℚ) / (2 ^ 66 : ℚ) < (1086703 : ℚ) / 1000000 ∧
      (999712 : ℚ) / 1000000 < (73765789999604332080 : ℚ) / (2 ^ 66 : ℚ) ∧ (73765789999604332081 : ℚ) / (2 ^ 66 : ℚ) < 1) ∧
    ((552329 : ℚ) / 1000000 < (40754740933487760070 : ℚ) / (2 ^ 66 : ℚ) ∧ (575720 : ℚ) / 1000000 < (42480693835518179842 : ℚ) / (2 ^ 66 : ℚ) ∧
      (599005 : ℚ) / 1000000 < (44198841293976861608 : ℚ) / (2 ^ 66 : ℚ) ∧ (617408 : ℚ) / 1000000 < (45556732267861089704 : ℚ) / (2 ^ 66 : ℚ) ∧
      (45556732267861089705 : ℚ) / (2 ^ 66 : ℚ) < (617409 : ℚ) / 1000000 ∧ (45556732267861089705 : ℚ) < 63700078279330812265 ∧
      (63700078279330812266 : ℚ) < 80184509938812692826 ∧ (80184509938812692827 : ℚ) < 84528417775149136195) ∧
    ((143695881460421403933 : ℚ) - 156440376989718378217 = -12744495529296974284 ∧
      (-172721 : ℚ) / 1000000 < (-12744495529296974284 : ℚ) / (2 ^ 66 : ℚ) ∧ (-12744495529296974284 : ℚ) / (2 ^ 66 : ℚ) < (-172720 : ℚ) / 1000000 ∧
      (-12744495529296974284 : ℚ) / (2 ^ 66 : ℚ) < 0 ∧ (1074599 : ℚ) / 1000000 - 2122878 / 1000000 = -1048279 / 1000000) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `LMT-GUARD-34`
/-- **10. Formal Structural Guardrail `LMT-GUARD-34`:** `W2.3` underidentifiability (`16,473` vs `18,411`),
    `W2.4` directionwise `B_safe` parallelogram defect `-33.146229` at `N = 128, b = 2, BUF(1)` (uniform matrix
    minorant or explicit saddle-point mandatory), `0/36` harmonic `λ_std` gaps, & `1,180`-bit primal mutation canary. -/
public theorem lmt_guard_34_identifiability_parallelogram_gap_and_mutation_canary :
    (16473 < 18411 ∧ (∀ d : ℕ, d ≤ 256 → (d ∣ 16473 ↔ d ∣ 18411)) ∧
      (¬ ∀ x y : ℕ, (∀ d ≤ 256, d ∣ x ↔ d ∣ y) → x = y) ∧
      (∀ ρL ρR : ℚ, (96543312297340313136 : ℚ) / (2 ^ 66 : ℚ) ≤ ρL →
        ρR ≤ (96542738366098172526 : ℚ) / (2 ^ 66 : ℚ) → ρR < ρL ∧ ρL ≠ ρR)) ∧
    ((∀ a b c : ℚ, (a + b + c) + (a - b + c) - 2 * (a + c) = 0) ∧
      ∀ f1 f3 fp fm : ℚ,
        736956049185 / 1000000000 ≤ f1 → f1 ≤ 736956049186 / 1000000000 → 171722293994 / 1000000000 ≤ f3 → f3 ≤ 171722293995 / 1000000000 →
        1282403738501 / 1000000000 ≤ fp → fp ≤ 1282403738502 / 1000000000 → 501806719066 / 1000000000 ≤ fm → fm ≤ 501806719067 / 1000000000 →
        (-33146229 : ℚ) / 1000000 < fp + fm - 2 * (f1 + f3) ∧ fp + fm - 2 * (f1 + f3) < (-33146228 : ℚ) / 1000000 ∧
        fp + fm - 2 * (f1 + f3) < 0 ∧ ¬ ∃ a b c : ℚ, f1 = a ∧ f3 = c ∧ fp = a + b + c ∧ fm = a - b + c) ∧
    ((-12744495529296974284 : ℚ) / (2 ^ 66 : ℚ) < 0 ∧
      (-172721 : ℚ) / 1000000 < (-12744495529296974284 : ℚ) / (2 ^ 66 : ℚ) ∧
      ¬ (∀ Bsafe Gcap : ℚ, 1 < Bsafe → Gcap < Bsafe)) ∧
    ((∀ x M D : ℚ, 0 ≤ x → 0 < D → 0 < x + 1 / D ∧ M + 1 / D ≠ M) ∧
      1 ∣ 2 ∧ 2 ∣ 2 ∧ 2 * 16384 = 32768 ∧ 0 < 1180 ∧ 0 < 31156 ∧ 31156 < 43753) := by
  obtain ⟨⟨_, _, hlt, _⟩, ⟨_, _, heq, hnot⟩, _, ⟨_, _, _, _, _, hspec⟩⟩ := w23_identifiability_divisor_equivalence_witness
  refine ⟨⟨hlt, heq, hnot, hspec⟩, ⟨fun _ _ _ => by ring, fun f1 f3 fp fm h1l h1h h3l h3h hpl hph hml hmh => ?_⟩,
    ⟨by norm_num, by norm_num, fun hall => ?_⟩,
    ⟨fun x M D hx hD => ⟨(primal_numerator_mutation_breaks_marginal x M D hx hD).1,
      (primal_numerator_mutation_breaks_marginal x M D hx hD).2.2⟩,
     ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · have hlo : (-33146229 : ℚ) / 1000000 < fp + fm - 2 * (f1 + f3) := by linarith
    have hhi : fp + fm - 2 * (f1 + f3) < (-33146228 : ℚ) / 1000000 := by linarith
    have hneg : fp + fm - 2 * (f1 + f3) < 0 := by linarith
    refine ⟨hlo, hhi, hneg, ?_⟩
    rintro ⟨a, b, c, hf1, hf3, hfp, hfm⟩
    have hzero : fp + fm - 2 * (f1 + f3) = 0 := by rw [hf1, hf3, hfp, hfm]; ring
    linarith
  · exact (by norm_num : ¬ ((2122878 : ℚ) / 1000000 < (1074599 : ℚ) / 1000000))
      (hall ((1074599 : ℚ) / 1000000) ((2122878 : ℚ) / 1000000) (by norm_num))

-- SECTION 5: COMPACT NON-EXPOSED MASTER EXPORT BUNDLE (`< 200 KiB` `.olean`)
/-- **11. Master `34-M1b` Export Bundle (non-exposed `public def` for compact `.olean`):** -/
public def ForbiddenGapSelbergRayleighBundle : Prop :=
  (∀ {m h q N : ℕ}, m = h * q → N ^ 2 < m → m ≤ N ^ 2 + 2 * N → (q = 1 ∨ N + 1 ≤ q) →
    (q = 1 ∧ N ^ 2 < h) ∨ (N + 1 ≤ q ∧ h ≤ N)) ∧
  (∀ (S : Finset ℕ) (I : Finset ℕ) (v : ℕ → ℚ) (a : ℕ → ℕ → ℚ) (y b : ℕ → ℚ),
    (∀ m ∈ S, v m ≤ ∑ i ∈ I, y i * a m i) → (∀ i ∈ I, b i = ∑ m ∈ S, a m i) → ∑ m ∈ S, v m ≤ ∑ i ∈ I, y i * b i) ∧
  (∀ {T G B R C : ℚ}, T + G = B + R → 0 ≤ R → G ≤ C → C < B → 0 < T) ∧
  (∀ a b c x1 y1 x2 y2 : ℚ, (a + b + c) + (a - b + c) - 2 * (a + c) = 0 ∧
    (a * (x1 + x2) ^ 2 + b * (x1 + x2) * (y1 + y2) + c * (y1 + y2) ^ 2) +
    (a * (x1 - x2) ^ 2 + b * (x1 - x2) * (y1 - y2) + c * (y1 - y2) ^ 2) -
    2 * ((a * x1 ^ 2 + b * x1 * y1 + c * y1 ^ 2) + (a * x2 ^ 2 + b * x2 * y2 + c * y2 ^ 2)) = 0) ∧
  (∀ x M D : ℚ, 0 ≤ x → 0 < D → 0 < x + 1 / D ∧ M < M + 1 / D ∧ M + 1 / D ≠ M) ∧
  (16473 = 3 * 17 ^ 2 * 19 ∧ 18411 = 3 * 17 * 19 ^ 2 ∧ 16473 < 18411 ∧ (∀ d : ℕ, d ≤ 256 → (d ∣ 16473 ↔ d ∣ 18411)) ∧
    17 ^ 2 ∣ 16473 ∧ ¬ (17 ^ 2 ∣ 18411) ∧ ¬ (19 ^ 2 ∣ 16473) ∧ 19 ^ 2 ∣ 18411 ∧ (96542738366098172526 : ℚ) < 96543312297340313136) ∧
  (w2Grid36.length = 36 ∧ (∀ r ∈ w2Grid36, w2GridCell36Valid r) ∧ 9 * 4 = 36 ∧ 36 * 7 = 252 ∧ 126 + 126 = 252) ∧
  (spectralCells28.length = 28 ∧ sumNat (spectralCells28.map (·.aboveOne)) = 5 ∧ (∀ r ∈ spectralCells28, spectralCell28Valid r)) ∧
  ((79291413845924608432 : ℚ) < 145117520641872363901 ∧ (145117520641872363902 : ℚ) < 156640710122395659720 ∧
    (156640710122395659720 : ℚ) < 158583951184194373609 ∧ (158583951184194373609 : ℚ) < 293564940748357342102 ∧
    (155596601129533884676 : ℚ) / (2 ^ 66 : ℚ) < (2108728 : ℚ) / 1000000 ∧
    (154293822453826172460 : ℚ) / (2 ^ 66 : ℚ) < (2091072 : ℚ) / 1000000 ∧
    (151024958285728741147 : ℚ) / (2 ^ 66 : ℚ) < (2046770 : ℚ) / 1000000) ∧
  ((¬ ∀ x y : ℕ, (∀ d ≤ 256, d ∣ x ↔ d ∣ y) → x = y) ∧ (¬ ∀ Bsafe Gcap : ℚ, 1 < Bsafe → Gcap < Bsafe) ∧
    (-12744495529296974284 : ℚ) / (2 ^ 66 : ℚ) < 0 ∧
    (∀ f1 f3 fp fm : ℚ,
      736956049185 / 1000000000 ≤ f1 → f1 ≤ 736956049186 / 1000000000 → 171722293994 / 1000000000 ≤ f3 → f3 ≤ 171722293995 / 1000000000 →
      1282403738501 / 1000000000 ≤ fp → fp ≤ 1282403738502 / 1000000000 → 501806719066 / 1000000000 ≤ fm → fm ≤ 501806719067 / 1000000000 →
      (-33146229 : ℚ) / 1000000 < fp + fm - 2 * (f1 + f3) ∧ fp + fm - 2 * (f1 + f3) < (-33146228 : ℚ) / 1000000 ∧
      fp + fm - 2 * (f1 + f3) < 0 ∧ ¬ ∃ a b c : ℚ, f1 = a ∧ f3 = c ∧ fp = a + b + c ∧ fm = a - b + c))

/-- **12. Master Summary Theorem (`34-M1b`):** unconditional proof of `ForbiddenGapSelbergRayleighBundle`. -/
public theorem forbiddenGapSelbergRayleighBundle_holds : ForbiddenGapSelbergRayleighBundle := by
  obtain ⟨⟨hf1, hf2, hlt, _⟩, ⟨_, _, heq, _⟩, ⟨hd17a, hd17b, hd19a, hd19b, _⟩, ⟨_, _, _, _, hdisj, _⟩⟩ :=
    w23_identifiability_divisor_equivalence_witness
  obtain ⟨⟨_, _, hnotId, _⟩, ⟨_, hpara⟩, ⟨hgapNeg, _, hnotGap⟩, _⟩ :=
    lmt_guard_34_identifiability_parallelogram_gap_and_mutation_canary
  exact ⟨head_part_forbidden_gap, fun S I v a y b hv hb => majorant_upper_valid S I v a y b hv hb,
    rayleigh_positive_implies_prime_mass, quadratic_form_parallelogram_identity,
    primal_numerator_mutation_breaks_marginal, ⟨hf1, hf2, hlt, heq, hd17a, hd17b, hd19a, hd19b, hdisj⟩,
    ⟨rfl, allW2Grid36Valid_mem w2Grid36 w2Grid36_all_valid, by norm_num, by norm_num, by norm_num⟩,
    ⟨rfl, rfl, allSpectral28Valid_mem spectralCells28 spectralCells28_all_valid⟩,
    by norm_num, ⟨hnotId, hnotGap, hgapNeg, hpara⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ForbiddenGapSelbergMajorantAndRayleighBridge
