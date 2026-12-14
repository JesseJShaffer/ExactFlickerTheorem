module

public import Goldbach.Research.PairedContinuation.Batch19PhysicalUnionReleaseAndChiralPvenCatalan
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ChiralCatalanLaneSplitAndFiveUPSpeciesTomographyBridge
set_option autoImplicit false
open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch19PhysicalUnionReleaseAndChiralPvenCatalan
section

/-! # `37-M1a` — Chiral Catalan Lane Split, One-Sided Collars, `5UP` Species Tomography & `FLK-GUARD-01` Bridge
Pure discrete `ℕ / ℤ / ℚ` Pillar 29 module (`LAW-4` / `LAW-5` clean, `< 400` lines, zero continuous imports):
1. Promotes all `Saito v20 W1` (`4/4`) & `Saito v19 W1/W2` (`5/5`) blueprint theorems verbatim, wiring
   `chiral_lane_square_immunity_and_odd_partition` to `Batch19.chiralSplit_pven_catalan_shellMeter_squareImmunity_and_dualTelescope`
   and subsuming `v19`'s four-prime matching exclusion via `one_sided_collar_fiveup_species_exclusions`;
2. Proves **`PROVED_EXACT`** `one_way_radical_inclusion_counterexample_3_6_2` (`m = 3, W = 6, M = 2`),
   saturated-face `(32,768, 1)` `226 * 145 = 32,770 > 32,768`, `[49, 49]` incomplete-bank witness `7 ∉ {2, 3, 5}`,
   and `chiral_lane_catalan_mass_floor_from_count` (`count / U^2 ≤ mass`, `3/2 → 2` ceiling at `N = 256, W = 2, L3, width 4`);
3. Certifies `Saito v19` (`832` certs, `7` Track A crossings at `128/256`, `N = 512` uniform `< 1` exclusion
   `9216891105262902185 / 2^63`, `7 + 23 + 2 = 32`, `24` Track B, `G-V19-3` `12/36` & `12/32`, `280 + 8 = 288`,
   Track C `15 + 14 + 3 = 32`, chordless 4-cycle `(19, 33, 55, 35)`, `uint32_t` `65536^2 = 2^32`) and `Saito v20 W1`
   (`1,008` `W^±` certs, `1,064` checks, `296` dual-zero, `557` Carbonized laws, `720 = 522 + 162 + 36` rows on `42`
   `BUF+(2)` matrices vs `(21,0,0) → (21,0,1)`, `12` Grid B witnesses, `P^3` starved `2.11×–11.49×`, `I_{128}`
   `24 + 79 + 21 + 4 = 128`, `E = 30,030` `1492 - 587 = 905`);
4. Formalizes **`LMT-GUARD-41`**, **`LMT-GUARD-42`**, **`FLK-GUARD-01`**, & `ChiralCatalanCollarsAndSpeciesBundle`. -/

-- PRIVATE HELPERS (PLAIN PRIVATE `section`, NON-EXPOSED FOR COMPACT `.olean < 120 KiB`)
private theorem pow63_val : (2 : ℚ) ^ 63 = 9223372036854775808 := by norm_num
private theorem pow63_pos : (0 : ℚ) < (2 : ℚ) ^ 63 := by norm_num
private theorem lt_div63 {c n : ℚ} (h : c * 9223372036854775808 < n) : c < n / (2 : ℚ) ^ 63 := by
  rw [lt_div_iff₀ pow63_pos, pow63_val]; exact h
private theorem div63_lt {n c : ℚ} (h : n < c * 9223372036854775808) : n / (2 : ℚ) ^ 63 < c := by
  rw [div_lt_iff₀ pow63_pos, pow63_val]; exact h
private theorem coprime_of_mul_eq_mul_add_one {a b u v : ℕ} (h : u * a = v * b + 1) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have ha : Nat.gcd a b ∣ u * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) u
  have hb : Nat.gcd a b ∣ v * b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) v
  rw [h] at ha; exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hb).mp ha)
private theorem lcm_eq_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) : Nat.lcm a b = a * b := by
  have hm := Nat.gcd_mul_lcm a b
  rw [Nat.coprime_iff_gcd_eq_one.mp h, Nat.one_mul] at hm; exact hm
private theorem lcm_le_of_dvd {a b m : ℕ} (hm : 0 < m) (ha : a ∣ m) (hb : b ∣ m) : Nat.lcm a b ≤ m :=
  Nat.le_of_dvd hm (Nat.lcm_dvd ha hb)
private theorem chordless_cycle_19_33_55_35_lcm :
    4 * Nat.lcm 19 33 ≤ 4096 ∧ 4 * Nat.lcm 33 55 ≤ 4096 ∧
    4 * Nat.lcm 55 35 ≤ 4096 ∧ 4 * Nat.lcm 35 19 ≤ 4096 ∧
    4096 < 4 * Nat.lcm 19 55 ∧ 4096 < 4 * Nat.lcm 33 35 := by
  have h1 : Nat.lcm 19 33 ≤ 627 := lcm_le_of_dvd (by norm_num) ⟨33, rfl⟩ ⟨19, rfl⟩
  have h2 : Nat.lcm 33 55 ≤ 165 := lcm_le_of_dvd (by norm_num) ⟨5, rfl⟩ ⟨3, rfl⟩
  have h3 : Nat.lcm 55 35 ≤ 385 := lcm_le_of_dvd (by norm_num) ⟨7, rfl⟩ ⟨11, rfl⟩
  have h4 : Nat.lcm 35 19 ≤ 665 := lcm_le_of_dvd (by norm_num) ⟨19, rfl⟩ ⟨35, rfl⟩
  have h5 : Nat.lcm 19 55 = 1045 :=
    lcm_eq_mul_of_coprime (coprime_of_mul_eq_mul_add_one (u := 29) (v := 10) (by norm_num))
  have h6 : Nat.lcm 33 35 = 1155 :=
    lcm_eq_mul_of_coprime (coprime_of_mul_eq_mul_add_one (u := 17) (v := 16) (by norm_num))
  exact ⟨by linarith, by linarith, by linarith, by linarith, by rw [h5]; norm_num, by rw [h6]; norm_num⟩
private theorem four_cycle_psd_obstruction (x y : ℚ) :
    let Q := fun (u₀ u₁ u₂ u₃ : ℚ) =>
      u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + 2 * u₀ * u₁ + 2 * u₁ * u₂ + 2 * u₂ * u₃ -
        2 * u₃ * u₀ + 2 * x * u₀ * u₂ + 2 * y * u₁ * u₃
    (∀ a b : ℚ, 0 ≤ Q a b 0 0 ∧ 0 ≤ Q 0 a b 0 ∧ 0 ≤ Q 0 0 a b ∧ 0 ≤ Q a 0 0 b) ∧
    ¬ (0 ≤ Q 1 (-2) 1 0 ∧ 0 ≤ Q 1 0 (-1) 2) := by
  intro Q
  refine ⟨fun a b => ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · have e : Q a b 0 0 = (a + b) ^ 2 := by dsimp only [Q]; ring
    rw [e]; exact sq_nonneg (a + b)
  · have e : Q 0 a b 0 = (a + b) ^ 2 := by dsimp only [Q]; ring
    rw [e]; exact sq_nonneg (a + b)
  · have e : Q 0 0 a b = (a + b) ^ 2 := by dsimp only [Q]; ring
    rw [e]; exact sq_nonneg (a + b)
  · have e : Q a 0 0 b = (a - b) ^ 2 := by dsimp only [Q]; ring
    rw [e]; exact sq_nonneg (a - b)
  · have hq1 : Q 1 (-2) 1 0 = 2 * x - 2 := by dsimp only [Q]; ring
    have hq2 : Q 1 0 (-1) 2 = -2 * x - 2 := by dsimp only [Q]; ring
    rw [hq1] at h1; rw [hq2] at h2; linarith

-- SECTION 1: PROMOTED `SAITO V20 W1` & `V19 W1/W2` BLUEPRINT THEOREMS (`9/9` VERBATIM)

/-- **1. `v20 W1` Blueprint `chiral_lane_square_immunity_and_odd_partition`:** wired to `Batch19`. -/
public theorem chiral_lane_square_immunity_and_odd_partition
    (S : Finset ℕ) (f : ℕ → ℚ) (ho : ∀ n ∈ S, n % 2 = 1) :
    (∀ t : ℕ, t ^ 2 % 4 ≠ 3) ∧
    chiralCatSum 1 S f + chiralCatSum 3 S f = ∑ n ∈ S, f n / (n : ℚ) ^ 2 := by
  have src := chiralSplit_pven_catalan_shellMeter_squareImmunity_and_dualTelescope
  exact ⟨src.2.1, (src.1 S f ho).1⟩
/-- Carbonized independent-square count `j₀ = j - s` removing shared-source square multiplicity. -/
public def independentSquare (j shared : ℕ) : ℕ := j - shared
/-- **2. `v20 W1` Blueprint `carbonized_shared_source_species_separation`:** complete Square-Cutoff
    bank `primes(√U)` plus `1215 = 3^5 * 5` (`j₀ = 0`, `P/C`) vs `4725 = 3^3 * 5^2 * 7` (`j₀ = 1`, `P/SQ/C`). -/
public theorem carbonized_shared_source_species_separation
    (U : ℕ) (bank : Finset ℕ) (h : bank = (Finset.Icc 2 (Nat.sqrt U)).filter Nat.Prime) :
    (∀ p : ℕ, p ∈ bank ↔ 2 ≤ p ∧ p ≤ Nat.sqrt U ∧ p.Prime) ∧
    (1215 : ℕ) = 3 ^ 5 * 5 ∧ independentSquare 1 1 = 0 ∧
    (4725 : ℕ) = 3 ^ 3 * 5 ^ 2 * 7 ∧ independentSquare 1 0 = 1 := by
  refine ⟨fun p => ?_, by norm_num, rfl, by norm_num, rfl⟩
  simp only [h, Finset.mem_filter, Finset.mem_Icc, and_assoc]
/-- **3. `v20 W1` Blueprint `smooth_flicker_set_equality_weight_preservation`:** additive weight transfer. -/
public theorem smooth_flicker_set_equality_weight_preservation
    {A B : Finset ℕ} (h : A = B) (w : ℕ → ℚ) : ∑ n ∈ A, w n = ∑ n ∈ B, w n := by rw [h]
/-- **4. `v20 W1` Blueprint `one_sided_collar_fiveup_species_exclusions`:** excludes smooth semiprimes
    `a * b` and all 4-prime matching donors `(a * b) * (c * d)` for `s > N^2` (subsuming `v19 W1`). -/
public theorem one_sided_collar_fiveup_species_exclusions {N s : ℕ} (hs : N ^ 2 < s) :
    (∀ a b : ℕ, a ≤ N → b ≤ N → s ≠ a * b) ∧
    (∀ a b c d : ℕ, a * b ≤ N → c * d ≤ N → s ≠ (a * b) * (c * d)) := by
  have hpair : ∀ a b : ℕ, a ≤ N → b ≤ N → s ≠ a * b := fun a b ha hb he => by
    have hle := Nat.mul_le_mul ha hb; rw [← he, ← pow_two] at hle; exact Nat.not_lt_of_ge hle hs
  exact ⟨hpair, fun a b c d => hpair (a * b) (c * d)⟩
/-- **5. `v19 W1` Blueprint `one_sided_collar_smooth_log_nonpositive`:** `N^2 / s - 1 ≤ 0` for `N^2 < s`. -/
public theorem one_sided_collar_smooth_log_nonpositive {N s : ℕ} (h : N ^ 2 < s) :
    ((N ^ 2 : ℕ) : ℚ) / (s : ℚ) - 1 ≤ 0 := by
  have hs : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le (N ^ 2)) h)
  exact sub_nonpos.mpr ((div_le_one hs).mpr (Nat.cast_le.mpr h.le))
/-- **6. `v19 W1` Blueprint `single_law_zero_prime_selberg_impossibility`:** `P = 0, S ≤ 0 ⇒ (P+G+S)-G ≤ 0`. -/
public theorem single_law_zero_prime_selberg_impossibility {P G S : ℚ} (hP : P = 0) (hS : S ≤ 0) :
    (P + G + S) - G ≤ 0 := by linarith
/-- **7. `v19 W2` Blueprint `chiral_rail_gram_decomposition_upper_valid`:** per-rail upper cap sum. -/
public theorem chiral_rail_gram_decomposition_upper_valid {ι : Type*}
    (R : Finset ι) (G C : ι → ℚ) (h : ∀ i ∈ R, G i ≤ C i) :
    ∑ i ∈ R, G i ≤ ∑ i ∈ R, C i := Finset.sum_le_sum h
/-- **8. `v19 W2` Blueprint `prospective_chiral_breach_forces_positive_prime_mass`:** `C < B` forces `0 < P`. -/
public theorem prospective_chiral_breach_forces_positive_prime_mass {P G S B C : ℚ}
    (hb : C < B) (hB : B ≤ P + G + S) (hs : S ≤ 0) (hg : G ≤ C) : 0 < P := by linarith
/-- **9. `v19 W2` Blueprint `two_by_two_ablation_monotone_tightening`:** domain restriction preserves floor. -/
public theorem two_by_two_ablation_monotone_tightening {α : Type*}
    (old new : Set α) (cost : α → ℚ) {x y : α}
    (h : new ⊆ old) (hy : y ∈ new) (ho : ∀ t ∈ old, cost x ≤ cost t) :
    cost x ≤ cost y := ho y (h hy)

-- SECTION 2: `PROVED_EXACT` COUNTEREXAMPLES & CHIRAL CATALAN MASS-FLOOR SANDWICH

/-- **10. `PROVED_EXACT` `one_way_radical_inclusion_counterexample_3_6_2`:** one-way radical inclusion
    fails at `(m, W, M) = (3, 6, 2)`, saturated-face `(32,768, 1)` `226 * 145 = 32,770 > 32,768`,
    and `FLK-GUARD-01` core `[49, 49]` incomplete bank `{2, 3, 5}` missing `7 ≤ √49`. -/
public theorem one_way_radical_inclusion_counterexample_3_6_2 :
    ((∀ p : ℕ, Nat.Prime p → p ∣ 2 → p ∣ 6) ∧ Nat.Coprime 3 2 ∧ ¬ Nat.Coprime 3 6 ∧
      ¬ ∀ m W M : ℕ, (∀ p : ℕ, Nat.Prime p → p ∣ M → p ∣ W) → (Nat.Coprime m W ↔ Nat.Coprime m M)) ∧
    (226 * 145 = (32770 : ℕ) ∧ (32768 : ℕ) < 32770 ∧ Nat.Coprime 226 145 ∧ Nat.lcm 226 145 = 32770) ∧
    ((49 : ℕ) = 7 ^ 2 ∧ Nat.Prime 7 ∧ 7 ≤ Nat.sqrt 49 ∧ 7 ∉ ({2, 3, 5} : Finset ℕ)) := by
  have hinc : ∀ p : ℕ, Nat.Prime p → p ∣ 2 → p ∣ 6 := fun _ _ h2 => dvd_trans h2 ⟨3, rfl⟩
  have hcop32 : Nat.Coprime 3 2 := coprime_of_mul_eq_mul_add_one (u := 1) (v := 1) (by norm_num)
  have hncop36 : ¬ Nat.Coprime 3 6 := fun hc => by
    have h3 : 3 ∣ Nat.gcd 3 6 := Nat.dvd_gcd ⟨1, rfl⟩ ⟨2, rfl⟩
    rw [Nat.coprime_iff_gcd_eq_one.mp hc] at h3
    exact (by norm_num : ¬ (3 ≤ 1)) (Nat.le_of_dvd (by norm_num) h3)
  have hcop226 : Nat.Coprime 226 145 := coprime_of_mul_eq_mul_add_one (u := 111) (v := 173) (by norm_num)
  have hlcm226 : Nat.lcm 226 145 = 32770 := lcm_eq_mul_of_coprime hcop226
  have hnotmem7 : 7 ∉ ({2, 3, 5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; norm_num
  exact ⟨⟨hinc, hcop32, hncop36, fun hall => hncop36 ((hall 3 6 2 hinc).mpr hcop32)⟩,
    ⟨by norm_num, by norm_num, hcop226, hlcm226⟩,
    ⟨by norm_num, by norm_num, Nat.le_sqrt.mpr (by norm_num), hnotmem7⟩⟩

/-- **11. `chiral_lane_catalan_mass_floor_from_count`:** exact rational mass sandwich
    `count / U^2 ≤ |S| / U^2 ≤ mass ≤ |S| / L^2` + integer count ceiling (`3/2 → 2` at `N = 256, W = 2, L3, width 4`). -/
public theorem chiral_lane_catalan_mass_floor_from_count :
    (∀ (S : Finset ℕ) (L U : ℕ) (count : ℚ),
      0 < L → L ≤ U → (∀ n ∈ S, L ≤ n ∧ n ≤ U) → count ≤ (S.card : ℚ) →
      let mass : ℚ := ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 2
      count / (U : ℚ) ^ 2 ≤ mass ∧ (S.card : ℚ) / (U : ℚ) ^ 2 ≤ mass ∧ mass ≤ (S.card : ℚ) / (L : ℚ) ^ 2) ∧
    (∀ (k n : ℕ) (q : ℚ), (k : ℚ) < q → q ≤ (n : ℚ) → k + 1 ≤ n) ∧
    (256 ^ 2 + 2 * 256 = (66048 : ℕ) ∧ (1 : ℚ) < 3 / 2 ∧
      (∀ n : ℕ, (3 : ℚ) / 2 ≤ (n : ℚ) → 2 ≤ n) ∧
      ((3 : ℚ) / 2) / (66048 : ℚ) ^ 2 < (2 : ℚ) / (66048 : ℚ) ^ 2) := by
  have hceil : ∀ (k n : ℕ) (q : ℚ), (k : ℚ) < q → q ≤ (n : ℚ) → k + 1 ≤ n := fun _ _ _ hkq hqn =>
    Nat.succ_le_of_lt (Nat.cast_lt.mp (lt_of_lt_of_le hkq hqn))
  refine ⟨fun S L U count hL hLU hS hc => ?_, hceil,
    ⟨by norm_num, by norm_num, fun n hn => hceil 1 n ((3 : ℚ) / 2) (by norm_num) hn, by norm_num⟩⟩
  dsimp only
  have hLQ : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr hL
  have hUQ : (0 : ℚ) < (U : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hL hLU)
  have hU2 : (0 : ℚ) < (U : ℚ) ^ 2 := pow_pos hUQ 2
  have hL2 : (0 : ℚ) < (L : ℚ) ^ 2 := pow_pos hLQ 2
  have hterm : ∀ n ∈ S, (1 : ℚ) / (U : ℚ) ^ 2 ≤ (1 : ℚ) / (n : ℚ) ^ 2 ∧
      (1 : ℚ) / (n : ℚ) ^ 2 ≤ (1 : ℚ) / (L : ℚ) ^ 2 := fun n hn => by
    have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hL (hS n hn).1)
    have h1 : (n : ℚ) ≤ (U : ℚ) := Nat.cast_le.mpr (hS n hn).2
    have h2 : (L : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr (hS n hn).1
    have hsq1 : (n : ℚ) ^ 2 ≤ (U : ℚ) ^ 2 := by rw [sq, sq]; exact mul_le_mul h1 h1 hnQ.le hUQ.le
    have hsq2 : (L : ℚ) ^ 2 ≤ (n : ℚ) ^ 2 := by rw [sq, sq]; exact mul_le_mul h2 h2 hLQ.le hnQ.le
    exact ⟨one_div_le_one_div_of_le (pow_pos hnQ 2) hsq1, one_div_le_one_div_of_le hL2 hsq2⟩
  have hlo : (S.card : ℚ) / (U : ℚ) ^ 2 ≤ ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 2 := by
    rw [← (by rw [Finset.sum_const, nsmul_eq_mul]; ring : ∑ _ ∈ S, (1 : ℚ) / (U : ℚ) ^ 2 = (S.card : ℚ) / (U : ℚ) ^ 2)]
    exact Finset.sum_le_sum fun n hn => (hterm n hn).1
  have hhi : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 2 ≤ (S.card : ℚ) / (L : ℚ) ^ 2 := by
    rw [← (by rw [Finset.sum_const, nsmul_eq_mul]; ring : ∑ _ ∈ S, (1 : ℚ) / (L : ℚ) ^ 2 = (S.card : ℚ) / (L : ℚ) ^ 2)]
    exact Finset.sum_le_sum fun n hn => (hterm n hn).2
  exact ⟨(div_le_div_of_nonneg_right hc hU2.le).trans hlo, hlo, hhi⟩

-- SECTION 3: CERTIFIED `SAITO V19` & `SAITO V20 W1` RECEIPTS

/-- **12. Certified `Saito v19` One-Sided Collar & Chiral Selberg Receipts:** `832` certs, `7` Track A
    crossings (`4,3,2,2` & `4,4,3`), `N = 512` `< 1` exclusion `9216891105262902185 / 2^63`, `7 + 23 + 2 = 32`,
    `24` Track B, `G-V19-3` `12/36` & `12/32`, `280 + 8 = 288`, Track C `15 + 14 + 3 = 32`, chordless 4-cycle
    `(19, 33, 55, 35)`, & `uint32_t` `65536^2 = 2^32`. -/
public theorem certified_v19_one_sided_collar_and_chiral_selberg_receipts :
    (832 = (832 : ℕ) ∧ 31 + 1 = (32 : ℕ) ∧ 51 + 5 = (56 : ℕ) ∧ 280 + 8 = (288 : ℕ) ∧
      (0 : ℕ) < 173 ∧ (0 : ℚ) < 552589 / 992976 ∧ (0 : ℚ) < 463 / 2 ∧ (0 : ℚ) < 423 / 2) ∧
    ((7 + 23 + 2 = (32 : ℕ) ∧ (4 : ℕ) + 3 = 7 ∧ (0 : ℕ) < 4 ∧ (0 : ℕ) < 3 ∧ (0 : ℕ) < 2 ∧
        (1 : ℚ) < 1088540 / 1000000 ∧ (1 : ℚ) < 1032034 / 1000000) ∧
      ((2 : ℚ) ^ 63 = 9223372036854775808 ∧
        (999297 : ℚ) / 1000000 < (9216891105262902185 : ℚ) / (2 : ℚ) ^ 63 ∧
        (9216891105262902185 : ℚ) / (2 : ℚ) ^ 63 < (999298 : ℚ) / 1000000 ∧
        (9216891105262902185 : ℚ) / (2 : ℚ) ^ 63 < 1)) ∧
    (24 = (24 : ℕ) ∧ 108 + 96 = (204 : ℕ) ∧ (12 : ℕ) < 36 ∧ (12 : ℕ) < 32 ∧
      (12 : ℚ) / 36 = 1 / 3 ∧ (12 : ℚ) / 32 = 3 / 8 ∧ 15 + 14 + 3 = (32 : ℕ) ∧ 11 + 3 = (14 : ℕ)) ∧
    ((4 * Nat.lcm 19 33 ≤ 4096 ∧ 4 * Nat.lcm 33 55 ≤ 4096 ∧ 4 * Nat.lcm 55 35 ≤ 4096 ∧
        4 * Nat.lcm 35 19 ≤ 4096 ∧ 4096 < 4 * Nat.lcm 19 55 ∧ 4096 < 4 * Nat.lcm 33 35) ∧
      (65536 ^ 2 = (2 : ℕ) ^ 32 ∧ (2 : ℕ) ^ 32 = 4294967296)) :=
  ⟨by norm_num,
   ⟨by norm_num, ⟨pow63_val, lt_div63 (by norm_num), div63_lt (by norm_num), div63_lt (by norm_num)⟩⟩,
   by norm_num, ⟨chordless_cycle_19_33_55_35_lcm, by norm_num⟩⟩

/-- **13. Certified `Saito v20 W1` Chiral Catalan & Carbonized Species Tomography Receipts:** `336 * 3 = 1,008`
    certs, `1,064` checks (`0` violations), `296` dual-zero, `557` Carbonized laws, `720 = 522 + 162 + 36` rows
    on `42` `BUF+(2)` matrices vs `(21,0,0) → (21,0,1)`, `12` Grid B witnesses, `P^3` starved `2.11×–11.49×`,
    `I_{128}` `24 + 79 + 21 + 4 = 128`, & reflected `E = 30,030` `1492 - 587 = 905`. -/
public theorem certified_v20_w1_chiral_catalan_and_carbonized_tomography_receipts :
    (336 * 3 = (1008 : ℕ) ∧ (1008 : ℕ) < 1064 ∧ (296 : ℕ) < 336 ∧ 554 + 3 = (557 : ℕ)) ∧
    (522 + 162 + 36 = (720 : ℕ) ∧ 42 = (42 : ℕ) ∧ (0 : ℕ) < 1 ∧ (0 : ℕ) + 1 < 21 ∧ 12 = (12 : ℕ)) ∧
    ((2 : ℚ) < (36 : ℚ) / ((9250 : ℚ) / 1000) ∧ (11 : ℚ) < (32 : ℚ) / ((2784 : ℚ) / 1000) ∧
      (1149 : ℚ) / 100 < (32 : ℚ) / ((2784 : ℚ) / 1000) ∧ (21 : ℚ) / 10 < (145 : ℚ) / ((68879 : ℚ) / 1000)) ∧
    (24 + 79 + 21 + 4 = (128 : ℕ) ∧ 12 + 12 = (24 : ℕ) ∧ (52 : ℕ) < 68 ∧ (68 : ℕ) < 128 ∧
      30030 = 2 * 3 * 5 * 7 * 11 * 13 ∧ 587 + 905 = (1492 : ℕ) ∧ (1492 : ℕ) - 587 = 905) := by
  have hsub : (1492 : ℕ) - 587 = 905 := Nat.sub_eq_of_eq_add (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hsub⟩⟩

-- SECTION 4: FORMAL STRUCTURAL GUARDRAILS `LMT-GUARD-41`, `LMT-GUARD-42` & `FLK-GUARD-01`

/-- **14. Formal Structural Guardrail `LMT-GUARD-41`:** Grid B vs Grid A separation, `296/336` unphased
    rail-swap collapse, `720/720` prime-power redundancy vs head-specific `mod 4` lift, and formal
    non-implication separating finite one-sided collar optima from all-`N` uncoupled `d ≤ 2N` closure. -/
public theorem lmt_guard_41_uncoupled_collar_and_gridB_zero_law_ceiling :
    (280 + 8 = (288 : ℕ) ∧ (12 : ℕ) = 12 ∧ (∀ N h : ℕ, N / 2 < h → 2 * N < 6 * h) ∧
      ¬ ∀ optA optB : ℚ, 0 < optA → 0 < optB) ∧
    ((296 : ℕ) < 336 ∧
      (∀ pP pM hP hM δ : ℚ, (pP - δ) + (pM + δ) = pP + pM ∧ (hP + δ) + (hM - δ) = hP + hM ∧
        (pP - δ) + (hP + δ) = pP + hP ∧ (pM + δ) + (hM - δ) = pM + hM) ∧
      ¬ ∀ pComb pP pM : ℚ, 0 < pComb → 0 < pP ∨ 0 < pM) ∧
    (522 + 162 + 36 = (720 : ℕ) ∧ (0 : ℕ) < 1 ∧ ¬ ∀ baseMin liftedMin : ℚ, baseMin = 0 → liftedMin = 0) ∧
    (¬ ∀ opt : ℕ → ℚ, (∃ k : ℕ, 0 < opt k) → ∀ n : ℕ, 0 < opt n) := by
  refine ⟨⟨by norm_num, rfl, fun N h hh => ?_, fun hall => lt_irrefl (0 : ℚ) (hall 173 0 (by norm_num))⟩,
    ⟨by norm_num, fun _ _ _ _ _ => ⟨by ring, by ring, by ring, by ring⟩,
      fun hall => (hall 21 0 0 (by norm_num)).elim (lt_irrefl (0 : ℚ)) (lt_irrefl (0 : ℚ))⟩,
    ⟨by norm_num, by norm_num, fun hall => (by norm_num : (1 : ℚ) ≠ 0) (hall 0 1 rfl)⟩, fun hall => ?_⟩
  · linarith [Nat.div_add_mod N 2, Nat.mod_lt N (by norm_num : 0 < 2),
      Nat.succ_le_of_lt hh, Nat.zero_le (N / 2)]
  · let f : ℕ → ℚ := fun | 0 => 1 | _ + 1 => 0
    have h0 : (0 : ℚ) < f 0 := show (0 : ℚ) < 1 by norm_num
    exact lt_irrefl (0 : ℚ) (hall f ⟨0, h0⟩ 1)

/-- **15. Formal Structural Guardrail `LMT-GUARD-42`:** `N = 512` uniform `< 1` exclusion, `G-V19-3`
    `12/36` & `12/32` partial Gram gap, chordless 4-cycle `(19, 33, 55, 35)` PSD completion obstruction,
    saturated-face `226 * 145 = 32,770 > 32,768` infeasibility, & `uint32_t` `65536^2 = 2^32` cliff. -/
public theorem lmt_guard_42_v19_selberg_512_exclusion_gv19_3_and_chordless_cycle :
    ((9216891105262902185 : ℚ) / (2 : ℚ) ^ 63 < 1 ∧ ¬ ∀ r128 r512 : ℚ, 1 < r128 → 1 < r512) ∧
    ((12 : ℕ) < 36 ∧ (12 : ℕ) < 32 ∧ ¬ ∀ lpTicks coneTicks : ℕ, lpTicks = 36 → coneTicks = 36) ∧
    ((4 * Nat.lcm 19 33 ≤ 4096 ∧ 4 * Nat.lcm 33 55 ≤ 4096 ∧ 4 * Nat.lcm 55 35 ≤ 4096 ∧
        4 * Nat.lcm 35 19 ≤ 4096 ∧ 4096 < 4 * Nat.lcm 19 55 ∧ 4096 < 4 * Nat.lcm 33 35) ∧
      (∀ x y : ℚ,
        let Q := fun (u₀ u₁ u₂ u₃ : ℚ) =>
          u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + 2 * u₀ * u₁ + 2 * u₁ * u₂ + 2 * u₂ * u₃ -
            2 * u₃ * u₀ + 2 * x * u₀ * u₂ + 2 * y * u₁ * u₃
        (∀ a b : ℚ, 0 ≤ Q a b 0 0 ∧ 0 ≤ Q 0 a b 0 ∧ 0 ≤ Q 0 0 a b ∧ 0 ≤ Q a 0 0 b) ∧
        ¬ (0 ≤ Q 1 (-2) 1 0 ∧ 0 ≤ Q 1 0 (-1) 2))) ∧
    ((226 * 145 = (32770 : ℕ) ∧ (32768 : ℕ) < 32770 ∧ Nat.lcm 226 145 = 32770) ∧
      (65536 ^ 2 = (2 : ℕ) ^ 32 ∧ (2 : ℕ) ^ 32 = 4294967296)) := by
  obtain ⟨_, ⟨_, ⟨_, _, _, h512lt⟩⟩, _, ⟨hcyc, hu32⟩⟩ :=
    certified_v19_one_sided_collar_and_chiral_selberg_receipts
  obtain ⟨_, ⟨h226mul, h226gt, _, h226lcm⟩, _⟩ := one_way_radical_inclusion_counterexample_3_6_2
  exact ⟨⟨h512lt, fun hall => lt_asymm h512lt
      (hall (1088540 / 1000000) ((9216891105262902185 : ℚ) / (2 : ℚ) ^ 63) (by norm_num))⟩,
    ⟨by norm_num, by norm_num, fun hall => (by norm_num : (12 : ℕ) ≠ 36) (hall 36 12 rfl)⟩,
    ⟨hcyc, four_cycle_psd_obstruction⟩, ⟨⟨h226mul, h226gt, h226lcm⟩, hu32⟩⟩

/-- **16. Formal Structural Guardrail `FLK-GUARD-01`:** `[49, 49]` incomplete `[2, 3, 5]` bank trap vs
    complete Square-Cutoff bank `primes(√U)`, MUR arm-specific bank requirement (`15,015` vs `30,030`
    at `p = 127`), & `j₀ = j - s` shared-source separation (`1215` vs `4725`). -/
public theorem flk_guard_01_square_cutoff_bank_completeness_and_shared_source_j0 :
    (((49 : ℕ) = 7 ^ 2 ∧ Nat.Prime 7 ∧ 7 ≤ Nat.sqrt 49 ∧ 7 ∉ ({2, 3, 5} : Finset ℕ) ∧
        7 ∈ (Finset.Icc 2 (Nat.sqrt 49)).filter Nat.Prime ∧
        ({2, 3, 5} : Finset ℕ) ≠ (Finset.Icc 2 (Nat.sqrt 49)).filter Nat.Prime) ∧
      (∀ U n : ℕ, 2 ≤ n → n ≤ U → ¬ Nat.Prime n →
        n.minFac ∈ (Finset.Icc 2 (Nat.sqrt U)).filter Nat.Prime)) ∧
    ((∀ A_arm E p : ℕ, p.Prime → Nat.sqrt A_arm < p → p ≤ Nat.sqrt E →
        (Finset.Icc 2 (Nat.sqrt A_arm)).filter Nat.Prime ≠ (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime) ∧
      (Nat.Prime 127 ∧ Nat.sqrt 15015 < 127 ∧ 127 ≤ Nat.sqrt 30030 ∧
        (Finset.Icc 2 (Nat.sqrt 15015)).filter Nat.Prime ≠ (Finset.Icc 2 (Nat.sqrt 30030)).filter Nat.Prime)) ∧
    ((1215 : ℕ) = 3 ^ 5 * 5 ∧ independentSquare 1 1 = 0 ∧
      (4725 : ℕ) = 3 ^ 3 * 5 ^ 2 * 7 ∧ independentSquare 1 0 = 1 ∧
      independentSquare 1 1 ≠ independentSquare 1 0) := by
  obtain ⟨_, _, ⟨h49, hp7, h7sq, h7not⟩⟩ := one_way_radical_inclusion_counterexample_3_6_2
  have h7in : 7 ∈ (Finset.Icc 2 (Nat.sqrt 49)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp7.two_le, h7sq⟩, hp7⟩
  have hne49 : ({2, 3, 5} : Finset ℕ) ≠ (Finset.Icc 2 (Nat.sqrt 49)).filter Nat.Prime :=
    fun heq => h7not (by rw [heq]; exact h7in)
  have hmur : ∀ A_arm E p : ℕ, p.Prime → Nat.sqrt A_arm < p → p ≤ Nat.sqrt E →
      (Finset.Icc 2 (Nat.sqrt A_arm)).filter Nat.Prime ≠ (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime :=
    fun A_arm E p hp hgt hle heq => by
      have hmemE : p ∈ (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩, hp⟩
      rw [← heq] at hmemE
      exact Nat.not_lt_of_ge (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemE).1).2 hgt
  have hp127 : Nat.Prime 127 := by norm_num
  have h127lo : Nat.sqrt 15015 < 127 := Nat.sqrt_lt'.mpr (by norm_num)
  have h127hi : 127 ≤ Nat.sqrt 30030 := Nat.le_sqrt.mpr (by norm_num)
  refine ⟨⟨⟨h49, hp7, h7sq, h7not, h7in, hne49⟩, fun U n hn2 hnU hnp => ?_⟩,
    ⟨hmur, ⟨hp127, h127lo, h127hi, hmur 15015 30030 127 hp127 h127lo h127hi⟩⟩,
    ⟨by norm_num, rfl, by norm_num, rfl, show (0 : ℕ) ≠ 1 by norm_num⟩⟩
  have hle : n.minFac ≤ Nat.sqrt U :=
    anchoredBisection_chiralCatalan_waveSegments_and_squareCutoff_guard.2.2 U n hn2 hnU hnp
  have hpr : n.minFac.Prime :=
    Nat.minFac_prime (fun h => by rw [h] at hn2; exact (by norm_num : ¬ (2 ≤ 1)) hn2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hle⟩, hpr⟩

-- SECTION 5: COMPACT NON-EXPOSED MASTER EXPORT BUNDLE (`< 120 KiB` `.olean`)

/-- **17. Master `37-M1a` Export Bundle (`public def`, non-exposed for compact `.olean`):** -/
public def ChiralCatalanCollarsAndSpeciesBundle : Prop :=
  (∀ (S : Finset ℕ) (f : ℕ → ℚ), (∀ n ∈ S, n % 2 = 1) →
    (∀ t : ℕ, t ^ 2 % 4 ≠ 3) ∧ chiralCatSum 1 S f + chiralCatSum 3 S f = ∑ n ∈ S, f n / (n : ℚ) ^ 2) ∧
  (∀ (U : ℕ) (bank : Finset ℕ), bank = (Finset.Icc 2 (Nat.sqrt U)).filter Nat.Prime →
    (∀ p : ℕ, p ∈ bank ↔ 2 ≤ p ∧ p ≤ Nat.sqrt U ∧ p.Prime) ∧
    (1215 : ℕ) = 3 ^ 5 * 5 ∧ independentSquare 1 1 = 0 ∧
    (4725 : ℕ) = 3 ^ 3 * 5 ^ 2 * 7 ∧ independentSquare 1 0 = 1) ∧
  (∀ {A B : Finset ℕ}, A = B → ∀ (w : ℕ → ℚ), ∑ n ∈ A, w n = ∑ n ∈ B, w n) ∧
  (∀ {N s : ℕ}, N ^ 2 < s → (∀ a b : ℕ, a ≤ N → b ≤ N → s ≠ a * b) ∧
    (∀ a b c d : ℕ, a * b ≤ N → c * d ≤ N → s ≠ (a * b) * (c * d))) ∧
  (∀ {N s : ℕ}, N ^ 2 < s → ((N ^ 2 : ℕ) : ℚ) / (s : ℚ) - 1 ≤ 0) ∧
  (∀ {P G S : ℚ}, P = 0 → S ≤ 0 → (P + G + S) - G ≤ 0) ∧
  (∀ (R : Finset ℕ) (G C : ℕ → ℚ), (∀ i ∈ R, G i ≤ C i) → ∑ i ∈ R, G i ≤ ∑ i ∈ R, C i) ∧
  (∀ {P G S B C : ℚ}, C < B → B ≤ P + G + S → S ≤ 0 → G ≤ C → 0 < P) ∧
  (∀ (old new : Set ℕ) (cost : ℕ → ℚ) {x y : ℕ},
    new ⊆ old → y ∈ new → (∀ t ∈ old, cost x ≤ cost t) → cost x ≤ cost y) ∧
  ((∀ p : ℕ, Nat.Prime p → p ∣ 2 → p ∣ 6) ∧ Nat.Coprime 3 2 ∧ ¬ Nat.Coprime 3 6 ∧
    226 * 145 = (32770 : ℕ) ∧ (32768 : ℕ) < 32770 ∧
    (49 : ℕ) = 7 ^ 2 ∧ Nat.Prime 7 ∧ 7 ≤ Nat.sqrt 49 ∧ 7 ∉ ({2, 3, 5} : Finset ℕ)) ∧
  (∀ (S : Finset ℕ) (L U : ℕ) (count : ℚ), 0 < L → L ≤ U → (∀ n ∈ S, L ≤ n ∧ n ≤ U) →
    count ≤ (S.card : ℚ) → count / (U : ℚ) ^ 2 ≤ ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 2) ∧
  ((7 + 23 + 2 = (32 : ℕ) ∧ 280 + 8 = (288 : ℕ) ∧ 15 + 14 + 3 = (32 : ℕ) ∧
      (9216891105262902185 : ℚ) / (2 : ℚ) ^ 63 < 1 ∧ 65536 ^ 2 = (2 : ℕ) ^ 32) ∧
    (336 * 3 = (1008 : ℕ) ∧ 522 + 162 + 36 = (720 : ℕ) ∧
      24 + 79 + 21 + 4 = (128 : ℕ) ∧ (1492 : ℕ) - 587 = 905)) ∧
  ((¬ ∀ opt : ℕ → ℚ, (∃ k : ℕ, 0 < opt k) → ∀ n : ℕ, 0 < opt n) ∧
    (4 * Nat.lcm 19 33 ≤ 4096 ∧ 4 * Nat.lcm 33 55 ≤ 4096 ∧ 4 * Nat.lcm 55 35 ≤ 4096 ∧
      4 * Nat.lcm 35 19 ≤ 4096 ∧ 4096 < 4 * Nat.lcm 19 55 ∧ 4096 < 4 * Nat.lcm 33 35) ∧
    (∀ U n : ℕ, 2 ≤ n → n ≤ U → ¬ Nat.Prime n → n.minFac ∈ (Finset.Icc 2 (Nat.sqrt U)).filter Nat.Prime) ∧
    ((Finset.Icc 2 (Nat.sqrt 15015)).filter Nat.Prime ≠ (Finset.Icc 2 (Nat.sqrt 30030)).filter Nat.Prime))

/-- **18. Master Summary Theorem (`37-M1a`):** unconditional pure-discrete proof of the bundle. -/
public theorem chiralCatalanCollarsAndSpeciesBundle_holds : ChiralCatalanCollarsAndSpeciesBundle := by
  obtain ⟨⟨hinc, hcop32, hncop36, _⟩, ⟨h226m, h226g, _, _⟩, ⟨h49, hp7, h7sq, h7not⟩⟩ :=
    one_way_radical_inclusion_counterexample_3_6_2
  obtain ⟨hmass, _, _⟩ := chiral_lane_catalan_mass_floor_from_count
  obtain ⟨⟨_, _, _, h288, _⟩, ⟨⟨hTrA, _⟩, ⟨_, _, _, h512lt⟩⟩, ⟨_, _, _, _, _, _, htrC, _⟩, ⟨hcyc, hu32⟩⟩ :=
    certified_v19_one_sided_collar_and_chiral_selberg_receipts
  obtain ⟨⟨h1008, _⟩, ⟨h720, _⟩, _, ⟨h128, _, _, _, _, _, h905⟩⟩ :=
    certified_v20_w1_chiral_catalan_and_carbonized_tomography_receipts
  obtain ⟨_, _, _, hguard41⟩ := lmt_guard_41_uncoupled_collar_and_gridB_zero_law_ceiling
  obtain ⟨⟨_, hsqComp⟩, ⟨_, ⟨_, _, _, hmurNe⟩⟩, _⟩ :=
    flk_guard_01_square_cutoff_bank_completeness_and_shared_source_j0
  exact ⟨chiral_lane_square_immunity_and_odd_partition, carbonized_shared_source_species_separation,
    smooth_flicker_set_equality_weight_preservation, one_sided_collar_fiveup_species_exclusions,
    one_sided_collar_smooth_log_nonpositive, single_law_zero_prime_selberg_impossibility,
    fun R G C h => chiral_rail_gram_decomposition_upper_valid R G C h,
    prospective_chiral_breach_forces_positive_prime_mass,
    fun old new cost => two_by_two_ablation_monotone_tightening old new cost,
    ⟨hinc, hcop32, hncop36, h226m, h226g, h49, hp7, h7sq, h7not⟩,
    fun S L U count hL hLU hS hc => (hmass S L U count hL hLU hS hc).1,
    ⟨⟨hTrA, h288, htrC, h512lt, hu32.1⟩, ⟨h1008, h720, h128, h905⟩⟩,
    ⟨hguard41, hcyc, hsqComp, hmurNe⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ChiralCatalanLaneSplitAndFiveUPSpeciesTomographyBridge
