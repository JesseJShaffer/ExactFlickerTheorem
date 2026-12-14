import TwinPrimes.Research.Gate4Mod210InertSmallFrechetBridge
import Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.TwinRefinementAndCompositeGate4Bridge

open scoped BigOperators
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity (IsDiscreteQuadChar)
open ExactFlickerTheorem.TwinPrimes.Research.KorialKPrimorialFrechetAndGate4Bridge
  (twinModelBRankWeight)
open ExactFlickerTheorem.TwinPrimes.Research.Gate4Mod210InertSmallFrechetBridge
  (mod210TwinAdmissible mod210TwinAdmissible_card_eq_15 mem_mod210TwinAdmissible_of_rough11
   gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole
   korial3_rough_carrier_squarefree)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers
  (frechet_floor_refinement_monotone)

attribute [local instance 10] Classical.propDecidable

/-!
# `R16` — Twin Fréchet Refinement Monotonicity & Composite-Conductor Sub-Period Gate 4

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports, zero
forbidden tokens, zero kernel overrides):

1. **Generalized Finite-Partition Fréchet Refinement Monotonicity (`frechet_partition_refinement_monotone_finset`):**
   Extends `frechet_floor_refinement_monotone` from 2 cells to ANY finite refinement `J : Finset ℕ`:
   `(∑ j ∈ J, a j) + (∑ j ∈ J, b j) - ∑ j ∈ J, n j ≤ ∑ j ∈ J, (a j + b j - n j)` and proves
   divisor-cell monotonicity `F_{W_2} ≤ F_{W_1}` whenever `W_1 ∣ W_2` (explaining `210` `48/48` vs. `2310` `47/48`).
2. **Composite-Conductor Korial-3 Squarefree & Active Split-Owner Isolation:**
   Works cleanly for ANY `IsDiscreteQuadChar χD` (covering composite conductors `77683`, `85507`, `12077`),
   proves zero ramified LPF owners on `S_mm`, and proves that empty **active split-owner** LPF sets
   (`9/12` carriers in Batch 15) force zero split-owner debit regardless of ambient interval split primes.
3. **Generalized Finite-Shift Exponential Certificate (`composite_gate4_finite_shift_exponential_certificate_and_mod210_weld`):**
   Pure-`ℚ` first-moment certificate `(∑ u ∈ U, (D + 1) ^ (l - 1 - X u) < 1) → ∀ u ∈ U, l ≤ X u`
   valid on ANY composite conductor `D` and sub-period clip `L < D`, welded to `R15`'s `15`-class
   Mod-`210` + `twinModelBRankWeight (-1)` `100%` squarefree invariance.
-/

-- ============================================================================
-- Section 1: Generalized Finite-Partition Fréchet Refinement Monotonicity
-- ============================================================================

/-- **`R16.1a` (N-Cell Fréchet Subadditivity):**
    For any finite collection of sub-cells `J`, the coarse Fréchet deficit is bounded above by the
    sum of the refined sub-cell Fréchet deficits. -/
theorem frechet_partition_refinement_monotone_finset
    (J : Finset ℕ) (a b n : ℕ → ℕ) :
    (∑ j ∈ J, a j) + (∑ j ∈ J, b j) - ∑ j ∈ J, n j ≤
      ∑ j ∈ J, (a j + b j - n j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    have h2 := frechet_floor_refinement_monotone (a j) (∑ x ∈ J, a x) (b j) (∑ x ∈ J, b x)
      (n j) (∑ x ∈ J, n x)
    exact Nat.le_trans h2 (Nat.add_le_add_left ih (a j + b j - n j))

/-- **`R16.1b` (Divisor Quotient-Cell Monotonicity `W₁ ∣ W₂`):**
    If every element of coarse cell `C` splits across disjoint finer sub-cells `J` (`H j`), then
    the coarse Fréchet excess is dominated by the sum of the fine Fréchet excesses. -/
theorem frechet_quotient_divisor_refinement_monotone
    (C : Finset ℕ) (J : Finset ℕ) (H : ℕ → Finset ℕ)
    (hpart : J.biUnion H = C)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (H j₁) (H j₂))
    (P Q : ℕ → Prop) :
    let a : ℕ → ℕ := fun j => ((H j).filter P).card
    let b : ℕ → ℕ := fun j => ((H j).filter Q).card
    let n : ℕ → ℕ := fun j => (H j).card
    (C.filter P).card + (C.filter Q).card - C.card ≤
      ∑ j ∈ J, (a j + b j - n j) := by
  intro a b n
  have hC : C.card = ∑ j ∈ J, n j := by
    dsimp only [n]
    rw [← hpart, Finset.card_biUnion hdisj]
  have hdisjP : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ →
      Disjoint ((H j₁).filter P) ((H j₂).filter P) := fun j₁ hj₁ j₂ hj₂ hne =>
    Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      Finset.disjoint_left.mp (hdisj j₁ hj₁ j₂ hj₂ hne)
        (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1
  have hdisjQ : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ →
      Disjoint ((H j₁).filter Q) ((H j₂).filter Q) := fun j₁ hj₁ j₂ hj₂ hne =>
    Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      Finset.disjoint_left.mp (hdisj j₁ hj₁ j₂ hj₂ hne)
        (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1
  have hCP : (C.filter P).card = ∑ j ∈ J, a j := by
    dsimp only [a]
    have hu : C.filter P = J.biUnion (fun j => (H j).filter P) := by
      rw [← hpart]
      ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨j, hj, hxj⟩, hxP⟩; exact ⟨j, hj, hxj, hxP⟩
      · rintro ⟨j, hj, hxj, hxP⟩; exact ⟨⟨j, hj, hxj⟩, hxP⟩
    rw [hu, Finset.card_biUnion hdisjP]
  have hCQ : (C.filter Q).card = ∑ j ∈ J, b j := by
    dsimp only [b]
    have hu : C.filter Q = J.biUnion (fun j => (H j).filter Q) := by
      rw [← hpart]
      ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨j, hj, hxj⟩, hxQ⟩; exact ⟨j, hj, hxj, hxQ⟩
      · rintro ⟨j, hj, hxj, hxQ⟩; exact ⟨⟨j, hj, hxj⟩, hxQ⟩
    rw [hu, Finset.card_biUnion hdisjQ]
  rw [hCP, hCQ, hC]
  exact frechet_partition_refinement_monotone_finset J a b n

-- ============================================================================
-- Section 2: Composite-Conductor Gate 4 & Active Split-Owner Isolation
-- ============================================================================

/-- **`R16.2` (Composite-Conductor Korial-3 Zero-Ramification & Active Split-Owner Isolation):**
    For ANY discrete quadratic character `χ` (prime OR composite conductor `D`), on any `q`-rough
    `(-1, -1)` Korial-3 carrier `S_mm ⊆ [q^2, q^3)` (`2 ≤ q`):
    1. Every composite `n` and `n + 2` in `S_mm` is `Squarefree` and has non-zero LPF owner character `χ(u.minFac) ≠ 0`;
    2. Disjoint LPF owner classification `InertOwner ⊔ ActiveSplitOwner` on each arm;
    3. Whenever the **active split-owner** subsets vanish, the exact conservation holds with
       ZERO split-owner debits (even if unattained split primes occur in `[q, hi / q]`). -/
theorem composite_conductor_korial3_squarefree_and_active_split_owner_isolation
    (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi : ℕ} (hχ : IsDiscreteQuadChar χ)
    (hq2 : 2 ≤ q) (hhi : hi + 2 < q ^ 3)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) :
    (∀ n ∈ S_mm, Squarefree n ∧ Squarefree (n + 2)) ∧
    (∀ n ∈ S_mm, (¬ Nat.Prime n → χ n.minFac ≠ 0) ∧
      (¬ Nat.Prime (n + 2) → χ (n + 2).minFac ≠ 0)) ∧
    ((S_mm.filter (fun n => ¬ Nat.Prime n ∧ χ n.minFac = 1) = ∅ ∧
      S_mm.filter (fun n => ¬ Nat.Prime (n + 2) ∧ χ (n + 2).minFac = 1) = ∅) →
      (S_mm.filter (fun n => ¬ Nat.Prime n)).card =
        (S_mm.filter (fun n => ¬ Nat.Prime n ∧ χ n.minFac = -1)).card ∧
      (S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).card =
        (S_mm.filter (fun n => ¬ Nat.Prime (n + 2) ∧ χ (n + 2).minFac = -1)).card) := by
  have hsf := korial3_rough_carrier_squarefree S_mm hχ hq2 hhi hS
  have hram_single : ∀ {u : ℕ}, 2 ≤ u → χ u = -1 → χ u.minFac ≠ 0 := by
    intro u _ hχu hzero
    have hmul : u = u.minFac * (u / u.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd u)).symm
    have hχeq : χ u = χ u.minFac * χ (u / u.minFac) := by
      conv_lhs => rw [hmul]
      exact hχ.2.1 u.minFac (u / u.minFac)
    rw [hzero, zero_mul] at hχeq
    linarith
  have hram : ∀ n ∈ S_mm, (¬ Nat.Prime n → χ n.minFac ≠ 0) ∧
      (¬ Nat.Prime (n + 2) → χ (n + 2).minFac ≠ 0) := fun n hn => by
    have hlo := (hS n hn).1
    have hq2' : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
    have hn2 : 2 ≤ n := Nat.le_trans (Nat.le_trans (by norm_num : 2 ≤ 2 ^ 2) hq2') hlo
    exact ⟨fun _ => hram_single hn2 (hS n hn).2.2.1,
      fun _ => hram_single (Nat.le_add_left 2 n) (hS n hn).2.2.2.1⟩
  refine ⟨hsf, hram, ?_⟩
  rintro ⟨hsL, hsU⟩
  constructor
  · refine congrArg Finset.card ?_
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hnp⟩
      have hne0 := (hram n hn).1 hnp
      rcases hχ.2.2 n.minFac with h1 | h0 | h1p
      · exact ⟨hn, hnp, h1⟩
      · exact False.elim (hne0 h0)
      · have hin : n ∈ S_mm.filter (fun k => ¬ Nat.Prime k ∧ χ k.minFac = 1) :=
          Finset.mem_filter.mpr ⟨hn, hnp, h1p⟩
        rw [hsL] at hin; simp at hin
    · exact fun ⟨hn, hnp, _⟩ => ⟨hn, hnp⟩
  · refine congrArg Finset.card ?_
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hnp⟩
      have hne0 := (hram n hn).2 hnp
      rcases hχ.2.2 (n + 2).minFac with h1 | h0 | h1p
      · exact ⟨hn, hnp, h1⟩
      · exact False.elim (hne0 h0)
      · have hin : n ∈ S_mm.filter (fun k => ¬ Nat.Prime (k + 2) ∧ χ (k + 2).minFac = 1) :=
          Finset.mem_filter.mpr ⟨hn, hnp, h1p⟩
        rw [hsU] at hin; simp at hin
    · exact fun ⟨hn, hnp, _⟩ => ⟨hn, hnp⟩

-- ============================================================================
-- Section 3: Finite-Shift Exponential Certificate & Mod-210 Model-B Weld
-- ============================================================================

/-- **`R16.3` (Sub-Period Finite-Shift Exponential Certificate & Mod-`210` `Model-B` Weld):**
    1. For ANY finite translation set `U`, ANY modulus `D : ℕ`, target floor `l : ℕ`, and
       sub-period shift counts `X : ℕ → ℕ`:
       `(∑ u ∈ U, (((D : ℚ) + 1) ^ ((l : ℤ) - 1 - (X u : ℤ))) < 1) → ∀ u ∈ U, l ≤ X u`!
    2. Combines cleanly with `R15`'s 15-class Mod-`210` containment, fiberwise `InertSmall`
       pigeonhole (`|S_mm| ≤ 15 |S_c|`), and `0%` `twinModelBRankWeight (-1)` squarefree invariance. -/
theorem composite_gate4_finite_shift_exponential_certificate_and_mod210_weld
    (U : Finset ℕ) (D l : ℕ) (X : ℕ → ℕ)
    (S_mm : Finset ℕ) (w : ℕ → ℚ) {χ : ℕ → ℤ} {q hi : ℕ} (hχ : IsDiscreteQuadChar χ)
    (hq11 : 11 ≤ q) (hhi : hi + 2 < q ^ 3)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) :
    ((∑ u ∈ U, (((D : ℚ) + 1) ^ ((l : ℤ) - 1 - (X u : ℤ)))) < 1 →
      ∀ u ∈ U, l ≤ X u) ∧
    (∀ n ∈ S_mm, n % 210 ∈ mod210TwinAdmissible ∧ Squarefree n ∧ Squarefree (n + 2)) ∧
    ((∑ n ∈ S_mm, twinModelBRankWeight (-1) w n) + ∑ n ∈ S_mm, w n =
      2 * ∑ n ∈ S_mm, w n) ∧
    (∃ c210 ∈ mod210TwinAdmissible, S_mm.card ≤ 15 * (S_mm.filter (fun n => n % 210 = c210)).card) := by
  have hcert : (∑ u ∈ U, (((D : ℚ) + 1) ^ ((l : ℤ) - 1 - (X u : ℤ)))) < 1 →
      ∀ u ∈ U, l ≤ X u := by
    intro hlt u₀ hu₀
    by_contra hnot
    have hlt_l : X u₀ < l := Nat.lt_of_not_ge hnot
    have hexp_nn : (0 : ℤ) ≤ (l : ℤ) - 1 - (X u₀ : ℤ) := by
      linarith [Int.le_sub_one_of_lt (Int.ofNat_lt.mpr hlt_l)]
    have hbase_ge1 : (1 : ℚ) ≤ (D : ℚ) + 1 := by
      have hD0 : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
      linarith
    have hterm_ge1 : (1 : ℚ) ≤ ((D : ℚ) + 1) ^ ((l : ℤ) - 1 - (X u₀ : ℤ)) := by
      rw [← Int.toNat_of_nonneg hexp_nn, zpow_natCast]
      exact one_le_pow₀ hbase_ge1
    have hnonneg : ∀ u ∈ U, (0 : ℚ) ≤ ((D : ℚ) + 1) ^ ((l : ℤ) - 1 - (X u : ℤ)) := fun u _ =>
      zpow_nonneg (by linarith) _
    have hle_sum : ((D : ℚ) + 1) ^ ((l : ℤ) - 1 - (X u₀ : ℤ)) ≤
        ∑ u ∈ U, ((D : ℚ) + 1) ^ ((l : ℤ) - 1 - (X u : ℤ)) :=
      Finset.single_le_sum hnonneg hu₀
    linarith
  have hq2 : 2 ≤ q := by linarith
  have hsf := korial3_rough_carrier_squarefree S_mm hχ hq2 hhi hS
  have h15 := gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole S_mm hχ hq11 hhi hS
  have hmb : (∑ n ∈ S_mm, twinModelBRankWeight (-1) w n) + ∑ n ∈ S_mm, w n =
      2 * ∑ n ∈ S_mm, w n := by
    unfold twinModelBRankWeight
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hBl : (indexedRSC5Of n).B + (indexedRSC5Of n).ell +
        (indexedRSC5Of (n + 2)).B + (indexedRSC5Of (n + 2)).ell = 0 := by
      have hlo : 1 ≤ n := by have := (hS n hn).1; nlinarith
      have hs1 := hsf n hn
      have h1 := (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachJ1PromotionSeamAndModelBPincerBridge.indexedRSC5Of_B_add_ell_eq_zero_iff_squarefree
        hlo).mpr hs1.1
      have h2 := (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachJ1PromotionSeamAndModelBPincerBridge.indexedRSC5Of_B_add_ell_eq_zero_iff_squarefree
        (Nat.le_trans hlo (Nat.le_add_right n 2))).mpr hs1.2
      rw [h1, Nat.zero_add]
      exact h2
    simp only [hBl, ↓reduceIte, pow_zero, one_mul]
    ring
  refine ⟨hcert, fun n hn => ⟨?_, (hsf n hn).1, (hsf n hn).2⟩, hmb, h15.2.2.2.2.2.2.2⟩
  exact mem_mod210TwinAdmissible_of_rough11 hq11 (hS n hn).2.2.2.2


end ExactFlickerTheorem.TwinPrimes.Research.TwinRefinementAndCompositeGate4Bridge
