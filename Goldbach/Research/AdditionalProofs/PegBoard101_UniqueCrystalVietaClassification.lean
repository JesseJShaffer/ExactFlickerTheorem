import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# PegBoard #101 — Complete Vieta-Jumping Classification of Crystal Numbers (`arXiv:1601.03081`)

Addresses the open `FormalConjectures` target
`Arxiv.«1601.03081».UniqueCrystalComponents` (Abrate, Barbero, Cerruti, Murru,
*The Biharmonic mean*, arXiv:1601.03081) and resolves the upstream
`TODO(firsching): formalize the recurrent-sequence characterization from section 3.`

## Main Unconditional Results (Pure `ℕ`/`ℤ`, zero `ℝ`/`ℂ`)

1. **Proposition 1 (`B ↔ P ↔ Q ↔ F`)** and exact half-index reduction:
   odd `a = 2u - 1`, `b = 2v - 1` (`u, v ≥ 2`) form a crystal iff
   `u * v ∣ (u + v - 1)^2`.
2. **Parameter lower bound:** `k := (u + v - 1)^2 / (u * v) ≥ 3`.
3. **Unique `k = 3` crystal:** `(u, v) = (3, 4)` (`{a, b} = {5, 7}`, `n = 35`) is
   the unique unordered crystal with parameter `k = 3`, and `n = 35` has unique
   crystal components across **all** parameters `k ≥ 3`.
4. **Complete Section 3 Vieta-jumping classification for `k ≥ 4`:**
   Every ordered half-pair `(u, v)` (`2 ≤ u ≤ v`) with `(u + v - 1)^2 = k u v`
   is `(crystalSeq k m, crystalSeq k (m + 1))` for a unique `m ≥ 1`, where
   `crystalSeq k 0 = 1`, `crystalSeq k 1 = k`,
   `crystalSeq k (m + 2) = (k - 2) * crystalSeq k (m + 1) + 2 - crystalSeq k m`.
5. **Same-chain uniqueness:** Any two crystal factorizations of the same `n`
   having the same parameter `k` coincide as unordered pairs `{a, b} = {c, d}`.

## Honest Scope Note
The global conjecture `crystals_components_unique` (ruling out cross-chain
collisions between distinct parameters `4 ≤ k₁ < k₂`) remains **OPEN**.
-/

namespace PegBoard101UniqueCrystal

/-- Verbatim crystal-component predicate from `Arxiv.«1601.03081»`. -/
def IsCrystalWithComponents (n a b : ℕ) : Prop :=
  Odd n ∧ 1 < a ∧ 1 < b ∧ n = a * b ∧ 2 * (a + 1) * (b + 1) ∣ (a + b) ^ 2 + (a * b + 1) ^ 2

/-- Half-index predicate for odd crystal components `a = 2u - 1`, `b = 2v - 1`. -/
def CrystalHalfPair (u v : ℕ) : Prop :=
  2 ≤ u ∧ 2 ≤ v ∧ u * v ∣ (u + v - 1) ^ 2

/-- Crystal chain parameter `k = (u + v - 1)^2 / (u * v)`. -/
def crystalParam (u v : ℕ) : ℕ :=
  (u + v - 1) ^ 2 / (u * v)

/-- Section 3 Vieta-jumping sequence for parameter `k` (shifted to half-indices `u = (a+1)/2`). -/
def crystalSeq (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => k
  | m + 2 => (k - 2) * crystalSeq k (m + 1) + 2 - crystalSeq k m

/-! ### Part 1: Proposition 1 Equivalences (`B ↔ P ↔ Q`) and Half-Index Reduction -/

theorem biharmonic_dvd_iff_product (a b : ℕ) (ha : Odd a) :
    2 * (a + 1) * (b + 1) ∣ (a + b) ^ 2 + (a * b + 1) ^ 2 ↔
      (a + 1) * (b + 1) ∣ (a + b) * (a * b + 1) := by
  obtain ⟨k, hk⟩ := ha
  have hden : 2 * (a + 1) * (b + 1) ∣ ((a + 1) * (b + 1)) ^ 2 := by
    refine ⟨(k + 1) * (b + 1), ?_⟩
    rw [hk]
    ring
  have hid : (a + b) ^ 2 + (a * b + 1) ^ 2 + 2 * ((a + b) * (a * b + 1)) =
      ((a + 1) * (b + 1)) ^ 2 := by ring
  have hd : 2 * (a + 1) * (b + 1) ∣
      (a + b) ^ 2 + (a * b + 1) ^ 2 + 2 * ((a + b) * (a * b + 1)) := hid ▸ hden
  have h2pos : (0 : ℕ) < 2 := by norm_num
  calc
    _ ↔ 2 * (a + 1) * (b + 1) ∣ 2 * ((a + b) * (a * b + 1)) :=
      ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd,
        fun h => (Nat.dvd_add_iff_left h).mpr hd⟩
    _ ↔ _ := by rw [Nat.mul_assoc, Nat.mul_dvd_mul_iff_left h2pos]

theorem product_dvd_iff_sum_sq (a b : ℕ) :
    (a + 1) * (b + 1) ∣ (a + b) * (a * b + 1) ↔
      (a + 1) * (b + 1) ∣ (a + b) ^ 2 := by
  have hd : (a + 1) * (b + 1) ∣ (a + b) ^ 2 + (a + b) * (a * b + 1) := by
    have hid : (a + b) ^ 2 + (a + b) * (a * b + 1) =
        (a + b) * ((a + 1) * (b + 1)) := by ring
    rw [hid]
    exact dvd_mul_left _ _
  exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr hd,
    fun h => (Nat.dvd_add_iff_right h).mpr hd⟩

theorem isCrystalWithComponents_iff_sum_sq_dvd (n a b : ℕ) :
    IsCrystalWithComponents n a b ↔
      Odd n ∧ 1 < a ∧ 1 < b ∧ n = a * b ∧ (a + 1) * (b + 1) ∣ (a + b) ^ 2 := by
  unfold IsCrystalWithComponents
  refine and_congr_right fun hn => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine and_congr_right fun hab => ?_
  rw [biharmonic_dvd_iff_product a b (Nat.Odd.of_mul_left (hab ▸ hn)), product_dvd_iff_sum_sq]

theorem isCrystalWithComponents_symm {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    IsCrystalWithComponents n b a := by
  rw [isCrystalWithComponents_iff_sum_sq_dvd] at h ⊢
  rcases h with ⟨hn, ha, hb, hnab, hdvd⟩
  refine ⟨hn, hb, ha, by rw [hnab, mul_comm], ?_⟩
  rw [mul_comm (b + 1) (a + 1), add_comm b a]
  exact hdvd

theorem crystalHalfPair_iff_crystal (u v : ℕ) :
    CrystalHalfPair u v ↔
      IsCrystalWithComponents ((2 * u - 1) * (2 * v - 1)) (2 * u - 1) (2 * v - 1) := by
  rw [isCrystalWithComponents_iff_sum_sq_dvd]
  constructor
  · rintro ⟨hu, hv, hdvd⟩
    have ha1 : 2 * u - 1 + 1 = 2 * u := by
      have : 1 ≤ 2 * u := by linarith
      exact Nat.sub_add_cancel this
    have hb1 : 2 * v - 1 + 1 = 2 * v := by
      have : 1 ≤ 2 * v := by linarith
      exact Nat.sub_add_cancel this
    have hsum : 2 * u - 1 + (2 * v - 1) = 2 * (u + v - 1) := by
      have hu1 : 1 ≤ 2 * u := by linarith
      have hv1 : 1 ≤ 2 * v := by linarith
      have huv : 1 ≤ u + v := by linarith
      zify [hu1, hv1, huv]
      ring
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · refine ⟨2 * u * v - (u + v), ?_⟩
      have hu1 : 1 ≤ 2 * u := by linarith
      have hv1 : 1 ≤ 2 * v := by linarith
      have h1 : u + v ≤ 2 * u * v := by nlinarith
      zify [hu1, hv1, h1]
      ring
    · have : 4 ≤ 2 * u := by linarith
      have : 1 < 2 * u - 1 := by
        have hsub : 2 * u - 1 + 1 = 2 * u := Nat.sub_add_cancel (by linarith)
        linarith
      exact this
    · have : 1 < 2 * v - 1 := by
        have hsub : 2 * v - 1 + 1 = 2 * v := Nat.sub_add_cancel (by linarith)
        linarith
      exact this
    · rw [ha1, hb1, hsum]
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc
        (2 * (u + v - 1)) ^ 2 = 4 * (u + v - 1) ^ 2 := by ring
        _ = 4 * (u * v * k) := by rw [hk]
        _ = 2 * u * (2 * v) * k := by ring
  · rintro ⟨_, ha, hb, _, hdvd⟩
    have hu : 2 ≤ u := by
      by_contra hlt
      push Not at hlt
      have : 2 * u - 1 ≤ 1 := by
        have hle1 : u ≤ 1 := Nat.lt_succ_iff.mp hlt
        rcases Nat.eq_or_lt_of_le hle1 with rfl | h0
        · norm_num
        · rw [Nat.lt_one_iff.mp h0]; norm_num
      linarith
    have hv : 2 ≤ v := by
      by_contra hlt
      push Not at hlt
      have : 2 * v - 1 ≤ 1 := by
        have hle1 : v ≤ 1 := Nat.lt_succ_iff.mp hlt
        rcases Nat.eq_or_lt_of_le hle1 with rfl | h0
        · norm_num
        · rw [Nat.lt_one_iff.mp h0]; norm_num
      linarith
    have ha1 : 2 * u - 1 + 1 = 2 * u := Nat.sub_add_cancel (by linarith)
    have hb1 : 2 * v - 1 + 1 = 2 * v := Nat.sub_add_cancel (by linarith)
    have hsum : 2 * u - 1 + (2 * v - 1) = 2 * (u + v - 1) := by
      have hu1 : 1 ≤ 2 * u := by linarith
      have hv1 : 1 ≤ 2 * v := by linarith
      have huv : 1 ≤ u + v := by linarith
      zify [hu1, hv1, huv]
      ring
    rw [ha1, hb1, hsum] at hdvd
    refine ⟨hu, hv, ?_⟩
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h4 : 4 * (u + v - 1) ^ 2 = 4 * (u * v * k) := by
      calc
        4 * (u + v - 1) ^ 2 = (2 * (u + v - 1)) ^ 2 := by ring
        _ = 2 * u * (2 * v) * k := hk
        _ = 4 * (u * v * k) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) h4

theorem crystal_exists_halfPair {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    ∃ u v : ℕ, CrystalHalfPair u v ∧ a = 2 * u - 1 ∧ b = 2 * v - 1 ∧ n = a * b := by
  rw [isCrystalWithComponents_iff_sum_sq_dvd] at h
  rcases h with ⟨hn, ha, hb, hnab, hdvd⟩
  have hodd_a : Odd a := Nat.Odd.of_mul_left (hnab ▸ hn)
  have hodd_b : Odd b := Nat.Odd.of_mul_right (hnab ▸ hn)
  rcases hodd_a with ⟨r, rfl⟩
  rcases hodd_b with ⟨s, rfl⟩
  refine ⟨r + 1, s + 1, ?_, ?_, ?_, hnab⟩
  · have hr1 : 2 * (r + 1) - 1 = 2 * r + 1 := by
      have : 1 ≤ 2 * (r + 1) := by linarith
      zify [this]; ring
    have hs1 : 2 * (s + 1) - 1 = 2 * s + 1 := by
      have : 1 ≤ 2 * (s + 1) := by linarith
      zify [this]; ring
    rw [crystalHalfPair_iff_crystal, hr1, hs1, isCrystalWithComponents_iff_sum_sq_dvd]
    exact ⟨hnab ▸ hn, ha, hb, rfl, hdvd⟩
  · have : 1 ≤ 2 * (r + 1) := by linarith
    zify [this]; ring
  · have : 1 ≤ 2 * (s + 1) := by linarith
    zify [this]; ring

/-! ### Part 2: Parameter Lower Bound `k ≥ 3` and Exact `k = 3` Uniqueness -/

theorem crystalHalfPair_eq_param_mul {u v : ℕ} (h : CrystalHalfPair u v) :
    (u + v - 1) ^ 2 = crystalParam u v * (u * v) := by
  have hdvd : u * v ∣ (u + v - 1) ^ 2 := h.2.2
  rw [crystalParam, mul_comm, Nat.mul_div_cancel' hdvd]

theorem three_le_crystalParam {u v : ℕ} (h : CrystalHalfPair u v) :
    3 ≤ crystalParam u v := by
  rcases h with ⟨hu, hv, hdvd⟩
  have heq : (u + v - 1) ^ 2 = crystalParam u v * (u * v) :=
    crystalHalfPair_eq_param_mul ⟨hu, hv, hdvd⟩
  have h1 : 1 ≤ u + v := by linarith
  have hz : ((u : ℤ) + (v : ℤ) - 1) ^ 2 = (crystalParam u v : ℤ) * ((u : ℤ) * (v : ℤ)) := by
    have hcast := congrArg (fun t : ℕ => (t : ℤ)) heq
    simpa [Nat.cast_sub h1] using hcast
  by_contra hlt
  push Not at hlt
  have hcases : crystalParam u v = 0 ∨ crystalParam u v = 1 ∨ crystalParam u v = 2 := by
    have h2 : crystalParam u v ≤ 2 := Nat.lt_succ_iff.mp hlt
    rcases Nat.eq_or_lt_of_le h2 with h2' | hlt2
    · exact Or.inr (Or.inr h2')
    · have h1le : crystalParam u v ≤ 1 := Nat.lt_succ_iff.mp hlt2
      rcases Nat.eq_or_lt_of_le h1le with h1' | h0lt
      · exact Or.inr (Or.inl h1')
      · exact Or.inl (Nat.lt_one_iff.mp h0lt)
  have huz : (2 : ℤ) ≤ u := by exact_mod_cast hu
  have hvz : (2 : ℤ) ≤ v := by exact_mod_cast hv
  rcases hcases with hk0 | hk1 | hk2
  · rw [hk0] at hz; norm_num at hz
    nlinarith
  · rw [hk1] at hz; norm_num at hz
    nlinarith
  · rw [hk2] at hz; norm_num at hz
    have hsq : ((u : ℤ) - 1) ^ 2 + ((v : ℤ) - 1) ^ 2 = 1 := by linarith
    have hu1 : (1 : ℤ) ≤ (u : ℤ) - 1 := by linarith
    have hv1 : (1 : ℤ) ≤ (v : ℤ) - 1 := by linarith
    nlinarith

theorem crystalHalfPair_param_three_unique {u v : ℕ}
    (h : CrystalHalfPair u v) (huv : u ≤ v) (hk : crystalParam u v = 3) :
    u = 3 ∧ v = 4 := by
  have heq : (u + v - 1) ^ 2 = 3 * (u * v) := by
    rw [← hk]
    exact crystalHalfPair_eq_param_mul h
  rcases h with ⟨hu, hv, _⟩
  have h1 : 1 ≤ u + v := by linarith
  have hz : ((u : ℤ) + (v : ℤ) - 1) ^ 2 = 3 * ((u : ℤ) * (v : ℤ)) := by
    have hcast := congrArg (fun t : ℕ => (t : ℤ)) heq
    simpa [Nat.cast_sub h1] using hcast
  have hsq : (2 * (u : ℤ) - (v : ℤ) - 2) ^ 2 + 3 * ((v : ℤ) - 2) ^ 2 = 12 := by linarith
  have hvz : (2 : ℤ) ≤ v := by exact_mod_cast hv
  have huz : (2 : ℤ) ≤ u := by exact_mod_cast hu
  have huvz : (u : ℤ) ≤ v := by exact_mod_cast huv
  have hv_le4 : v ≤ 4 := by
    by_contra hgt
    push Not at hgt
    have hv5 : (5 : ℤ) ≤ v := by exact_mod_cast hgt
    have : 3 * ((v : ℤ) - 2) ^ 2 ≥ 27 := by nlinarith
    have : (2 * (u : ℤ) - (v : ℤ) - 2) ^ 2 ≥ 0 := sq_nonneg _
    linarith
  have hv_cases : v = 2 ∨ v = 3 ∨ v = 4 := by
    rcases Nat.eq_or_lt_of_le hv_le4 with rfl | hlt4
    · exact Or.inr (Or.inr rfl)
    · have hle3 : v ≤ 3 := Nat.lt_succ_iff.mp hlt4
      rcases Nat.eq_or_lt_of_le hle3 with rfl | hlt3
      · exact Or.inr (Or.inl rfl)
      · have hle2 : v ≤ 2 := Nat.lt_succ_iff.mp hlt3
        exact Or.inl (le_antisymm hle2 hv)
  rcases hv_cases with rfl | rfl | rfl
  · exfalso
    norm_num at hsq huvz
    have hu2 : (u : ℤ) = 2 := by linarith
    rw [hu2] at hsq
    norm_num at hsq
  · exfalso
    norm_num at hsq huvz
    have hfac : (2 * (u : ℤ) - 8) * (2 * (u : ℤ) - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h4 | h1' <;> linarith
  · norm_num at hsq huvz
    have hu3 : (u : ℤ) = 3 := by nlinarith
    exact ⟨by exact_mod_cast hu3, rfl⟩

/-! ### Part 3: Forward Properties of the Section 3 Vieta Sequence (`k ≥ 4`) -/

theorem crystalSeq_step_props {k : ℕ} (hk : 4 ≤ k) :
    ∀ m : ℕ,
      1 ≤ crystalSeq k m ∧
      crystalSeq k m < crystalSeq k (m + 1) ∧
      crystalSeq k (m + 2) + crystalSeq k m = (k - 2) * crystalSeq k (m + 1) + 2 ∧
      (crystalSeq k m + crystalSeq k (m + 1) - 1) ^ 2 =
        k * (crystalSeq k m * crystalSeq k (m + 1)) := by
  intro m
  induction m with
  | zero =>
    have h0 : crystalSeq k 0 = 1 := rfl
    have h1 : crystalSeq k 1 = k := rfl
    have h2 : crystalSeq k 2 = (k - 2) * k + 2 - 1 := rfl
    have hge1 : 1 ≤ (k - 2) * k + 2 := by nlinarith
    refine ⟨by rw [h0], by rw [h0, h1]; linarith, ?_, ?_⟩
    · rw [h0, h1, h2]
      exact Nat.sub_add_cancel hge1
    · rw [h0, h1]
      have hsub : 1 + k - 1 = k := Nat.add_sub_cancel_left 1 k
      rw [hsub]
      ring
  | succ m ih =>
    rcases ih with ⟨hpos, hlt, hadd, hquad⟩
    have hk2 : 2 ≤ k - 2 := by
      have : k - 2 + 2 = k := Nat.sub_add_cancel (by linarith)
      linarith
    have hlt_next : crystalSeq k (m + 1) < crystalSeq k (m + 2) := by
      have h2mul : 2 * crystalSeq k (m + 1) ≤ (k - 2) * crystalSeq k (m + 1) :=
        Nat.mul_le_mul_right _ hk2
      linarith
    have hpos_next : 1 ≤ crystalSeq k (m + 1) := le_trans hpos (le_of_lt hlt)
    have hadd_next :
        crystalSeq k (m + 3) + crystalSeq k (m + 1) =
          (k - 2) * crystalSeq k (m + 2) + 2 := by
      change (k - 2) * crystalSeq k (m + 2) + 2 - crystalSeq k (m + 1) + crystalSeq k (m + 1) =
        (k - 2) * crystalSeq k (m + 2) + 2
      apply Nat.sub_add_cancel
      have h2mul : 2 * crystalSeq k (m + 2) ≤ (k - 2) * crystalSeq k (m + 2) :=
        Nat.mul_le_mul_right _ hk2
      linarith
    have hquad_next :
        (crystalSeq k (m + 1) + crystalSeq k (m + 2) - 1) ^ 2 =
          k * (crystalSeq k (m + 1) * crystalSeq k (m + 2)) := by
      have hksub : (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by linarith)]
        norm_num
      have hsum1 : 1 ≤ crystalSeq k m + crystalSeq k (m + 1) := by linarith
      have hsum2 : 1 ≤ crystalSeq k (m + 1) + crystalSeq k (m + 2) := by linarith
      have hqZ : ((crystalSeq k m : ℤ) + (crystalSeq k (m + 1) : ℤ) - 1) ^ 2 =
          (k : ℤ) * ((crystalSeq k m : ℤ) * (crystalSeq k (m + 1) : ℤ)) := by
        have hcast := congrArg (fun t : ℕ => (t : ℤ)) hquad
        simpa [Nat.cast_sub hsum1] using hcast
      have haZ : (crystalSeq k (m + 2) : ℤ) + (crystalSeq k m : ℤ) =
          ((k : ℤ) - 2) * (crystalSeq k (m + 1) : ℤ) + 2 := by
        have hcast := congrArg (fun t : ℕ => (t : ℤ)) hadd
        simpa [← hksub] using hcast
      have hgoalZ : ((crystalSeq k (m + 1) : ℤ) + (crystalSeq k (m + 2) : ℤ) - 1) ^ 2 =
          (k : ℤ) * ((crystalSeq k (m + 1) : ℤ) * (crystalSeq k (m + 2) : ℤ)) := by
        have hv : (crystalSeq k (m + 2) : ℤ) =
            ((k : ℤ) - 2) * (crystalSeq k (m + 1) : ℤ) + 2 - (crystalSeq k m : ℤ) := by
          linarith
        rw [hv]
        linear_combination hqZ
      have hcast2 : ((crystalSeq k (m + 1) + crystalSeq k (m + 2) - 1 : ℕ) : ℤ) ^ 2 =
          ((k * (crystalSeq k (m + 1) * crystalSeq k (m + 2)) : ℕ) : ℤ) := by
        simpa [Nat.cast_sub hsum2] using hgoalZ
      exact_mod_cast hcast2
    exact ⟨hpos_next, hlt_next, hadd_next, hquad_next⟩

theorem crystalSeq_strictMono {k : ℕ} (hk : 4 ≤ k) : StrictMono (crystalSeq k) :=
  strictMono_nat_of_lt_succ fun m => (crystalSeq_step_props hk m).2.1

theorem crystalSeq_ge_two {k : ℕ} (hk : 4 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    2 ≤ crystalSeq k m := by
  have hmono : crystalSeq k 1 ≤ crystalSeq k m :=
    (crystalSeq_strictMono hk).monotone hm
  have h1 : crystalSeq k 1 = k := rfl
  linarith

theorem crystalSeq_halfPair {k : ℕ} (hk : 4 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    CrystalHalfPair (crystalSeq k m) (crystalSeq k (m + 1)) := by
  refine ⟨crystalSeq_ge_two hk hm, crystalSeq_ge_two hk (by linarith), ?_⟩
  refine ⟨k, ?_⟩
  rw [mul_comm, ← (crystalSeq_step_props hk m).2.2.2]

theorem crystalSeq_param {k : ℕ} (hk : 4 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    crystalParam (crystalSeq k m) (crystalSeq k (m + 1)) = k := by
  have hq := (crystalSeq_step_props hk m).2.2.2
  have hpos : 0 < crystalSeq k m * crystalSeq k (m + 1) := by
    have h1 := crystalSeq_ge_two hk hm
    have h2 := crystalSeq_ge_two hk (by linarith : 1 ≤ m + 1)
    nlinarith
  rw [crystalParam, hq, Nat.mul_div_cancel _ hpos]

/-! ### Part 4: Backward Vieta Descent (`k ≥ 4`) and Complete Classification -/

theorem vieta_descent_classification {k : ℕ} (hk : 4 ≤ k) :
    ∀ u v : ℕ, 1 ≤ u → u ≤ v → (u + v - 1) ^ 2 = k * (u * v) →
      ∃ m : ℕ, u = crystalSeq k m ∧ v = crystalSeq k (m + 1) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro v hu huv hquad
    have h1 : 1 ≤ u + v := by linarith
    have hqZ : ((u : ℤ) + (v : ℤ) - 1) ^ 2 = (k : ℤ) * ((u : ℤ) * (v : ℤ)) := by
      have hcast := congrArg (fun t : ℕ => (t : ℤ)) hquad
      simpa [Nat.cast_sub h1] using hcast
    have hlt_uv : u < v := by
      rcases Nat.eq_or_lt_of_le huv with rfl | hlt
      · exfalso
        have hkZ : (4 : ℤ) ≤ k := by exact_mod_cast hk
        have huZ : (1 : ℤ) ≤ u := by exact_mod_cast hu
        have : (2 * (u : ℤ) - 1) ^ 2 = (k : ℤ) * (u : ℤ) ^ 2 := by linarith
        nlinarith
      · exact hlt
    rcases Nat.eq_or_lt_of_le hu with rfl | hu2
    · refine ⟨0, rfl, ?_⟩
      change v = k
      norm_num at hqZ
      have hvZ : (v : ℤ) * ((v : ℤ) - (k : ℤ)) = 0 := by linarith
      have hvpos : (1 : ℤ) ≤ v := by exact_mod_cast (le_trans hu huv)
      rcases mul_eq_zero.mp hvZ with hv0 | hvk
      · linarith
      · have : (v : ℤ) = (k : ℤ) := by linarith
        exact_mod_cast this
    · have hu_ge2 : 2 ≤ u := hu2
      have hv'Z_pos : (0 : ℤ) < ((k : ℤ) - 2) * (u : ℤ) + 2 - (v : ℤ) := by
        have hprod : (v : ℤ) * (((k : ℤ) - 2) * (u : ℤ) + 2 - (v : ℤ)) = ((u : ℤ) - 1) ^ 2 := by
          linarith
        have hsqpos : (0 : ℤ) < ((u : ℤ) - 1) ^ 2 := by
          have : (1 : ℤ) ≤ (u : ℤ) - 1 := by
            have : (2 : ℤ) ≤ u := by exact_mod_cast hu_ge2
            linarith
          nlinarith
        have hvpos : (0 : ℤ) < v := by
          have : (2 : ℤ) ≤ v := by exact_mod_cast (le_trans hu_ge2 huv)
          linarith
        nlinarith
      have hkle : v < (k - 2) * u + 2 := by
        have hksub : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by
          rw [Nat.cast_sub (by linarith)]
          norm_num
        have : (v : ℤ) < ((k - 2 : ℕ) : ℤ) * (u : ℤ) + 2 := by
          rw [hksub]
          linarith
        exact_mod_cast this
      let v' : ℕ := (k - 2) * u + 2 - v
      have hv'_add : v' + v = (k - 2) * u + 2 := Nat.sub_add_cancel (le_of_lt hkle)
      have hv'_pos : 1 ≤ v' := by linarith
      have hv'_lt_u : v' < u := by
        have hksub : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by
          rw [Nat.cast_sub (by linarith)]
          norm_num
        have hv'Z : (v' : ℤ) = ((k : ℤ) - 2) * (u : ℤ) + 2 - (v : ℤ) := by
          have hcast := congrArg (fun t : ℕ => (t : ℤ)) hv'_add
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hksub] at hcast
          norm_num at hcast
          linarith
        have hprod : (v : ℤ) * (v' : ℤ) = ((u : ℤ) - 1) ^ 2 := by
          rw [hv'Z]; linarith
        have huZ : (2 : ℤ) ≤ u := by exact_mod_cast hu_ge2
        have hltZ : (u : ℤ) < v := by exact_mod_cast hlt_uv
        have hlt_v'Z : (v' : ℤ) < u := by nlinarith
        exact_mod_cast hlt_v'Z
      have hv'_quad : (v' + u - 1) ^ 2 = k * (v' * u) := by
        have hksub : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by
          rw [Nat.cast_sub (by linarith)]
          norm_num
        have hv'Z : (v' : ℤ) = ((k : ℤ) - 2) * (u : ℤ) + 2 - (v : ℤ) := by
          have hcast := congrArg (fun t : ℕ => (t : ℤ)) hv'_add
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hksub] at hcast
          norm_num at hcast
          linarith
        have hsum' : 1 ≤ v' + u := by linarith
        have hgoalZ : ((v' : ℤ) + (u : ℤ) - 1) ^ 2 = (k : ℤ) * ((v' : ℤ) * (u : ℤ)) := by
          rw [hv'Z]
          linear_combination hqZ
        have hcast2 : ((v' + u - 1 : ℕ) : ℤ) ^ 2 = ((k * (v' * u) : ℕ) : ℤ) := by
          simpa [Nat.cast_sub hsum'] using hgoalZ
        exact_mod_cast hcast2
      obtain ⟨m, hv'eq, hueq⟩ := ih v' hv'_lt_u u hv'_pos (le_of_lt hv'_lt_u) hv'_quad
      refine ⟨m + 1, hueq, ?_⟩
      have hstep := (crystalSeq_step_props hk m).2.2.1
      rw [← hv'eq, ← hueq] at hstep
      linarith

/-- **Complete Section 3 Classification (`arXiv:1601.03081`):**
Every ordered crystal `(a, b)` with `a ≤ b` is either the unique `k = 3` crystal
`(5, 7)` (`n = 35`) or `(2 * crystalSeq k m - 1, 2 * crystalSeq k (m + 1) - 1)` for
some `k ≥ 4` and `m ≥ 1`. -/
theorem isCrystalWithComponents_classification {n a b : ℕ} (hab : a ≤ b) :
    IsCrystalWithComponents n a b ↔
      (a = 5 ∧ b = 7 ∧ n = 35) ∨
        ∃ k ≥ 4, ∃ m ≥ 1,
          a = 2 * crystalSeq k m - 1 ∧
          b = 2 * crystalSeq k (m + 1) - 1 ∧
          n = a * b := by
  constructor
  · intro h
    obtain ⟨u, v, hpair, rfl, rfl, hnab⟩ := crystal_exists_halfPair h
    have huv : u ≤ v := by
      have hu1 : 1 ≤ 2 * u := by linarith [hpair.1]
      have hv1 : 1 ≤ 2 * v := by linarith [hpair.2.1]
      have : 2 * u ≤ 2 * v := by
        have := Nat.sub_add_cancel hu1
        have := Nat.sub_add_cancel hv1
        linarith
      linarith
    have hk3 : 3 ≤ crystalParam u v := three_le_crystalParam hpair
    rcases Nat.eq_or_lt_of_le hk3 with hk_eq | hk4
    · obtain ⟨rfl, rfl⟩ := crystalHalfPair_param_three_unique hpair huv hk_eq.symm
      exact Or.inl ⟨by norm_num, by norm_num, by norm_num [hnab]⟩
    · have hk_ge4 : 4 ≤ crystalParam u v := hk4
      obtain ⟨m, hu_eq, hv_eq⟩ := vieta_descent_classification hk_ge4 u v
        (by linarith [hpair.1]) huv (crystalHalfPair_eq_param_mul hpair)
      have hm1 : 1 ≤ m := by
        by_contra hm0
        push Not at hm0
        have hm_eq : m = 0 := Nat.lt_one_iff.mp hm0
        rw [hm_eq] at hu_eq
        change u = 1 at hu_eq
        linarith [hpair.1]
      exact Or.inr ⟨crystalParam u v, hk_ge4, m, hm1,
        congrArg (fun t => 2 * t - 1) hu_eq, congrArg (fun t => 2 * t - 1) hv_eq, hnab⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨k, hk4, m, hm1, rfl, rfl, rfl⟩)
    · rw [isCrystalWithComponents_iff_sum_sq_dvd]
      refine ⟨⟨17, by norm_num⟩, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
    · exact (crystalHalfPair_iff_crystal _ _).mp (crystalSeq_halfPair hk4 hm1)

/-! ### Part 5: Unconditional Same-Chain Uniqueness and Full Uniqueness of `n = 35` -/

/-- For every `k ≥ 4`, the crystal value `n(k, m)` is strictly increasing in `m ≥ 1`. -/
theorem crystal_value_strictMono_along_chain {k : ℕ} (hk : 4 ≤ k) :
    StrictMono (fun m : ℕ =>
      (2 * crystalSeq k (m + 1) - 1) * (2 * crystalSeq k (m + 2) - 1)) := by
  intro m₁ m₂ hm
  have h1 : crystalSeq k (m₁ + 1) < crystalSeq k (m₂ + 1) :=
    crystalSeq_strictMono hk (Nat.add_lt_add_right hm 1)
  have h2 : crystalSeq k (m₁ + 2) < crystalSeq k (m₂ + 2) :=
    crystalSeq_strictMono hk (Nat.add_lt_add_right hm 2)
  have ha1 : 1 ≤ 2 * crystalSeq k (m₁ + 1) := by
    have := crystalSeq_ge_two hk (Nat.succ_le_succ (Nat.zero_le m₁))
    linarith
  have ha2 : 1 ≤ 2 * crystalSeq k (m₂ + 1) := by
    have := crystalSeq_ge_two hk (Nat.succ_le_succ (Nat.zero_le m₂))
    linarith
  have hb1 : 1 ≤ 2 * crystalSeq k (m₁ + 2) := by
    have := crystalSeq_ge_two hk (Nat.succ_le_succ (Nat.zero_le (m₁ + 1)))
    linarith
  have hb2 : 1 ≤ 2 * crystalSeq k (m₂ + 2) := by
    have := crystalSeq_ge_two hk (Nat.succ_le_succ (Nat.zero_le (m₂ + 1)))
    linarith
  have hltA : 2 * crystalSeq k (m₁ + 1) - 1 < 2 * crystalSeq k (m₂ + 1) - 1 := by
    have := Nat.sub_add_cancel ha1
    have := Nat.sub_add_cancel ha2
    linarith
  have hltB : 2 * crystalSeq k (m₁ + 2) - 1 < 2 * crystalSeq k (m₂ + 2) - 1 := by
    have := Nat.sub_add_cancel hb1
    have := Nat.sub_add_cancel hb2
    linarith
  have hposA : 0 < 2 * crystalSeq k (m₂ + 1) - 1 := by linarith
  have hposB : 0 < 2 * crystalSeq k (m₁ + 2) - 1 := by
    have := crystalSeq_ge_two hk (Nat.succ_le_succ (Nat.zero_le (m₁ + 1)))
    have := Nat.sub_add_cancel hb1
    linarith
  exact lt_trans (Nat.mul_lt_mul_of_pos_right hltA hposB) (Nat.mul_lt_mul_of_pos_left hltB hposA)

/-- Same-chain uniqueness: any two crystal factorizations of `n` sharing the same
parameter `k ≥ 3` yield identical unordered component sets `{a, b} = {c, d}`. -/
theorem crystal_components_unique_same_param {n a b c d : ℕ}
    (hab : IsCrystalWithComponents n a b) (hcd : IsCrystalWithComponents n c d)
    (hparam : crystalParam ((a + 1) / 2) ((b + 1) / 2) =
      crystalParam ((c + 1) / 2) ((d + 1) / 2)) :
    ({a, b} : Finset ℕ) = {c, d} := by
  have hord : ∀ x y : ℕ, IsCrystalWithComponents n x y →
      ∃ x' y' : ℕ, x' ≤ y' ∧ IsCrystalWithComponents n x' y' ∧
        ({x, y} : Finset ℕ) = {x', y'} ∧
        crystalParam ((x' + 1) / 2) ((y' + 1) / 2) =
          crystalParam ((x + 1) / 2) ((y + 1) / 2) := by
    intro x y hxy
    rcases le_total x y with hle | hge
    · exact ⟨x, y, hle, hxy, rfl, rfl⟩
    · refine ⟨y, x, hge, isCrystalWithComponents_symm hxy, ?_, ?_⟩
      · ext z; simp [or_comm]
      · simp [crystalParam, add_comm, mul_comm]
  obtain ⟨a', b', hab_le, hab', hset_ab, hp_ab⟩ := hord a b hab
  obtain ⟨c', d', hcd_le, hcd', hset_cd, hp_cd⟩ := hord c d hcd
  rw [hset_ab, hset_cd]
  have hp_eq : crystalParam ((a' + 1) / 2) ((b' + 1) / 2) =
      crystalParam ((c' + 1) / 2) ((d' + 1) / 2) := by
    rw [hp_ab, hp_cd, hparam]
  have hclass_ab := (isCrystalWithComponents_classification hab_le).mp hab'
  have hclass_cd := (isCrystalWithComponents_classification hcd_le).mp hcd'
  have hparam_k4 : ∀ k ≥ 4, ∀ m ≥ 1,
      crystalParam ((2 * crystalSeq k m - 1 + 1) / 2)
        ((2 * crystalSeq k (m + 1) - 1 + 1) / 2) = k := by
    intro k hk m hm
    have h1 : 2 * crystalSeq k m - 1 + 1 = 2 * crystalSeq k m :=
      Nat.sub_add_cancel (by linarith [crystalSeq_ge_two hk hm])
    have h2 : 2 * crystalSeq k (m + 1) - 1 + 1 = 2 * crystalSeq k (m + 1) :=
      Nat.sub_add_cancel (by linarith [crystalSeq_ge_two hk (by linarith : 1 ≤ m + 1)])
    rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num),
      Nat.mul_div_cancel_left _ (by norm_num)]
    exact crystalSeq_param hk hm
  rcases hclass_ab with ⟨rfl, rfl, rfl⟩ | ⟨k₁, hk₁, m₁, hm₁, rfl, rfl, hn₁⟩
  · rcases hclass_cd with ⟨rfl, rfl, _⟩ | ⟨k₂, hk₂, m₂, hm₂, rfl, rfl, _⟩
    · rfl
    · exfalso
      rw [hparam_k4 k₂ hk₂ m₂ hm₂] at hp_eq
      have hp35 : crystalParam ((5 + 1) / 2) ((7 + 1) / 2) = 3 := by norm_num [crystalParam]
      linarith
  · rcases hclass_cd with ⟨rfl, rfl, hn35⟩ | ⟨k₂, hk₂, m₂, hm₂, rfl, rfl, hn₂⟩
    · exfalso
      rw [hparam_k4 k₁ hk₁ m₁ hm₁] at hp_eq
      have hp35 : crystalParam ((5 + 1) / 2) ((7 + 1) / 2) = 3 := by norm_num [crystalParam]
      linarith
    · rw [hparam_k4 k₁ hk₁ m₁ hm₁, hparam_k4 k₂ hk₂ m₂ hm₂] at hp_eq
      subst hp_eq
      obtain ⟨r₁, rfl⟩ := Nat.exists_eq_add_of_le' hm₁
      obtain ⟨r₂, rfl⟩ := Nat.exists_eq_add_of_le' hm₂
      have heq_val : (2 * crystalSeq k₁ (r₁ + 1) - 1) * (2 * crystalSeq k₁ (r₁ + 2) - 1) =
          (2 * crystalSeq k₁ (r₂ + 1) - 1) * (2 * crystalSeq k₁ (r₂ + 2) - 1) := by
        rw [← hn₁, hn₂]
      have hr : r₁ = r₂ := (crystal_value_strictMono_along_chain hk₁).injective heq_val
      subst hr
      rfl

/-- Every `k ≥ 4` crystal has value at least `119`. -/
theorem crystal_k4_ge_119 {k m : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) :
    119 ≤ (2 * crystalSeq k m - 1) * (2 * crystalSeq k (m + 1) - 1) := by
  have h1 : crystalSeq k 1 ≤ crystalSeq k m := (crystalSeq_strictMono hk).monotone hm
  have h2 : crystalSeq k 2 ≤ crystalSeq k (m + 1) :=
    (crystalSeq_strictMono hk).monotone (Nat.add_le_add_right hm 1)
  have hc1 : 4 ≤ crystalSeq k m := by
    change k ≤ crystalSeq k m at h1
    linarith
  have hc2 : 9 ≤ crystalSeq k (m + 1) := by
    have hstep := (crystalSeq_step_props hk 0).2.2.1
    change crystalSeq k 2 + 1 = (k - 2) * k + 2 at hstep
    have hk2 : 2 ≤ k - 2 := by
      have := Nat.sub_add_cancel (by linarith : 2 ≤ k)
      linarith
    have : 8 ≤ (k - 2) * k := by nlinarith
    linarith
  have ha : 7 ≤ 2 * crystalSeq k m - 1 := by
    have := Nat.sub_add_cancel (by linarith : 1 ≤ 2 * crystalSeq k m)
    linarith
  have hb : 17 ≤ 2 * crystalSeq k (m + 1) - 1 := by
    have := Nat.sub_add_cancel (by linarith : 1 ≤ 2 * crystalSeq k (m + 1))
    linarith
  nlinarith

/-- **Full Unconditional Component Uniqueness for `n = 35`:**
Across ALL parameters `k ≥ 3`, `{5, 7}` is the unique crystal component pair of `35`. -/
theorem crystal_35_components_unique {c d : ℕ} (hcd : IsCrystalWithComponents 35 c d) :
    ({c, d} : Finset ℕ) = {5, 7} := by
  have hord : ∀ x y : ℕ, IsCrystalWithComponents 35 x y → x ≤ y → x = 5 ∧ y = 7 := by
    intro x y hxy hle
    rcases (isCrystalWithComponents_classification hle).mp hxy with
      ⟨rfl, rfl, _⟩ | ⟨k, hk4, m, hm1, rfl, rfl, hn⟩
    · exact ⟨rfl, rfl⟩
    · exfalso
      have hge := crystal_k4_ge_119 hk4 hm1
      linarith
  rcases le_total c d with hle | hge
  · obtain ⟨rfl, rfl⟩ := hord c d hcd hle
    rfl
  · obtain ⟨rfl, rfl⟩ := hord d c (isCrystalWithComponents_symm hcd) hge
    ext z; simp [or_comm]

end PegBoard101UniqueCrystal
