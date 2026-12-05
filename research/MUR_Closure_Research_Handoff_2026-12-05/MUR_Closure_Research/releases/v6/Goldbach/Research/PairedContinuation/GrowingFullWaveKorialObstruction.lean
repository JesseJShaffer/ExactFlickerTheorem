module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators

/-- The entire aligned integer tile, retaining its quotient. -/
def discreteWave (W q : ℕ) : Finset ℕ := Finset.Ico (q * W) ((q + 1) * W)

def discretePrimalBlocked (W q : ℕ) : Prop :=
  ∀ n ∈ discreteWave W q, ¬ n.Prime

def discretePairedBlocked (E W q : ℕ) : Prop :=
  ∀ a ∈ discreteWave W q, ¬ (a.Prime ∧ (E - a).Prime)

def discreteWaveFits (W q P Q : ℕ) : Prop :=
  discreteWave W q ⊆ Finset.Ioo P Q

def discreteFirstBlocked (W q₀ q : ℕ) : Prop :=
  IsLeast {j | q₀ ≤ j ∧ discretePrimalBlocked W j} q

theorem card_discreteWave (W q : ℕ) : (discreteWave W q).card = W := by
  simp [discreteWave, Nat.card_Ico, Nat.add_mul]

theorem mem_discreteWave_iff_div {W q n : ℕ} (hW : 0 < W) :
    n ∈ discreteWave W q ↔ n / W = q := by
  simp only [discreteWave, Finset.mem_Ico]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hl := (Nat.le_div_iff_mul_le hW).mpr hlo
    have hh := (Nat.div_lt_iff_lt_mul hW).mpr hhi
    linarith
  · intro h
    constructor
    · apply (Nat.le_div_iff_mul_le hW).mp
      rw [h]
    · apply (Nat.div_lt_iff_lt_mul hW).mp
      rw [h]
      exact Nat.lt_succ_self q

theorem discrete_primal_implies_paired {E W q : ℕ}
    (h : discretePrimalBlocked W q) : discretePairedBlocked E W q := by
  intro a ha hp
  exact h a ha hp.1

theorem discreteWaveFits_iff {W q P Q : ℕ} (hW : 0 < W) :
    discreteWaveFits W q P Q ↔ P < q * W ∧ (q + 1) * W ≤ Q := by
  have he : 1 ≤ (q + 1) * W := by nlinarith
  have hp := Nat.sub_add_cancel he
  constructor
  · intro h
    have hf : q * W ∈ discreteWave W q :=
      Finset.mem_Ico.mpr ⟨le_rfl, by nlinarith⟩
    have hl : (q + 1) * W - 1 ∈ discreteWave W q :=
      Finset.mem_Ico.mpr ⟨Nat.le_sub_of_add_le (by nlinarith), by linarith⟩
    exact ⟨(Finset.mem_Ioo.mp (h hf)).1, by
      have hh := (Finset.mem_Ioo.mp (h hl)).2
      linarith⟩
  · rintro ⟨hlo, hhi⟩ n hn
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ioo.mpr ⟨hlo.trans_le hnlo, hnhi.trans_le hhi⟩

theorem exists_discreteWaveFits_iff (W P Q : ℕ) (hW : 0 < W) :
    (∃ q, discreteWaveFits W q P Q) ↔ (P / W + 2) * W ≤ Q := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hlo, hhi⟩ := (discreteWaveFits_iff hW).mp hq
    have hqlo := (Nat.div_lt_iff_lt_mul hW).mpr hlo
    exact (Nat.mul_le_mul_right W (by linarith : P / W + 2 ≤ q + 1)).trans hhi
  · intro h
    refine ⟨P / W + 1, (discreteWaveFits_iff hW).mpr ⟨?_, ?_⟩⟩
    · exact (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self (P / W))
    · simpa only [Nat.add_assoc, Nat.reduceAdd] using h

/-- Exact open-gap placement includes the original left endpoint phase. -/
theorem discrete_gap_phase_iff (W P Q : ℕ) (hW : 0 < W) (hPQ : P ≤ Q) :
    (∃ q, discreteWaveFits W q P Q) ↔ 2 * W - P % W ≤ Q - P := by
  rw [exists_discreteWaveFits_iff W P Q hW]
  have hm := Nat.mod_lt P hW
  have hd := Nat.div_add_mod P W
  have hs : 2 * W - P % W + P % W = 2 * W := Nat.sub_add_cancel (by linarith)
  have he : (P / W + 2) * W = P + (2 * W - P % W) := by nlinarith
  rw [he, Nat.le_sub_iff_add_le hPQ]
  constructor <;> intro h <;> simpa only [Nat.add_comm] using h

theorem discrete_gap_double_width (W P Q : ℕ) (hW : 0 < W)
    (hPQ : P ≤ Q) (hwidth : 2 * W ≤ Q - P) :
    ∃ q, discreteWaveFits W q P Q := by
  apply (discrete_gap_phase_iff W P Q hW hPQ).mpr
  exact (Nat.sub_le _ _).trans hwidth

theorem discrete_gap_113_127_width10 :
    ¬ ∃ q, discreteWaveFits 10 q 113 127 := by
  rw [exists_discreteWaveFits_iff 10 113 127 (by norm_num)]
  norm_num

theorem discrete_paired_primal_separation :
    discretePairedBlocked 46 6 1 ∧ ¬ discretePrimalBlocked 6 1 := by
  constructor
  · intro a ha hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ha
    norm_num at hlo hhi
    interval_cases a <;> norm_num at hp
  · intro h
    exact h 7 (Finset.mem_Ico.mpr (by norm_num)) (by norm_num)

private theorem factorial_corridor_composite {N k : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) :
    ¬ (N.factorial + k).Prime := by
  intro hp
  have hd : k ∣ N.factorial + k := dvd_add (Nat.dvd_factorial (by linarith) hN) (dvd_refl k)
  have hsmall : k < N.factorial + k := by linarith [Nat.factorial_pos N]
  exact ((Nat.prime_def_lt'.mp hp).2 k hk hsmall) hd

/-- A factorial corridor supplies a blocked aligned tile beyond every chosen start. -/
theorem discrete_blocked_after (W q₀ : ℕ) (hW : 0 < W) :
    ∃ q, q₀ ≤ q ∧ discretePrimalBlocked W q := by
  let N := 2 * W + q₀ * W + 2
  let B := N.factorial
  have hNB : N ≤ B := Nat.self_le_factorial N
  have hBase : q₀ * W ≤ B := by dsimp only [N] at hNB; nlinarith
  have hwidth : 2 * W ≤ (B + N + 1) - (B + 1) := by
    rw [show B + N + 1 = (B + 1) + N by ring, Nat.add_sub_cancel_left]
    dsimp only [N]
    nlinarith
  obtain ⟨q, hFit⟩ := discrete_gap_double_width W (B + 1) (B + N + 1)
    hW (by linarith) hwidth
  have hStart := ((discreteWaveFits_iff hW).mp hFit).1
  refine ⟨q, ?_, ?_⟩
  · by_contra h
    have hqle : q ≤ q₀ := (lt_of_not_ge h).le
    have hmul := Nat.mul_le_mul_right W hqle
    linarith
  · intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp (hFit hn)
    have hBn : B ≤ n := by linarith
    have hs := Nat.sub_add_cancel hBn
    have hc := factorial_corridor_composite (N := N) (k := n - B)
      (by linarith) (by linarith)
    simpa only [B, Nat.add_sub_of_le hBn] using hc

theorem discrete_first_blocked_exists (W q₀ : ℕ) (hW : 0 < W) :
    ∃ q, discreteFirstBlocked W q₀ q := by
  classical
  have h := discrete_blocked_after W q₀ hW
  exact ⟨Nat.find h, Nat.find_spec h, fun j hj => Nat.find_min' h hj⟩

/-- No fixed positive tile width has a prime in every aligned tile. -/
theorem discrete_no_fixed_width_survival (W : ℕ) (hW : 0 < W) :
    ¬ ∀ q, ∃ n ∈ discreteWave W q, n.Prime := by
  intro h
  obtain ⟨q, _, hq⟩ := discrete_blocked_after W 0 hW
  obtain ⟨n, hn, hp⟩ := h q
  exact hq n hn hp

/-- Every larger tile splits into a fixed number of aligned smaller tiles. -/
theorem discrete_nested_width_membership (w K q n : ℕ) (hw : 0 < w) :
    n ∈ discreteWave (K * w) q ↔
      ∃ i ∈ Finset.range K, n ∈ discreteWave w (q * K + i) := by
  constructor
  · intro hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    have hquotlo : q * K ≤ n / w := (Nat.le_div_iff_mul_le hw).mpr (by nlinarith)
    have hquothi : n / w < q * K + K := (Nat.div_lt_iff_lt_mul hw).mpr (by nlinarith)
    refine ⟨n / w - q * K, Finset.mem_range.mpr ?_, ?_⟩
    · have hs := Nat.sub_add_cancel hquotlo
      linarith
    · apply (mem_discreteWave_iff_div hw).mpr
      exact (Nat.add_sub_of_le hquotlo).symm
  · rintro ⟨i, hi, hn⟩
    have hiK := Finset.mem_range.mp hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩

theorem discrete_nested_width_partition (w K q : ℕ) (hw : 0 < w) :
    discreteWave (K * w) q =
      (Finset.range K).biUnion (fun i => discreteWave w (q * K + i)) := by
  ext n
  rw [discrete_nested_width_membership w K q n hw]
  exact Finset.mem_biUnion.symm

theorem discrete_wave_rows_disjoint {w i j : ℕ} (hw : 0 < w) (hij : i ≠ j) :
    Disjoint (discreteWave w i) (discreteWave w j) := by
  apply Finset.disjoint_left.mpr
  intro n hi hj
  exact hij (((mem_discreteWave_iff_div hw).mp hi).symm.trans
    ((mem_discreteWave_iff_div hw).mp hj))

theorem discrete_divisor_width_partition {w W : ℕ} (hw : 0 < w) (hd : w ∣ W)
    (q : ℕ) : discreteWave W q =
      (Finset.range (W / w)).biUnion (fun i => discreteWave w (q * (W / w) + i)) := by
  simpa only [Nat.div_mul_cancel hd] using discrete_nested_width_partition w (W / w) q hw

/-- A local transfer needs witnesses only in the subtiles of this admitted larger tile. -/
theorem discrete_local_width_transfer (w K q : ℕ) (hw : 0 < w) (hK : 0 < K)
    (P : ℕ → Prop)
    (hsmall : ∀ i ∈ Finset.range K, ∃ n ∈ discreteWave w (q * K + i), P n) :
    ∃ n ∈ discreteWave (K * w) q, P n := by
  obtain ⟨n, hn, hp⟩ := hsmall 0 (Finset.mem_range.mpr hK)
  exact ⟨n, (discrete_nested_width_membership w K q n hw).mpr
    ⟨0, Finset.mem_range.mpr hK, hn⟩, hp⟩

/-- Transfer concerns the same predicate and actual physical tiles. -/
theorem discrete_zero_miss_width_transfer {w W : ℕ} (hw : 0 < w)
    (hW : 0 < W) (hd : w ∣ W) (P : ℕ → Prop)
    (hsmall : ∀ q, ∃ n ∈ discreteWave w q, P n) :
    ∀ q, ∃ n ∈ discreteWave W q, P n := by
  obtain ⟨K, rfl⟩ := hd
  intro q
  have hK : 0 < K := Nat.pos_of_mul_pos_left hW
  obtain ⟨n, hn, hp⟩ := hsmall (q * K)
  refine ⟨n, ?_, hp⟩
  rw [Nat.mul_comm w K, discrete_nested_width_membership w K q n hw]
  exact ⟨0, Finset.mem_range.mpr hK, by simpa using hn⟩

/-- Consecutive-product widths retain the factorial ratio exactly. -/
def korialWidth (a L : ℕ) : ℕ := a.ascFactorial L

theorem korialWidth_factorial_ratio (a L : ℕ) (ha : 0 < a) :
    korialWidth a L = (a + L - 1).factorial / (a - 1).factorial := by
  exact Nat.ascFactorial_eq_div' a L ha

theorem korialWidth_extend (a L : ℕ) :
    korialWidth a L ∣ korialWidth a (L + 1) := by
  unfold korialWidth
  rw [Nat.ascFactorial_succ]
  exact dvd_mul_left _ _

theorem discrete_width_chain_instances :
    6 ∣ 24 ∧ 24 ∣ 120 ∧ 120 ∣ 720 ∧ 720 ∣ 5040 ∧
    6 ∣ 30 ∧ 30 ∣ 210 ∧ 210 ∣ 2310 ∧ korialWidth 4 4 = 840 := by
  norm_num [korialWidth, Nat.ascFactorial]

/-- Reflection is taken only inside the physical target, before natural truncation. -/
theorem discrete_reflected_interior {E W q n : ℕ} (hW : 0 < W)
    (hdiv : W ∣ E) (hframe : (q + 1) * W ≤ E)
    (hn : n ∈ Finset.Icc (q * W + 1) ((q + 1) * W - 1)) :
    E - n ∈ Finset.Icc ((E / W - q - 1) * W + 1) ((E / W - q) * W - 1) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  have hEW : E / W * W = E := Nat.div_mul_cancel hdiv
  have hq : q + 1 ≤ E / W := (Nat.le_div_iff_mul_le hW).mpr hframe
  have hsubq := Nat.sub_add_cancel (show q ≤ E / W by linarith)
  have hsubone := Nat.sub_add_cancel (show 1 ≤ E / W - q by linarith)
  have hnE : n ≤ E := hhi.trans ((Nat.sub_le _ _).trans hframe)
  have hsubn := Nat.sub_add_cancel hnE
  have hEnd : 1 ≤ (q + 1) * W := by nlinarith
  have hEndsub := Nat.sub_add_cancel hEnd
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · nlinarith
  · apply Nat.le_sub_of_add_le
    nlinarith

theorem discrete_reflection_injective (E : ℕ) :
    Set.InjOn (fun n : ℕ => E - n) {n | n ≤ E} := by
  intro a ha b hb he
  have ha' := Nat.sub_add_cancel ha
  have hb' := Nat.sub_add_cancel hb
  linarith

theorem discrete_reflected_interior_image {E W q : ℕ} (hW : 0 < W)
    (hdiv : W ∣ E) (hframe : (q + 1) * W ≤ E) :
    (Finset.Icc (q * W + 1) ((q + 1) * W - 1)).image (fun n => E - n) =
      Finset.Icc ((E / W - q - 1) * W + 1) ((E / W - q) * W - 1) := by
  have hEW : E / W * W = E := Nat.div_mul_cancel hdiv
  have hq : q + 1 ≤ E / W := (Nat.le_div_iff_mul_le hW).mpr hframe
  have hsubq := Nat.sub_add_cancel (show q ≤ E / W by linarith)
  have hsubone := Nat.sub_add_cancel (show 1 ≤ E / W - q by linarith)
  have hframe' : (E / W - q - 1 + 1) * W ≤ E := by nlinarith
  have hback : E / W - (E / W - q - 1) - 1 = q := by
    have hleft : E / W - q - 1 ≤ E / W :=
      (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    have hs := Nat.sub_add_cancel hleft
    have ht : 1 ≤ E / W - (E / W - q - 1) := by linarith
    have hu := Nat.sub_add_cancel ht
    linarith
  have hback' : E / W - (E / W - q - 1) = q + 1 := by
    have hleft : E / W - q - 1 ≤ E / W :=
      (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    have hs := Nat.sub_add_cancel hleft
    linarith
  ext n
  constructor
  · rintro hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact discrete_reflected_interior hW hdiv hframe hm
  · intro hn
    have hn' : n ∈ Finset.Icc ((E / W - q - 1) * W + 1)
        ((E / W - q - 1 + 1) * W - 1) := by
      simpa only [hsubone] using hn
    have hm := discrete_reflected_interior hW hdiv hframe' hn'
    rw [hback, hback'] at hm
    have hnE : n ≤ E := by
      have hh := (Finset.mem_Icc.mp hn).2
      have hqe : (E / W - q) * W ≤ E := by nlinarith
      exact hh.trans ((Nat.sub_le _ _).trans hqe)
    exact Finset.mem_image.mpr ⟨E - n, hm, Nat.sub_sub_self hnE⟩

theorem discrete_reflected_interior_bijective {E W q : ℕ} (hW : 0 < W)
    (hdiv : W ∣ E) (hframe : (q + 1) * W ≤ E) :
    Set.BijOn (fun n => E - n)
      (↑(Finset.Icc (q * W + 1) ((q + 1) * W - 1)) : Set ℕ)
      (↑(Finset.Icc ((E / W - q - 1) * W + 1) ((E / W - q) * W - 1)) : Set ℕ) := by
  refine ⟨fun n hn => discrete_reflected_interior hW hdiv hframe hn, ?_, ?_⟩
  · intro a ha b hb he
    have haE := (Finset.mem_Icc.mp ha).2.trans ((Nat.sub_le _ _).trans hframe)
    have hbE := (Finset.mem_Icc.mp hb).2.trans ((Nat.sub_le _ _).trans hframe)
    exact discrete_reflection_injective E haE hbE he
  · intro n hn
    have hi : n ∈ (Finset.Icc (q * W + 1) ((q + 1) * W - 1)).image (fun m => E - m) := by
      rw [discrete_reflected_interior_image hW hdiv hframe]
      exact hn
    exact Finset.mem_image.mp hi

def discreteRoughSlots (W : ℕ) : Finset ℕ :=
  (Finset.range W).filter (fun r => r.Coprime W)

theorem discrete_odd_three_owner {n : ℕ} (hn : 2 ≤ n)
    (ho : n % 2 = 1) (hd : 3 ∣ n) : n.minFac = 3 := by
  have hp := Nat.minFac_prime (by linarith : n ≠ 1)
  have hlo := hp.two_le
  have hhi := Nat.minFac_le_of_dvd (by norm_num : 2 ≤ 3) hd
  have hne : n.minFac ≠ 2 := by
    intro he
    have hz := Nat.dvd_iff_mod_eq_zero.mp ((Nat.minFac_eq_two_iff n).mp he)
    linarith
  have hgt : 2 < n.minFac := lt_of_le_of_ne hlo (Ne.symm hne)
  have hthree := Nat.succ_le_of_lt hgt
  linarith

/-- Width fourteen has two rough slots with the same least owner in every positive tile. -/
theorem discrete_width14_repeated_owner (q : ℕ) (hq : 1 ≤ q) :
    ∃ r ∈ discreteRoughSlots 14, ∃ t ∈ discreteRoughSlots 14,
      r ≠ t ∧ (14 * q + r).minFac = 3 ∧ (14 * q + t).minFac = 3 := by
  have hm := Nat.mod_lt q (by norm_num : 0 < 3)
  interval_cases hrem : q % 3
  · refine ⟨3, by norm_num [discreteRoughSlots], 9,
      by norm_num [discreteRoughSlots], by norm_num, ?_, ?_⟩
    · apply discrete_odd_three_owner (by nlinarith)
      · norm_num [Nat.add_mod, Nat.mul_mod]
      · apply Nat.dvd_iff_mod_eq_zero.mpr
        norm_num [Nat.add_mod, Nat.mul_mod, hrem]
    · apply discrete_odd_three_owner (by nlinarith)
      · norm_num [Nat.add_mod, Nat.mul_mod]
      · apply Nat.dvd_iff_mod_eq_zero.mpr
        norm_num [Nat.add_mod, Nat.mul_mod, hrem]
  · refine ⟨1, by norm_num [discreteRoughSlots], 13,
      by norm_num [discreteRoughSlots], by norm_num, ?_, ?_⟩
    · apply discrete_odd_three_owner (by nlinarith)
      · norm_num [Nat.add_mod, Nat.mul_mod]
      · apply Nat.dvd_iff_mod_eq_zero.mpr
        norm_num [Nat.add_mod, Nat.mul_mod, hrem]
    · apply discrete_odd_three_owner (by nlinarith)
      · norm_num [Nat.add_mod, Nat.mul_mod]
      · apply Nat.dvd_iff_mod_eq_zero.mpr
        norm_num [Nat.add_mod, Nat.mul_mod, hrem]
  · refine ⟨5, by norm_num [discreteRoughSlots], 11,
      by norm_num [discreteRoughSlots], by norm_num, ?_, ?_⟩
    · apply discrete_odd_three_owner (by nlinarith)
      · norm_num [Nat.add_mod, Nat.mul_mod]
      · apply Nat.dvd_iff_mod_eq_zero.mpr
        norm_num [Nat.add_mod, Nat.mul_mod, hrem]
    · apply discrete_odd_three_owner (by nlinarith)
      · norm_num [Nat.add_mod, Nat.mul_mod]
      · apply Nat.dvd_iff_mod_eq_zero.mpr
        norm_num [Nat.add_mod, Nat.mul_mod, hrem]

theorem discrete_width14_distinct_lpf_impossible :
    ¬ ∃ q, (∀ r ∈ discreteRoughSlots 14, ¬ (14 * q + r).Prime) ∧
      Set.InjOn (fun r => (14 * q + r).minFac) (discreteRoughSlots 14) := by
  rintro ⟨q, hc, hinj⟩
  by_cases hq : q = 0
  · subst q
    exact hc 3 (by norm_num [discreteRoughSlots]) (by norm_num)
  · obtain ⟨r, hr, t, ht, hne, hro, hto⟩ :=
      discrete_width14_repeated_owner q (Nat.one_le_iff_ne_zero.mpr hq)
    exact hne (hinj hr ht (hro.trans hto.symm))

noncomputable def discretePrimeAbove (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (n + 1))

private theorem discretePrimeAbove_spec (n : ℕ) :
    n < discretePrimeAbove n ∧ (discretePrimeAbove n).Prime := by
  have h := Nat.find_spec (Nat.exists_infinite_primes (n + 1))
  exact ⟨h.1, h.2⟩

noncomputable def discreteAssignedPrime (W : ℕ) : ℕ → ℕ
  | 0 => discretePrimeAbove W
  | i + 1 => discretePrimeAbove (discreteAssignedPrime W i)

theorem discreteAssignedPrime_prime (W i : ℕ) : (discreteAssignedPrime W i).Prime := by
  cases i with
  | zero => exact (discretePrimeAbove_spec W).2
  | succ i => exact (discretePrimeAbove_spec (discreteAssignedPrime W i)).2

theorem discreteAssignedPrime_strictMono (W : ℕ) : StrictMono (discreteAssignedPrime W) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (discretePrimeAbove_spec (discreteAssignedPrime W i)).1

theorem discreteAssignedPrime_above (W i : ℕ) : W < discreteAssignedPrime W i :=
  (discretePrimeAbove_spec W).1.trans_le
    ((discreteAssignedPrime_strictMono W).monotone (Nat.zero_le i))

noncomputable def discreteTileModulus (W i : ℕ) : ℕ :=
  if i = 0 then W else discreteAssignedPrime W i

noncomputable def discreteTileResidue (W i : ℕ) : ℕ :=
  if i = 0 then 0 else discreteAssignedPrime W i - (i - 1)

noncomputable def discreteTilePeriod (W : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (W + 1), discreteTileModulus W i

private theorem discreteTileModulus_pos (W i : ℕ) (hW : 0 < W) :
    0 < discreteTileModulus W i := by
  by_cases hi : i = 0
  · simpa [discreteTileModulus, hi] using hW
  · simpa [discreteTileModulus, hi] using (discreteAssignedPrime_prime W i).pos

private theorem discreteTileModulus_pairwise (W : ℕ) (hW : 0 < W) :
    Set.Pairwise (↑(Finset.range (W + 1)) : Set ℕ)
      (fun i j => (discreteTileModulus W i).Coprime (discreteTileModulus W j)) := by
  intro i _ j _ hij
  by_cases hi : i = 0
  · subst i
    have hj : j ≠ 0 := Ne.symm hij
    simp only [discreteTileModulus, hj, ite_false, ite_true, eq_self]
    exact (Nat.coprime_of_lt_prime hW.ne' (discreteAssignedPrime_above W j)
      (discreteAssignedPrime_prime W j)).symm
  · by_cases hj : j = 0
    · subst j
      simp [discreteTileModulus, hi]
      exact Nat.coprime_of_lt_prime hW.ne' (discreteAssignedPrime_above W i)
        (discreteAssignedPrime_prime W i)
    · simp only [discreteTileModulus, hi, hj, ite_false]
      exact (Nat.coprime_primes (discreteAssignedPrime_prime W i)
        (discreteAssignedPrime_prime W j)).mpr
          (fun h => hij ((discreteAssignedPrime_strictMono W).injective h))

/-- Finite CRT constructs an aligned composite tile with distinct assigned prime divisors.
These assigned divisors are not asserted to be least factors. -/
theorem discrete_crt_composite_tile (W q₀ : ℕ) (hW : 0 < W) :
    ∃ q, q₀ ≤ q ∧ ∀ r < W,
      (discreteAssignedPrime W (r + 1)).Prime ∧
      W < discreteAssignedPrime W (r + 1) ∧
      discreteAssignedPrime W (r + 1) ∣ q * W + r ∧
      discreteAssignedPrime W (r + 1) < q * W + r := by
  classical
  let z := Nat.chineseRemainderOfFinset (discreteTileResidue W) (discreteTileModulus W)
    (Finset.range (W + 1))
    (fun i _ => (discreteTileModulus_pos W i hW).ne') (discreteTileModulus_pairwise W hW)
  let L := discreteTilePeriod W
  let N := z.val + L * (q₀ * W + L + 1)
  have hL : 0 < L := Finset.prod_pos (fun i _ => discreteTileModulus_pos W i hW)
  have hLm (i : ℕ) (hi : i ∈ Finset.range (W + 1)) : discreteTileModulus W i ∣ L :=
    Finset.dvd_prod_of_mem (discreteTileModulus W) hi
  have hNmod (i : ℕ) (hi : i ∈ Finset.range (W + 1)) :
      Nat.ModEq (discreteTileModulus W i) N (discreteTileResidue W i) := by
    have hd : discreteTileModulus W i ∣ L * (q₀ * W + L + 1) := (hLm i hi).mul_right _
    exact (Nat.add_modEq_left_iff.mpr hd).trans (z.property i hi)
  have hNW : W ∣ N := by
    apply Nat.modEq_zero_iff_dvd.mp
    simpa [discreteTileModulus, discreteTileResidue] using
      hNmod 0 (Finset.mem_range.mpr (Nat.succ_pos W))
  have hLone : 1 ≤ L := hL
  have hLsq : 0 < L * L := Nat.mul_pos hL hL
  have hStartMul := Nat.mul_le_mul_right (q₀ * W) hLone
  have hNlarge : L < N := by dsimp only [N]; nlinarith [Nat.zero_le (L * (q₀ * W))]
  have hNstart : q₀ * W ≤ N := by dsimp only [N]; nlinarith [Nat.zero_le (L * L)]
  refine ⟨N / W, (Nat.le_div_iff_mul_le hW).mpr hNstart, ?_⟩
  intro r hr
  have hi : r + 1 ∈ Finset.range (W + 1) := Finset.mem_range.mpr (by linarith)
  have hp := discreteAssignedPrime_prime W (r + 1)
  have hpW := discreteAssignedPrime_above W (r + 1)
  have hpL : discreteAssignedPrime W (r + 1) ∣ L := by
    simpa only [discreteTileModulus, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ite_false] using hLm (r + 1) hi
  have hpLe : discreteAssignedPrime W (r + 1) ≤ L := Nat.le_of_dvd hL hpL
  have hmod : Nat.ModEq (discreteAssignedPrime W (r + 1))
      (N + r) (discreteAssignedPrime W (r + 1)) := by
    have h := (hNmod (r + 1) hi).add_right r
    have hs := Nat.sub_add_cancel (show r ≤ discreteAssignedPrime W (r + 1) by linarith)
    simpa only [discreteTileModulus, discreteTileResidue, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, hs] using h
  rw [Nat.div_mul_cancel hNW]
  exact ⟨hp, hpW, (hmod.dvd_iff (dvd_refl _)).mpr (dvd_refl _), by linarith⟩

theorem discrete_crt_rough_obstruction (W q₀ : ℕ) (hW : 0 < W) :
    ∃ q, q₀ ≤ q ∧
      (∀ r ∈ discreteRoughSlots W, ¬ (q * W + r).Prime) ∧
      Set.InjOn (fun r => discreteAssignedPrime W (r + 1)) (discreteRoughSlots W) ∧
      (∀ r ∈ discreteRoughSlots W, discreteAssignedPrime W (r + 1) ∣ q * W + r) := by
  obtain ⟨q, hq, h⟩ := discrete_crt_composite_tile W q₀ hW
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · intro r hr hp
    have hrW := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    obtain ⟨hs, _, hd, hlt⟩ := h r hrW
    exact ((Nat.prime_def_lt'.mp hp).2 _ hs.two_le hlt) hd
  · intro r _ t _ he
    have he' := (discreteAssignedPrime_strictMono W).injective he
    exact Nat.add_right_cancel he'
  · intro r hr
    exact (h r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).2.2.1

def discretePrefixClear (W X : ℕ) : Prop :=
  ∀ q, 1 ≤ q → (q + 1) * W ≤ X → ∃ n ∈ discreteWave W q, n.Prime

/-- One finite factorial corridor obstructs every positive width below a chosen bound. -/
theorem discrete_bounded_width_common_obstruction (B X₀ : ℕ) :
    ∃ X, X₀ ≤ X ∧ ∀ W, 0 < W → W ≤ B →
      ∃ q, 1 ≤ q ∧ (q + 1) * W ≤ X ∧ discretePrimalBlocked W q := by
  let N := 2 * B + X₀ + 2
  let A := N.factorial
  refine ⟨A + N + 1, ?_, ?_⟩
  · dsimp only [N]
    nlinarith
  · intro W hW hWB
    have hwidth : 2 * W ≤ (A + N + 1) - (A + 1) := by
      rw [show A + N + 1 = (A + 1) + N by ring, Nat.add_sub_cancel_left]
      dsimp only [N]
      nlinarith
    obtain ⟨q, hFit⟩ := discrete_gap_double_width W (A + 1) (A + N + 1)
      hW (by linarith) hwidth
    have hstart := ((discreteWaveFits_iff hW).mp hFit).1
    have hqpos : 0 < q := Nat.pos_of_mul_pos_right (by linarith : 0 < q * W)
    refine ⟨q, hqpos, ((discreteWaveFits_iff hW).mp hFit).2, ?_⟩
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp (hFit hn)
    have hAn : A ≤ n := by linarith
    have hs := Nat.sub_add_cancel hAn
    have hc := factorial_corridor_composite (N := N) (k := n - A)
      (by linarith) (by linarith)
    simpa only [A, Nat.add_sub_of_le hAn] using hc

/-- All-scale clear prefixes force unbounded widths; no sufficient growth rate is asserted. -/
theorem discrete_surviving_schedule_unbounded (width : ℕ → ℕ) (X₀ : ℕ)
    (hpos : ∀ X, X₀ ≤ X → 0 < width X)
    (hclear : ∀ X, X₀ ≤ X → discretePrefixClear (width X) X) :
    ∀ B, ∃ X, X₀ ≤ X ∧ B < width X := by
  intro B
  obtain ⟨X, hX, hblock⟩ := discrete_bounded_width_common_obstruction B X₀
  refine ⟨X, hX, ?_⟩
  by_contra h
  obtain ⟨q, hqpos, hq, hbad⟩ := hblock (width X) (hpos X hX) (le_of_not_gt h)
  obtain ⟨n, hn, hp⟩ := hclear X hX q hqpos hq
  exact hbad n hn hp

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
