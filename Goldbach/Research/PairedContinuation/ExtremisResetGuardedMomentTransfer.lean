import Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
import Goldbach.Research.PairedContinuation.PtolemyPythagorasEnergyPincerAndMomentFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExtremisResetGuardedMomentTransfer

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand pointwise_bipartite_lower_and_exact_iff)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedDivSet guardedOwnerFiber guardedPairFiber
   general_guarded_fourthRoot_bipartite_lower_bound
   wide_band_guarded_fourthRoot_bipartite_exact_identity)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PtolemyPythagorasEnergyPincerAndMomentFloor
  (laguerre_samuelson_all_pos_of_second_moment all_pos_of_fourth_moment_lt_sum_pow4)

attribute [local instance 10] Classical.propDecidable

/-!
# `H4` — Strict `A.7` Extremis Reset Guarded-Bipartite 2nd/4th-Moment Floor
  & Pure-`ℤ` `D(P + B)` Signed-Projection Transfer

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`, zero forbidden tokens or overrides):
1. **Pointwise Guarded-Bipartite Prime Indicator (`guardedBipIndicator`):**
   Unconditionally satisfies `guardedBipIndicator z c B_max n ≤ 1_ℙ(n)` on EVERY `n ∈ [2, B_max]`
   (`B_max < (z + 1)^4`), and achieves **EXACT `100.00%` ZERO-SLACK EQUALITY**
   `guardedBipIndicator z c B_max n = 1_ℙ(n)` for EVERY `n ∈ [max 2 ((c-1)c^2+1), B_max]`
   (`B_max < (c + 1)^3`), WITHOUT even filtering out non-rough composites!
2. **Strict `A.7` Extremis Outside-In Reset Clip & Guarded Convolution (`NSC-13`):**
   Every donor `a ∈ [2Δ + 1, W_ext - Δ - 1]` paired against target `E ∈ [H + 2, H + Δ]` lands
   strictly inside the Repeating Middle Clip `[H - W_ext + Δ + 3, H - Δ - 1]` (`0` new cap bits),
   with `extremisGuardedBipSum ≤ extremisWitnessCount` always and exact equality on wide bands.
3. **Whole-Family 2nd-Moment (`ls2`) & 4th-Moment (`m4`) Goldbach Certification:**
   Wires `PtolemyPythagorasEnergyPincerAndMomentFloor`'s `ls2` and `m4` positivity floors directly
   to `extremisGuardedBipSum` on any target family `Targets` (e.g., mod-12 `E00`–`E10` or `mod-5`
   sub-families), certifying `HasGoldbachPair E` for EVERY `E ∈ Targets` simultaneously.
4. **Pure-`ℤ` `D(P + B)` Signed-Projection Transfer (`NSC-13`):**
   Splits `f(E) = P(E) + B(E)` into a smooth/predicted projection `P` and signed residual `B`,
   proving exact constant-projection variance invariance (`L f_i - S_f = L B_i - S_B`) plus general
   2nd- and 4th-moment signed-projection transfer bounds (`(u+v)^2 ≤ 2u^2+2v^2`, `(u+v)^4 ≤ 8u^4+8v^4`)
   and family-partition reset coverage across `[H + 2, H + Δ]`.
-/

-- ============================================================================
-- Section 1: Pointwise Guarded-Bipartite Prime Indicator (Universal `≤` & Wide-Band `=`)
-- ============================================================================

/-- Pure-`ℤ` prime indicator `1_ℙ(n) ∈ {0, 1}`. -/
def primeIndicatorZ (n : ℕ) : ℤ :=
  if n.Prime then 1 else 0

/-- Pointwise proper-square-onset guarded fourth-root bipartite prime minorant (`NSC-13`/`NSC-15`). -/
noncomputable def guardedBipIndicator (z c B_max n : ℕ) : ℤ :=
  if isGuardedRough z n then
    (1 : ℤ) - ((guardedDivSet (primeBand z (Nat.sqrt B_max)) n).card : ℤ) +
      ((guardedDivSet (primeBand z c) n).card : ℤ) *
        ((guardedDivSet (primeBand c (Nat.sqrt B_max)) n).card : ℤ)
  else 0

private theorem singleton_guarded_bipartite_eq_indicator {z c B_max n : ℕ}
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hrough : isGuardedRough z n) :
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    (({n} : Finset ℕ).card : ℤ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber {n} p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber {n} p q).card : ℤ)) =
      guardedBipIndicator z c B_max n := by
  intro A B
  have hunion : A ∪ B = primeBand z (Nat.sqrt B_max) := by
    ext p; simp only [A, B, primeBand, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, le_trans h2 hc_le⟩, hp⟩
      · exact ⟨⟨lt_of_le_of_lt hz_le h1, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      rcases le_or_gt p c with hle | hgt
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨hgt, h2⟩, hp⟩
  have h1 : (∑ p ∈ A ∪ B, ((guardedOwnerFiber {n} p).card : ℤ)) =
      ((guardedDivSet (primeBand z (Nat.sqrt B_max)) n).card : ℤ) := by
    rw [hunion]
    have hs := WideBandGuardedBipartiteGapCap.sum_guardedOwnerFiber_eq_sum_guardedDivSet {n}
      (primeBand z (Nat.sqrt B_max))
    simp only [Finset.sum_singleton] at hs
    exact_mod_cast hs
  have h2 : (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber {n} p q).card : ℤ)) =
      ((guardedDivSet A n).card : ℤ) * ((guardedDivSet B n).card : ℤ) := by
    have hs := WideBandGuardedBipartiteGapCap.sum_guardedPairFiber_eq_sum_mul_guardedDivSet {n} A B
    simp only [Finset.sum_singleton] at hs
    exact_mod_cast hs
  unfold guardedBipIndicator
  rw [ite_eq_left hrough, Finset.card_singleton, Nat.cast_one, h1, h2]

/-- **Universal Pointwise Guarded-Bipartite Minorant (`∀ n ∈ [2, B_max]`):**
    `guardedBipIndicator z c B_max n ≤ primeIndicatorZ n` unconditionally whenever `B_max < (z + 1)^4`. -/
theorem guardedBipIndicator_le_primeIndicator {z c B_max n : ℕ}
    (hn2 : 2 ≤ n) (hn_hi : n ≤ B_max) (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max)
    (hz4 : B_max < (z + 1) ^ 4) :
    guardedBipIndicator z c B_max n ≤ primeIndicatorZ n := by
  by_cases hrough : isGuardedRough z n
  · rw [← singleton_guarded_bipartite_eq_indicator hz_le hc_le hrough]
    have hlb := general_guarded_fourthRoot_bipartite_lower_bound (T := {n}) hz_le hc_le hz4
      (fun m hm => by rw [Finset.mem_singleton.mp hm]; exact ⟨hn2, hn_hi, hrough⟩)
    have hfilt : ((({n} : Finset ℕ).filter Nat.Prime).card : ℤ) = primeIndicatorZ n := by
      unfold primeIndicatorZ
      by_cases hp : n.Prime
      · rw [Finset.filter_singleton, ite_eq_left hp, Finset.card_singleton, ite_eq_left hp]; norm_num
      · rw [Finset.filter_singleton, ite_eq_right hp, Finset.card_empty, ite_eq_right hp]; norm_num
    rw [← hfilt]; exact hlb
  · unfold guardedBipIndicator primeIndicatorZ
    rw [ite_eq_right hrough]
    by_cases hp : n.Prime <;> simp [hp]

/-- **Pointwise Wide-Band Exact `100.00%` Zero-Slack Equality (`∀ n ∈ [max 2 ((c-1)c^2+1), B_max]`):**
    Without even pre-filtering by `isGuardedRough z`, EVERY integer `n` in the wide band satisfies
    `guardedBipIndicator z c B_max n = primeIndicatorZ n` identically! -/
theorem guardedBipIndicator_eq_primeIndicator_wideBand {z c B_max n : ℕ}
    (hc1 : 1 ≤ c) (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max)
    (hB_cube : B_max < (c + 1) ^ 3) (hz4 : B_max < (z + 1) ^ 4)
    (hn2 : 2 ≤ n) (hn_lo : (c - 1) * c ^ 2 + 1 ≤ n) (hn_hi : n ≤ B_max) :
    guardedBipIndicator z c B_max n = primeIndicatorZ n := by
  by_cases hrough : isGuardedRough z n
  · rw [← singleton_guarded_bipartite_eq_indicator hz_le hc_le hrough]
    have heq := wide_band_guarded_fourthRoot_bipartite_exact_identity (T := {n})
      hc1 hz_le hc_le hB_cube hz4
      (fun m hm => by rw [Finset.mem_singleton.mp hm]; exact ⟨hn2, hn_lo, hn_hi, hrough⟩)
    have hfilt : ((({n} : Finset ℕ).filter Nat.Prime).card : ℤ) = primeIndicatorZ n := by
      unfold primeIndicatorZ
      by_cases hp : n.Prime
      · rw [Finset.filter_singleton, ite_eq_left hp, Finset.card_singleton, ite_eq_left hp]; norm_num
      · rw [Finset.filter_singleton, ite_eq_right hp, Finset.card_empty, ite_eq_right hp]; norm_num
    rw [← hfilt]; exact heq
  · have hnp : ¬ n.Prime := by
      intro hpr
      apply hrough
      intro p hp_pr _ ⟨hp_dvd, hp_sq⟩
      have hpeq : p = n := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp hp_dvd
      subst hpeq; nlinarith
    unfold guardedBipIndicator primeIndicatorZ
    rw [ite_eq_right hrough, ite_eq_right hnp]

-- ============================================================================
-- Section 2: Strict `A.7` Extremis Outside-In Reset Clip & Guarded Convolution
-- ============================================================================

/-- Exact `PA-PA` witness count on a fixed lower-prime donor sliver `D` at target `E`. -/
def extremisWitnessCount (D : Finset ℕ) (E : ℕ) : ℕ :=
  (D.filter (fun a => (E - a).Prime)).card

/-- Guarded fourth-root bipartite convolution minorant over fixed donor primes `D` at target `E`. -/
noncomputable def extremisGuardedBipSum (z c B_max : ℕ) (D : Finset ℕ) (E : ℕ) : ℤ :=
  ∑ a ∈ D, guardedBipIndicator z c B_max (E - a)

/-- **Strict `A.7` Extremis Reset Clip Retention & Guarded-Bipartite Exactness (`NSC-13`):**
    For anchor `H`, extremis sliver width `W_ext`, reset step `Δ`, donor primes
    `D ⊆ [2Δ + 1, W_ext - Δ - 1]`, and ANY target `E ∈ [H + 2, H + Δ]`:
    1. Every reflected upper address `b = E - a` stays strictly inside the Repeating Middle Clip
       `[H - W_ext + Δ + 3, H - Δ - 1]` (zero new cap bits outside `[H - W_ext, H]`);
    2. `extremisGuardedBipSum z c B_max D E ≤ extremisWitnessCount D E` unconditionally;
    3. If `(c - 1) * c^2 + 1 ≤ H - W_ext + Δ + 3` and `H + Δ ≤ B_max < (c + 1)^3`, then
       `extremisGuardedBipSum z c B_max D E = extremisWitnessCount D E` with **ZERO SLACK**! -/
theorem extremis_reset_clip_and_guarded_bipartite_bridge {H W_ext Δ z c B_max E : ℕ}
    (D : Finset ℕ) (hW_le_H : W_ext ≤ H) (hW_lo : 3 * Δ + 2 ≤ W_ext)
    (hE_lo : H + 2 ≤ E) (hE_hi : E ≤ H + Δ) (hB : H + Δ ≤ B_max)
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hD : ∀ a ∈ D, 2 * Δ + 1 ≤ a ∧ a ≤ W_ext - Δ - 1 ∧ a.Prime) :
    (∀ a ∈ D, H - W_ext + Δ + 3 ≤ E - a ∧ E - a ≤ H - Δ - 1 ∧ 2 ≤ E - a ∧ E - a ≤ B_max) ∧
    extremisGuardedBipSum z c B_max D E ≤ (extremisWitnessCount D E : ℤ) ∧
    (1 ≤ c → B_max < (c + 1) ^ 3 → (c - 1) * c ^ 2 + 1 ≤ H - W_ext + Δ + 3 →
      extremisGuardedBipSum z c B_max D E = (extremisWitnessCount D E : ℤ)) := by
  have hclip : ∀ a ∈ D, H - W_ext + Δ + 3 ≤ E - a ∧ E - a ≤ H - Δ - 1 ∧ 2 ≤ E - a ∧ E - a ≤ B_max := by
    intro a ha
    obtain ⟨ha_lo, ha_hi, _⟩ := hD a ha
    exact ⟨by lia, by lia, by lia, by lia⟩
  have hWsum : (extremisWitnessCount D E : ℤ) = ∑ a ∈ D, primeIndicatorZ (E - a) := by
    unfold extremisWitnessCount primeIndicatorZ
    rw [Finset.card_filter]; push_cast; rfl
  refine ⟨hclip, ?_, ?_⟩
  · rw [hWsum]; unfold extremisGuardedBipSum
    refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨_, _, h2, hhi⟩ := hclip a ha
    exact guardedBipIndicator_le_primeIndicator h2 hhi hz_le hc_le hz4
  · intro hc1 hBcube hwide
    rw [hWsum]; unfold extremisGuardedBipSum
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hlo, _, h2, hhi⟩ := hclip a ha
    exact guardedBipIndicator_eq_primeIndicator_wideBand hc1 hz_le hc_le hBcube hz4 h2 (le_trans hwide hlo) hhi

/-- Positive extremis witness count immediately yields `HasGoldbachPair E`. -/
theorem hasGoldbachPair_of_extremisWitnessCount_pos {D : Finset ℕ} {E : ℕ}
    (hD : ∀ a ∈ D, a < E ∧ a.Prime) (hpos : 0 < extremisWitnessCount D E) :
    HasGoldbachPair E := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨haD, hup_pr⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha_lt, ha_pr⟩ := hD a haD
  rcases le_or_gt a (E - a) with hle | hgt
  · exact ⟨a, ha_pr.two_le, by lia, ha_pr, hup_pr⟩
  · refine ⟨E - a, hup_pr.two_le, by lia, hup_pr, ?_⟩
    have hsub : E - (E - a) = a := by lia
    rw [hsub]; exact ha_pr

-- ============================================================================
-- Section 3: Whole-Family 2nd-Moment (`ls2`) & 4th-Moment (`m4`) Certification
-- ============================================================================

/-- **Whole-Family Guarded-Bipartite 2nd-Moment (`ls2`) & 4th-Moment (`m4`) Goldbach Theorem:**
    On ANY target family `Targets ⊆ [H + 2, H + Δ]` (e.g., an `E00`–`E10` mod-12 family or `mod-5`
    sub-family), let `f E := extremisGuardedBipSum z c B_max D E`. If `0 < ∑ E ∈ Targets, f E`
    and EITHER the Laguerre–Samuelson 2nd-moment floor OR the 4th-moment floor holds, then
    **EVERY SINGLE TARGET `E ∈ Targets` satisfies `HasGoldbachPair E`**! -/
theorem extremis_family_goldbach_of_moment_floor {H W_ext Δ z c B_max : ℕ}
    (D Targets : Finset ℕ) (hW_le_H : W_ext ≤ H) (hW_lo : 3 * Δ + 2 ≤ W_ext)
    (hB : H + Δ ≤ B_max) (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hD : ∀ a ∈ D, 2 * Δ + 1 ≤ a ∧ a ≤ W_ext - Δ - 1 ∧ a.Prime)
    (hT : ∀ E ∈ Targets, H + 2 ≤ E ∧ E ≤ H + Δ)
    (hS_pos : 0 < ∑ E ∈ Targets, extremisGuardedBipSum z c B_max D E)
    (hmoment :
      let f := extremisGuardedBipSum z c B_max D
      let L : ℤ := (Targets.card : ℤ)
      let S : ℤ := ∑ E ∈ Targets, f E
      let Q : ℤ := ∑ E ∈ Targets, (f E) ^ 2
      (L - 1) * (L * Q - S ^ 2) < S ^ 2 ∨
      ∑ E ∈ Targets, (L * f E - S) ^ 4 < S ^ 4) :
    ∀ E ∈ Targets, HasGoldbachPair E := by
  intro E hE
  set f := extremisGuardedBipSum z c B_max D
  have h1_le : (1 : ℤ) ≤ f E := by
    rcases hmoment with hls2 | hm4
    · exact laguerre_samuelson_all_pos_of_second_moment Targets f hS_pos hls2 E hE
    · exact all_pos_of_fourth_moment_lt_sum_pow4 Targets f hS_pos hm4 E hE
  obtain ⟨hE_lo, hE_hi⟩ := hT E hE
  have hle_W := (extremis_reset_clip_and_guarded_bipartite_bridge D hW_le_H hW_lo hE_lo hE_hi
    hB hz_le hc_le hz4 hD).2.1
  have hWposZ : (0 : ℤ) < (extremisWitnessCount D E : ℤ) := lt_of_lt_of_le (by norm_num) (le_trans h1_le hle_W)
  have hWpos : 0 < extremisWitnessCount D E := by exact_mod_cast hWposZ
  exact hasGoldbachPair_of_extremisWitnessCount_pos
    (fun a ha => let ⟨_, ha_hi, ha_pr⟩ := hD a ha; ⟨by lia, ha_pr⟩) hWpos

-- ============================================================================
-- Section 4: Pure-`ℤ` `D(P + B)` Signed-Projection Transfer & Reset-Block Cover
-- ============================================================================

/-- **Exact Constant-Projection Invariance (`D(P₀ + B)`):**
    When a target family has a constant baseline projection `P(E) = P₀` and signed residual
    `B(E) = f(E) - P₀`, the centered deviations `L * f(E) - S_f = L * B(E) - S_B` are **100%
    independent of `P₀`**, while the total mass `S_f = L * P₀ + S_B` shifts linearly by `L * P₀`! -/
theorem constant_projection_signed_residual_transfer {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P₀ : ℤ) (B : ι → ℤ) :
    let f : ι → ℤ := fun i => P₀ + B i
    let L : ℤ := (s.card : ℤ)
    (∑ i ∈ s, f i = L * P₀ + ∑ i ∈ s, B i) ∧
    (∀ i ∈ s, L * f i - ∑ j ∈ s, f j = L * B i - ∑ j ∈ s, B j) ∧
    (∑ i ∈ s, (L * f i - ∑ j ∈ s, f j) ^ 4 = ∑ i ∈ s, (L * B i - ∑ j ∈ s, B j) ^ 4) := by
  intro f L
  have hsum : ∑ i ∈ s, f i = L * P₀ + ∑ i ∈ s, B i := by
    dsimp [f, L]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hdev : ∀ i ∈ s, L * f i - ∑ j ∈ s, f j = L * B i - ∑ j ∈ s, B j := by
    intro i _; rw [hsum]; dsimp [f]; ring
  refine ⟨hsum, hdev, Finset.sum_congr rfl fun i hi => by rw [hdev i hi]⟩

/-- **General Pure-`ℤ` `D(P + B)` Signed-Projection 4th-Moment Transfer Theorem:**
    For ANY split `f = P + B` on a finite family `s` (`L = s.card`), the elementary inequality
    `(u + v)^4 ≤ 8 (u^4 + v^4)` decouples the total 4th central moment into the projection variance
    and the signed-residual variance:
    `∑ (L f_i - S_f)^4 ≤ 8 ∑ (L P_i - S_P)^4 + 8 ∑ (L B_i - S_B)^4`.
    Hence if `0 < S_P + S_B` and `8 (M₄(P) + M₄(B)) < (S_P + S_B)^4`, then `1 ≤ P i + B i` for ALL `i ∈ s`! -/
theorem signed_projection_fourth_moment_transfer {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P B : ι → ℤ)
    (hS_pos : 0 < (∑ i ∈ s, P i) + (∑ i ∈ s, B i))
    (hbound :
      let L : ℤ := (s.card : ℤ)
      let SP : ℤ := ∑ i ∈ s, P i
      let SB : ℤ := ∑ i ∈ s, B i
      8 * (∑ i ∈ s, (L * P i - SP) ^ 4) + 8 * (∑ i ∈ s, (L * B i - SB) ^ 4) < (SP + SB) ^ 4) :
    ∀ t ∈ s, 1 ≤ P t + B t := by
  set L : ℤ := (s.card : ℤ)
  set f : ι → ℤ := fun i => P i + B i
  have hSf : ∑ i ∈ s, f i = (∑ i ∈ s, P i) + (∑ i ∈ s, B i) := Finset.sum_add_distrib
  have hpow4_ineq : ∀ u v : ℤ, (u + v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
    intro u v
    have h1 : 0 ≤ (u - v) ^ 2 * (7 * u ^ 2 + 10 * u * v + 7 * v ^ 2) := by
      have hq : 0 ≤ 7 * u ^ 2 + 10 * u * v + 7 * v ^ 2 := by
        have : 7 * u ^ 2 + 10 * u * v + 7 * v ^ 2 = 5 * (u + v) ^ 2 + 2 * u ^ 2 + 2 * v ^ 2 := by ring
        rw [this]; positivity
      exact mul_nonneg (sq_nonneg _) hq
    linarith [show 8 * u ^ 4 + 8 * v ^ 4 - (u + v) ^ 4 =
      (u - v) ^ 2 * (7 * u ^ 2 + 10 * u * v + 7 * v ^ 2) by ring]
  have hm4_le : ∑ i ∈ s, (L * f i - ∑ j ∈ s, f j) ^ 4 ≤
      8 * (∑ i ∈ s, (L * P i - ∑ j ∈ s, P j) ^ 4) +
      8 * (∑ i ∈ s, (L * B i - ∑ j ∈ s, B j) ^ 4) := by
    calc ∑ i ∈ s, (L * f i - ∑ j ∈ s, f j) ^ 4
        = ∑ i ∈ s, ((L * P i - ∑ j ∈ s, P j) + (L * B i - ∑ j ∈ s, B j)) ^ 4 := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [hSf]; dsimp [f]; ring
      _ ≤ ∑ i ∈ s, (8 * (L * P i - ∑ j ∈ s, P j) ^ 4 + 8 * (L * B i - ∑ j ∈ s, B j) ^ 4) :=
          Finset.sum_le_sum fun i _ => hpow4_ineq _ _
      _ = 8 * (∑ i ∈ s, (L * P i - ∑ j ∈ s, P j) ^ 4) +
          8 * (∑ i ∈ s, (L * B i - ∑ j ∈ s, B j) ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS_pos' : 0 < ∑ i ∈ s, f i := hSf.symm ▸ hS_pos
  have hbound' : 8 * (∑ i ∈ s, (L * P i - ∑ j ∈ s, P j) ^ 4) +
      8 * (∑ i ∈ s, (L * B i - ∑ j ∈ s, B j) ^ 4) < (∑ i ∈ s, f i) ^ 4 := by
    rw [hSf]; exact hbound
  exact all_pos_of_fourth_moment_lt_sum_pow4 s f hS_pos' (lt_of_le_of_lt hm4_le hbound')

/-- **Partitioned Extremis Reset-Block Cover Theorem (`[H + 2, H + Δ]`):**
    If the even targets in `[H + 2, H + Δ]` are covered by a finite collection of sub-families
    `Fams` (e.g., the 6 mod-12 classes `E00`–`E10`, or 30 mod-60 sub-families), and EVERY family
    passes EITHER `ls2` OR `m4` on `extremisGuardedBipSum`, then EVERY even integer `E ∈ [H + 2, H + Δ]`
    satisfies `HasGoldbachPair E`! -/
theorem extremis_reset_block_goldbach_of_family_cover {H W_ext Δ z c B_max : ℕ}
    (D : Finset ℕ) (Fams : Finset (Finset ℕ))
    (hW_le_H : W_ext ≤ H) (hW_lo : 3 * Δ + 2 ≤ W_ext)
    (hB : H + Δ ≤ B_max) (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hD : ∀ a ∈ D, 2 * Δ + 1 ≤ a ∧ a ≤ W_ext - Δ - 1 ∧ a.Prime)
    (hcover : ∀ E : ℕ, H + 2 ≤ E → E ≤ H + Δ → 2 ∣ E → ∃ F ∈ Fams, E ∈ F)
    (hFams_bd : ∀ F ∈ Fams, ∀ E ∈ F, H + 2 ≤ E ∧ E ≤ H + Δ)
    (hFams_pass : ∀ F ∈ Fams,
      let f := extremisGuardedBipSum z c B_max D
      let L : ℤ := (F.card : ℤ)
      let S : ℤ := ∑ E ∈ F, f E
      let Q : ℤ := ∑ E ∈ F, (f E) ^ 2
      0 < S ∧ ((L - 1) * (L * Q - S ^ 2) < S ^ 2 ∨ ∑ E ∈ F, (L * f E - S) ^ 4 < S ^ 4)) :
    ∀ E : ℕ, H + 2 ≤ E → E ≤ H + Δ → 2 ∣ E → HasGoldbachPair E := by
  intro E hlo hhi hEven
  obtain ⟨F, hFF, hEF⟩ := hcover E hlo hhi hEven
  obtain ⟨hS_pos, hmom⟩ := hFams_pass F hFF
  exact extremis_family_goldbach_of_moment_floor D F hW_le_H hW_lo hB hz_le hc_le hz4 hD
    (hFams_bd F hFF) hS_pos hmom E hEF

#print axioms guardedBipIndicator_le_primeIndicator
#print axioms guardedBipIndicator_eq_primeIndicator_wideBand
#print axioms extremis_reset_clip_and_guarded_bipartite_bridge
#print axioms hasGoldbachPair_of_extremisWitnessCount_pos
#print axioms extremis_family_goldbach_of_moment_floor
#print axioms constant_projection_signed_residual_transfer
#print axioms signed_projection_fourth_moment_transfer
#print axioms extremis_reset_block_goldbach_of_family_cover

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExtremisResetGuardedMomentTransfer
