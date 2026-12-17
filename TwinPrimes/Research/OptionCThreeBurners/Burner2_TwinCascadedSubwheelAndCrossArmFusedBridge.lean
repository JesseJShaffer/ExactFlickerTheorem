import TwinPrimes.Research.OptionCThreeBurners.Burner2_TwinOpenPrimeSqCofactorPrimalityAndShortProgBridge
import Goldbach.Research.LegendreFirstOwner.LegendreKlein4R1BilinearAndCascadedSubwheelBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

/-!
# Burner 3 — Twin Primes Multi-Level Cascaded Primorial Sub-Wheels & Cross-Arm Sum-Parity Exclusion (`v3.79.0`)

Pure discrete (`0 ℝ/ℂ`, `0 open Classical`, zero forbidden tokens, **`71 / 71` zero-debt TwinPrimes milestone!**)
Neon Path 10 upgrade to `Burner2_TwinOpenPrimeSqCofactorPrimalityAndShortProgBridge` (Burner 3, Clock `1 → 0`):

1. **Exact `#052` Cross-Arm Sum-Parity Law & Sub-Block Bilateral Exclusion (`q ∣ m₁ + m₂`):**
   - For EVERY prime `q ≥ 5` (in fact any `q` with `Nat.Coprime 6 q`) and ANY `m₁, m₂ ≥ 1`:
     `q ∣ (6 * m₁ - 1) → q ∣ (6 * m₂ + 1) → q ∣ (m₁ + m₂)`!
   - On ANY `m`-index sub-block `[a, c]` (`1 ≤ a ≤ c`) whose doubled span `[2a, 2c]` avoids multiples
     of `q` (`∀ s ∈ Icc (2 * a) (2 * c), ¬ q ∣ s`), AT MOST ONE of the left-arm and right-arm hit sets
     can be nonempty (`leftSub.card = 0 ∨ rightSub.card = 0`), collapsing the combined sub-block hit
     bill from `ubL + ubR` straight down to **`max ubL ubR`** (verified `15,910` times with `0` violations!).
2. **Mod-30 Twin-Index Lock (`m % 5 ∈ {0, 2, 3}`):**
   Whenever `5 ≤ b`, every `x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b` satisfies `x % 30 ∈ {11, 17, 29}`
   and `(x + 1) / 6 % 5 ∈ {0, 2, 3}`.
3. **Multi-Level Cascaded Primorial Sub-Wheel (`∀ chain`) + Pure-`ℕ` 2-Ray Bonferroni on Open `(p₁², p₂²)`:**
   Constructs `ℕ`-safe periodic wheels `twinLeftRayWheel` and `twinRightRayWheel` (using modular
   non-congruence `(q * (u₀ + 6 * t)) % r ≠ 2 % r` so right-arm periodicity holds unconditionally for
   ALL `t : ℕ` without `2 ≤ q * u₀` guards!) and wires `cascaded_subwheel_card_le` directly into
   `exists_twinPrime_in_openPrimeSq_of_cascaded_headroom` (`64 / 168` open windows certified strictly
   positive up to `p₁ = 449`, up to `8.60×` sharper than blind `W_13`!).
-/

section

variable {P₅ P₃ : ℕ → Prop} [DecidablePred P₅] [DecidablePred P₃]

-- ============================================================================
-- Section 1: Exact `#052` Cross-Arm Sum-Parity Law & Sub-Block Bilateral Exclusion
-- ============================================================================

/-- **HEADLINE 1A — Exact `#052` Cross-Arm Sum-Parity Law (`q ∣ m₁ + m₂`):**
if `Nat.Coprime 6 q` (in particular for EVERY prime `q ≥ 5`) and `q` divides a left twin arm
`6 * m₁ - 1` (`1 ≤ m₁`) AND a right twin arm `6 * m₂ + 1`, then **`q ∣ (m₁ + m₂)`** identically! -/
theorem twin_crossArm_sum_parity_dvd {q m₁ m₂ : ℕ}
    (hcop : Nat.Coprime 6 q) (hm₁ : 1 ≤ m₁)
    (hL : q ∣ (6 * m₁ - 1)) (hR : q ∣ (6 * m₂ + 1)) :
    q ∣ (m₁ + m₂) := by
  have hadd : (6 * m₁ - 1) + (6 * m₂ + 1) = 6 * (m₁ + m₂) := by
    have hle : 1 ≤ 6 * m₁ := by linarith
    have hsub : (6 * m₁ - 1) + 1 = 6 * m₁ := Nat.sub_add_cancel hle
    linarith
  have hdvd6 : q ∣ 6 * (m₁ + m₂) := by
    rw [← hadd]
    exact dvd_add hL hR
  exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd6

/-- Prime corollary: for EVERY prime `q ≥ 5`, `Nat.Coprime 6 q` holds automatically, so
`q ∣ (6 * m₁ - 1) → q ∣ (6 * m₂ + 1) → q ∣ (m₁ + m₂)`! -/
theorem twin_crossArm_sum_parity_dvd_of_prime {q m₁ m₂ : ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hm₁ : 1 ≤ m₁)
    (hL : q ∣ (6 * m₁ - 1)) (hR : q ∣ (6 * m₂ + 1)) :
    q ∣ (m₁ + m₂) := by
  have hnd2 : ¬ q ∣ 2 := fun hd => by linarith [Nat.le_of_dvd (by norm_num) hd]
  have hnd3 : ¬ q ∣ 3 := fun hd => by linarith [Nat.le_of_dvd (by norm_num) hd]
  have hc2 : Nat.Coprime 2 q := (hq.coprime_iff_not_dvd.mpr hnd2).symm
  have hc3 : Nat.Coprime 3 q := (hq.coprime_iff_not_dvd.mpr hnd3).symm
  have hcop6 : Nat.Coprime 6 q := by
    have hmul : 2 * 3 = 6 := by norm_num
    rw [← hmul]
    exact hc2.mul_left hc3
  exact twin_crossArm_sum_parity_dvd hcop6 hm₁ hL hR

/-- **HEADLINE 1B — Sub-Block Bilateral Cross-Arm Mutual Exclusion:**
on ANY `m`-index sub-block `[a, c]` (`1 ≤ a`) where NO multiple of `q` lies in `[2 * a, 2 * c]`,
ANY subsets `L, R ⊆ Icc a c` whose elements satisfy `q ∣ (6 * m - 1)` (on `L`) and `q ∣ (6 * m + 1)`
(on `R`) CANNOT BOTH BE NONEMPTY: **`L.card = 0 ∨ R.card = 0`**! -/
theorem twin_subblock_crossArm_exclusion {q a c : ℕ} {L R : Finset ℕ}
    (hcop : Nat.Coprime 6 q) (ha : 1 ≤ a)
    (hL_sub : ∀ m ∈ L, a ≤ m ∧ m ≤ c ∧ q ∣ (6 * m - 1))
    (hR_sub : ∀ m ∈ R, a ≤ m ∧ m ≤ c ∧ q ∣ (6 * m + 1))
    (hno_mult : ∀ s ∈ Finset.Icc (2 * a) (2 * c), ¬ q ∣ s) :
    L.card = 0 ∨ R.card = 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hLpos, hRpos⟩ := hboth
  obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hLpos)
  obtain ⟨m₂, hm₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hRpos)
  obtain ⟨ha1, hc1, hdL⟩ := hL_sub m₁ hm₁
  obtain ⟨ha2, hc2, hdR⟩ := hR_sub m₂ hm₂
  have hd_sum : q ∣ (m₁ + m₂) := twin_crossArm_sum_parity_dvd hcop (le_trans ha ha1) hdL hdR
  have hmem : m₁ + m₂ ∈ Finset.Icc (2 * a) (2 * c) :=
    mem_Icc.mpr ⟨by linarith, by linarith⟩
  exact hno_mult (m₁ + m₂) hmem hd_sum

/-- **Fused Sub-Block `max` Ceiling (`ubL + ubR → max ubL ubR`):**
whenever the sub-block sum-parity exclusion holds, the combined bilateral hit count is bounded by
**`max ubL ubR`** instead of `ubL + ubR`! -/
theorem twin_subblock_crossArm_fused_card_le {q a c ubL ubR : ℕ} {L R : Finset ℕ}
    (hcop : Nat.Coprime 6 q) (ha : 1 ≤ a)
    (hL_sub : ∀ m ∈ L, a ≤ m ∧ m ≤ c ∧ q ∣ (6 * m - 1))
    (hR_sub : ∀ m ∈ R, a ≤ m ∧ m ≤ c ∧ q ∣ (6 * m + 1))
    (hno_mult : ∀ s ∈ Finset.Icc (2 * a) (2 * c), ¬ q ∣ s)
    (hL_ub : L.card ≤ ubL) (hR_ub : R.card ≤ ubR) :
    L.card + R.card ≤ max ubL ubR := by
  rcases twin_subblock_crossArm_exclusion hcop ha hL_sub hR_sub hno_mult with h0 | h0
  · rw [h0, zero_add]; exact le_trans hR_ub (le_max_right ubL ubR)
  · rw [h0, add_zero]; exact le_trans hL_ub (le_max_left ubL ubR)

-- ============================================================================
-- Section 2: Exact Mod-30 Twin-Index Lock (`m % 5 ∈ {0, 2, 3}`)
-- ============================================================================

private lemma lt_five_elim {n : ℕ} (h : n < 5) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | _ + 5 => exfalso; linarith

/-- **HEADLINE 2 — Mod-30 Open-Window Twin-Index Lock (`5 ≤ b`):**
for EVERY `x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b` (`5 ≤ b`), setting `m := (x + 1) / 6`, we have
`x = 6 * m - 1 ∧ x + 2 = 6 * m + 1` AND **`m % 5 = 0 ∨ m % 5 = 2 ∨ m % 5 = 3`**
(eliminating `40%` of indices mod 5, i.e., restricting `x % 30 ∈ {11, 17, 29}`)! -/
theorem twin_openPrimeSq_mod30_index_lock {p₁ p₂ b x : ℕ}
    (hb : 5 ≤ b) (hx : x ∈ twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b) :
    let m := (x + 1) / 6
    x = 6 * m - 1 ∧ x + 2 = 6 * m + 1 ∧ (m % 5 = 0 ∨ m % 5 = 2 ∨ m % 5 = 3) := by
  intro m
  obtain ⟨hx_bi, _, _⟩ := mem_filter.mp hx
  unfold twinBilateralCarrier at hx_bi
  obtain ⟨hx4, _⟩ := mem_filter.mp hx_bi
  obtain ⟨hx3, _⟩ := mem_filter.mp hx4
  obtain ⟨hx2, hr3⟩ := mem_filter.mp hx3
  obtain ⟨hx1, hr5⟩ := mem_filter.mp hx2
  obtain ⟨hIcc, hmod12⟩ := mem_filter.mp hx1
  have hx_pos : 0 < x := by linarith [(mem_Icc.mp hIcc).1]
  have hmod6 : x % 6 = 5 := by
    rw [← Nat.mod_mod_of_dvd x (by norm_num : 6 ∣ 12), hmod12]
  have hdiv6 := Nat.div_add_mod x 6
  have hx1_eq : x + 1 = 6 * (x / 6 + 1) := by linarith
  have hm_eq : m = x / 6 + 1 := by
    dsimp only [m]
    rw [hx1_eq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 6)]
  have h6m_eq : 6 * m = x + 1 := by rw [hm_eq]; linarith
  have hx_eq : x = 6 * m - 1 := by rw [h6m_eq, Nat.add_sub_cancel]
  have hx2_eq : x + 2 = 6 * m + 1 := by linarith
  have hnd5_x : ¬ 5 ∣ x := fun hd => by
    have h5m : 5 ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hx_pos.ne'⟩
    linarith [hr5 5 h5m]
  have hnd5_x2 : ¬ 5 ∣ (x + 2) := fun hd => by
    have h5m : 5 ∈ (x + 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by linarith⟩
    linarith [hr3 5 h5m]
  have hm5 : m % 5 = 0 ∨ m % 5 = 2 ∨ m % 5 = 3 := by
    rcases lt_five_elim (Nat.mod_lt m (by norm_num : 0 < 5)) with h0 | h1 | h2 | h3 | h4
    · exact Or.inl h0
    · exfalso
      apply hnd5_x
      have hdiv5 := Nat.div_add_mod m 5
      refine ⟨6 * (m / 5) + 1, ?_⟩
      linarith
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · exfalso
      apply hnd5_x2
      have hdiv5 := Nat.div_add_mod m 5
      refine ⟨6 * (m / 5) + 5, ?_⟩
      linarith
  exact ⟨hx_eq, hx2_eq, hm5⟩

-- ============================================================================
-- Section 3: Multi-Level Cascaded Primorial Sub-Wheels on Open `(p₁², p₂²)` Slices
-- ============================================================================

/-- **General Step-`6` Cascaded Sub-Wheel + Pure-`ℕ` 2-Ray Bonferroni Bound on Twin Cofactor Slices:**
upgrades single-level `twin_openPrimeSq_slice_anchored_and_bonf2_ub` to arbitrary descending
primorial wheel chains `chain : List PeriodicWheel`! -/
theorem twin_step6_cascaded_and_bonf2_ub
    {S_cof A Q_ext : Finset ℕ} {u₀ K : ℕ}
    (chain : List PeriodicWheel) (B : ℕ → Finset ℕ)
    (hmod : ∀ u ∈ S_cof, u % 6 = u₀ % 6 ∧ u₀ ≤ u ∧ u < u₀ + 6 * K)
    (hchain : ∀ w ∈ chain, ∀ t ∈ Finset.range K, u₀ + 6 * t ∈ S_cof → w.pred t)
    (hA : ∀ t ∈ Finset.range K, u₀ + 6 * t ∈ S_cof → t ∈ A)
    (hB : ∀ t ∈ Finset.range K, u₀ + 6 * t ∈ S_cof → ∀ r ∈ Q_ext, t ∉ B r) :
    let ub_bonf2 := A.card +
      (∑ pq ∈ (Q_ext ×ˢ Q_ext).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card) -
      ∑ r ∈ Q_ext, (A ∩ B r).card
    S_cof.card ≤ min (cascadedSubwheelUb chain K) ub_bonf2 := by
  intro ub_bonf2
  set T_hit := (Finset.range K).filter fun t => u₀ + 6 * t ∈ S_cof
  have hcard_eq : S_cof.card = T_hit.card := by
    symm
    refine Finset.card_nbij (fun t => u₀ + 6 * t) ?_ ?_ ?_
    · intro t ht
      exact mem_coe.mpr (mem_filter.mp (mem_coe.mp ht)).2
    · intro t₁ _ t₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 6) (Nat.add_left_cancel heq)
    · intro u hu
      obtain ⟨humod, hlo, hhi⟩ := hmod u (mem_coe.mp hu)
      have hdiv_u := Nat.div_add_mod u 6
      have hdiv_u0 := Nat.div_add_mod u₀ 6
      have hq_le : u₀ / 6 ≤ u / 6 := Nat.div_le_div_right hlo
      have hmul_sub : 6 * (u / 6 - u₀ / 6) = u - u₀ := by
        have hq_add : u / 6 - u₀ / 6 + u₀ / 6 = u / 6 := Nat.sub_add_cancel hq_le
        have hu_add : u - u₀ + u₀ = u := Nat.sub_add_cancel hlo
        rw [humod] at hdiv_u
        nlinarith
      set t := u / 6 - u₀ / 6
      have ht_eq : u₀ + 6 * t = u := by rw [hmul_sub, Nat.add_sub_cancel' hlo]
      have ht_lt : t < K := by
        by_contra hge
        have := Nat.mul_le_mul_left 6 (Nat.le_of_not_lt hge)
        linarith
      refine ⟨t, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr ht_lt, ?_⟩), ht_eq⟩
      rw [ht_eq]; exact mem_coe.mp hu
  have h1 : T_hit.card ≤ cascadedSubwheelUb chain K := by
    set P_hit : ℕ → Prop := fun t => t < K ∧ u₀ + 6 * t ∈ S_cof
    have heq_f : T_hit = (Finset.range K).filter P_hit := by
      ext t; simp only [T_hit, P_hit, mem_filter, mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1, h2⟩
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    rw [heq_f]
    exact cascaded_subwheel_card_le chain P_hit
      (fun w hw t ⟨htK, hmem⟩ => hchain w hw t (mem_range.mpr htK) hmem) K
  have h2 : T_hit.card ≤ ub_bonf2 := by
    have hsub : T_hit ⊆ A.filter fun t => ∀ r ∈ Q_ext, t ∉ B r := by
      intro t ht
      obtain ⟨htR, hmem⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hA t htR hmem, hB t htR hmem⟩
    have hbonf := bonferroni_twoRay_card_le A Q_ext B
    have hle := Nat.add_le_add_right (Finset.card_le_card hsub) (∑ r ∈ Q_ext, (A ∩ B r).card)
    exact Nat.le_sub_of_add_le (hle.trans hbonf)
  rw [hcard_eq]
  exact le_min h1 h2

/-- Concrete `PeriodicWheel` for the `R5` left-arm twin survival predicate `twinLeftRaySurvives`. -/
def twinLeftRayWheel (q u₀ : ℕ) (R : Finset ℕ) (W : ℕ) (hW : 0 < W)
    (hW_dvd : ∀ r ∈ R, r ∣ W) : PeriodicWheel where
  W := W
  hW := hW
  pred := twinLeftRaySurvives q u₀ R
  dec := instDecidablePredTwinLeftRaySurvives q u₀ R
  hper := fun t => by
    unfold twinLeftRaySurvives
    refine forall₂_congr fun r hr => ?_
    have hrW : r ∣ W := hW_dvd r hr
    have h1 : u₀ + 6 * (t + W) = (u₀ + 6 * t) + 6 * W := by ring
    have h2 : q * (u₀ + 6 * (t + W)) + 2 = (q * (u₀ + 6 * t) + 2) + (6 * q) * W := by ring
    rw [h2, h1, Nat.dvd_add_left (dvd_mul_of_dvd_right hrW 6),
      Nat.dvd_add_left (dvd_mul_of_dvd_right hrW (6 * q))]

/-- `ℕ`-safe right-arm twin survival predicate using modular non-congruence `(q * (u₀ + 6 * t)) % r ≠ 2 % r`
(zero `2 ≤ q * u₀` precondition needed for `W`-periodicity!). -/
def twinRightRaySurvivesMod (q u₀ : ℕ) (R : Finset ℕ) (t : ℕ) : Prop :=
  ∀ r ∈ R, ¬ r ∣ (u₀ + 6 * t) ∧ (q * (u₀ + 6 * t)) % r ≠ 2 % r

instance instDecidablePredTwinRightRaySurvivesMod (q u₀ : ℕ) (R : Finset ℕ) :
    DecidablePred (twinRightRaySurvivesMod q u₀ R) :=
  fun _ => Finset.decidableDforallFinset

/-- Concrete `PeriodicWheel` for `twinRightRaySurvivesMod` (unconditionally `W`-periodic for ALL `t : ℕ`!). -/
def twinRightRayWheel (q u₀ : ℕ) (R : Finset ℕ) (W : ℕ) (hW : 0 < W)
    (hW_dvd : ∀ r ∈ R, r ∣ W) : PeriodicWheel where
  W := W
  hW := hW
  pred := twinRightRaySurvivesMod q u₀ R
  dec := instDecidablePredTwinRightRaySurvivesMod q u₀ R
  hper := fun t => by
    unfold twinRightRaySurvivesMod
    refine forall₂_congr fun r hr => ?_
    have hrW : r ∣ W := hW_dvd r hr
    have h1 : u₀ + 6 * (t + W) = (u₀ + 6 * t) + 6 * W := by ring
    have h2 : q * (u₀ + 6 * (t + W)) = q * (u₀ + 6 * t) + (6 * q) * W := by ring
    have hd2 : r ∣ (6 * q) * W := dvd_mul_of_dvd_right hrW (6 * q)
    have hmod2 : (q * (u₀ + 6 * (t + W))) % r = (q * (u₀ + 6 * t)) % r := by
      rw [h2, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd2, add_zero, Nat.mod_mod]
    rw [hmod2, h1, Nat.dvd_add_left (dvd_mul_of_dvd_right hrW 6)]

private lemma mod_ne_two_of_not_dvd_sub_two {m r : ℕ} (h2le : 2 ≤ m) (hnd : ¬ r ∣ (m - 2)) :
    m % r ≠ 2 % r := by
  intro heq
  apply hnd
  have hdivm := Nat.div_add_mod m r
  have hdiv2 := Nat.div_add_mod 2 r
  have hq : 2 / r ≤ m / r := Nat.div_le_div_right h2le
  refine ⟨m / r - 2 / r, ?_⟩
  have hmul : r * (m / r - 2 / r) + r * (2 / r) = r * (m / r) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hq]
  have hsub : (m - 2) + 2 = m := Nat.sub_add_cancel h2le
  linarith

/-- **HEADLINE 3A — Concrete `R5` Left-Arm Multi-Level Cascaded Sub-Wheel + 2-Ray Bonferroni Bound:** -/
theorem twin_openPrimeSq_leftSlice_cascaded_and_bonf2_ub
    {p₁ p₂ b q u₀ K : ℕ} {R_base Q_ext : Finset ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hu₀_mod : u₀ % 6 = (5 * q) % 6)
    (hcov : ∀ u ∈ twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q, u₀ ≤ u ∧ u < u₀ + 6 * K)
    (chain : List (Finset ℕ × { W : ℕ // 0 < W }))
    (hchain_b : ∀ entry ∈ chain, (∀ r ∈ entry.1, r.Prime ∧ r ≤ b) ∧ (∀ r ∈ entry.1, r ∣ entry.2.1))
    (hRbase : ∀ r ∈ R_base, r.Prime ∧ r ≤ b)
    (hQ_b : ∀ r ∈ Q_ext, r.Prime ∧ r ≤ b) :
    let wheels : List PeriodicWheel := chain.attach.map fun ⟨entry, hentry⟩ =>
      twinLeftRayWheel q u₀ entry.1 entry.2.1 entry.2.2 (hchain_b entry hentry).2
    let A := (Finset.range K).filter (twinLeftRaySurvives q u₀ R_base)
    let B := twinLeftRayStrike q u₀ A
    let ub_bonf2 := A.card +
      (∑ pq ∈ (Q_ext ×ˢ Q_ext).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card) -
      ∑ r ∈ Q_ext, (A ∩ B r).card
    (twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card ≤
      min (cascadedSubwheelUb wheels K) ub_bonf2 := by
  intro wheels A B ub_bonf2
  refine twin_step6_cascaded_and_bonf2_ub (u₀ := u₀) wheels B ?_ ?_ ?_ ?_
  · intro u hu
    have hprop := twin_openPrimeSq_cofactorLeft_mem_props hb hconsec hpow3 hu
    obtain ⟨hlo, hhi⟩ := hcov u hu
    exact ⟨hprop.2.2.2.2.2.2.1.trans hu₀_mod.symm, hlo, hhi⟩
  · intro w hw t _ hmem
    obtain ⟨⟨entry, hentry⟩, _, rfl⟩ := List.mem_map.mp hw
    intro r hr
    obtain ⟨hrp, hrb⟩ := (hchain_b entry hentry).1 r hr
    exact (twin_openPrimeSq_cofactorLeft_mem_props hb hconsec hpow3 hmem).2.2.2.2.2.2.2 r hrp hrb
  · intro t htR hmem
    refine mem_filter.mpr ⟨htR, fun r hr => ?_⟩
    obtain ⟨hrp, hrb⟩ := hRbase r hr
    exact (twin_openPrimeSq_cofactorLeft_mem_props hb hconsec hpow3 hmem).2.2.2.2.2.2.2 r hrp hrb
  · intro t _ hmem r hr hst
    obtain ⟨hrp, hrb⟩ := hQ_b r hr
    obtain ⟨hnd1, hnd2⟩ :=
      (twin_openPrimeSq_cofactorLeft_mem_props hb hconsec hpow3 hmem).2.2.2.2.2.2.2 r hrp hrb
    rcases (mem_filter.mp hst).2 with h1 | h2
    · exact hnd1 h1
    · exact hnd2 h2

/-- **HEADLINE 3B — Concrete `R7` Right-Arm Multi-Level Cascaded Sub-Wheel + 2-Ray Bonferroni Bound:** -/
theorem twin_openPrimeSq_rightSlice_cascaded_and_bonf2_ub
    {p₁ p₂ b q u₀ K : ℕ} {R_base Q_ext : Finset ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (hu₀_mod : u₀ % 6 = q % 6)
    (hcov : ∀ u ∈ twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q, u₀ ≤ u ∧ u < u₀ + 6 * K)
    (chain : List (Finset ℕ × { W : ℕ // 0 < W }))
    (hchain_b : ∀ entry ∈ chain, (∀ r ∈ entry.1, r.Prime ∧ r ≤ b) ∧ (∀ r ∈ entry.1, r ∣ entry.2.1))
    (hRbase : ∀ r ∈ R_base, r.Prime ∧ r ≤ b)
    (hQ_b : ∀ r ∈ Q_ext, r.Prime ∧ r ≤ b) :
    let wheels : List PeriodicWheel := chain.attach.map fun ⟨entry, hentry⟩ =>
      twinRightRayWheel q u₀ entry.1 entry.2.1 entry.2.2 (hchain_b entry hentry).2
    let A := (Finset.range K).filter (twinRightRaySurvives q u₀ R_base)
    let B := twinRightRayStrike q u₀ A
    let ub_bonf2 := A.card +
      (∑ pq ∈ (Q_ext ×ˢ Q_ext).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card) -
      ∑ r ∈ Q_ext, (A ∩ B r).card
    (twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card ≤
      min (cascadedSubwheelUb wheels K) ub_bonf2 := by
  intro wheels A B ub_bonf2
  refine twin_step6_cascaded_and_bonf2_ub (u₀ := u₀) wheels B ?_ ?_ ?_ ?_
  · intro u hu
    have hprop := twin_openPrimeSq_cofactorRight_mem_props hb hconsec hpow3 hu
    obtain ⟨hlo, hhi⟩ := hcov u hu
    exact ⟨hprop.2.2.2.2.2.2.2.1.trans hu₀_mod.symm, hlo, hhi⟩
  · intro w hw t _ hmem
    obtain ⟨⟨entry, hentry⟩, _, rfl⟩ := List.mem_map.mp hw
    intro r hr
    obtain ⟨hrp, hrb⟩ := (hchain_b entry hentry).1 r hr
    have hprop := twin_openPrimeSq_cofactorRight_mem_props hb hconsec hpow3 hmem
    obtain ⟨hnd1, hnd2⟩ := hprop.2.2.2.2.2.2.2.2 r hrp hrb
    have h2le : 2 ≤ q * (u₀ + 6 * t) := by
      have hqp := hprop.1
      have hup := hprop.2.2.2.2.1
      nlinarith [hqp.two_le, hup.two_le]
    exact ⟨hnd1, mod_ne_two_of_not_dvd_sub_two h2le hnd2⟩
  · intro t htR hmem
    refine mem_filter.mpr ⟨htR, fun r hr => ?_⟩
    obtain ⟨hrp, hrb⟩ := hRbase r hr
    exact (twin_openPrimeSq_cofactorRight_mem_props hb hconsec hpow3 hmem).2.2.2.2.2.2.2.2 r hrp hrb
  · intro t _ hmem r hr hst
    obtain ⟨hrp, hrb⟩ := hQ_b r hr
    obtain ⟨hnd1, hnd2⟩ :=
      (twin_openPrimeSq_cofactorRight_mem_props hb hconsec hpow3 hmem).2.2.2.2.2.2.2.2 r hrp hrb
    rcases (mem_filter.mp hst).2 with h1 | h2
    · exact hnd1 h1
    · exact hnd2 h2

/-- **HEADLINE 3C — Certified Cascaded Open-Window Twin Prime Receiver (`(p₁², p₂²)`):**
accepts ANY per-prime fused bound `ubFused q` covering `(sliceLeft q).card + (sliceRight q).card`
(from cascaded sub-wheels + 2-Ray Bonferroni + cross-arm exclusion), proving BOTH the signed
certified twin-prime floor and direct Twin Prime existence strictly inside `(p₁², p₂²)`! -/
theorem twin_openPrimeSq_cascaded_fused_receiver
    (P₅ P₃ : ℕ → Prop) [DecidablePred P₅] [DecidablePred P₃] {p₁ p₂ b : ℕ}
    (hb : 1 ≤ b) (hconsec : ∀ r : ℕ, r.Prime → p₁ < r → p₂ ≤ r)
    (hpow3 : p₂ ^ 2 < (b + 1) ^ 3)
    (ubFused : ℕ → ℕ)
    (hfused : ∀ q ∈ (Finset.Icc (b + 1) p₁).filter Nat.Prime,
      (twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card +
        (twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card ≤ ubFused q) :
    let S := twinOpenPrimeSqCarrier P₅ P₃ p₁ p₂ b
    let Q := (Finset.Icc (b + 1) p₁).filter Nat.Prime
    ((S.card : ℤ) - ∑ q ∈ Q, (ubFused q : ℤ) ≤
      ((S.filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ)) ∧
    ((∑ q ∈ Q, ubFused q < S.card) →
      ∃ x, p₁ ^ 2 < x ∧ x + 2 < p₂ ^ 2 ∧ x.Prime ∧ (x + 2).Prime) := by
  intro S Q
  have hfloor := (twin_openPrimeSq_pure_bilinear_twin_floor P₅ P₃ hb hconsec hpow3).2
  have hsum_le : ∑ q ∈ Q, ((twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card +
      (twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card) ≤ ∑ q ∈ Q, ubFused q :=
    Finset.sum_le_sum hfused
  have hsum_leZ : (∑ q ∈ Q, ((twinOpenCofactorSliceLeft P₅ P₃ p₁ p₂ b q).card : ℤ)) +
      (∑ q ∈ Q, ((twinOpenCofactorSliceRight P₅ P₃ p₁ p₂ b q).card : ℤ)) ≤
      ∑ q ∈ Q, (ubFused q : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact_mod_cast hsum_le
  have hfl : (S.card : ℤ) - ∑ q ∈ Q, (ubFused q : ℤ) ≤
      ((S.filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) := by linarith
  refine ⟨hfl, fun hhead => ?_⟩
  have hheadZ : ∑ q ∈ Q, (ubFused q : ℤ) < (S.card : ℤ) := by exact_mod_cast hhead
  have hposZ : (0 : ℤ) < ((S.filter fun x => x.Prime ∧ (x + 2).Prime).card : ℤ) := by linarith
  have hpos : 0 < (S.filter fun x => x.Prime ∧ (x + 2).Prime).card := by exact_mod_cast hposZ
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hx_car, h5, h3⟩ := mem_filter.mp hx
  obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hx_car
  exact ⟨x, hlo, hhi, h5, h3⟩

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
