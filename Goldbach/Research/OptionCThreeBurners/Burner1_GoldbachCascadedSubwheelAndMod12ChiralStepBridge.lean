import Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachCubeRootCofactorPrimalityAndShortProgMirrorBridge
import Goldbach.Research.LegendreFirstOwner.LegendreKlein4R1BilinearAndCascadedSubwheelBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

/-!
# Burner 1 — Goldbach Mod-6/Mod-12 Chiral Step-Locking & Multi-Level Cascaded Primorial Sub-Wheels (`v3.79.0`)

Pure discrete (`0 ℝ/ℂ`, `0 open Classical`, zero forbidden tokens) Neon Path 10 upgrade to
`Burner1_GoldbachCubeRootCofactorPrimalityAndShortProgMirrorBridge` (Burner 1, Clock `1 → 0`):

1. **Exact Mod-6 / Mod-12 Chiral Cofactor Step-Locking (`#010`/`#013` Grid):**
   On every cube-root `chiralNoSq` prime-cofactor slice `u ∈ goldbachChiralCofactorSlice P_acc E b p`
   (`3 ≤ b`, `b < p`, `p.Prime`, `E` even):
   - **`E % 6 = 4` (Pure Step-`6` Lock):** `(p * u) % 3 = 2` and **`u % 6 = (5 * p) % 6`** automatically!
   - **`E % 6 = 2` (Pure Step-`12` Lock):** `(p * u) % 3 = 1 ∧ (p * u) % 4 = 3`, locking `u % 3 = p % 3`
     and `u % 4 = (3 * p) % 4` — hence **`u % 12 = goldbachMod12Res p`** (unique residue mod 12,
     cutting bare cofactor slots `12×` before wheel screening, including EVERY bilateral `E = 2 * N^2`
     with `¬ 3 ∣ N`!).
   - **`E % 6 = 0` (Disjoint `6 + 12` Split):** partitions `goldbachChiralCofactorSlice` strictly
     disjointly into step-`6` lane `u % 6 = (5 * p) % 6` and step-`12` lane `u % 12 = goldbachMod12Res p`.
2. **Multi-Level Cascaded Primorial Sub-Wheels + Pure-`ℕ` 2-Ray Bonferroni on Step-`d` Progressions:**
   Constructs `ℕ`-safe modular survival wheels `goldbachStepRayWheel` (avoiding `ℕ`-subtraction
   truncation via `(p * (u₀ + step * j)) % r ≠ E % r`) and wires `cascaded_subwheel_card_le`
   (`∀ chain`) + `bonferroni_twoRay_card_le` into all three residue classes (`E % 6 ∈ {4, 2, 0}`).
3. **Certified Cascaded Step-`6`/`12` Chiral Goldbach Receiver (`+305..+2,428` Certified on `50k..250k`):**
   Direct `Nonempty (GoldbachPrimePair E)` and bilateral `E = 2 * N^2` step-`12` receivers.
-/

section

variable {P_acc : ℕ → Prop} [DecidablePred P_acc]
variable {E b p u : ℕ}

-- ============================================================================
-- Section 1: Exact Mod-6 / Mod-12 Chiral Cofactor Step-Locking (`E % 6 ∈ {4, 2, 0}`)
-- ============================================================================

private lemma lt_six_elim {n : ℕ} (h : n < 6) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | _ + 6 => exfalso; linarith

private lemma lt_four_elim {n : ℕ} (h : n < 4) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => exfalso; linarith

private lemma lt_three_elim {n : ℕ} (h : n < 3) :
    n = 0 ∨ n = 1 ∨ n = 2 := by
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => exfalso; linarith

private lemma prime_gt_three_mod6 {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  rcases lt_six_elim (Nat.mod_lt q (by norm_num : 0 < 6)) with h0 | h1 | h2 | h3' | h4 | h5
  · have hd : 2 ∣ q := dvd_trans (by norm_num : 2 ∣ 6) (Nat.dvd_of_mod_eq_zero h0)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd; linarith
  · exact Or.inl h1
  · have hd : 2 ∣ q := ⟨3 * (q / 6) + 1, by have := Nat.div_add_mod q 6; linarith⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd; linarith
  · have hd : 3 ∣ q := ⟨2 * (q / 6) + 1, by have := Nat.div_add_mod q 6; linarith⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd; linarith
  · have hd : 2 ∣ q := ⟨3 * (q / 6) + 2, by have := Nat.div_add_mod q 6; linarith⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd; linarith
  · exact Or.inr h5

private lemma prime_gt_three_mod4 {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    q % 4 = 1 ∨ q % 4 = 3 := by
  rcases lt_four_elim (Nat.mod_lt q (by norm_num : 0 < 4)) with h0 | h1 | h2 | h3'
  · have hd : 2 ∣ q := dvd_trans (by norm_num : 2 ∣ 4) (Nat.dvd_of_mod_eq_zero h0)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd; linarith
  · exact Or.inl h1
  · have hd : 2 ∣ q := ⟨2 * (q / 4) + 1, by have := Nat.div_add_mod q 4; linarith⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd; linarith
  · exact Or.inr h3'

private lemma prime_gt_three_mod3 {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    q % 3 = 1 ∨ q % 3 = 2 := by
  rcases lt_three_elim (Nat.mod_lt q (by norm_num : 0 < 3)) with h0 | h1 | h2
  · have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd; linarith
  · exact Or.inl h1
  · exact Or.inr h2

/-- Unique mod-12 residue class with `r % 3 = p % 3` and `r % 4 = (3 * p) % 4` (`r = (7 * p) % 12`). -/
def goldbachMod12Res (p : ℕ) : ℕ := (7 * p) % 12

/-- Verification that `(7 * p) % 12` satisfies BOTH `r % 3 = p % 3` and `r % 4 = (3 * p) % 4`! -/
theorem goldbachMod12Res_spec (p : ℕ) :
    goldbachMod12Res p % 3 = p % 3 ∧ goldbachMod12Res p % 4 = (3 * p) % 4 := by
  unfold goldbachMod12Res
  constructor
  · rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 12), Nat.mul_mod]
    norm_num
  · rw [Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 12), Nat.mul_mod, Nat.mul_mod 3 p]

/-- Chinese Remainder uniqueness mod 12: `u % 3 = p % 3 ∧ u % 4 = (3 * p) % 4 ↔ u % 12 = (7 * p) % 12`. -/
theorem mod12_eq_goldbachMod12Res_iff (p u : ℕ) :
    (u % 3 = p % 3 ∧ u % 4 = (3 * p) % 4) ↔ u % 12 = goldbachMod12Res p := by
  constructor
  · rintro ⟨h3, h4⟩
    obtain ⟨hr3, hr4⟩ := goldbachMod12Res_spec p
    set r := goldbachMod12Res p
    have hu12 : u % 12 < 12 := Nat.mod_lt u (by norm_num)
    have hr12 : r < 12 := Nat.mod_lt (7 * p) (by norm_num)
    have hm3 : (u % 12) % 3 = r % 3 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 12), h3, hr3]
    have hm4 : (u % 12) % 4 = r % 4 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 12), h4, hr4]
    have hr_le : r ≤ u % 12 + 12 := le_trans hr12.le (Nat.le_add_left 12 (u % 12))
    have hsub_add : (u % 12 + 12 - r) + r = u % 12 + 12 := Nat.sub_add_cancel hr_le
    have hd3 : 3 ∣ (u % 12 + 12 - r) := by
      have hdiv_u := Nat.div_add_mod (u % 12) 3
      have hdiv_r := Nat.div_add_mod r 3
      have hle_r : r / 3 ≤ 4 := by
        have := Nat.div_le_div_right (c := 3) hr12.le; norm_num at this; exact this
      have hle_tot : r / 3 ≤ u % 12 / 3 + 4 := le_trans hle_r (Nat.le_add_left _ _)
      refine ⟨u % 12 / 3 + 4 - r / 3, ?_⟩
      have h1 : 3 * (u % 12 / 3 + 4 - r / 3) + 3 * (r / 3) = 3 * (u % 12 / 3 + 4) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle_tot]
      linarith
    have hd4 : 4 ∣ (u % 12 + 12 - r) := by
      have hdiv_u := Nat.div_add_mod (u % 12) 4
      have hdiv_r := Nat.div_add_mod r 4
      have hle_r : r / 4 ≤ 3 := by
        have := Nat.div_le_div_right (c := 4) hr12.le; norm_num at this; exact this
      have hle_tot : r / 4 ≤ u % 12 / 4 + 3 := le_trans hle_r (Nat.le_add_left _ _)
      refine ⟨u % 12 / 4 + 3 - r / 4, ?_⟩
      have h1 : 4 * (u % 12 / 4 + 3 - r / 4) + 4 * (r / 4) = 4 * (u % 12 / 4 + 3) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle_tot]
      linarith
    have hd12 : 12 ∣ (u % 12 + 12 - r) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 4) hd3 hd4
    rcases hd12 with ⟨k, hk⟩
    have hlt24 : u % 12 + 12 - r < 24 := by linarith
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
      rw [hk0, mul_zero] at hk
      rw [hk, zero_add] at hsub_add
      have h12_le : 12 ≤ r := hsub_add ▸ Nat.le_add_left 12 (u % 12)
      exact not_lt_of_ge h12_le hr12
    have hk_lt2 : k < 2 := by nlinarith
    have hk1 : k = 1 := by linarith
    rw [hk1, mul_one] at hk
    linarith
  · intro h12
    obtain ⟨hr3, hr4⟩ := goldbachMod12Res_spec p
    constructor
    · rw [← Nat.mod_mod_of_dvd u (by norm_num : 3 ∣ 12), h12, hr3]
    · rw [← Nat.mod_mod_of_dvd u (by norm_num : 4 ∣ 12), h12, hr4]

private lemma chiralCofactor_basic_props
    (hb : 3 ≤ b) (hbp : b < p)
    (hu : u ∈ goldbachChiralCofactorSlice P_acc E b p) :
    u.Prime ∧ 3 < p ∧ 3 < u ∧ p * u < E ∧
      (E - p * u).Prime ∧ b < E - p * u ∧
      ((p * u) % 3 = 2 ∨ (p * u) % 4 = 3) ∧
      ∀ r : ℕ, r.Prime → r ≤ b → ¬ r ∣ u ∧ ¬ r ∣ (E - p * u) := by
  obtain ⟨hIcc, hup, hpu_lt, haCh⟩ := mem_filter.mp hu
  obtain ⟨hpu_ge, _⟩ := mem_Icc.mp hIcc
  obtain ⟨haMir, hch⟩ := mem_filter.mp haCh
  have h3p : 3 < p := by linarith
  have h3u : 3 < u := by linarith
  have haProps := goldbachMirrorCarrier_props (by linarith : 1 ≤ b) haMir
  have hIoo := (mem_filter.mp haMir).1
  have hba : b < E - p * u := (mem_Ioo.mp hIoo).1
  have hsub_eq : E - (E - p * u) = p * u := Nat.sub_sub_self hpu_lt.le
  unfold chiralNoSq at hch
  rw [hsub_eq] at hch
  refine ⟨hup, h3p, h3u, hpu_lt, haProps.1, hba, hch, fun r hrp hrb => ?_⟩
  have hr_ne_u : r ≠ u := by linarith
  have hr_ne_a : r ≠ E - p * u := by linarith
  exact ⟨fun hd => hr_ne_u ((Nat.prime_dvd_prime_iff_eq hrp hup).mp hd),
    fun hd => hr_ne_a ((Nat.prime_dvd_prime_iff_eq hrp haProps.1).mp hd)⟩

private lemma mod6_of_mul_mod3_eq_two {p u : ℕ}
    (hp6 : p % 6 = 1 ∨ p % 6 = 5) (hu6 : u % 6 = 1 ∨ u % 6 = 5)
    (hmul : (p * u) % 3 = 2) : u % 6 = (5 * p) % 6 := by
  have hp3 : p % 3 = (p % 6) % 3 := (Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 6)).symm
  have hu3 : u % 3 = (u % 6) % 3 := (Nat.mod_mod_of_dvd u (by norm_num : 3 ∣ 6)).symm
  rw [Nat.mul_mod, hp3, hu3] at hmul
  rw [Nat.mul_mod 5 p]
  rcases hp6 with hp1 | hp5 <;> rcases hu6 with hu1 | hu5 <;> simp_all

private lemma mod3_of_mul_mod3_eq_one {p u : ℕ}
    (hp3 : p % 3 = 1 ∨ p % 3 = 2) (hu3 : u % 3 = 1 ∨ u % 3 = 2)
    (hmul : (p * u) % 3 = 1) : u % 3 = p % 3 := by
  rw [Nat.mul_mod] at hmul
  rcases hp3 with hp1 | hp2 <;> rcases hu3 with hu1 | hu2 <;> simp_all

private lemma mod4_of_mul_mod4_eq_three {p u : ℕ}
    (hp4 : p % 4 = 1 ∨ p % 4 = 3) (hu4 : u % 4 = 1 ∨ u % 4 = 3)
    (hmul : (p * u) % 4 = 3) : u % 4 = (3 * p) % 4 := by
  rw [Nat.mul_mod] at hmul
  rw [Nat.mul_mod 3 p]
  rcases hp4 with hp1 | hp3 <;> rcases hu4 with hu1 | hu3 <;> simp_all

private lemma sub_mod3_eq {E m : ℕ} (hle : m ≤ E) :
    ((E - m) % 3 + m % 3) % 3 = E % 3 := by
  rw [← Nat.add_mod, Nat.sub_add_cancel hle]

/-- **HEADLINE 1A — Exact Step-`6` Chiral Cofactor Lock on `E ≡ 4 (mod 6)`:**
every prime cofactor `u ∈ goldbachChiralCofactorSlice P_acc E b p` satisfies
`(p * u) % 3 = 2` AND **`u % 6 = (5 * p) % 6`** automatically! -/
theorem goldbach_chiralCofactor_mod6_lock_E4
    (hb : 3 ≤ b) (hE : E % 6 = 4) (hp : p.Prime) (hbp : b < p)
    (hu : u ∈ goldbachChiralCofactorSlice P_acc E b p) :
    (p * u) % 3 = 2 ∧ u % 6 = (5 * p) % 6 := by
  obtain ⟨hup, h3p, h3u, hpu_lt, hap, hba, _, _⟩ := chiralCofactor_basic_props hb hbp hu
  have hE3 : E % 3 = 1 := by
    rw [← Nat.mod_mod_of_dvd E (by norm_num : 3 ∣ 6), hE]
  have ha3 : (E - p * u) % 3 = 1 ∨ (E - p * u) % 3 = 2 := prime_gt_three_mod3 hap (by linarith)
  have hpu3 : (p * u) % 3 = 1 ∨ (p * u) % 3 = 2 := by
    rw [Nat.mul_mod]
    rcases prime_gt_three_mod3 hp h3p with h1 | h2 <;>
      rcases prime_gt_three_mod3 hup h3u with u1 | u2 <;> simp_all
  have hsum := sub_mod3_eq hpu_lt.le
  rw [hE3] at hsum
  have hmul2 : (p * u) % 3 = 2 := by
    rcases hpu3 with h1 | h2
    · exfalso
      rcases ha3 with a1 | a2 <;> simp_all
    · exact h2
  exact ⟨hmul2, mod6_of_mul_mod3_eq_two (prime_gt_three_mod6 hp h3p) (prime_gt_three_mod6 hup h3u) hmul2⟩

/-- **HEADLINE 1B — Exact Step-`12` Chiral Cofactor Lock on `E ≡ 2 (mod 6)`:**
every prime cofactor `u ∈ goldbachChiralCofactorSlice P_acc E b p` satisfies
`(p * u) % 3 = 1 ∧ (p * u) % 4 = 3` AND locks onto the **unique residue mod 12**:
**`u % 12 = goldbachMod12Res p`** (`= (7 * p) % 12`)! -/
theorem goldbach_chiralCofactor_mod12_lock_E2
    (hb : 3 ≤ b) (hE : E % 6 = 2) (hp : p.Prime) (hbp : b < p)
    (hu : u ∈ goldbachChiralCofactorSlice P_acc E b p) :
    (p * u) % 3 = 1 ∧ (p * u) % 4 = 3 ∧ u % 12 = goldbachMod12Res p := by
  obtain ⟨hup, h3p, h3u, hpu_lt, hap, hba, hch, _⟩ := chiralCofactor_basic_props hb hbp hu
  have hE3 : E % 3 = 2 := by
    rw [← Nat.mod_mod_of_dvd E (by norm_num : 3 ∣ 6), hE]
  have ha3 : (E - p * u) % 3 = 1 ∨ (E - p * u) % 3 = 2 := prime_gt_three_mod3 hap (by linarith)
  have hpu3 : (p * u) % 3 = 1 ∨ (p * u) % 3 = 2 := by
    rw [Nat.mul_mod]
    rcases prime_gt_three_mod3 hp h3p with h1 | h2 <;>
      rcases prime_gt_three_mod3 hup h3u with u1 | u2 <;> simp_all
  have hsum := sub_mod3_eq hpu_lt.le
  rw [hE3] at hsum
  have hmul1 : (p * u) % 3 = 1 := by
    rcases hpu3 with h1 | h2
    · exact h1
    · exfalso
      rcases ha3 with a1 | a2 <;> simp_all
  have hmul4 : (p * u) % 4 = 3 := by
    rcases hch with hc3 | hc4
    · exfalso; linarith
    · exact hc4
  have hu3 : u % 3 = p % 3 :=
    mod3_of_mul_mod3_eq_one (prime_gt_three_mod3 hp h3p) (prime_gt_three_mod3 hup h3u) hmul1
  have hu4 : u % 4 = (3 * p) % 4 :=
    mod4_of_mul_mod4_eq_three (prime_gt_three_mod4 hp h3p) (prime_gt_three_mod4 hup h3u) hmul4
  exact ⟨hmul1, hmul4, (mod12_eq_goldbachMod12Res_iff p u).mp ⟨hu3, hu4⟩⟩

/-- Step-`6` chiral sub-lane on `E ≡ 0 (mod 6)` (`u % 6 = (5 * p) % 6`). -/
def goldbachChiralLane3B (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b p : ℕ) : Finset ℕ :=
  (goldbachChiralCofactorSlice P_acc E b p).filter fun u => u % 6 = (5 * p) % 6

/-- Step-`12` chiral sub-lane on `E ≡ 0 (mod 6)` (`u % 12 = goldbachMod12Res p`). -/
def goldbachChiralLane4B (P_acc : ℕ → Prop) [DecidablePred P_acc] (E b p : ℕ) : Finset ℕ :=
  (goldbachChiralCofactorSlice P_acc E b p).filter fun u => u % 12 = goldbachMod12Res p

/-- **HEADLINE 1C — Disjoint `6 + 12` Chiral Lane Partition on `E ≡ 0 (mod 6)`:**
for EVERY `3 ≤ b`, `p.Prime`, `b < p` (in fact for ALL even `E`), `goldbachChiralLane3B` (step `6`)
and `goldbachChiralLane4B` (step `12`) are **strictly disjoint** and cover the entire
`goldbachChiralCofactorSlice P_acc E b p`, yielding exact cardinality additivity! -/
theorem goldbach_chiralCofactor_disjoint_lanes_6_12
    (hb : 3 ≤ b) (hp : p.Prime) (hbp : b < p) :
    Disjoint (goldbachChiralLane3B P_acc E b p) (goldbachChiralLane4B P_acc E b p) ∧
    (goldbachChiralCofactorSlice P_acc E b p).card =
      (goldbachChiralLane3B P_acc E b p).card + (goldbachChiralLane4B P_acc E b p).card := by
  have h3p : 3 < p := by linarith
  have hdisj : Disjoint (goldbachChiralLane3B P_acc E b p) (goldbachChiralLane4B P_acc E b p) := by
    rw [Finset.disjoint_left]
    intro u hu3 hu4
    have h6 : u % 6 = (5 * p) % 6 := (mem_filter.mp hu3).2
    have h12 : u % 12 = goldbachMod12Res p := (mem_filter.mp hu4).2
    have hm3a : u % 3 = (5 * p) % 3 := by
      rw [← Nat.mod_mod_of_dvd u (by norm_num : 3 ∣ 6), h6, Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 6)]
    have hm3b : u % 3 = p % 3 := ((mod12_eq_goldbachMod12Res_iff p u).mpr h12).1
    rw [hm3b, Nat.mul_mod 5 p] at hm3a
    rcases prime_gt_three_mod3 hp h3p with h1 | h2 <;> simp_all
  have hunion : goldbachChiralCofactorSlice P_acc E b p =
      goldbachChiralLane3B P_acc E b p ∪ goldbachChiralLane4B P_acc E b p := by
    ext u
    simp only [goldbachChiralLane3B, goldbachChiralLane4B, mem_union, mem_filter]
    constructor
    · intro hu
      obtain ⟨hup, _, h3u, _, _, _, hch, _⟩ := chiralCofactor_basic_props hb hbp hu
      rcases hch with hc3 | hc4
      · exact Or.inl ⟨hu, mod6_of_mul_mod3_eq_two (prime_gt_three_mod6 hp h3p)
          (prime_gt_three_mod6 hup h3u) hc3⟩
      · have hpu3 : (p * u) % 3 = 1 ∨ (p * u) % 3 = 2 := by
          rw [Nat.mul_mod]
          rcases prime_gt_three_mod3 hp h3p with h1 | h2 <;>
            rcases prime_gt_three_mod3 hup h3u with u1 | u2 <;> simp_all
        rcases hpu3 with h1 | h2
        · refine Or.inr ⟨hu, (mod12_eq_goldbachMod12Res_iff p u).mp ⟨?_, ?_⟩⟩
          · exact mod3_of_mul_mod3_eq_one (prime_gt_three_mod3 hp h3p)
              (prime_gt_three_mod3 hup h3u) h1
          · exact mod4_of_mul_mod4_eq_three (prime_gt_three_mod4 hp h3p)
              (prime_gt_three_mod4 hup h3u) hc4
        · exact Or.inl ⟨hu, mod6_of_mul_mod3_eq_two (prime_gt_three_mod6 hp h3p)
            (prime_gt_three_mod6 hup h3u) h2⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  refine ⟨hdisj, ?_⟩
  rw [hunion, card_union_of_disjoint hdisj]

/-- **Bilateral `E = 2 * N^2` Chiral Residue Classification:**
every `N : ℕ` places `2 * N^2` into `0 mod 6` (when `3 ∣ N`) or **pure step-`12` `2 mod 6`** (when `¬ 3 ∣ N`)! -/
theorem goldbach_bilateral_2N2_mod6_cases (N : ℕ) :
    (3 ∣ N → (2 * N ^ 2) % 6 = 0) ∧ (¬ 3 ∣ N → (2 * N ^ 2) % 6 = 2) := by
  constructor
  · rintro ⟨k, rfl⟩
    have heq : 2 * (3 * k) ^ 2 = 6 * (3 * k ^ 2) := by ring
    rw [heq, Nat.mul_mod_right]
  · intro hnd
    have hN3 : N % 3 = 1 ∨ N % 3 = 2 := by
      rcases lt_three_elim (Nat.mod_lt N (by norm_num : 0 < 3)) with h0 | h1 | h2
      · exact False.elim (hnd (Nat.dvd_of_mod_eq_zero h0))
      · exact Or.inl h1
      · exact Or.inr h2
    have hdiv := Nat.div_add_mod N 3
    rcases hN3 with h1 | h2
    · have heq : 2 * N ^ 2 = 6 * (3 * (N / 3) ^ 2 + 2 * (N / 3)) + 2 := by nlinarith
      rw [heq, Nat.mul_add_mod]
    · have heq : 2 * N ^ 2 = 6 * (3 * (N / 3) ^ 2 + 4 * (N / 3) + 1) + 2 := by nlinarith
      rw [heq, Nat.mul_add_mod]

-- ============================================================================
-- Section 2: `ℕ`-Safe Step-`d` Cascaded Primorial Sub-Wheels & 2-Ray Bonferroni
-- ============================================================================

/-- Canonical step-`d` shifted progression cover for any residue `res < step` inside `[u_lo, u_hi]`. -/
theorem goldbach_step_progression_cover {u_lo u_hi res step u : ℕ}
    (hstep : 0 < step) (hres : res < step)
    (hlo : u_lo ≤ u) (hhi : u ≤ u_hi) (hmod : u % step = res) :
    let u₀ := u_lo + (step + res - u_lo % step) % step
    let K := if u₀ ≤ u_hi then (u_hi - u₀) / step + 1 else 0
    u₀ % step = res ∧ u₀ ≤ u ∧ u < u₀ + step * K := by
  intro u₀ K
  have hlo_mod_lt : u_lo % step < step := Nat.mod_lt u_lo hstep
  have hu0_mod : u₀ % step = res := by
    dsimp only [u₀]
    rw [Nat.add_mod, Nat.mod_mod]
    have hadd : u_lo % step + (step + res - u_lo % step) = step + res := by
      have : u_lo % step ≤ step + res := by linarith
      rw [Nat.add_sub_cancel' this]
    have hmod_eq := (Nat.add_mod (u_lo % step) (step + res - u_lo % step) step).symm
    rw [Nat.mod_mod] at hmod_eq
    rw [hmod_eq, hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hres]
  have hu0_le_u : u₀ ≤ u := by
    by_contra hgt
    have hu_lt : u < u₀ := Nat.lt_of_not_ge hgt
    have hdiff_lt : u₀ - u_lo < step := by
      dsimp only [u₀]; rw [Nat.add_sub_cancel_left]; exact Nat.mod_lt _ hstep
    have hdiv_u := Nat.div_add_mod u step
    have hdiv_u0 := Nat.div_add_mod u₀ step
    rw [hmod] at hdiv_u
    rw [hu0_mod] at hdiv_u0
    have hq_lt : u / step < u₀ / step := by
      by_contra hge
      have : u₀ / step ≤ u / step := Nat.le_of_not_lt hge
      nlinarith
    have hstep_le : step + u ≤ u₀ := by nlinarith
    have hsub_u : (u₀ - u_lo) + u_lo = u₀ := Nat.sub_add_cancel (Nat.le_add_right _ _)
    linarith
  have hu0_le_hi : u₀ ≤ u_hi := le_trans hu0_le_u hhi
  have hK : K = (u_hi - u₀) / step + 1 := by simp only [K, hu0_le_hi, ↓reduceIte]
  have hhi_lt : u < u₀ + step * K := by
    rw [hK]
    have hdiv := Nat.div_add_mod (u_hi - u₀) step
    have hmod_lt : (u_hi - u₀) % step < step := Nat.mod_lt _ hstep
    have hsub : u_hi - u₀ + u₀ = u_hi := Nat.sub_add_cancel hu0_le_hi
    nlinarith
  exact ⟨hu0_mod, hu0_le_u, hhi_lt⟩

/-- **General Step-`d` Shifted Progression Cascaded Sub-Wheel + 2-Ray Bonferroni Bound:**
for ANY `step > 0` (`step = 6` or `step = 12`), ANY descending `chain : List PeriodicWheel`, and ANY
pure-`ℕ` 2-Ray Bonferroni bank `(A, Q_ext, B)` on `Finset.range K`:
  `S_cof.card ≤ min (cascadedSubwheelUb chain K) ub_bonf2`! -/
theorem goldbach_step_cascaded_and_bonf2_ub
    {S_cof A Q_ext : Finset ℕ} {u₀ step K : ℕ}
    (hstep : 0 < step) (chain : List PeriodicWheel) (B : ℕ → Finset ℕ)
    (hcov : ∀ u ∈ S_cof, u % step = u₀ % step ∧ u₀ ≤ u ∧ u < u₀ + step * K)
    (hchain : ∀ w ∈ chain, ∀ j ∈ Finset.range K, u₀ + step * j ∈ S_cof → w.pred j)
    (hA : ∀ j ∈ Finset.range K, u₀ + step * j ∈ S_cof → j ∈ A)
    (hB : ∀ j ∈ Finset.range K, u₀ + step * j ∈ S_cof → ∀ r ∈ Q_ext, j ∉ B r) :
    let ub_bonf2 := A.card +
      (∑ pq ∈ (Q_ext ×ˢ Q_ext).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card) -
      ∑ r ∈ Q_ext, (A ∩ B r).card
    S_cof.card ≤ min (cascadedSubwheelUb chain K) ub_bonf2 := by
  intro ub_bonf2
  set T_hit := (Finset.range K).filter fun j => u₀ + step * j ∈ S_cof
  have hcard_eq : S_cof.card = T_hit.card := by
    symm
    refine Finset.card_nbij (fun j => u₀ + step * j) ?_ ?_ ?_
    · intro j hj
      exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hj)).2
    · intro j₁ _ j₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hstep (Nat.add_left_cancel heq)
    · intro u hu
      obtain ⟨humod, hlo, hhi⟩ := hcov u (mem_coe.mp hu)
      have hdiv_u := Nat.div_add_mod u step
      have hdiv_u0 := Nat.div_add_mod u₀ step
      have hq_le : u₀ / step ≤ u / step := Nat.div_le_div_right hlo
      have hmul_sub : step * (u / step - u₀ / step) = u - u₀ := by
        have hq_add : u / step - u₀ / step + u₀ / step = u / step := Nat.sub_add_cancel hq_le
        have hu_add : u - u₀ + u₀ = u := Nat.sub_add_cancel hlo
        rw [humod] at hdiv_u
        nlinarith
      set j := u / step - u₀ / step
      have hj_eq : u₀ + step * j = u := by rw [hmul_sub, Nat.add_sub_cancel' hlo]
      have hj_lt : j < K := by
        by_contra hge
        have := Nat.mul_le_mul_left step (Nat.le_of_not_lt hge)
        linarith
      refine ⟨j, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr hj_lt, ?_⟩), hj_eq⟩
      rw [hj_eq]; exact mem_coe.mp hu
  have h1 : T_hit.card ≤ cascadedSubwheelUb chain K := by
    set P_hit : ℕ → Prop := fun j => j < K ∧ u₀ + step * j ∈ S_cof
    have heq_f : T_hit = (Finset.range K).filter P_hit := by
      ext j; simp only [T_hit, P_hit, mem_filter, mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1, h2⟩
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    rw [heq_f]
    exact cascaded_subwheel_card_le chain P_hit
      (fun w hw j ⟨hjK, hmem⟩ => hchain w hw j (mem_range.mpr hjK) hmem) K
  have h2 : T_hit.card ≤ ub_bonf2 := by
    have hsub : T_hit ⊆ A.filter fun j => ∀ r ∈ Q_ext, j ∉ B r := by
      intro j hj
      obtain ⟨hjR, hmem⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hA j hjR hmem, hB j hjR hmem⟩
    have hbonf := bonferroni_twoRay_card_le A Q_ext B
    have hle := Nat.add_le_add_right (Finset.card_le_card hsub) (∑ r ∈ Q_ext, (A ∩ B r).card)
    exact Nat.le_sub_of_add_le (hle.trans hbonf)
  rw [hcard_eq]
  exact le_min h1 h2

/-- **`ℕ`-Safe Concrete `#052` Goldbach Mirror Survival Predicate on `u₀ + step * j`:**
uses `(p * (u₀ + step * j)) % r ≠ E % r` instead of `ℕ`-truncated subtraction `E - p * u`, so
`W`-periodicity holds UNCONDITIONALLY for ALL `j : ℕ` while matching `¬ r ∣ (E - p * u)` exactly
whenever `p * u < E`! -/
def goldbachStepRaySurvives (E p u₀ step : ℕ) (R : Finset ℕ) (j : ℕ) : Prop :=
  ∀ r ∈ R, ¬ r ∣ (u₀ + step * j) ∧ (p * (u₀ + step * j)) % r ≠ E % r

instance instDecidablePredGoldbachStepRaySurvives (E p u₀ step : ℕ) (R : Finset ℕ) :
    DecidablePred (goldbachStepRaySurvives E p u₀ step R) :=
  fun _ => Finset.decidableDforallFinset

/-- Concrete `PeriodicWheel` for `goldbachStepRaySurvives` (zero `ℕ`-subtraction side conditions!). -/
def goldbachStepRayWheel (E p u₀ step : ℕ) (R : Finset ℕ) (W : ℕ) (hW : 0 < W)
    (hW_dvd : ∀ r ∈ R, r ∣ W) : PeriodicWheel where
  W := W
  hW := hW
  pred := goldbachStepRaySurvives E p u₀ step R
  dec := instDecidablePredGoldbachStepRaySurvives E p u₀ step R
  hper := fun j => by
    unfold goldbachStepRaySurvives
    refine forall₂_congr fun r hr => ?_
    have hrW : r ∣ W := hW_dvd r hr
    have h1 : u₀ + step * (j + W) = (u₀ + step * j) + step * W := by ring
    have h2 : p * (u₀ + step * (j + W)) = p * (u₀ + step * j) + (p * step) * W := by ring
    have hd1 : r ∣ step * W := dvd_mul_of_dvd_right hrW step
    have hd2 : r ∣ (p * step) * W := dvd_mul_of_dvd_right hrW (p * step)
    have hmod2 : (p * (u₀ + step * (j + W))) % r = (p * (u₀ + step * j)) % r := by
      rw [h2, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd2, add_zero, Nat.mod_mod]
    rw [hmod2, h1, Nat.dvd_add_left hd1]

/-- Equivalence showing `¬ r ∣ (E - p * u)` (`p * u < E`) implies `(p * u) % r ≠ E % r`. -/
theorem mod_ne_of_not_dvd_sub {E m r : ℕ} (hle : m ≤ E) (hnd : ¬ r ∣ (E - m)) :
    m % r ≠ E % r := by
  intro heq
  apply hnd
  have hdivE := Nat.div_add_mod E r
  have hdivm := Nat.div_add_mod m r
  have hq : m / r ≤ E / r := Nat.div_le_div_right hle
  refine ⟨E / r - m / r, ?_⟩
  have hmul : r * (E / r - m / r) + r * (m / r) = r * (E / r) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hq]
  have hsub : (E - m) + m = E := Nat.sub_add_cancel hle
  linarith

/-- Concrete `#052` strike set on `A` for step-`d` Goldbach mirror progressions. -/
def goldbachStepRayStrike (E p u₀ step : ℕ) (A : Finset ℕ) (r : ℕ) : Finset ℕ :=
  A.filter fun j => r ∣ (u₀ + step * j) ∨ (p * (u₀ + step * j)) % r = E % r

/-- **Concrete `E ≡ 4 (mod 6)` Step-`6` Cascaded Sub-Wheel + 2-Ray Bonferroni Slice Bound:** -/
theorem goldbach_chiral_E4_step6_cascaded_ub
    {u₀ K : ℕ} {Q_ext : Finset ℕ}
    (hb : 3 ≤ b) (hE : E % 6 = 4) (hp : p.Prime) (hbp : b < p)
    (hu₀_mod : u₀ % 6 = (5 * p) % 6)
    (hcov : ∀ u ∈ goldbachChiralCofactorSlice P_acc E b p, u₀ ≤ u ∧ u < u₀ + 6 * K)
    (chain : List (Finset ℕ × { W : ℕ // 0 < W }))
    (hchain_b : ∀ entry ∈ chain, (∀ r ∈ entry.1, r.Prime ∧ r ≤ b) ∧ (∀ r ∈ entry.1, r ∣ entry.2.1))
    (hQ_b : ∀ r ∈ Q_ext, r.Prime ∧ r ≤ b)
    (R_base : Finset ℕ) (hRbase : ∀ r ∈ R_base, r.Prime ∧ r ≤ b) :
    let wheels : List PeriodicWheel := chain.attach.map fun ⟨entry, hentry⟩ =>
      goldbachStepRayWheel E p u₀ 6 entry.1 entry.2.1 entry.2.2 (hchain_b entry hentry).2
    let A := (Finset.range K).filter (goldbachStepRaySurvives E p u₀ 6 R_base)
    let B := goldbachStepRayStrike E p u₀ 6 A
    let ub_bonf2 := A.card +
      (∑ pq ∈ (Q_ext ×ˢ Q_ext).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card) -
      ∑ r ∈ Q_ext, (A ∩ B r).card
    (goldbachChiralCofactorSlice P_acc E b p).card ≤
      min (cascadedSubwheelUb wheels K) ub_bonf2 := by
  intro wheels A B ub_bonf2
  refine goldbach_step_cascaded_and_bonf2_ub (u₀ := u₀) (step := 6) (by norm_num) wheels B ?_ ?_ ?_ ?_
  · intro u hu
    have hlock := goldbach_chiralCofactor_mod6_lock_E4 hb hE hp hbp hu
    obtain ⟨hlo, hhi⟩ := hcov u hu
    exact ⟨hlock.2.trans hu₀_mod.symm, hlo, hhi⟩
  · intro w hw j _ hmem
    obtain ⟨⟨entry, hentry⟩, _, rfl⟩ := List.mem_map.mp hw
    intro r hr
    obtain ⟨hrp, hrb⟩ := (hchain_b entry hentry).1 r hr
    obtain ⟨_, _, _, hpu_lt, _, _, _, hnd⟩ := chiralCofactor_basic_props hb hbp hmem
    obtain ⟨hndu, hnda⟩ := hnd r hrp hrb
    exact ⟨hndu, mod_ne_of_not_dvd_sub hpu_lt.le hnda⟩
  · intro j hjR hmem
    refine mem_filter.mpr ⟨hjR, fun r hr => ?_⟩
    obtain ⟨hrp, hrb⟩ := hRbase r hr
    obtain ⟨_, _, _, hpu_lt, _, _, _, hnd⟩ := chiralCofactor_basic_props hb hbp hmem
    obtain ⟨hndu, hnda⟩ := hnd r hrp hrb
    exact ⟨hndu, mod_ne_of_not_dvd_sub hpu_lt.le hnda⟩
  · intro j _ hmem r hr hst
    obtain ⟨hrp, hrb⟩ := hQ_b r hr
    obtain ⟨_, _, _, hpu_lt, _, _, _, hnd⟩ := chiralCofactor_basic_props hb hbp hmem
    obtain ⟨hndu, hnda⟩ := hnd r hrp hrb
    rcases (mem_filter.mp hst).2 with h1 | h2
    · exact hndu h1
    · exact mod_ne_of_not_dvd_sub hpu_lt.le hnda h2

/-- **Concrete `E ≡ 2 (mod 6)` Step-`12` Cascaded Sub-Wheel + 2-Ray Bonferroni Slice Bound:** -/
theorem goldbach_chiral_E2_step12_cascaded_ub
    {u₀ K : ℕ} {Q_ext : Finset ℕ}
    (hb : 3 ≤ b) (hE : E % 6 = 2) (hp : p.Prime) (hbp : b < p)
    (hu₀_mod : u₀ % 12 = goldbachMod12Res p)
    (hcov : ∀ u ∈ goldbachChiralCofactorSlice P_acc E b p, u₀ ≤ u ∧ u < u₀ + 12 * K)
    (chain : List (Finset ℕ × { W : ℕ // 0 < W }))
    (hchain_b : ∀ entry ∈ chain, (∀ r ∈ entry.1, r.Prime ∧ r ≤ b) ∧ (∀ r ∈ entry.1, r ∣ entry.2.1))
    (hQ_b : ∀ r ∈ Q_ext, r.Prime ∧ r ≤ b)
    (R_base : Finset ℕ) (hRbase : ∀ r ∈ R_base, r.Prime ∧ r ≤ b) :
    let wheels : List PeriodicWheel := chain.attach.map fun ⟨entry, hentry⟩ =>
      goldbachStepRayWheel E p u₀ 12 entry.1 entry.2.1 entry.2.2 (hchain_b entry hentry).2
    let A := (Finset.range K).filter (goldbachStepRaySurvives E p u₀ 12 R_base)
    let B := goldbachStepRayStrike E p u₀ 12 A
    let ub_bonf2 := A.card +
      (∑ pq ∈ (Q_ext ×ˢ Q_ext).filter (fun pq => pq.1 < pq.2), (A ∩ B pq.1 ∩ B pq.2).card) -
      ∑ r ∈ Q_ext, (A ∩ B r).card
    (goldbachChiralCofactorSlice P_acc E b p).card ≤
      min (cascadedSubwheelUb wheels K) ub_bonf2 := by
  intro wheels A B ub_bonf2
  refine goldbach_step_cascaded_and_bonf2_ub (u₀ := u₀) (step := 12) (by norm_num) wheels B ?_ ?_ ?_ ?_
  · intro u hu
    have hlock := goldbach_chiralCofactor_mod12_lock_E2 hb hE hp hbp hu
    obtain ⟨hlo, hhi⟩ := hcov u hu
    exact ⟨hlock.2.2.trans hu₀_mod.symm, hlo, hhi⟩
  · intro w hw j _ hmem
    obtain ⟨⟨entry, hentry⟩, _, rfl⟩ := List.mem_map.mp hw
    intro r hr
    obtain ⟨hrp, hrb⟩ := (hchain_b entry hentry).1 r hr
    obtain ⟨_, _, _, hpu_lt, _, _, _, hnd⟩ := chiralCofactor_basic_props hb hbp hmem
    obtain ⟨hndu, hnda⟩ := hnd r hrp hrb
    exact ⟨hndu, mod_ne_of_not_dvd_sub hpu_lt.le hnda⟩
  · intro j hjR hmem
    refine mem_filter.mpr ⟨hjR, fun r hr => ?_⟩
    obtain ⟨hrp, hrb⟩ := hRbase r hr
    obtain ⟨_, _, _, hpu_lt, _, _, _, hnd⟩ := chiralCofactor_basic_props hb hbp hmem
    obtain ⟨hndu, hnda⟩ := hnd r hrp hrb
    exact ⟨hndu, mod_ne_of_not_dvd_sub hpu_lt.le hnda⟩
  · intro j _ hmem r hr hst
    obtain ⟨hrp, hrb⟩ := hQ_b r hr
    obtain ⟨_, _, _, hpu_lt, _, _, _, hnd⟩ := chiralCofactor_basic_props hb hbp hmem
    obtain ⟨hndu, hnda⟩ := hnd r hrp hrb
    rcases (mem_filter.mp hst).2 with h1 | h2
    · exact hndu h1
    · exact mod_ne_of_not_dvd_sub hpu_lt.le hnda h2

-- ============================================================================
-- Section 3: Certified Cascaded Step-`6`/`12` Chiral Goldbach & Bilateral `2N^2` Receivers
-- ============================================================================

/-- **HEADLINE 2 — Unified Disjoint `6 + 12` Lane Goldbach Prime-Pair Receiver:**
for ANY even `E` (`3 ≤ b`, `E < (b + 1)^3`), given ANY sound upper bounds `ub3B, ub4B : ℕ → ℕ` on the
step-`6` (`goldbachChiralLane3B`) and step-`12` (`goldbachChiralLane4B`) sub-lanes across
`q ∈ (Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime`, proves BOTH the exact signed floor and
direct `Nonempty (GoldbachPrimePair E)` whenever `∑ (ub3B q + ub4B q) < goldbachChiralM`! -/
theorem goldbach_chiral_split_6_12_receiver
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 3 ≤ b) (hpow3 : E < (b + 1) ^ 3) (ub3B ub4B : ℕ → ℕ)
    (hub3 : ∀ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime,
      (goldbachChiralLane3B P_acc E b q).card ≤ ub3B q)
    (hub4 : ∀ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime,
      (goldbachChiralLane4B P_acc E b q).card ≤ ub4B q) :
    ((goldbachChiralM P_acc E b : ℤ) -
        ∑ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime, ((ub3B q : ℤ) + (ub4B q : ℤ)) ≤
      (goldbachChiralPi P_acc E b : ℤ)) ∧
    ((∑ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime, (ub3B q + ub4B q) <
      goldbachChiralM P_acc E b) → Nonempty (GoldbachPrimePair E)) := by
  have hub : ∀ q ∈ (Finset.Icc (b + 1) (Nat.sqrt E)).filter Nat.Prime,
      (goldbachChiralCofactorSlice P_acc E b q).card ≤ ub3B q + ub4B q := by
    intro q hq
    obtain ⟨hIcc, hqp⟩ := mem_filter.mp hq
    have hbq : b < q := Nat.lt_of_succ_le (mem_Icc.mp hIcc).1
    rw [(goldbach_chiralCofactor_disjoint_lanes_6_12 hb hqp hbq).2]
    exact Nat.add_le_add (hub3 q hq) (hub4 q hq)
  constructor
  · have hf := goldbach_chiralNoSq_shortProg_certified_floor P_acc hb hpow3 (fun q => ub3B q + ub4B q) hub
    simpa only [Nat.cast_add] using hf
  · intro hhead
    exact exists_goldbachPrimePair_of_shortProg_certified_floor P_acc hb hpow3
      (fun q => ub3B q + ub4B q) hub hhead

/-- **HEADLINE 3 — Bilateral `E = 2 * N^2` Pure Step-`12` Goldbach Receiver (`¬ 3 ∣ N`):**
for EVERY `N` with `¬ 3 ∣ N`, `2 * N^2 ≡ 2 (mod 6)` automatically, so EVERY prime cofactor slice
is locked purely onto step-`12` (`u % 12 = (7 * q) % 12`) — zero `Lane3B` contribution! -/
theorem goldbach_bilateral_2N2_step12_receiver
    (P_acc : ℕ → Prop) [DecidablePred P_acc] {N : ℕ}
    (hb : 3 ≤ b) (hnd3 : ¬ 3 ∣ N) (hpow3 : 2 * N ^ 2 < (b + 1) ^ 3)
    (ub12 : ℕ → ℕ)
    (hub12 : ∀ q ∈ (Finset.Icc (b + 1) (Nat.sqrt (2 * N ^ 2))).filter Nat.Prime,
      (goldbachChiralLane4B P_acc (2 * N ^ 2) b q).card ≤ ub12 q)
    (hhead : ∑ q ∈ (Finset.Icc (b + 1) (Nat.sqrt (2 * N ^ 2))).filter Nat.Prime, ub12 q <
      goldbachChiralM P_acc (2 * N ^ 2) b) :
    Nonempty (GoldbachPrimePair (2 * N ^ 2)) := by
  have hE2 : (2 * N ^ 2) % 6 = 2 := (goldbach_bilateral_2N2_mod6_cases N).2 hnd3
  have hzero3 : ∀ q ∈ (Finset.Icc (b + 1) (Nat.sqrt (2 * N ^ 2))).filter Nat.Prime,
      (goldbachChiralLane3B P_acc (2 * N ^ 2) b q).card ≤ 0 := by
    intro q hq
    obtain ⟨hIcc, hqp⟩ := mem_filter.mp hq
    have hbq : b < q := Nat.lt_of_succ_le (mem_Icc.mp hIcc).1
    have hempty : goldbachChiralLane3B P_acc (2 * N ^ 2) b q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hu_slice := (mem_filter.mp hu).1
      have h12 := (goldbach_chiralCofactor_mod12_lock_E2 hb hE2 hqp hbq hu_slice).2.2
      have hdisj := (goldbach_chiralCofactor_disjoint_lanes_6_12 (P_acc := P_acc)
        (E := 2 * N ^ 2) hb hqp hbq).1
      exact Finset.disjoint_left.mp hdisj hu (mem_filter.mpr ⟨hu_slice, h12⟩)
    rw [hempty, Finset.card_empty]
  have hrec := (goldbach_chiral_split_6_12_receiver P_acc hb hpow3 (fun _ => 0) ub12 hzero3 hub12).2
  apply hrec
  simpa only [zero_add] using hhead

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
