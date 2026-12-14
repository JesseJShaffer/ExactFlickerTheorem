import TwinPrimes.Research.KorialKPrimorialFrechetAndGate4Bridge
import Goldbach.Research.PairedContinuation.GoldbachJ1PromotionSeamAndModelBPincerBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate4Mod210InertSmallFrechetBridge

open scoped BigOperators
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
  (primorialProd)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachJ1PromotionSeamAndModelBPincerBridge
  (indexedRSC5Of_B_add_ell_eq_zero_iff_squarefree)
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
  (twinAutocorrForbiddenCount harmonicBothOpenInd slidingWindowCount)
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
  (IsDiscreteQuadChar)
open ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation
  (IsPrimeQuadChar)
open ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld
  (charFTDMLiveChannels gate3b_gate4_korial3_origin_pinned_twin_survival_bridge
    gate4_character_ftdm_exponential_chernoff_origin_weld)
open ExactFlickerTheorem.TwinPrimes.Research.KorialKPrimorialFrechetAndGate4Bridge
  (twinModelBRankWeight twin_mod210_frechet_cell_partition_and_admissible_counts
    korialK_primorial_mod210_to_gate4_origin_weld)

attribute [local instance 10] Classical.propDecidable

/-!
# `R15` — Gate 4 × Mod-`210` (`15` Classes) × `InertSmall` Fiberwise Partition & `Model-B` Squarefree Bridge

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports, zero prohibited
tactics or kernel limit overrides):

1. **Mod-`210` (`P₄#`) Admissible Container & Containment (`mod210TwinAdmissible`):**
   - Exposes the `15` twin-admissible residue classes mod `210 = P₄#` (`mod210TwinAdmissible_card_eq_15`)
     and proves `mem_mod210TwinAdmissible_of_rough11`: for EVERY `q ≥ 11`, every `q`-rough pair
     `(n, n + 2)` lands in `n % 210 ∈ mod210TwinAdmissible` (zero `2, 3, 5, 7` hits).
2. **Fiberwise 15-Class `InertSmall` & Pigeonhole Bridge (`gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole`):**
   - Decomposes `S_mm`, `S_bothComp`, `InertSmall_lo`, and `InertSmall_hi` identically across the `15`
     Mod-`210` twin-admissible residue classes, invokes `R13.6` (`gate3b_gate4_korial3_origin_pinned_twin_survival_bridge`)
     simultaneously on every single residue class `c ∈ mod210TwinAdmissible`, and deduces the exact
     pigeonhole lower bound `∃ c ∈ mod210TwinAdmissible, S_mm.card ≤ 15 * S_c.card`.
3. **Korial-3 Square-Immunity × `Model-B` `(-1)` Invariance × Mod-`210` Fréchet & Chernoff Weld:**
   - Proves `korial3_rough_carrier_squarefree` (`∀ n ∈ S_mm, Squarefree n ∧ Squarefree (n + 2)`
     on `[q^2, q^3)` from `χ n = -1`, `χ (n + 2) = -1`, `q`-roughness), yielding `0%` annihilation under
     `twinModelBRankWeight (-1)` (`(∑ n ∈ S_mm, twinModelBRankWeight (-1) w n) + ∑ n ∈ S_mm, w n = 2 * ∑ n ∈ S_mm, w n`)
     alongside `R14` Mod-`210` Fréchet refinement and Gate 4 `R13a→R13b` Chernoff contraction.
-/

-- ============================================================================
-- Section 1: Mod-210 (`P₄#`) Twin-Admissible Residue Container (`card = 15`)
-- ============================================================================

/-- Exact set of `15` twin-admissible residue classes modulo `P₄# = 210`. -/
def mod210TwinAdmissible : Finset ℕ :=
  (Finset.range 210).filter (fun r => Nat.Coprime r 210 ∧ Nat.Coprime (r + 2) 210)

/-- Exact CRT cardinality `|mod210TwinAdmissible| = 15`. -/
theorem mod210TwinAdmissible_card_eq_15 : mod210TwinAdmissible.card = 15 := by
  have h := twin_mod210_frechet_cell_partition_and_admissible_counts
    (T := ∅) (z := 1) (c := 1) (B_max := 1) (Q := 0)
    le_rfl (by norm_num) (by norm_num) (fun _ hx => by simp at hx) (fun _ hx => by simp at hx)
  exact h.2.2.1

private lemma prime_dvd_210_lt_11 {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ 210) : p < 11 := by
  have h210 : 210 = 2 * (3 * (5 * 7)) := by norm_num
  rw [h210] at hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | hrem1
  · have hEq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp h2
    rw [hEq]; norm_num
  · rcases hp.dvd_mul.mp hrem1 with h3 | hrem2
    · have hEq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp h3
      rw [hEq]; norm_num
    · rcases hp.dvd_mul.mp hrem2 with h5 | h7
      · have hEq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h5
        rw [hEq]; norm_num
      · have hEq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).mp h7
        rw [hEq]; norm_num

private lemma coprime_210_of_rough_mod {q n x : ℕ} (hq11 : 11 ≤ q)
    (hx : x = n % 210 ∨ x = n % 210 + 2)
    (hrough : ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) :
    Nat.Coprime x 210 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  set g := x.gcd 210
  have hg_dvd_x : g ∣ x := Nat.gcd_dvd_left x 210
  have hg_dvd_210 : g ∣ 210 := Nat.gcd_dvd_right x 210
  have hg0 : g ≠ 0 := by
    intro hgz
    rw [hgz] at hg_dvd_210
    norm_num at hg_dvd_210
  set p := g.minFac
  have hp_pr : Nat.Prime p := Nat.minFac_prime hne1
  have hp_dvd_g : p ∣ g := Nat.minFac_dvd g
  have hp_dvd_x : p ∣ x := dvd_trans hp_dvd_g hg_dvd_x
  have hp_dvd_210 : p ∣ 210 := dvd_trans hp_dvd_g hg_dvd_210
  have hp_lt_q : p < q := lt_of_lt_of_le (prime_dvd_210_lt_11 hp_pr hp_dvd_210) hq11
  have hmod_add : 210 * (n / 210) + n % 210 = n := Nat.div_add_mod n 210
  have hp_dvd_mul : p ∣ 210 * (n / 210) := dvd_mul_of_dvd_left hp_dvd_210 (n / 210)
  rcases hx with rfl | rfl
  · have hp_dvd_n : p ∣ n := by rw [← hmod_add]; exact dvd_add hp_dvd_mul hp_dvd_x
    exact (hrough p hp_lt_q hp_pr).1 hp_dvd_n
  · have hp_dvd_n2 : p ∣ n + 2 := by
      have hadd2 : 210 * (n / 210) + (n % 210 + 2) = n + 2 := by
        rw [← Nat.add_assoc, hmod_add]
      rw [← hadd2]
      exact dvd_add hp_dvd_mul hp_dvd_x
    exact (hrough p hp_lt_q hp_pr).2 hp_dvd_n2

/-- Every `q`-rough pair `(n, n + 2)` with `11 ≤ q` satisfies `n % 210 ∈ mod210TwinAdmissible`. -/
theorem mem_mod210TwinAdmissible_of_rough11 {q n : ℕ} (hq11 : 11 ≤ q)
    (hrough : ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) :
    n % 210 ∈ mod210TwinAdmissible := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n (by norm_num)), ?_⟩
  exact ⟨coprime_210_of_rough_mod hq11 (Or.inl rfl) hrough,
    coprime_210_of_rough_mod hq11 (Or.inr rfl) hrough⟩

-- ============================================================================
-- Section 2: Fiberwise 15-Class Mod-210 `InertSmall` Partition & Pigeonhole
-- ============================================================================

/-- **Gate 4 × Mod-`210` (`15`-Class) `InertSmall` Fiberwise Partition & Per-Class Survival (`R15.1`):**
    On any `11 ≤ q` Korial-3 rough `(-1, -1)` shell `S_mm` (`[q^2, hi]` with `hi + 2 < q^3`):
    1. All `|S_mm|`, `|S_bothComp|`, `InertSmall_lo`, and `InertSmall_hi` partition identically
       across the `15` residue classes `c ∈ mod210TwinAdmissible`;
    2. Under zero split primes up to `√(hi + 2)`, EVERY single residue class `c ∈ mod210TwinAdmissible`
       satisfying `InertSmall_lo(c) + InertSmall_hi(c) < |S_c| + |S_bothComp(c)|` contains an exact
       twin prime `n ∈ S_mm` with `n % 210 = c`;
    3. Exact discrete pigeonhole: `∃ c ∈ mod210TwinAdmissible, S_mm.card ≤ 15 * S_c.card`. -/
theorem gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole
    (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi : ℕ} (hχ : IsDiscreteQuadChar χ)
    (hq11 : 11 ≤ q) (hhi : hi + 2 < q ^ 3)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) :
    let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
    let S_lo_comp := S_mm.filter (fun n => ¬ Nat.Prime n)
    let S_hi_comp := S_mm.filter (fun n => ¬ Nat.Prime (n + 2))
    let S_bothComp := S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))
    let InertSmall_lo := ∑ r ∈ P_inert_sq, (S_lo_comp.filter (fun n => n.minFac = r)).card
    let InertSmall_hi := ∑ r ∈ P_inert_sq, (S_hi_comp.filter (fun n => (n + 2).minFac = r)).card
    let S_cls : ℕ → Finset ℕ := fun c => S_mm.filter (fun n => n % 210 = c)
    let S_cls_both : ℕ → Finset ℕ := fun c =>
      (S_cls c).filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))
    let InertSmall_cls_lo : ℕ → ℕ := fun c =>
      ∑ r ∈ P_inert_sq, (((S_cls c).filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
    let InertSmall_cls_hi : ℕ → ℕ := fun c =>
      ∑ r ∈ P_inert_sq,
        (((S_cls c).filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
    mod210TwinAdmissible.card = 15 ∧
    (∀ n ∈ S_mm, n % 210 ∈ mod210TwinAdmissible) ∧
    (S_mm.card = ∑ c ∈ mod210TwinAdmissible, (S_cls c).card) ∧
    (S_bothComp.card = ∑ c ∈ mod210TwinAdmissible, (S_cls_both c).card) ∧
    (InertSmall_lo = ∑ c ∈ mod210TwinAdmissible, InertSmall_cls_lo c) ∧
    (InertSmall_hi = ∑ c ∈ mod210TwinAdmissible, InertSmall_cls_hi c) ∧
    ((∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + 2) → Nat.Prime p → χ p ≠ 1) →
      ∀ c ∈ mod210TwinAdmissible,
        InertSmall_cls_lo c + InertSmall_cls_hi c < (S_cls c).card + (S_cls_both c).card →
        ∃ n ∈ S_cls c, Nat.Prime n ∧ Nat.Prime (n + 2)) ∧
    (∃ c ∈ mod210TwinAdmissible, S_mm.card ≤ 15 * (S_cls c).card) := by
  intro P_inert_sq S_lo_comp S_hi_comp S_bothComp InertSmall_lo InertSmall_hi
    S_cls S_cls_both InertSmall_cls_lo InertSmall_cls_hi
  have hmem_adm : ∀ n ∈ S_mm, n % 210 ∈ mod210TwinAdmissible := fun n hn =>
    mem_mod210TwinAdmissible_of_rough11 hq11 (hS n hn).2.2.2.2
  have hcard_Smm : S_mm.card = ∑ c ∈ mod210TwinAdmissible, (S_cls c).card :=
    Finset.card_eq_sum_card_fiberwise hmem_adm
  have hcard_both : S_bothComp.card = ∑ c ∈ mod210TwinAdmissible, (S_cls_both c).card := by
    have hf : S_bothComp.card =
        ∑ c ∈ mod210TwinAdmissible, (S_bothComp.filter (fun n => n % 210 = c)).card :=
      Finset.card_eq_sum_card_fiberwise (fun n hn => hmem_adm n (Finset.mem_filter.mp hn).1)
    rw [hf]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ext n; simp only [S_bothComp, S_cls_both, S_cls, Finset.mem_filter]; tauto
  have hcard_lo : InertSmall_lo = ∑ c ∈ mod210TwinAdmissible, InertSmall_cls_lo c := by
    dsimp only [InertSmall_lo]
    have step1 : (∑ r ∈ P_inert_sq, (S_lo_comp.filter (fun n => n.minFac = r)).card) =
        ∑ r ∈ P_inert_sq, ∑ c ∈ mod210TwinAdmissible,
          ((S_lo_comp.filter (fun n => n.minFac = r)).filter (fun n => n % 210 = c)).card := by
      refine Finset.sum_congr rfl fun r _ => ?_
      exact Finset.card_eq_sum_card_fiberwise
        (fun n hn => hmem_adm n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)
    rw [step1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [InertSmall_cls_lo]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    ext n; simp only [S_lo_comp, S_cls, Finset.mem_filter]; tauto
  have hcard_hi : InertSmall_hi = ∑ c ∈ mod210TwinAdmissible, InertSmall_cls_hi c := by
    dsimp only [InertSmall_hi]
    have step1 : (∑ r ∈ P_inert_sq, (S_hi_comp.filter (fun n => (n + 2).minFac = r)).card) =
        ∑ r ∈ P_inert_sq, ∑ c ∈ mod210TwinAdmissible,
          ((S_hi_comp.filter (fun n => (n + 2).minFac = r)).filter (fun n => n % 210 = c)).card := by
      refine Finset.sum_congr rfl fun r _ => ?_
      exact Finset.card_eq_sum_card_fiberwise
        (fun n hn => hmem_adm n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)
    rw [step1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [InertSmall_cls_hi]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    ext n; simp only [S_hi_comp, S_cls, Finset.mem_filter]; tauto
  have hper_cls :
      (∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + 2) → Nat.Prime p → χ p ≠ 1) →
      ∀ c ∈ mod210TwinAdmissible,
        InertSmall_cls_lo c + InertSmall_cls_hi c < (S_cls c).card + (S_cls_both c).card →
        ∃ n ∈ S_cls c, Nat.Prime n ∧ Nat.Prime (n + 2) := by
    intro hnosplit c _ hlt
    have hq2 : 2 ≤ q := Nat.le_trans (by norm_num : (2 : ℕ) ≤ 11) hq11
    have h13 := gate3b_gate4_korial3_origin_pinned_twin_survival_bridge
      (S_cls c) (gap := 2) hχ hq2 hhi le_rfl (fun n hn => hS n (Finset.mem_filter.mp hn).1)
    exact (h13.2 hnosplit).2.2 hlt
  have hpig : ∃ c ∈ mod210TwinAdmissible, S_mm.card ≤ 15 * (S_cls c).card := by
    by_contra hno
    have hall : ∀ c ∈ mod210TwinAdmissible, 15 * (S_cls c).card < S_mm.card := fun c hc => by
      by_contra hle
      exact hno ⟨c, hc, Nat.le_of_not_lt hle⟩
    have h11 : 11 ∈ mod210TwinAdmissible :=
      mem_mod210TwinAdmissible_of_rough11 (q := 11) le_rfl fun ℓ hℓ hp =>
        ⟨fun hd => (by
          have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).mp hd
          rw [heq] at hℓ
          norm_num at hℓ),
         fun hd => (by
          have heq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)).mp hd
          rw [heq] at hℓ
          norm_num at hℓ)⟩
    have hsum_lt : (∑ c ∈ mod210TwinAdmissible, 15 * (S_cls c).card) <
        ∑ _c ∈ mod210TwinAdmissible, S_mm.card :=
      Finset.sum_lt_sum (fun c hc => le_of_lt (hall c hc)) ⟨11, h11, hall 11 h11⟩
    rw [← Finset.mul_sum, ← hcard_Smm, Finset.sum_const, mod210TwinAdmissible_card_eq_15,
      smul_eq_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  exact ⟨mod210TwinAdmissible_card_eq_15, hmem_adm, hcard_Smm, hcard_both,
    hcard_lo, hcard_hi, hper_cls, hpig⟩

-- ============================================================================
-- Section 3: Korial-3 Squarefree Immunity, `Model-B` `(-1)` Invariance & Weld
-- ============================================================================

private lemma korial3_rough_single_squarefree {χ : ℕ → ℤ} {q u : ℕ}
    (hχ : IsDiscreteQuadChar χ) (hq2 : 2 ≤ q) (hqu : q ^ 2 ≤ u) (hu3 : u < q ^ 3)
    (hχu : χ u = -1) (hrough : ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ u)) :
    Squarefree u := by
  intro d hd
  rw [Nat.isUnit_iff]
  by_contra hd1
  have hu_pos : 4 ≤ u := le_trans (by nlinarith : 4 ≤ q ^ 2) hqu
  have hd0 : d ≠ 0 := by
    intro hdz
    rw [hdz, zero_mul] at hd
    have huz : u = 0 := zero_dvd_iff.mp hd
    rw [huz] at hu_pos
    norm_num at hu_pos
  set p := d.minFac
  have hp_pr : Nat.Prime p := Nat.minFac_prime hd1
  have hp_dvd_d : p ∣ d := Nat.minFac_dvd d
  have hp2_dvd_u : p ^ 2 ∣ u := dvd_trans (by rw [sq]; exact mul_dvd_mul hp_dvd_d hp_dvd_d) hd
  have hqp : q ≤ p := by
    by_contra hlt
    exact hrough p (not_le.mp hlt) hp_pr
      (dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hp2_dvd_u)
  set m := u / p ^ 2
  have hmul : p ^ 2 * m = u := Nat.mul_div_cancel' hp2_dvd_u
  have hp_pos : 1 ≤ p := hp_pr.one_le
  have hm_pos : 1 ≤ m :=
    Nat.div_pos (Nat.le_of_dvd (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4) hu_pos) hp2_dvd_u)
      (pow_pos hp_pos 2)
  have hq2_le_p2 : q ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hqp 2
  have hm_lt_q : m < q := by
    by_contra hge
    have hle1 : q ^ 2 * q ≤ p ^ 2 * m := Nat.mul_le_mul hq2_le_p2 (Nat.le_of_not_lt hge)
    have hq3 : q ^ 2 * q = q ^ 3 := by ring
    rw [hq3, hmul] at hle1
    exact lt_irrefl _ (lt_of_lt_of_le hu3 hle1)
  rcases eq_or_lt_of_le hm_pos with hm1 | hm2
  · rw [← hm1, mul_one, sq] at hmul
    have hχsq : χ p * χ p = -1 := by rw [← hχ.2.1 p p, hmul]; exact hχu
    rcases hχ.2.2 p with h | h | h <;> rw [h] at hχsq <;> norm_num at hχsq
  · set ℓ := m.minFac
    have hℓ_pr : Nat.Prime ℓ := Nat.minFac_prime (Nat.ne_of_gt hm2)
    have hℓ_le_m : ℓ ≤ m := Nat.minFac_le (Nat.lt_trans Nat.zero_lt_one hm2)
    have hℓ_dvd_u : ℓ ∣ u := dvd_trans (Nat.minFac_dvd m) (by rw [← hmul]; exact dvd_mul_left m (p ^ 2))
    exact hrough ℓ (lt_of_le_of_lt hℓ_le_m hm_lt_q) hℓ_pr hℓ_dvd_u

/-- **Korial-3 Squarefree Carrier (`R15.2`):**
    On ANY `q`-rough `(-1, -1)` Korial-3 shell (`2 ≤ q`, `q^2 ≤ n ≤ hi`, `hi + 2 < q^3`),
    100% of both coordinates satisfy `Squarefree n ∧ Squarefree (n + 2)`. -/
theorem korial3_rough_carrier_squarefree
    (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi : ℕ} (hχ : IsDiscreteQuadChar χ)
    (hq2 : 2 ≤ q) (hhi : hi + 2 < q ^ 3)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) :
    ∀ n ∈ S_mm, Squarefree n ∧ Squarefree (n + 2) := by
  intro n hn
  obtain ⟨hlo, hle, hχ1, hχ2, hrough⟩ := hS n hn
  have hsf1 : Squarefree n :=
    korial3_rough_single_squarefree hχ hq2 hlo
      (lt_of_le_of_lt (Nat.le_trans hle (Nat.le_add_right hi 2)) hhi)
      hχ1 (fun ℓ hlt hp => (hrough ℓ hlt hp).1)
  have hsf2 : Squarefree (n + 2) :=
    korial3_rough_single_squarefree hχ hq2
      (Nat.le_trans hlo (Nat.le_add_right n 2))
      (lt_of_le_of_lt (Nat.add_le_add_right hle 2) hhi)
      hχ2 (fun ℓ hlt hp => (hrough ℓ hlt hp).2)
  exact ⟨hsf1, hsf2⟩

/-- **Korial-3 Square Immunity × `Model-B` `(-1)` Invariance × Mod-`210` Fréchet & Chernoff Weld (`R15.3`):**
    Unifies `R15.1` (`15`-class Mod-`210` partition & pigeonhole), `R15.2` (`100%` `Squarefree` Korial-3
    carrier with `0%` `twinModelBRankWeight (-1)` loss), `R14` Mod-`210` Fréchet refinement (`cellW = 210`),
    and Gate 4 `R13a→R13b` coupled character FTDM Chernoff exponential contraction. -/
theorem gate4_korial3_square_immunity_modelB_and_chernoff_mod210_weld
    (S_mm : Finset ℕ) (w : ℕ → ℚ) {χD : ℕ → ℤ} {q hi L_mm : ℕ} (hχD : IsDiscreteQuadChar χD)
    (hq11 : 11 ≤ q) (hhi : hi + 2 < q ^ 3) (hLmm : L_mm ≤ S_mm.card)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χD n = -1 ∧ χD (n + 2) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2)))
    {T : Finset ℕ} {z c B_max Q : ℕ}
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hTL : ∀ x ∈ T, 2 ≤ x ∧ x ≤ B_max ∧ isGuardedRough z x)
    (hTU : ∀ x ∈ T, 2 ≤ x + 2 ∧ x + 2 ≤ B_max ∧ isGuardedRough z (x + 2))
    {D step b₁ b₂ L m : ℕ} {χP : ℕ → ℤ} (Q_sel Q₂ : Finset ℕ)
    (hχP : IsPrimeQuadChar D χP) (hD7 : 7 ≤ D) (hD34 : χP (D - 1) = -1)
    (hb : b₁ ≤ b₂) (hcop_sD : Nat.Coprime step D) (hgap_D : ¬ (D ∣ (b₂ - b₁)))
    (hdisj : Disjoint Q_sel Q₂) (hD_sel : D ∉ Q_sel) (hD_Q₂ : D ∉ Q₂)
    (hQsel : ∀ r ∈ Q_sel, Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)))
    (hQ₂ : ∀ r ∈ Q₂, Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)) ∧
      ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) r d = 4) :
    (∀ n ∈ S_mm, Squarefree n ∧ Squarefree (n + 2) ∧
      (indexedRSC5Of n).B + (indexedRSC5Of n).ell +
        (indexedRSC5Of (n + 2)).B + (indexedRSC5Of (n + 2)).ell = 0) ∧
    ((∑ n ∈ S_mm, twinModelBRankWeight (-1) w n) + ∑ n ∈ S_mm, w n = 2 * ∑ n ∈ S_mm, w n) ∧
    (∃ c210 ∈ mod210TwinAdmissible, S_mm.card ≤ 15 * (S_mm.filter (fun n => n % 210 = c210)).card) ∧
    (primorialProd 4 = 210 ∧
      ((Finset.range 210).filter (fun r => Nat.Coprime r 210)).card = 48 ∧
      mod210TwinAdmissible.card = 15) ∧
    (4 * ((charFTDMLiveChannels D χP Q_sel step b₁ b₂).card : ℤ) =
      ((D : ℤ) - 3) * ((∏ q ∈ Q_sel, (q - 2) : ℕ) : ℤ) ∧
      (L = m * (D * ∏ q ∈ Q_sel, q) →
        (∏ q ∈ Q₂, q) ^ (m * (charFTDMLiveChannels D χP Q_sel step b₁ b₂).card) *
          ((Finset.range ((D * ∏ q ∈ Q_sel, q) * ∏ q ∈ Q₂, q)).filter (fun a =>
            slidingWindowCount ((D * ∏ q ∈ Q_sel, q) * ∏ q ∈ Q₂, q) L
              (fun j =>
                ((if χP (step * j + b₁) = -1 ∧ χP (step * j + b₂) = -1 then 1 else 0) *
                  harmonicBothOpenInd Q_sel step b₁ b₂ j) *
                  harmonicBothOpenInd Q₂ step b₁ b₂ j) a = 0)).card ≤
          (D * ∏ q ∈ Q_sel, q) * (∏ q ∈ Q₂, q) *
            ((∏ q ∈ Q₂, q) - (∏ q ∈ Q₂, (q - 2))) ^
              (m * (charFTDMLiveChannels D χP Q_sel step b₁ b₂).card))) := by
  have hq2 : 2 ≤ q := Nat.le_trans (by norm_num : (2 : ℕ) ≤ 11) hq11
  have hsf := korial3_rough_carrier_squarefree S_mm hχD hq2 hhi hS
  have hzero : ∀ n ∈ S_mm, Squarefree n ∧ Squarefree (n + 2) ∧
      (indexedRSC5Of n).B + (indexedRSC5Of n).ell +
        (indexedRSC5Of (n + 2)).B + (indexedRSC5Of (n + 2)).ell = 0 := by
    intro n hn
    obtain ⟨hsf1, hsf2⟩ := hsf n hn
    have hlo : 1 ≤ n := by have := (hS n hn).1; nlinarith
    have h1 := (indexedRSC5Of_B_add_ell_eq_zero_iff_squarefree hlo).mpr hsf1
    have h2 :=
      (indexedRSC5Of_B_add_ell_eq_zero_iff_squarefree (Nat.le_trans hlo (Nat.le_add_right n 2))).mpr
        hsf2
    exact ⟨hsf1, hsf2, by rw [h1, Nat.zero_add, h2]⟩
  have hmb : (∑ n ∈ S_mm, twinModelBRankWeight (-1) w n) + ∑ n ∈ S_mm, w n =
      2 * ∑ n ∈ S_mm, w n := by
    unfold twinModelBRankWeight
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hBl := (hzero n hn).2.2
    simp only [hBl, ↓reduceIte, pow_zero, one_mul]
    ring
  have hpig := (gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole
    S_mm hχD hq11 hhi hS).2.2.2.2.2.2.2
  have hfr := twin_mod210_frechet_cell_partition_and_admissible_counts (Q := Q)
    hz_le hc_le hz4 hTL hTU
  have hw := korialK_primorial_mod210_to_gate4_origin_weld S_mm (m := m) hχD hq2 hhi hLmm hS
    Q_sel Q₂ hχP hD7 hD34 hb hcop_sD hgap_D hdisj hD_sel hD_Q₂ hQsel hQ₂
  exact ⟨hzero, hmb, hpig, ⟨hfr.1, hfr.2.1, mod210TwinAdmissible_card_eq_15⟩, hw.2⟩


end ExactFlickerTheorem.TwinPrimes.Research.Gate4Mod210InertSmallFrechetBridge
