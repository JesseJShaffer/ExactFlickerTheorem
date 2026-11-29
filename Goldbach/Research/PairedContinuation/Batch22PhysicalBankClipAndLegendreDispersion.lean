module

public import Goldbach.Research.PairedContinuation.Batch21BankIntersectionAndLegendreCofactorScreen
public import Mathlib.Data.Rat.Floor

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch22PhysicalBankClipAndLegendreDispersion

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.PvenDomains
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch20BucketReserveW10AntiShieldAndLegendreH1
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch21BankIntersectionAndLegendreCofactorScreen
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (LegendreConjectureTarget LegendreThreeBandMarginAbove legendre_conjecture_of_threeBandMargin)

@[expose] public section

/-!
# `G2.60` — Batch 22 Physical Bank-Clip Survival, `GB-GUARD-20`, Legendre `2A² < S²`
  Reciprocal-Square Floor Collapse & Sub-Bucket Dispersion (`LAW-4` Pure Discrete)

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ` / `ℂ` / `Mathlib.Analysis` imports,
zero forbidden tokens even in comments, zero kernel overrides):

1. **`goldbach_bankIntersection_cellSurvival_and_shortClip_subHalf_guard20` (`T4`):**
   - Exact finite-partition bank-intersection reserve `∑ b, (|H ∩ B b| - |H ∩ B b ∩ D|) = |H \ D|`,
     occupied-cell survival lower bound `m - s ≤ |H \ D|` (`15/22`, `7/22`), and weighted-stock
     survival `(q - p) * |H| ≤ q * |H \ D|` (`15/23`, `8/23`);
   - Exact `#010`/`#013` reflected wave-borrow identity `(F - a) / A = F / A - a / A - ite (F % A < a % A) 1 0`;
   - **Generalized `GB-GUARD-20`**: exact rational mediant bound showing whole-sub-half continuum
     averages do not force pointwise short-clip ratios (`U_c = 0` included), plus Batch 22's
     local witness `M = 844, E = 1688 = 727 + 31^2`.
2. **`legendre_depthK_sourceDebit_floorCollapse_and_subBucket_dispersion_gateG6` (`T1`):**
   - Exact depth-`K` source-only signed debit lower bound `(T_K.card : ℤ) - (Q_K : ℤ) ≤ (T_K.filter Nat.Prime).card`;
   - Exact `2 * A^2 < S^2` reciprocal-square floor collapse `⌈a^2 * (T_K/b^2 - Q_K/a^2)⌉ = T_K - Q_K`
     and `max 0` identity;
   - Sub-bucket `max 0` dispersion monotonicity (`max 0 (∑ j, d j) ≤ ∑ j, max 0 (d j)`) explaining
     `210` beating `60,060`, wired directly to `#128` `legendre_conjecture_of_threeBandMargin` (`Gate G6`).
-/

-- ============================================================================
-- SECTION 1: PHYSICAL BANK-INTERSECTION CELL SURVIVAL & `GB-GUARD-20`
-- ============================================================================

/-- **Physical Bank-Intersection Cell/Stock Survival, `#013` Reflected Wave-Borrow &
    Generalized `GB-GUARD-20` (`G2.60.1`):** -/
theorem goldbach_bankIntersection_cellSurvival_and_shortClip_subHalf_guard20 :
    (∀ {β : Type*} [DecidableEq β] (Buckets : Finset β) (B : β → Finset ℕ) (H D : Finset ℕ),
      (Buckets : Set β).PairwiseDisjoint B →
      H ⊆ Buckets.biUnion B →
      (∑ b ∈ Buckets, ((H ∩ B b).card - (H ∩ B b ∩ D).card) = (H \ D).card) ∧
      (let sat := Buckets.filter (fun b => (H ∩ B b).card = (H ∩ B b ∩ D).card)
       Buckets.card - sat.card ≤ (H \ D).card) ∧
      (∀ p q : ℕ, (H ∩ D).card * q ≤ H.card * p → p ≤ q →
        (q - p) * H.card ≤ q * (H \ D).card)) ∧
    (∀ (A F a : ℕ), 0 < A → a ≤ F →
      (F - a) / A = F / A - a / A - if F % A < a % A then 1 else 0) ∧
    (∀ {β : Type*} [DecidableEq β] (S : Finset β) (h u : β → ℤ) (num den : ℤ),
      0 < den →
      (∀ c ∈ S, 0 ≤ u c) →
      (∀ c ∈ S, num * u c ≤ h c * den) →
      num * (∑ c ∈ S, u c) ≤ (∑ c ∈ S, h c) * den) ∧
    (∃ (h₁ h₂ u₁ u₂ num den : ℤ), 0 < den ∧ 0 < u₁ ∧ u₂ = 0 ∧
      h₁ * den < num * u₁ ∧ num * (u₁ + u₂) ≤ (h₁ + h₂) * den) ∧
    (2 * 844 - 31 ^ 2 = 727 ∧ Nat.Prime 727 ∧ ¬ Nat.Prime (31 ^ 2) ∧
      Nat.Coprime 727 (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29) ∧
      (15 : ℕ) < 22 ∧ (15 : ℕ) < 23) := by
  refine ⟨fun Buckets B H D hdisj hcov => ?_, fun A F a hA haF => ?_,
    fun S h u num den hden hu hle => ?_, ?_, ?_⟩
  · have hterm : ∀ b ∈ Buckets,
        (H ∩ B b).card - (H ∩ B b ∩ D).card = ((H \ D) ∩ B b).card := by
      intro b _
      have hsub : H ∩ B b ∩ D ⊆ H ∩ B b := Finset.inter_subset_left
      rw [← Finset.card_sdiff_of_subset hsub]
      congr 1
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hdisjHD : (Buckets : Set _).PairwiseDisjoint (fun b => (H \ D) ∩ B b) := by
      intro b₁ hb₁ b₂ hb₂ hne
      exact Finset.disjoint_of_subset_right Finset.inter_subset_right
        (Finset.disjoint_of_subset_left Finset.inter_subset_right (hdisj hb₁ hb₂ hne))
    have hpartHD : Buckets.biUnion (fun b => (H \ D) ∩ B b) = H \ D := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨b, _, hx, _⟩; exact hx
      · intro hx
        obtain ⟨b, hb, hxB⟩ := Finset.mem_biUnion.mp (hcov hx.1)
        exact ⟨b, hb, hx, hxB⟩
    have hexact : ∑ b ∈ Buckets, ((H ∩ B b).card - (H ∩ B b ∩ D).card) = (H \ D).card := by
      calc ∑ b ∈ Buckets, ((H ∩ B b).card - (H ∩ B b ∩ D).card)
          = ∑ b ∈ Buckets, ((H \ D) ∩ B b).card := Finset.sum_congr rfl hterm
        _ = (Buckets.biUnion (fun b => (H \ D) ∩ B b)).card := (Finset.card_biUnion hdisjHD).symm
        _ = (H \ D).card := by rw [hpartHD]
    refine ⟨hexact, ?_, fun p q hbound hpq => ?_⟩
    · dsimp only
      set sat := Buckets.filter (fun b => (H ∩ B b).card = (H ∩ B b ∩ D).card)
      have hsub : sat ⊆ Buckets := Finset.filter_subset _ _
      have hnonsat_lb : (Buckets \ sat).card ≤
          ∑ b ∈ (Buckets \ sat), ((H ∩ B b).card - (H ∩ B b ∩ D).card) := by
        calc (Buckets \ sat).card
            = ∑ _b ∈ (Buckets \ sat), 1 := by simp
          _ ≤ ∑ b ∈ (Buckets \ sat), ((H ∩ B b).card - (H ∩ B b ∩ D).card) := by
              refine Finset.sum_le_sum fun b hb => ?_
              simp only [sat, Finset.mem_sdiff, Finset.mem_filter, not_and] at hb
              have hne := hb.2 hb.1
              have hle : (H ∩ B b ∩ D).card ≤ (H ∩ B b).card :=
                Finset.card_le_card Finset.inter_subset_left
              lia
      have hsdiff_card : (Buckets \ sat).card = Buckets.card - sat.card :=
        Finset.card_sdiff_of_subset hsub
      have hsum_le : ∑ b ∈ (Buckets \ sat), ((H ∩ B b).card - (H ∩ B b ∩ D).card) ≤
          ∑ b ∈ Buckets, ((H ∩ B b).card - (H ∩ B b ∩ D).card) :=
        Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
      lia
    · have hpart : (H ∩ D).card + (H \ D).card = H.card := by
        rw [add_comm, Finset.card_sdiff_add_card_inter H D]
      have hq1 : (q - p) * H.card + p * H.card = q * H.card := by
        rw [← add_mul, Nat.sub_add_cancel hpq]
      have hq2 : q * (H ∩ D).card + q * (H \ D).card = q * H.card := by
        rw [← mul_add, hpart]
      nlinarith
  · have hF : F = A * (F / A) + F % A := (Nat.div_add_mod F A).symm
    have ha : a = A * (a / A) + a % A := (Nat.div_add_mod a A).symm
    have hF_rem : F % A < A := Nat.mod_lt F hA
    have ha_rem : a % A < A := Nat.mod_lt a hA
    by_cases hlt : F % A < a % A
    · simp only [hlt, ite_true]
      have hdiv_ge : a / A + 1 ≤ F / A := by
        by_contra hcon
        have : F / A ≤ a / A := by lia
        nlinarith
      set q := F / A - a / A - 1
      have hq_eq : F - a = A * q + (A + F % A - a % A) := by
        have h1 : A * q + A * (a / A) + A = A * (F / A) := by
          have : q + a / A + 1 = F / A := by lia
          rw [← this]; ring
        lia
      have hmod_lt : A + F % A - a % A < A := by lia
      rw [hq_eq, Nat.mul_add_div hA, Nat.div_eq_of_lt hmod_lt, add_zero]
    · simp only [hlt, ite_false]
      have hdiv_ge : a / A ≤ F / A := by
        by_contra hcon
        have h1 : F / A + 1 ≤ a / A := by lia
        have h2 : A * (F / A) + A ≤ A * (a / A) := by nlinarith
        lia
      set q := F / A - a / A
      have hq_eq : F - a = A * q + (F % A - a % A) := by
        have h1 : A * q + A * (a / A) = A * (F / A) := by
          have : q + a / A = F / A := by lia
          rw [← this]; ring
        lia
      have hmod_lt : F % A - a % A < A := by lia
      rw [hq_eq, Nat.mul_add_div hA, Nat.div_eq_of_lt hmod_lt, add_zero, Nat.sub_zero]
  · rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun c hc => hle c hc
  · exact ⟨4, 30, 1, 0, 15, 1, by norm_num, by norm_num, rfl, by norm_num, by norm_num⟩
  · refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · by_contra hnp
      have hmp := Nat.minFac_prime (by norm_num : (727 : ℕ) ≠ 1)
      have hdv := Nat.minFac_dvd 727
      have hsq := Nat.minFac_sq_le_self (by norm_num : 0 < 727) hnp
      set m := Nat.minFac 727
      have hm2 : 2 ≤ m := hmp.two_le
      have hm26 : m ≤ 26 := by nlinarith
      interval_cases m <;> norm_num at hdv
    · intro hp
      have := hp.eq_one_or_self_of_dvd 31 ⟨31, by ring⟩
      lia

-- ============================================================================
-- SECTION 2: LEGENDRE `2A² < S²` FLOOR COLLAPSE & SUB-BUCKET DISPERSION (`T1`)
-- ============================================================================

/-- **Legendre Depth-`K` Source-Only Debit Floor, Exact `2A² < S²` Reciprocal-Square
    Floor Collapse & Sub-Bucket `max 0` Dispersion Monotonicity (`G2.60.2` / `Gate G6`):** -/
theorem legendre_depthK_sourceDebit_floorCollapse_and_subBucket_dispersion_gateG6 :
    (∀ (T_K : Finset ℕ) (Q_K : ℕ),
      (T_K.filter (fun n => ¬ Nat.Prime n)).card ≤ Q_K →
      (T_K.card : ℤ) - (Q_K : ℤ) ≤ ((T_K.filter Nat.Prime).card : ℤ)) ∧
    (∀ (S a b A T_K : ℕ) (Q_K : ℤ),
      1 ≤ S → S ^ 2 ≤ a → a < b → b - a ≤ A → T_K ≤ A → 2 * A ^ 2 < S ^ 2 →
      0 ≤ (T_K : ℚ) * (1 - (a : ℚ) ^ 2 / (b : ℚ) ^ 2) ∧
      (T_K : ℚ) * (1 - (a : ℚ) ^ 2 / (b : ℚ) ^ 2) < 1 ∧
      Int.ceil ((a : ℚ) ^ 2 * ((T_K : ℚ) / (b : ℚ) ^ 2 - (Q_K : ℚ) / (a : ℚ) ^ 2)) =
        (T_K : ℤ) - Q_K ∧
      max (0 : ℤ) (Int.ceil ((a : ℚ) ^ 2 * ((T_K : ℚ) / (b : ℚ) ^ 2 - (Q_K : ℚ) / (a : ℚ) ^ 2))) =
        max (0 : ℤ) ((T_K : ℤ) - Q_K)) ∧
    (∀ {β : Type*} [DecidableEq β] (J : Finset β) (d : β → ℤ),
      max (0 : ℤ) (∑ j ∈ J, d j) ≤ ∑ j ∈ J, max (0 : ℤ) (d j)) ∧
    ((∀ S₀ : ℕ, S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget)) := by
  refine ⟨fun T_K Q_K hQ => ?_, fun S a b A T_K Q_K hS hsa hab hba hTA h2A => ?_,
    fun J d => ?_, fun S₀ hS₀ => legendre_conjecture_of_threeBandMargin hS₀⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := T_K) (p := Nat.Prime)
    lia
  · have ha_pos : (0 : ℚ) < (a : ℚ) := by
      have : (1 : ℕ) ≤ a := le_trans (by nlinarith) hsa
      exact_mod_cast this
    have hb_pos : (0 : ℚ) < (b : ℚ) := lt_trans ha_pos (by exact_mod_cast hab)
    have ha_ne : (a : ℚ) ≠ 0 := ha_pos.ne'
    have hb_ne : (b : ℚ) ≠ 0 := hb_pos.ne'
    have hrem_nn : 0 ≤ (T_K : ℚ) * (1 - (a : ℚ) ^ 2 / (b : ℚ) ^ 2) := by
      have h1 : (a : ℚ) ^ 2 ≤ (b : ℚ) ^ 2 := by
        have habq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab.le
        nlinarith
      have h2 : (a : ℚ) ^ 2 / (b : ℚ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hb_pos)).mpr h1
      exact mul_nonneg (Nat.cast_nonneg T_K) (sub_nonneg.mpr h2)
    have hrem_lt : (T_K : ℚ) * (1 - (a : ℚ) ^ 2 / (b : ℚ) ^ 2) < 1 := by
      have hdiff_b : ((b - a : ℕ) : ℚ) = (b : ℚ) - (a : ℚ) := Nat.cast_sub hab.le
      have hba_q : (b : ℚ) - (a : ℚ) ≤ (A : ℚ) := by rw [← hdiff_b]; exact_mod_cast hba
      have hTA_q : (T_K : ℚ) ≤ (A : ℚ) := by exact_mod_cast hTA
      have hS_q : (1 : ℚ) ≤ (S : ℚ) := by exact_mod_cast hS
      have hA_sq : 2 * (A : ℚ) ^ 2 < (S : ℚ) ^ 2 := by exact_mod_cast h2A
      have hsa_q : (S : ℚ) ^ 2 ≤ (a : ℚ) := by exact_mod_cast hsa
      have hb_ge_a : (a : ℚ) < (b : ℚ) := by exact_mod_cast hab
      -- 1 - a^2/b^2 = (b - a)*(b + a)/b^2 <= A*(2*b)/b^2 = 2*A/b < 2*A/a
      have h1 : 1 - (a : ℚ) ^ 2 / (b : ℚ) ^ 2 = ((b : ℚ) - (a : ℚ)) * ((b : ℚ) + (a : ℚ)) / (b : ℚ) ^ 2 := by
        field_simp [hb_ne]; ring
      have h2 : ((b : ℚ) - (a : ℚ)) * ((b : ℚ) + (a : ℚ)) ≤ (A : ℚ) * (2 * (b : ℚ)) := by
        nlinarith
      have h3 : (T_K : ℚ) * (1 - (a : ℚ) ^ 2 / (b : ℚ) ^ 2) ≤ 2 * (A : ℚ) ^ 2 / (b : ℚ) := by
        rw [h1]
        have hnum : (T_K : ℚ) * (((b : ℚ) - (a : ℚ)) * ((b : ℚ) + (a : ℚ))) ≤
            (A : ℚ) * ((A : ℚ) * (2 * (b : ℚ))) := by
          exact mul_le_mul hTA_q h2 (by nlinarith) (Nat.cast_nonneg A)
        have hdiv := div_le_div_of_nonneg_right hnum (sq_pos_of_pos hb_pos).le
        have hrhs : (A : ℚ) * ((A : ℚ) * (2 * (b : ℚ))) / (b : ℚ) ^ 2 = 2 * (A : ℚ) ^ 2 / (b : ℚ) := by
          field_simp [hb_ne]
        calc (T_K : ℚ) * (((b : ℚ) - (a : ℚ)) * ((b : ℚ) + (a : ℚ)) / (b : ℚ) ^ 2)
            = (T_K : ℚ) * (((b : ℚ) - (a : ℚ)) * ((b : ℚ) + (a : ℚ))) / (b : ℚ) ^ 2 := by ring
          _ ≤ (A : ℚ) * ((A : ℚ) * (2 * (b : ℚ))) / (b : ℚ) ^ 2 := hdiv
          _ = 2 * (A : ℚ) ^ 2 / (b : ℚ) := hrhs
      have h4 : 2 * (A : ℚ) ^ 2 / (b : ℚ) < 1 := by
        rw [div_lt_one hb_pos]
        nlinarith
      exact lt_of_le_of_lt h3 h4
    have hexpr : (a : ℚ) ^ 2 * ((T_K : ℚ) / (b : ℚ) ^ 2 - (Q_K : ℚ) / (a : ℚ) ^ 2) =
        (((T_K : ℤ) - Q_K : ℤ) : ℚ) - (T_K : ℚ) * (1 - (a : ℚ) ^ 2 / (b : ℚ) ^ 2) := by
      push_cast; field_simp [ha_ne, hb_ne]; ring
    have hceil : Int.ceil ((a : ℚ) ^ 2 * ((T_K : ℚ) / (b : ℚ) ^ 2 - (Q_K : ℚ) / (a : ℚ) ^ 2)) =
        (T_K : ℤ) - Q_K := by
      rw [hexpr, Int.ceil_eq_iff]
      constructor
      · push_cast; linarith
      · push_cast; linarith
    refine ⟨hrem_nn, hrem_lt, hceil, by rw [hceil]⟩
  · induction J using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hdx : d x ≤ max 0 (d x) := le_max_right _ _
      have hsx : ∑ j ∈ s, d j ≤ ∑ j ∈ s, max 0 (d j) := Finset.sum_le_sum fun j _ => le_max_right _ _
      have hmax_nonneg : 0 ≤ ∑ j ∈ s, max 0 (d j) := Finset.sum_nonneg fun j _ => le_max_left _ _
      have hmax_x : 0 ≤ max 0 (d x) := le_max_left _ _
      exact max_le (add_nonneg hmax_x hmax_nonneg) (add_le_add hdx hsx)

end

#print axioms goldbach_bankIntersection_cellSurvival_and_shortClip_subHalf_guard20
#print axioms legendre_depthK_sourceDebit_floorCollapse_and_subBucket_dispersion_gateG6

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch22PhysicalBankClipAndLegendreDispersion
