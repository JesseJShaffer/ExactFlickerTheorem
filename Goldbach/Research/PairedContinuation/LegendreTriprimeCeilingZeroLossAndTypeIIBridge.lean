module

public import Goldbach.Research.PairedContinuation.Batch23LegendreConstructiveCofactorAndParityFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreTriprimeCeilingZeroLossAndTypeIIBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch23LegendreConstructiveCofactorAndParityFloor
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (LegendreConjectureTarget LegendreThreeBandMarginAbove legendre_conjecture_of_threeBandMargin)

@[expose] public section

/-!
# `G2.63` (`#2 P2-D1` Legendre Gate `G6`) — Triprime Ceiling, Zero-Loss Rigidity & Type-II Bridge

Pure discrete `ℕ / ℤ` (`LAW-4` & `LAW-5` clean: zero continuous/analytic imports, zero forbidden tokens):
1. `legendre_mixedTriprime_singleHit_and_natTrunc_ceiling`: unique `p^2 * q` factorization of
   head-clear mixed triprimes in `(S^2, (S+1)^2)`, single-hit uniqueness per `p` from
   `2*S + 1 < (h*z + 1)^2 ≤ p^2`, explicit `Finset.card_le_card_of_injOn` ceiling into
   `Ioc (h*z) (Nat.sqrt ((S+1)^2 / (h*z + 1)))`, zero-triprime cutoff, and concrete witnesses
   `S = 81 (h = 2)`, `S = 4119 (h = 4)`, `S = 262239 (h = 8)`.
2. `legendre_cellwise_exactLoss_twoMin_and_T_le_two_zeroLoss`: exact cellwise parity-receiver loss
   `(P_K : ℤ) - max c_K ((c_K % 2 + 2) % 2) = 2 * min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ)`,
   zero-loss rigidity for `P_K ≤ 1 ∨ D_K = 0` and `A = 12` (`T_K ≤ 2`), and the full cellwise
   hierarchy from `(∑ T_K) - (∑ Q_K)` through the parity-floor boost to `∑ max c_K ...` and `∑ P_K`.
3. `legendre_nonCircular_typeII_global_and_zeroPrime_obstruction`: non-circular source-side Type-II
   bridge `∑ Q_K < ∑ T_K ⇒ 1 ≤ ∑ P_K ⇒ ∃ p ∈ (S^2, (S+1)^2), Prime p`, wiring to Gate `G6`
   (`LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget` for `S₀ ≤ 33`), and the exact
   zero-prime parity-floor obstruction `oddExcessCells.card ≤ ∑ M_K`.
-/

-- ============================================================================
-- SECTION 1: MIXED TRIPRIME FACTORIZATION, SINGLE-HIT & SHELL HELPERS
-- ============================================================================

private lemma mixedTriprime_factor_bounds {S h n : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hlo : S ^ 2 < n) (hhi : n < (S + 1) ^ 2) (hclear : h * Nat.sqrt S < n.minFac)
    (hmix : isMixedTriprime n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
      h * Nat.sqrt S < p ∧ h * Nat.sqrt S < q ∧
      p ≤ Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1)) ∧ n = p ^ 2 * q := by
  have hlo' : S * S < n := by simpa [sq] using hlo
  obtain ⟨⟨p, q, hp, hq, hpq, _, _, hn⟩, _⟩ :=
    (legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.1
      S h n hS hh hlo' hhi hclear).2.2.2.1 hmix
  have hzp : h * Nat.sqrt S < p :=
    lt_of_lt_of_le hclear (Nat.minFac_le_of_dvd hp.two_le ⟨p * q, by rw [hn]; ring⟩)
  have hzq : h * Nat.sqrt S < q :=
    lt_of_lt_of_le hclear (Nat.minFac_le_of_dvd hq.two_le ⟨p ^ 2, by rw [hn]; ring⟩)
  have hmul_le : p ^ 2 * (h * Nat.sqrt S + 1) ≤ (S + 1) ^ 2 := by
    have h1 : p ^ 2 * (h * Nat.sqrt S + 1) ≤ p ^ 2 * q := Nat.mul_le_mul_left (p ^ 2) (Nat.succ_le_of_lt hzq)
    exact le_trans (by rw [hn]; exact h1) hhi.le
  have hp_ceil : p ≤ Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1)) :=
    Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa [sq] using hmul_le))
  exact ⟨p, q, hp, hq, hpq, hzp, hzq, hp_ceil, hn⟩

private lemma mixedTriprime_factor_unique {n p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (_hq₁ : Nat.Prime q₁) (_hne₁ : p₁ ≠ q₁) (hn₁ : n = p₁ ^ 2 * q₁)
    (hp₂ : Nat.Prime p₂) (hq₂ : Nat.Prime q₂) (hne₂ : p₂ ≠ q₂) (hn₂ : n = p₂ ^ 2 * q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hp12 : p₁ = p₂ := by
    have hdvd : p₁ ∣ p₂ ^ 2 * q₂ := by rw [← hn₂, hn₁]; exact ⟨p₁ * q₁, by ring⟩
    rcases hp₁.dvd_mul.mp hdvd with hsq | hq2
    · exact (hp₂.eq_one_or_self_of_dvd p₁ (hp₁.dvd_of_dvd_pow hsq)).resolve_left hp₁.ne_one
    · have hp1_q2 : p₁ = q₂ := (hq₂.eq_one_or_self_of_dvd p₁ hq2).resolve_left hp₁.ne_one
      have hmul_eq : p₁ * (p₁ * q₁) = p₁ * p₂ ^ 2 := by
        calc p₁ * (p₁ * q₁) = p₁ ^ 2 * q₁ := by ring
          _ = n := hn₁.symm
          _ = p₂ ^ 2 * q₂ := hn₂
          _ = p₁ * p₂ ^ 2 := by rw [← hp1_q2]; ring
      have hcancel : p₁ * q₁ = p₂ ^ 2 := Nat.mul_left_cancel hp₁.pos hmul_eq
      have hp1_eq_p2 : p₁ = p₂ :=
        (hp₂.eq_one_or_self_of_dvd p₁ (hp₁.dvd_of_dvd_pow ⟨q₁, by rw [← hcancel]⟩)).resolve_left hp₁.ne_one
      exact absurd (hp1_eq_p2.symm.trans hp1_q2) hne₂
  have hq12 : q₁ = q₂ := by
    have hmul_q : p₁ ^ 2 * q₁ = p₁ ^ 2 * q₂ := by
      calc p₁ ^ 2 * q₁ = n := hn₁.symm
        _ = p₂ ^ 2 * q₂ := hn₂
        _ = p₁ ^ 2 * q₂ := by rw [hp12]
    exact Nat.mul_left_cancel (by rw [sq]; exact Nat.mul_pos hp₁.pos hp₁.pos) hmul_q
  exact ⟨hp12, hq12⟩

private lemma shell_doubleS_lt_headClear_sq {S h : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h) :
    2 * S + 1 < (h * Nat.sqrt S + 1) ^ 2 := by
  set z := Nat.sqrt S
  have hz_lt : S < (z + 1) * (z + 1) := Nat.lt_succ_sqrt S
  have hz_pos : 1 ≤ z := by
    by_contra hz0
    have hzeq : z = 0 := by lia
    rw [hzeq] at hz_lt
    lia
  have h2z_le : 2 * z ≤ h * z := Nat.mul_le_mul_right z hh
  have h1 : 2 * S + 1 ≤ 2 * z ^ 2 + 4 * z + 1 := by nlinarith
  have h2 : 2 * z ^ 2 + 4 * z + 1 < (2 * z + 1) ^ 2 := by nlinarith
  have h3 : (2 * z + 1) ^ 2 ≤ (h * z + 1) ^ 2 := by nlinarith
  lia

private lemma mixedTriprime_singleHit_per_base {S h p q₁ q₂ : ℕ}
    (hS : 2 ≤ S) (hh : 2 ≤ h) (hp : h * Nat.sqrt S < p)
    (hlo₁ : S ^ 2 < p ^ 2 * q₁) (hhi₁ : p ^ 2 * q₁ < (S + 1) ^ 2)
    (hlo₂ : S ^ 2 < p ^ 2 * q₂) (hhi₂ : p ^ 2 * q₂ < (S + 1) ^ 2) :
    2 * S + 1 < (h * Nat.sqrt S + 1) ^ 2 ∧ 2 * S + 1 < p ^ 2 ∧ q₁ = q₂ := by
  have hbound := shell_doubleS_lt_headClear_sq hS hh
  have hle_p : h * Nat.sqrt S + 1 ≤ p := Nat.succ_le_of_lt hp
  have hsq_p : (h * Nat.sqrt S + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hle_p 2
  have hp2 : 2 * S + 1 < p ^ 2 := lt_of_lt_of_le hbound hsq_p
  have hS_expand : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
    · have hstep : p ^ 2 * q₁ + p ^ 2 ≤ p ^ 2 * q₂ := by
        calc p ^ 2 * q₁ + p ^ 2 = p ^ 2 * (q₁ + 1) := by ring
          _ ≤ p ^ 2 * q₂ := Nat.mul_le_mul_left (p ^ 2) hlt
      rw [hS_expand] at hhi₂; lia
    · exact heq
    · have hstep : p ^ 2 * q₂ + p ^ 2 ≤ p ^ 2 * q₁ := by
        calc p ^ 2 * q₂ + p ^ 2 = p ^ 2 * (q₂ + 1) := by ring
          _ ≤ p ^ 2 * q₁ := Nat.mul_le_mul_left (p ^ 2) hgt
      rw [hS_expand] at hhi₁; lia
  exact ⟨hbound, hp2, hq⟩

private lemma sqrt_div_le_of_lt_cube {S h z : ℕ}
    (hz_lo : z * z ≤ S) (hz_hi : S < (z + 1) * (z + 1)) (hcube : (S + 1) ^ 2 < (h * z + 1) ^ 3) :
    Nat.sqrt ((S + 1) ^ 2 / (h * z + 1)) ≤ h * z ∧ h * z = h * Nat.sqrt S := by
  have hz_ge : z ≤ Nat.sqrt S := Nat.le_sqrt.mpr hz_lo
  have hz_le : Nat.sqrt S ≤ z := by by_contra hgt; have := Nat.sqrt_le S; nlinarith
  set q := (S + 1) ^ 2 / (h * z + 1)
  have hqm : q * (h * z + 1) ≤ (S + 1) ^ 2 := Nat.div_mul_le_self _ _
  have hq_lt : q < (h * z + 1) ^ 2 := by
    by_contra hge
    have hle : (h * z + 1) ^ 2 ≤ q := by lia
    have hcub : (h * z + 1) ^ 3 ≤ q * (h * z + 1) := by
      rw [show (h * z + 1) ^ 3 = (h * z + 1) ^ 2 * (h * z + 1) by ring]
      exact Nat.mul_le_mul_right _ hle
    lia
  have hsqrt_le : Nat.sqrt q ≤ h * z := by
    by_contra hgt
    have h1 : h * z + 1 ≤ Nat.sqrt q := by lia
    have h2 : (h * z + 1) ^ 2 ≤ (Nat.sqrt q) ^ 2 := Nat.pow_le_pow_left h1 2
    have hsq : (Nat.sqrt q) ^ 2 ≤ q := Nat.sqrt_le' q
    lia
  exact ⟨hsqrt_le, by rw [le_antisymm hz_le hz_ge]⟩

private lemma shell_cell_rel {β : Type} (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ)
    (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hCells : ∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) :
    ∀ K ∈ Cells,
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      ((C K).card : ℤ) - ((∑ n ∈ C K, m n : ℕ) : ℤ) =
        (((C K).filter Nat.Prime).card : ℤ) -
          ((((C K).filter isMixedTriprime).card : ℤ) + 2 * (((C K).filter isDistinctTriprime).card : ℤ)) := by
  intro K hK; dsimp only
  set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
  have hC_K : ∀ n ∈ C K, S * S < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac := fun n hn => by
    obtain ⟨h1, h2, h3⟩ := hCells K hK n hn; exact ⟨by simpa [sq] using h1, h2, h3⟩
  have h2 := legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.2 S h (C K) hS hh hC_K
  have hZ := (legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.1 (C K) m h2.1).1
  rw [h2.2] at hZ; push_cast at hZ ⊢; exact hZ

-- ============================================================================
-- SECTION 2: THEOREM 1 — MIXED TRIPRIME SINGLE-HIT & `Nat.sqrt` CEILING
-- ============================================================================

/-- **Mixed Triprime Unique Factorization, Single-Hit Bound & Constructive `Nat.sqrt` Ceiling:**
    Every head-clear mixed triprime in `(S^2, (S+1)^2)` factors uniquely as `p^2 * q` with
    `h * Nat.sqrt S < p ≤ Nat.sqrt ((S + 1)^2 / (h * Nat.sqrt S + 1))`, hits at most once per `p`
    because `2 * S + 1 < (h * Nat.sqrt S + 1)^2 ≤ p^2`, injects into the prime interval
    `Ioc (h * Nat.sqrt S) (Nat.sqrt ((S + 1)^2 / (h * Nat.sqrt S + 1)))`, and vanishes cleanly at
    `S = 81 (h = 2)`, `S = 4119 (h = 4)`, `S = 262239 (h = 8)`. -/
theorem legendre_mixedTriprime_singleHit_and_natTrunc_ceiling :
    (∀ (S h n : ℕ), 2 ≤ S → 2 ≤ h → S ^ 2 < n → n < (S + 1) ^ 2 →
      h * Nat.sqrt S < n.minFac → isMixedTriprime n →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
        h * Nat.sqrt S < p ∧ h * Nat.sqrt S < q ∧
        p ≤ Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1)) ∧ n = p ^ 2 * q) ∧
      (∀ p₁ q₁ p₂ q₂ : ℕ,
        Nat.Prime p₁ → Nat.Prime q₁ → p₁ ≠ q₁ → n = p₁ ^ 2 * q₁ →
        Nat.Prime p₂ → Nat.Prime q₂ → p₂ ≠ q₂ → n = p₂ ^ 2 * q₂ →
        p₁ = p₂ ∧ q₁ = q₂)) ∧
    (∀ (S h p q₁ q₂ : ℕ), 2 ≤ S → 2 ≤ h → h * Nat.sqrt S < p →
      S ^ 2 < p ^ 2 * q₁ → p ^ 2 * q₁ < (S + 1) ^ 2 →
      S ^ 2 < p ^ 2 * q₂ → p ^ 2 * q₂ < (S + 1) ^ 2 →
      2 * S + 1 < (h * Nat.sqrt S + 1) ^ 2 ∧ 2 * S + 1 < p ^ 2 ∧ q₁ = q₂) ∧
    (∀ (S h : ℕ) (C : Finset ℕ), 2 ≤ S → 2 ≤ h →
      (∀ n ∈ C, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      (C.filter isMixedTriprime).card ≤
        ((Finset.Ioc (h * Nat.sqrt S) (Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1)))).filter Nat.Prime).card ∧
      (Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1)) ≤ h * Nat.sqrt S →
        (C.filter isMixedTriprime).card = 0)) ∧
    (Nat.sqrt ((81 + 1) ^ 2 / (2 * Nat.sqrt 81 + 1)) ≤ 2 * Nat.sqrt 81 ∧
      Nat.sqrt ((4119 + 1) ^ 2 / (4 * Nat.sqrt 4119 + 1)) ≤ 4 * Nat.sqrt 4119 ∧
      Nat.sqrt ((262239 + 1) ^ 2 / (8 * Nat.sqrt 262239 + 1)) ≤ 8 * Nat.sqrt 262239 ∧
      (∀ C : Finset ℕ, (∀ n ∈ C, 81 ^ 2 < n ∧ n < 82 ^ 2 ∧ 2 * Nat.sqrt 81 < n.minFac) →
        (C.filter isMixedTriprime).card = 0) ∧
      (∀ C : Finset ℕ, (∀ n ∈ C, 4119 ^ 2 < n ∧ n < 4120 ^ 2 ∧ 4 * Nat.sqrt 4119 < n.minFac) →
        (C.filter isMixedTriprime).card = 0) ∧
      (∀ C : Finset ℕ, (∀ n ∈ C, 262239 ^ 2 < n ∧ n < 262240 ^ 2 ∧ 8 * Nat.sqrt 262239 < n.minFac) →
        (C.filter isMixedTriprime).card = 0)) := by
  have hceil : ∀ (S h : ℕ) (C : Finset ℕ), 2 ≤ S → 2 ≤ h →
      (∀ n ∈ C, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      (C.filter isMixedTriprime).card ≤
        ((Finset.Ioc (h * Nat.sqrt S) (Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1)))).filter Nat.Prime).card ∧
      (Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1)) ≤ h * Nat.sqrt S → (C.filter isMixedTriprime).card = 0) := by
    intro S h C hS hh hC
    set hz := h * Nat.sqrt S; set M := C.filter isMixedTriprime
    set U := (Finset.Ioc hz (Nat.sqrt ((S + 1) ^ 2 / (hz + 1)))).filter Nat.Prime
    have hmem_prop : ∀ n ∈ M, ∃ p : ℕ, Nat.Prime p ∧ hz < p ∧
        p ≤ Nat.sqrt ((S + 1) ^ 2 / (hz + 1)) ∧ ∃ q : ℕ, Nat.Prime q ∧ p ≠ q ∧ n = p ^ 2 * q := fun n hn => by
      obtain ⟨hnC, hmix⟩ := Finset.mem_filter.mp hn; obtain ⟨hlo, hhi, hclear⟩ := hC n hnC
      obtain ⟨p, q, hp, hq, hpq, hzp, _, hp_ceil, hnpq⟩ := mixedTriprime_factor_bounds hS hh hlo hhi hclear hmix
      exact ⟨p, hp, hzp, hp_ceil, q, hq, hpq, hnpq⟩
    let f : ℕ → ℕ := fun n => if hn : n ∈ M then Classical.choose (hmem_prop n hn) else 0
    have hmaps : ∀ n ∈ M, f n ∈ U := fun n hn => by
      have hf : f n = Classical.choose (hmem_prop n hn) := dite_eq_left hn
      obtain ⟨hp, hzp, hp_ceil, _⟩ := Classical.choose_spec (hmem_prop n hn)
      rw [hf]; exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzp, hp_ceil⟩, hp⟩
    have hinj : ∀ n₁ ∈ M, ∀ n₂ ∈ M, f n₁ = f n₂ → n₁ = n₂ := fun n₁ hn₁ n₂ hn₂ hfeq => by
      have hf₁ : f n₁ = Classical.choose (hmem_prop n₁ hn₁) := dite_eq_left hn₁
      have hf₂ : f n₂ = Classical.choose (hmem_prop n₂ hn₂) := dite_eq_left hn₂
      obtain ⟨_, hzp₁, _, q₁, _, _, hn₁_eq⟩ := Classical.choose_spec (hmem_prop n₁ hn₁)
      obtain ⟨_, _, _, q₂, _, _, hn₂_eq⟩ := Classical.choose_spec (hmem_prop n₂ hn₂)
      set p₁ := Classical.choose (hmem_prop n₁ hn₁); set p₂ := Classical.choose (hmem_prop n₂ hn₂)
      have hp_eq : p₁ = p₂ := by rw [← hf₁, ← hf₂, hfeq]
      obtain ⟨hlo₁, hhi₁, _⟩ := hC n₁ (Finset.mem_filter.mp hn₁).1
      obtain ⟨hlo₂, hhi₂, _⟩ := hC n₂ (Finset.mem_filter.mp hn₂).1
      rw [hn₁_eq] at hlo₁ hhi₁; rw [hn₂_eq, ← hp_eq] at hlo₂ hhi₂
      have hq_eq := (mixedTriprime_singleHit_per_base hS hh hzp₁ hlo₁ hhi₁ hlo₂ hhi₂).2.2
      rw [hn₁_eq, hn₂_eq, ← hp_eq, hq_eq]
    have hcard_le : M.card ≤ U.card := Finset.card_le_card_of_injOn f hmaps hinj
    refine ⟨hcard_le, fun hcut => ?_⟩
    have hempty : U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; simp only [U, Finset.mem_filter, Finset.mem_Ioc] at hp; lia
    rw [hempty, Finset.card_empty] at hcard_le; exact Nat.eq_zero_of_le_zero hcard_le
  have hw81 := sqrt_div_le_of_lt_cube (S := 81) (h := 2) (z := 9) (by norm_num) (by norm_num) (by norm_num)
  have hw4119 := sqrt_div_le_of_lt_cube (S := 4119) (h := 4) (z := 64) (by norm_num) (by norm_num) (by norm_num)
  have hw262239 := sqrt_div_le_of_lt_cube (S := 262239) (h := 8) (z := 512) (by norm_num) (by norm_num) (by norm_num)
  have hc81 : Nat.sqrt ((81 + 1) ^ 2 / (2 * Nat.sqrt 81 + 1)) ≤ 2 * Nat.sqrt 81 := by rw [← hw81.2]; exact hw81.1
  have hc4119 : Nat.sqrt ((4119 + 1) ^ 2 / (4 * Nat.sqrt 4119 + 1)) ≤ 4 * Nat.sqrt 4119 := by rw [← hw4119.2]; exact hw4119.1
  have hc262239 : Nat.sqrt ((262239 + 1) ^ 2 / (8 * Nat.sqrt 262239 + 1)) ≤ 8 * Nat.sqrt 262239 := by rw [← hw262239.2]; exact hw262239.1
  refine ⟨fun S h n hS hh hlo hhi hclear hmix =>
      ⟨mixedTriprime_factor_bounds hS hh hlo hhi hclear hmix,
       fun p₁ q₁ p₂ q₂ hp₁ hq₁ hne₁ hn₁ hp₂ hq₂ hne₂ hn₂ =>
         mixedTriprime_factor_unique hp₁ hq₁ hne₁ hn₁ hp₂ hq₂ hne₂ hn₂⟩,
    fun S h p q₁ q₂ hS hh hp hlo₁ hhi₁ hlo₂ hhi₂ => mixedTriprime_singleHit_per_base hS hh hp hlo₁ hhi₁ hlo₂ hhi₂,
    hceil, hc81, hc4119, hc262239,
    fun C hC => (hceil 81 2 C (by norm_num) (by norm_num) hC).2 hc81,
    fun C hC => (hceil 4119 4 C (by norm_num) (by norm_num) hC).2 hc4119,
    fun C hC => (hceil 262239 8 C (by norm_num) (by norm_num) hC).2 hc262239⟩

-- ============================================================================
-- SECTION 3: THEOREM 2 — CELLWISE EXACT LOSS, ZERO-LOSS & HIERARCHY
-- ============================================================================

private lemma cellwise_exactLoss_identity {T_K Q_K P_K M_K D_K : ℕ}
    (hrel : (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ))) :
    let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
    (P_K : ℤ) - max c_K ((c_K % 2 + 2) % 2) = 2 * min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) := by
  dsimp only; set c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
  have hmod_add : (c_K % 2 + 2) % 2 = c_K % 2 :=
    (legendre_batch23_parityFloor_s10e11Cert_and_gateG6_transfer.2.1 T_K Q_K P_K M_K D_K hrel).1
  have hc_eq : c_K = (P_K : ℤ) - 2 * (D_K : ℤ) := by lia
  have hc_mod : c_K % 2 = (P_K : ℤ) % 2 := by
    rw [hc_eq, Int.sub_emod, Int.mul_emod]
    have h2 : (2 : ℤ) % 2 = 0 := by norm_num
    rw [h2, zero_mul, Int.zero_emod, sub_zero, Int.emod_emod]
  have hmod_val : (c_K % 2 + 2) % 2 = ((P_K % 2 : ℕ) : ℤ) := by
    rw [hmod_add, hc_mod]; push_cast; rfl
  have hPZ : (P_K : ℤ) = 2 * ((P_K / 2 : ℕ) : ℤ) + ((P_K % 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod P_K 2).symm
  rw [hmod_val]
  rcases le_or_gt D_K (P_K / 2) with hle | hgt
  · rw [min_eq_left (by exact_mod_cast hle), max_eq_left (by lia)]; lia
  · rw [min_eq_right (by exact_mod_cast hgt.le), max_eq_right (by lia)]; lia

private lemma prime_not_isDistinctTriprime {n : ℕ} (hp : Nat.Prime n) : ¬ isDistinctTriprime n := by
  intro hd
  have hsub : n.primeFactorsList.toFinset ⊆ {n} := fun x hx => by
    rw [List.mem_toFinset] at hx; rw [Finset.mem_singleton]
    exact (hp.eq_one_or_self_of_dvd x (Nat.dvd_of_mem_primeFactorsList hx)).resolve_left
      (Nat.prime_of_mem_primeFactorsList hx).ne_one
  have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle; have h3 := hd.2; lia

/-- **Exact Cellwise Parity-Receiver Loss, `T_K ≤ 2` (`A = 12`) Zero-Loss Rigidity & Hierarchy:**
    1. Exact cellwise loss `(P_K : ℤ) - max c_K ((c_K % 2 + 2) % 2) = 2 * min D_K (P_K / 2)`,
       forcing zero loss whenever `P_K ≤ 1 ∨ D_K = 0` or `P_K + D_K ≤ T_K ∧ T_K ≤ 2`;
    2. `100%` exactness on any `A = 12` (`T_K ≤ 2`) partition (both abstract and head-clear shell);
    3. Full cellwise hierarchy `(∑ T_K) - (∑ Q_K) ≤ lane_boost + ∑ max 0 (T_K - Q_K) ≤ ∑ max c_K ... ≤ ∑ P_K`. -/
theorem legendre_cellwise_exactLoss_twoMin_and_T_le_two_zeroLoss :
    (∀ (T_K Q_K P_K M_K D_K : ℕ),
      (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ)) →
      let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
      (P_K : ℤ) - max c_K ((c_K % 2 + 2) % 2) = 2 * min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) ∧
      ((P_K ≤ 1 ∨ D_K = 0) → (P_K : ℤ) - max c_K ((c_K % 2 + 2) % 2) = 0) ∧
      ((P_K + D_K ≤ T_K ∧ T_K ≤ 2) → (P_K : ℤ) - max c_K ((c_K % 2 + 2) % 2) = 0)) ∧
    (∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K + D_K K ≤ T_K K ∧ T_K K ≤ 2) →
      ∑ K ∈ Cells, max ((T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ))
          ((((T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)) % 2 + 2) % 2) =
        ∑ K ∈ Cells, (P_K K : ℤ)) ∧
    (∀ {β : Type} [DecidableEq β] (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ),
      2 ≤ S → 2 ≤ h →
      (∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      (∀ K ∈ Cells, (C K).card ≤ 2) →
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      let T_K := fun K => (C K).card
      let Q_K := fun K => ∑ n ∈ C K, m n
      let P_K := fun K => ((C K).filter Nat.Prime).card
      let M_K := fun K => ((C K).filter isMixedTriprime).card
      let c_K := fun K => (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
      ∑ K ∈ Cells, max (c_K K) ((c_K K % 2 + 2) % 2) = ∑ K ∈ Cells, (P_K K : ℤ)) ∧
    (∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      let oddExcessCells :=
        Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      let c_K := fun K => (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
      (∑ K ∈ Cells, (T_K K : ℤ)) - (∑ K ∈ Cells, (Q_K K : ℤ)) ≤
        max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) +
          ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ∧
      max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) +
          ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤
        ∑ K ∈ Cells, max (c_K K) ((c_K K % 2 + 2) % 2) ∧
      ∑ K ∈ Cells, max (c_K K) ((c_K K % 2 + 2) % 2) ≤ ∑ K ∈ Cells, (P_K K : ℤ)) := by
  have hcell : ∀ T_K Q_K P_K M_K D_K : ℕ,
      (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ)) →
      let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
      (P_K : ℤ) - max c_K ((c_K % 2 + 2) % 2) = 2 * min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) ∧
      ((P_K ≤ 1 ∨ D_K = 0) → (P_K : ℤ) - max c_K ((c_K % 2 + 2) % 2) = 0) ∧
      ((P_K + D_K ≤ T_K ∧ T_K ≤ 2) → (P_K : ℤ) - max c_K ((c_K % 2 + 2) % 2) = 0) := by
    intro T_K Q_K P_K M_K D_K hrel; dsimp only
    have hid := cellwise_exactLoss_identity hrel
    have hzero : P_K ≤ 1 ∨ D_K = 0 →
        (P_K : ℤ) - max ((T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ))
          ((((T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)) % 2 + 2) % 2) = 0 := fun hdisj => by
      rw [hid]; rcases hdisj with hP1 | hD0
      · rw [Nat.div_eq_of_lt (by lia)]; simp only [Nat.cast_zero]
        rw [min_eq_right (Int.natCast_nonneg D_K), mul_zero]
      · rw [hD0]; simp only [Nat.cast_zero]
        rw [min_eq_left (Int.natCast_nonneg (P_K / 2)), mul_zero]
    exact ⟨hid, hzero, fun ⟨hPD, hT2⟩ => hzero (by lia)⟩
  have hpart : ∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K + D_K K ≤ T_K K ∧ T_K K ≤ 2) →
      ∑ K ∈ Cells, max ((T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ))
          ((((T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)) % 2 + 2) % 2) =
        ∑ K ∈ Cells, (P_K K : ℤ) := fun Cells T_K Q_K P_K M_K D_K hrel hT2 =>
    Finset.sum_congr rfl fun K hK => by
      have h0 := (hcell (T_K K) (Q_K K) (P_K K) (M_K K) (D_K K) (hrel K hK)).2.2 (hT2 K hK); lia
  refine ⟨hcell, hpart, fun {β} _ S h Cells C hS hh hCells hC2 => ?_, fun {β} _ Cells T_K Q_K P_K M_K D_K hrel => ?_⟩
  · dsimp only
    set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
    set T_K := fun K => (C K).card; set Q_K := fun K => ∑ n ∈ C K, m n
    set P_K := fun K => ((C K).filter Nat.Prime).card
    set M_K := fun K => ((C K).filter isMixedTriprime).card
    set D_K := fun K => ((C K).filter isDistinctTriprime).card
    have hPD : ∀ K ∈ Cells, P_K K + D_K K ≤ T_K K ∧ T_K K ≤ 2 := fun K hK => by
      have hdisj : Disjoint ((C K).filter Nat.Prime) ((C K).filter isDistinctTriprime) :=
        Finset.disjoint_left.mpr fun n hn1 hn2 =>
          prime_not_isDistinctTriprime (Finset.mem_filter.mp hn1).2 (Finset.mem_filter.mp hn2).2
      have hcard : P_K K + D_K K ≤ T_K K := by
        dsimp only [P_K, D_K, T_K]; rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      exact ⟨hcard, hC2 K hK⟩
    exact hpart Cells T_K Q_K P_K M_K D_K (shell_cell_rel S h Cells C hS hh hCells) hPD
  · dsimp only
    set oddExcessCells := Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
    set c_K := fun K => (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
    have hlow : (∑ K ∈ Cells, (T_K K : ℤ)) - (∑ K ∈ Cells, (Q_K K : ℤ)) ≤
        max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) +
          ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∑ K ∈ Cells, ((T_K K : ℤ) - (Q_K K : ℤ)) ≤ ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) :=
        Finset.sum_le_sum fun K _ => le_max_right (0 : ℤ) _
      have h2 : (0 : ℤ) ≤ max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) := le_max_left _ _
      lia
    have hpt_max : ∀ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤ max (c_K K) ((c_K K % 2 + 2) % 2) :=
      fun K _ => max_le (le_max_of_le_right (Int.emod_nonneg _ (by norm_num)))
        (le_max_of_le_left (by dsimp only [c_K]; lia))
    have hsum_max := Finset.sum_le_sum hpt_max
    have hpt_boost : ∀ K ∈ Cells,
        max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) + (if K ∈ oddExcessCells then (1 : ℤ) else 0) ≤
          max (c_K K) ((c_K K % 2 + 2) % 2) + (M_K K : ℤ) := fun K hK => by
      by_cases hodd : K ∈ oddExcessCells
      · simp only [hodd, ↓reduceIte]; obtain ⟨_, hTQ_lt, hodd_mod⟩ := Finset.mem_filter.mp hodd
        rw [max_eq_left (by lia), zero_add]
        rcases Nat.eq_zero_or_pos (M_K K) with hM0 | hMpos
        · have hc_eq : c_K K = 0 - ((Q_K K : ℤ) - (T_K K : ℤ)) := by dsimp only [c_K]; rw [hM0]; lia
          have hmod1 : c_K K % 2 = 1 := by rw [hc_eq, Int.sub_emod, hodd_mod]; norm_num
          have hright1 : (c_K K % 2 + 2) % 2 = 1 := by rw [hmod1]; norm_num
          have hge1 : (1 : ℤ) ≤ max (c_K K) ((c_K K % 2 + 2) % 2) := le_max_of_le_right (by lia)
          lia
        · have hge0 : (0 : ℤ) ≤ max (c_K K) ((c_K K % 2 + 2) % 2) :=
            le_max_of_le_right (Int.emod_nonneg _ (by norm_num))
          lia
      · simp only [hodd, ↓reduceIte, add_zero]; have := hpt_max K hK; lia
    have hsum_boost : (∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ))) + (oddExcessCells.card : ℤ) ≤
        (∑ K ∈ Cells, max (c_K K) ((c_K K % 2 + 2) % 2)) + ((∑ K ∈ Cells, M_K K : ℕ) : ℤ) := by
      have h1 := Finset.sum_le_sum hpt_boost
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at h1
      have heq : Cells.filter (fun K => K ∈ oddExcessCells) = oddExcessCells := by
        ext K; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.filter_subset _ _) h, h⟩⟩
      rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      rwa [Nat.cast_sum]
    have hmid : max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) +
        ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤
        ∑ K ∈ Cells, max (c_K K) ((c_K K % 2 + 2) % 2) := by
      rcases le_total (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) with hnn | hnp
      · rw [max_eq_right hnn]; lia
      · rw [max_eq_left hnp, zero_add]; exact hsum_max
    have htop : ∑ K ∈ Cells, max (c_K K) ((c_K K % 2 + 2) % 2) ≤ ∑ K ∈ Cells, (P_K K : ℤ) :=
      Finset.sum_le_sum fun K hK =>
        (legendre_batch23_parityFloor_s10e11Cert_and_gateG6_transfer.2.1
          (T_K K) (Q_K K) (P_K K) (M_K K) (D_K K) (hrel K hK)).2
    exact ⟨hlow, hmid, htop⟩

-- ============================================================================
-- SECTION 4: THEOREM 3 — TYPE-II GLOBAL BRIDGE & ZERO-PRIME OBSTRUCTION
-- ============================================================================

/-- **Non-Circular Source-Side Type-II Global Bridge, Gate `G6` Wiring & Zero-Prime Obstruction:**
    1. Pure source-side deficit `∑ Q_K < ∑ T_K` on any head-clear shell partition yields
       `1 ≤ ∑ P_K` and an explicit prime `p ∈ (S^2, (S+1)^2)`;
    2. All-`S ≥ 2` source-side deficit discharges `LegendreConjectureTarget`, wired alongside
       `S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget`;
    3. Exact zero-prime parity-floor obstruction: if `∀ K ∈ Cells, P_K K = 0`, then
       `oddExcessCells.card ≤ ∑ M_K`, `max 0 (oddExcessCells.card - totalMixedMK) = 0`,
       `∑ max 0 (T_K - Q_K) = 0`, and `∑ T_K ≤ ∑ Q_K`. -/
theorem legendre_nonCircular_typeII_global_and_zeroPrime_obstruction :
    (∀ {β : Type} [DecidableEq β] (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ),
      2 ≤ S → 2 ≤ h →
      (∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      let T_K := fun K => (C K).card
      let Q_K := fun K => ∑ n ∈ C K, m n
      let P_K := fun K => ((C K).filter Nat.Prime).card
      ∑ K ∈ Cells, Q_K K < ∑ K ∈ Cells, T_K K →
      1 ≤ ∑ K ∈ Cells, P_K K ∧ ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p) ∧
    (((∀ S : ℕ, 2 ≤ S →
        ∃ (β : Type) (_ : DecidableEq β) (Cells : Finset β) (C : β → Finset ℕ) (h : ℕ),
          2 ≤ h ∧
          (∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) ∧
          ∑ K ∈ Cells, (∑ n ∈ C K, (distinctSourceOffers (h * Nat.sqrt S) S n).card) <
            ∑ K ∈ Cells, (C K).card) → LegendreConjectureTarget) ∧
      (∀ S₀ : ℕ, S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget)) ∧
    ((∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K = 0) →
      let oddExcessCells :=
        Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      let totalMixedMK := ∑ K ∈ Cells, M_K K
      oddExcessCells.card ≤ totalMixedMK ∧
      max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) = 0 ∧
      ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) = 0 ∧
      ∑ K ∈ Cells, T_K K ≤ ∑ K ∈ Cells, Q_K K) ∧
     (∀ {β : Type} [DecidableEq β] (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ),
      2 ≤ S → 2 ≤ h →
      (∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      (∀ K ∈ Cells, ((C K).filter Nat.Prime).card = 0) →
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      let T_K := fun K => (C K).card
      let Q_K := fun K => ∑ n ∈ C K, m n
      let M_K := fun K => ((C K).filter isMixedTriprime).card
      let oddExcessCells :=
        Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      oddExcessCells.card ≤ ∑ K ∈ Cells, M_K K ∧
      max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) = 0 ∧
      ∑ K ∈ Cells, T_K K ≤ ∑ K ∈ Cells, Q_K K)) := by
  have hTypeII : ∀ {β : Type} [DecidableEq β] (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ),
      2 ≤ S → 2 ≤ h →
      (∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      ∑ K ∈ Cells, (∑ n ∈ C K, (distinctSourceOffers (h * Nat.sqrt S) S n).card) < ∑ K ∈ Cells, (C K).card →
      1 ≤ ∑ K ∈ Cells, ((C K).filter Nat.Prime).card ∧
        ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p := by
    intro β _ S h Cells C hS hh hCells hlt
    set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
    set T_K := fun K => (C K).card; set Q_K := fun K => ∑ n ∈ C K, m n
    set P_K := fun K => ((C K).filter Nat.Prime).card
    set M_K := fun K => ((C K).filter isMixedTriprime).card
    set D_K := fun K => ((C K).filter isDistinctTriprime).card
    have hhier := legendre_cellwise_exactLoss_twoMin_and_T_le_two_zeroLoss.2.2.2
      Cells T_K Q_K P_K M_K D_K (shell_cell_rel S h Cells C hS hh hCells)
    have hdiff_pos : (1 : ℤ) ≤ (∑ K ∈ Cells, (T_K K : ℤ)) - (∑ K ∈ Cells, (Q_K K : ℤ)) := by
      have hltZ : (∑ K ∈ Cells, (Q_K K : ℤ)) < (∑ K ∈ Cells, (T_K K : ℤ)) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum]; exact_mod_cast hlt
      lia
    have hsum_pos : 1 ≤ ∑ K ∈ Cells, P_K K := by
      exact_mod_cast (show (1 : ℤ) ≤ ((∑ K ∈ Cells, P_K K : ℕ) : ℤ) by
        rw [Nat.cast_sum]; exact le_trans hdiff_pos (le_trans hhier.1 (le_trans hhier.2.1 hhier.2.2)))
    have hex_K : ∃ K ∈ Cells, 1 ≤ P_K K := by
      by_contra hnone
      have hsum0 : ∑ K ∈ Cells, P_K K = 0 := Finset.sum_eq_zero fun K hK => by
        have : ¬ 1 ≤ P_K K := fun h1 => hnone ⟨K, hK, h1⟩; lia
      lia
    obtain ⟨K, hK, hPK⟩ := hex_K; obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hPK
    obtain ⟨hp_C, hp_pr⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨hlo, hhi, _⟩ := hCells K hK p hp_C
    exact ⟨hsum_pos, p, by simpa [sq] using hlo, by simpa [sq] using hhi, hp_pr⟩
  have hobs : ∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K = 0) →
      let oddExcessCells := Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      let totalMixedMK := ∑ K ∈ Cells, M_K K
      oddExcessCells.card ≤ totalMixedMK ∧ max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) = 0 ∧
      ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) = 0 ∧ ∑ K ∈ Cells, T_K K ≤ ∑ K ∈ Cells, Q_K K := by
    intro β _ Cells T_K Q_K P_K M_K D_K hrel hP0; dsimp only
    set oddExcessCells := Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
    set totalMixedMK := ∑ K ∈ Cells, M_K K
    have hlane := legendre_batch23_parityFloor_s10e11Cert_and_gateG6_transfer.1 Cells T_K Q_K P_K M_K D_K hrel
    have hsum_P0 : ∑ K ∈ Cells, (P_K K : ℤ) = 0 := Finset.sum_eq_zero fun K hK => by rw [hP0 K hK]; rfl
    rw [hsum_P0] at hlane
    have hboost_nn : (0 : ℤ) ≤ max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) := le_max_left _ _
    have hex_nn : (0 : ℤ) ≤ ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) :=
      Finset.sum_nonneg fun K _ => le_max_left _ _
    have hboost0 : max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) = 0 := by lia
    have hex0 : ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) = 0 := by lia
    have hcard_le : oddExcessCells.card ≤ totalMixedMK := by
      exact_mod_cast show (oddExcessCells.card : ℤ) ≤ (totalMixedMK : ℤ) by
        by_contra hgt; have hpos : (0 : ℤ) < (oddExcessCells.card : ℤ) - (totalMixedMK : ℤ) := by lia
        rw [max_eq_right hpos.le] at hboost0; lia
    have hdiff_le0 : (∑ K ∈ Cells, (T_K K : ℤ)) - (∑ K ∈ Cells, (Q_K K : ℤ)) ≤ 0 := by
      rw [← Finset.sum_sub_distrib, ← hex0]; exact Finset.sum_le_sum fun K _ => le_max_right (0 : ℤ) _
    have hTQ : ∑ K ∈ Cells, T_K K ≤ ∑ K ∈ Cells, Q_K K := by
      exact_mod_cast (show ((∑ K ∈ Cells, T_K K : ℕ) : ℤ) ≤ ((∑ K ∈ Cells, Q_K K : ℕ) : ℤ) by
        rw [Nat.cast_sum, Nat.cast_sum]; lia)
    exact ⟨hcard_le, hboost0, hex0, hTQ⟩
  refine ⟨hTypeII, ⟨fun hAll S hS => ?_, fun S₀ hS₀ => legendre_conjecture_of_threeBandMargin hS₀⟩,
    hobs, fun {β} _ S h Cells C hS hh hCells hP0 => ?_⟩
  · rcases eq_or_lt_of_le hS with rfl | hS2
    · exact ⟨2, by norm_num, by norm_num, Nat.prime_two⟩
    · obtain ⟨β, _, Cells, C, h, hh, hCells, hlt⟩ := hAll S hS2
      exact (hTypeII S h Cells C hS2 hh hCells hlt).2
  · dsimp only; set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
    set T_K := fun K => (C K).card; set Q_K := fun K => ∑ n ∈ C K, m n
    set P_K := fun K => ((C K).filter Nat.Prime).card; set M_K := fun K => ((C K).filter isMixedTriprime).card
    set D_K := fun K => ((C K).filter isDistinctTriprime).card
    have hres := hobs Cells T_K Q_K P_K M_K D_K (shell_cell_rel S h Cells C hS hh hCells) hP0
    exact ⟨hres.1, hres.2.1, hres.2.2.2⟩

end

#print axioms legendre_mixedTriprime_singleHit_and_natTrunc_ceiling
#print axioms legendre_cellwise_exactLoss_twoMin_and_T_le_two_zeroLoss
#print axioms legendre_nonCircular_typeII_global_and_zeroPrime_obstruction

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreTriprimeCeilingZeroLossAndTypeIIBridge
