module

public import Goldbach.Research.PairedContinuation.Batch23LegendreConstructiveCofactorAndParityFloor
public import Operations.OMC.NativeOmegaV4_OSPBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch24LegendreTriprimeCeilingAndZeroLossRigidity

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec isqrtExec_eq_sqrt)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (primeDivisorSupport mem_primeDivisorSupport_iff eDepthExec eDepthExec_spec bigOmega)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (bigOmega5UP bigOmega5UP_mul omegaQuarterTurnRotor)
open ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge
  (screened_cube_frontier_prime_iff_rotor_im_one)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch23LegendreConstructiveCofactorAndParityFloor
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (LegendreConjectureTarget LegendreThreeBandMarginAbove legendre_conjecture_of_threeBandMargin)

@[expose] public section

/-!
# `G2.63` — Batch 24 Legendre Triprime Ceiling, Zero-Loss Rigidity, Type-II Bridge & Square-Cutoff Subordination (`LAW-4` Pure Discrete)

Pure discrete `ℕ / ℤ` (`LAW-4` & `LAW-5` clean: `module` line 1, `public import` only,
zero continuous/analytic imports, zero forbidden tokens):
1. `mixedTriprimeCap`, `phiCell`, `legendre_mixedTriprime_singleHit_and_natTruncation_ceiling`:
   unique `p^2 * q` factorization, stronger single-hit `2*S+1 < (h*z+1)^2 ≤ p^2`, constructive
   `mixedSqPrime` ceiling, and extinction at `S = 81 (h=2), 4119 (h=4), 262239 (h=8)`.
2. `legendre_cellwise_parityLoss_exact_and_T_le_two_zeroLoss`: exact loss `2 * min D_K (P_K / 2)`,
   `P_K ≤ 1 ∨ D_K = 0` & `T_K ≤ 2` (`A=12`) zero-loss rigidity, `3 ≤ T_K` support reduction,
   and full 3-step cellwise hierarchy.
3. `legendre_noncircular_typeII_bridge_and_zeroPrime_obstruction`: single-set & partition-level
   Type-II transfer (`∑ Q_K < ∑ T_K → 1 ≤ ∑ P_K ∧ ∃ p`), global `LegendreConjectureTarget` +
   `#128` Gate `G6`, and abstract + concrete zero-prime obstruction.
4. `legendre_squareCutoff_subordination_and_cubeFrontier_rotor`: `(2, S]` & `(hz, S]` subordinate to
   `#001`/`#064` `isqrtExec ((S + 1)^2 - 1) = S` and `#147` `screened_cube_frontier_prime_iff_rotor_im_one`.
-/

-- ============================================================================
-- SECTION 1: DEFINITIONS & ELEMENTARY `ℕ / ℤ` HELPERS
-- ============================================================================

/-- Natural-truncation ceiling for the squared prime `p` of a mixed triprime `p^2 * q < (S+1)^2`. -/
def mixedTriprimeCap (S h : ℕ) : ℕ := Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1))

/-- Cellwise parity-boosted prime lower bound `max c ((c % 2 + 2) % 2)`. -/
def phiCell (c : ℤ) : ℤ := max c ((c % 2 + 2) % 2)

private lemma int_sub_two_mul_emod_two (a b : ℤ) : (a - 2 * b) % 2 = a % 2 := by
  rw [Int.sub_emod, Int.mul_emod, show (2 : ℤ) % 2 = 0 by norm_num, zero_mul, Int.zero_emod, sub_zero, Int.emod_emod]

private lemma int_emod_two_add_two_emod_two (x : ℤ) : (x % 2 + 2) % 2 = x % 2 := by
  rw [Int.add_emod, Int.emod_emod, show (2 : ℤ) % 2 = 0 by norm_num, add_zero, Int.emod_emod]

private lemma headClear_sq_gt_twoS_add_one {S h p : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hp : h * Nat.sqrt S < p) : 2 * S + 1 < (h * Nat.sqrt S + 1) ^ 2 ∧ 2 * S + 1 < p ^ 2 := by
  set z := Nat.sqrt S; have hz_lt : S < (z + 1) * (z + 1) := Nat.lt_succ_sqrt S
  have hz_pos : 1 ≤ z := by
    by_contra hz0; have hzeq : z = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hz0)
    rw [hzeq] at hz_lt; linarith
  have h2z_le : 2 * z ≤ h * z := Nat.mul_le_mul_right z hh
  have hS_le : S + 1 ≤ (z + 1) * (z + 1) := hz_lt
  have h1 : 2 * S + 1 ≤ 2 * z ^ 2 + 4 * z + 1 := by nlinarith
  have h2 : 2 * z ^ 2 + 4 * z + 1 < (2 * z + 1) ^ 2 := by nlinarith
  have h3 : (2 * z + 1) ^ 2 ≤ (h * z + 1) ^ 2 := Nat.pow_le_pow_left (Nat.add_le_add_right h2z_le 1) 2
  have hbound : 2 * S + 1 < (h * z + 1) ^ 2 := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  exact ⟨hbound, lt_of_lt_of_le hbound (Nat.pow_le_pow_left (Nat.succ_le_of_lt hp) 2)⟩

private lemma mixedTriprime_singleHit_core {S h p q₁ q₂ : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hp : h * Nat.sqrt S < p) (hlo₁ : S ^ 2 < p ^ 2 * q₁) (hhi₁ : p ^ 2 * q₁ < (S + 1) ^ 2)
    (hlo₂ : S ^ 2 < p ^ 2 * q₂) (hhi₂ : p ^ 2 * q₂ < (S + 1) ^ 2) :
    2 * S + 1 < (h * Nat.sqrt S + 1) ^ 2 ∧ 2 * S + 1 < p ^ 2 ∧ q₁ = q₂ := by
  obtain ⟨hbound, hp2_gt⟩ := headClear_sq_gt_twoS_add_one hS hh hp
  have hstep : ∀ {a b : ℕ}, S ^ 2 < p ^ 2 * a → p ^ 2 * b < (S + 1) ^ 2 → a < b → False := fun {a b} ha hb hab => by
    have hmul : p ^ 2 * a + p ^ 2 ≤ p ^ 2 * b := by rw [← mul_add_one]; exact Nat.mul_le_mul_left (p ^ 2) hab
    have hsq : (S + 1) ^ 2 = S ^ 2 + (2 * S + 1) := by ring
    linarith
  refine ⟨hbound, hp2_gt, ?_⟩
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · exact absurd hlt (fun h => hstep hlo₁ hhi₂ h)
  · exact heq
  · exact absurd hgt (fun h => hstep hlo₂ hhi₁ h)

private lemma unique_sq_prime_of_mixed {n p q p' : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hn : n = p ^ 2 * q) (hp' : Nat.Prime p') (hdvd : p' ^ 2 ∣ n) : p' = p := by
  rw [hn] at hdvd
  rcases hp'.dvd_mul.mp (dvd_trans (dvd_pow_self p' (by norm_num)) hdvd) with hpp | hpq_dvd
  · exact (hp.eq_one_or_self_of_dvd p' (hp'.dvd_of_dvd_pow hpp)).resolve_left hp'.ne_one
  · have heq : p' = q := (hq.eq_one_or_self_of_dvd p' hpq_dvd).resolve_left hp'.ne_one; subst heq
    have hd3 : p' ∣ p ^ 2 := (Nat.mul_dvd_mul_iff_right hp'.pos).mp (by simpa [sq] using hdvd)
    exact absurd ((hp.eq_one_or_self_of_dvd p' (hp'.dvd_of_dvd_pow hd3)).resolve_left hp'.ne_one).symm hpq

private def mixedSqPrime (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ^ 2 ∣ n)).sum id

private lemma mixedSqPrime_spec {S h n : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hlo : S ^ 2 < n) (hhi : n < (S + 1) ^ 2) (hclear : h * Nat.sqrt S < n.minFac)
    (hmix : isMixedTriprime n) :
    let hz := h * Nat.sqrt S; let p := mixedSqPrime n
    p ∈ (Finset.Ioc hz (mixedTriprimeCap S h)).filter Nat.Prime ∧
    p ∣ n ∧ p ^ 2 ∣ n ∧ Nat.Prime (n / p ^ 2) ∧ hz < n / p ^ 2 ∧
    n = p ^ 2 * (n / p ^ 2) ∧ p ≠ n / p ^ 2 ∧ (∀ p' : ℕ, Nat.Prime p' → p' ^ 2 ∣ n → p' = p) := by
  dsimp only; set hz := h * Nat.sqrt S
  obtain ⟨⟨p₀, q₀, hp₀_pr, hq₀_pr, hpq_ne, _, _, hnpq⟩, _⟩ :=
    (legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.1
      S h n hS hh (by simpa [sq] using hlo) hhi hclear).2.2.2.1 hmix
  have hp₀_dvd_n : p₀ ∣ n := ⟨p₀ * q₀, by rw [hnpq]; ring⟩
  have hq₀_dvd_n : q₀ ∣ n := ⟨p₀ ^ 2, by rw [hnpq]; ring⟩
  have hp₀_hz : hz < p₀ := lt_of_lt_of_le hclear (Nat.minFac_le_of_dvd hp₀_pr.two_le hp₀_dvd_n)
  have hq₀_hz : hz < q₀ := lt_of_lt_of_le hclear (Nat.minFac_le_of_dvd hq₀_pr.two_le hq₀_dvd_n)
  have hp₀_sq_dvd : p₀ ^ 2 ∣ n := ⟨q₀, hnpq⟩
  have hp₀_le_n : p₀ ≤ n := by
    have hle : p₀ * 1 ≤ p₀ * (p₀ * q₀) := Nat.mul_le_mul_left p₀ (Nat.mul_pos hp₀_pr.pos hq₀_pr.pos)
    rwa [mul_one, show p₀ * (p₀ * q₀) = n by rw [hnpq]; ring] at hle
  have hfil_eq : (Finset.Icc 2 n).filter (fun r => Nat.Prime r ∧ r ^ 2 ∣ n) = {p₀} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨_, hr_pr, hr_sq⟩ => unique_sq_prime_of_mixed hp₀_pr hq₀_pr hpq_ne hnpq hr_pr hr_sq,
      fun h => h ▸ ⟨⟨hp₀_pr.two_le, hp₀_le_n⟩, hp₀_pr, hp₀_sq_dvd⟩⟩
  have hmsp_eq : mixedSqPrime n = p₀ := by
    change ((Finset.Icc 2 n).filter (fun r => Nat.Prime r ∧ r ^ 2 ∣ n)).sum id = p₀
    rw [hfil_eq, Finset.sum_singleton]; rfl
  have hmul_le : p₀ ^ 2 * (hz + 1) ≤ (S + 1) ^ 2 := by
    have h1 := Nat.mul_le_mul_left (p₀ ^ 2) hq₀_hz; rw [← hnpq] at h1; exact le_trans h1 hhi.le
  have hp₀_le_cap : p₀ ≤ mixedTriprimeCap S h :=
    Nat.le_sqrt.mpr (by rw [← sq]; exact (Nat.le_div_iff_mul_le (Nat.succ_pos hz)).mpr hmul_le)
  have hdiv_eq : n / p₀ ^ 2 = q₀ := by rw [hnpq, Nat.mul_div_cancel_left q₀ (pow_pos hp₀_pr.pos 2)]
  rw [hmsp_eq]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp₀_hz, hp₀_le_cap⟩, hp₀_pr⟩,
    hp₀_dvd_n, hp₀_sq_dvd, hdiv_eq ▸ hq₀_pr, hdiv_eq ▸ hq₀_hz,
    by rw [hdiv_eq]; exact hnpq, hdiv_eq ▸ hpq_ne,
    fun p' hp' hdvd => unique_sq_prime_of_mixed hp₀_pr hq₀_pr hpq_ne hnpq hp' hdvd⟩

private lemma mixedTriprimeCap_le_of_witness {S h z : ℕ}
    (hz_lo : z * z ≤ S) (hz_hi : S < (z + 1) * (z + 1)) (hcap : (S + 1) ^ 2 < (h * z + 1) ^ 3) :
    mixedTriprimeCap S h ≤ h * Nat.sqrt S := by
  have hz_eq : Nat.sqrt S = z := le_antisymm (by
    have hsq := Nat.sqrt_le S; by_contra hgt
    have hsucc := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); nlinarith) (Nat.le_sqrt.mpr hz_lo)
  change Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1)) ≤ h * Nat.sqrt S; rw [hz_eq]
  set q := (S + 1) ^ 2 / (h * z + 1)
  have hdiv_mul : q * (h * z + 1) ≤ (S + 1) ^ 2 := Nat.div_mul_le_self _ _
  have hq_lt : q < (h * z + 1) ^ 2 := by
    by_contra hge
    have hcub : (h * z + 1) ^ 3 ≤ q * (h * z + 1) := by
      rw [show (h * z + 1) ^ 3 = (h * z + 1) ^ 2 * (h * z + 1) by ring]
      exact Nat.mul_le_mul_right (h * z + 1) (Nat.le_of_not_lt hge)
    linarith
  have hsq : Nat.sqrt q * Nat.sqrt q ≤ q := Nat.sqrt_le q; by_contra hgt
  have hle_sqrt := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hmul_sq : (h * z + 1) ^ 2 ≤ Nat.sqrt q * Nat.sqrt q := by rw [sq]; exact Nat.mul_le_mul hle_sqrt hle_sqrt
  linarith

private lemma shell_cell_rel {β : Type} (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ)
    (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hCells : ∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) :
    ∀ K ∈ Cells,
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      ((C K).card : ℤ) - ((∑ n ∈ C K, m n : ℕ) : ℤ) =
        (((C K).filter Nat.Prime).card : ℤ) -
          ((((C K).filter isMixedTriprime).card : ℤ) + 2 * (((C K).filter isDistinctTriprime).card : ℤ)) := by
  intro K hK; dsimp only; set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
  have hC_K : ∀ n ∈ C K, S * S < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac := fun n hn => by
    obtain ⟨h1, h2, h3⟩ := hCells K hK n hn; exact ⟨by simpa [sq] using h1, h2, h3⟩
  have h2 := legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.2 S h (C K) hS hh hC_K
  have hZ := (legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.1 (C K) m h2.1).1
  rw [h2.2] at hZ; push_cast at hZ ⊢; exact hZ

-- ============================================================================
-- SECTION 2: MIXED TRIPRIME SINGLE-HIT & `ℕ`-TRUNCATION CEILING
-- ============================================================================

/-- **Mixed Triprime Unique Factorization, Single-Hit Bound, Constructive `Nat.sqrt` Ceiling
    & Concrete Extinction Witnesses (`S = 81, 4119, 262239`):** -/
theorem legendre_mixedTriprime_singleHit_and_natTruncation_ceiling :
    (∀ (S h n : ℕ), 2 ≤ S → 2 ≤ h → S ^ 2 < n → n < (S + 1) ^ 2 →
      h * Nat.sqrt S < n.minFac → isMixedTriprime n →
      (∃! p : ℕ, p ∈ (Finset.Ioc (h * Nat.sqrt S) (mixedTriprimeCap S h)).filter Nat.Prime ∧
        p ∣ n ∧ p ^ 2 ∣ n ∧ Nat.Prime (n / p ^ 2) ∧ h * Nat.sqrt S < n / p ^ 2) ∧
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
        h * Nat.sqrt S < p ∧ h * Nat.sqrt S < q ∧ p ≤ mixedTriprimeCap S h ∧ n = p ^ 2 * q) ∧
      (∀ p₁ q₁ p₂ q₂ : ℕ, Nat.Prime p₁ → Nat.Prime q₁ → p₁ ≠ q₁ → n = p₁ ^ 2 * q₁ →
        Nat.Prime p₂ → Nat.Prime q₂ → p₂ ≠ q₂ → n = p₂ ^ 2 * q₂ → p₁ = p₂ ∧ q₁ = q₂)) ∧
    (∀ (S h p q₁ q₂ : ℕ), 2 ≤ S → 2 ≤ h → h * Nat.sqrt S < p →
      S ^ 2 < p ^ 2 * q₁ → p ^ 2 * q₁ < (S + 1) ^ 2 → S ^ 2 < p ^ 2 * q₂ → p ^ 2 * q₂ < (S + 1) ^ 2 →
      2 * S + 1 < (h * Nat.sqrt S + 1) ^ 2 ∧ 2 * S + 1 < p ^ 2 ∧ q₁ = q₂) ∧
    (∀ (S h : ℕ) (C_shell : Finset ℕ), 2 ≤ S → 2 ≤ h →
      (∀ n ∈ C_shell, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      (C_shell.filter isMixedTriprime).card ≤
        ((Finset.Ioc (h * Nat.sqrt S) (mixedTriprimeCap S h)).filter Nat.Prime).card ∧
      (mixedTriprimeCap S h ≤ h * Nat.sqrt S → (C_shell.filter isMixedTriprime).card = 0)) ∧
    (mixedTriprimeCap 81 2 ≤ 2 * Nat.sqrt 81 ∧
      mixedTriprimeCap 4119 4 ≤ 4 * Nat.sqrt 4119 ∧
      mixedTriprimeCap 262239 8 ≤ 8 * Nat.sqrt 262239 ∧
      (∀ C : Finset ℕ, (∀ n ∈ C, 81 ^ 2 < n ∧ n < 82 ^ 2 ∧ 2 * Nat.sqrt 81 < n.minFac) →
        (C.filter isMixedTriprime).card = 0) ∧
      (∀ C : Finset ℕ, (∀ n ∈ C, 4119 ^ 2 < n ∧ n < 4120 ^ 2 ∧ 4 * Nat.sqrt 4119 < n.minFac) →
        (C.filter isMixedTriprime).card = 0) ∧
      (∀ C : Finset ℕ, (∀ n ∈ C, 262239 ^ 2 < n ∧ n < 262240 ^ 2 ∧ 8 * Nat.sqrt 262239 < n.minFac) →
        (C.filter isMixedTriprime).card = 0)) := by
  have hceil : ∀ (S h : ℕ) (C_shell : Finset ℕ), 2 ≤ S → 2 ≤ h →
      (∀ n ∈ C_shell, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      (C_shell.filter isMixedTriprime).card ≤
        ((Finset.Ioc (h * Nat.sqrt S) (mixedTriprimeCap S h)).filter Nat.Prime).card ∧
      (mixedTriprimeCap S h ≤ h * Nat.sqrt S → (C_shell.filter isMixedTriprime).card = 0) := by
    intro S h C_shell hS hh hC; set hz := h * Nat.sqrt S
    have hmaps : ∀ n ∈ C_shell.filter isMixedTriprime,
        mixedSqPrime n ∈ (Finset.Ioc hz (mixedTriprimeCap S h)).filter Nat.Prime := fun n hn => by
      obtain ⟨hnC, hmix⟩ := Finset.mem_filter.mp hn; obtain ⟨hlo, hhi, hclear⟩ := hC n hnC
      exact (mixedSqPrime_spec hS hh hlo hhi hclear hmix).1
    have hinj : Set.InjOn mixedSqPrime (C_shell.filter isMixedTriprime) := by
      intro n₁ hn₁ n₂ hn₂ heq
      obtain ⟨hn₁C, hmix₁⟩ := Finset.mem_filter.mp hn₁; obtain ⟨hn₂C, hmix₂⟩ := Finset.mem_filter.mp hn₂
      obtain ⟨hlo₁, hhi₁, hclear₁⟩ := hC n₁ hn₁C; obtain ⟨hlo₂, hhi₂, hclear₂⟩ := hC n₂ hn₂C
      obtain ⟨hmem₁, _, _, _, _, hn₁_eq, _, _⟩ := mixedSqPrime_spec hS hh hlo₁ hhi₁ hclear₁ hmix₁
      obtain ⟨_, _, _, _, _, hn₂_eq, _, _⟩ := mixedSqPrime_spec hS hh hlo₂ hhi₂ hclear₂ hmix₂
      set p := mixedSqPrime n₁
      have hp_hz : hz < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem₁).1).1
      have hq_eq : n₁ / p ^ 2 = n₂ / p ^ 2 := by
        refine (mixedTriprime_singleHit_core hS hh hp_hz ?_ ?_ ?_ ?_).2.2
        · rw [← hn₁_eq]; exact hlo₁
        · rw [← hn₁_eq]; exact hhi₁
        · have h2 : n₂ = p ^ 2 * (n₂ / p ^ 2) := by simpa only [p, heq] using hn₂_eq
          rw [← h2]; exact hlo₂
        · have h2 : n₂ = p ^ 2 * (n₂ / p ^ 2) := by simpa only [p, heq] using hn₂_eq
          rw [← h2]; exact hhi₂
      rw [hn₁_eq, hn₂_eq, ← heq, hq_eq]
    have hcard_le := Finset.card_le_card_of_injOn mixedSqPrime hmaps hinj
    refine ⟨hcard_le, fun hle => ?_⟩
    rw [Finset.Ioc_eq_empty_of_le hle, Finset.filter_empty, Finset.card_empty] at hcard_le
    exact Nat.eq_zero_of_le_zero hcard_le
  have hc81 := mixedTriprimeCap_le_of_witness (S := 81) (h := 2) (z := 9) (by norm_num) (by norm_num) (by norm_num)
  have hc4119 := mixedTriprimeCap_le_of_witness (S := 4119) (h := 4) (z := 64) (by norm_num) (by norm_num) (by norm_num)
  have hc262239 := mixedTriprimeCap_le_of_witness (S := 262239) (h := 8) (z := 512) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun S h n hS hh hlo hhi hclear hmix => ?_,
    fun S h p q₁ q₂ hS hh hp hlo₁ hhi₁ hlo₂ hhi₂ => mixedTriprime_singleHit_core hS hh hp hlo₁ hhi₁ hlo₂ hhi₂,
    hceil, hc81, hc4119, hc262239,
    fun C hC => (hceil 81 2 C (by norm_num) (by norm_num) hC).2 hc81,
    fun C hC => (hceil 4119 4 C (by norm_num) (by norm_num) hC).2 hc4119,
    fun C hC => (hceil 262239 8 C (by norm_num) (by norm_num) hC).2 hc262239⟩
  obtain ⟨hmem, hdvd, hsq_dvd, hq_pr, hq_hz, hnpq, hne, huniq⟩ := mixedSqPrime_spec hS hh hlo hhi hclear hmix
  have hp_mem := Finset.mem_filter.mp hmem; have hp_ioc := Finset.mem_Ioc.mp hp_mem.1
  refine ⟨⟨mixedSqPrime n, ⟨hmem, hdvd, hsq_dvd, hq_pr, hq_hz⟩,
      fun p' ⟨hp'_mem, _, hp'_sq, _, _⟩ => huniq p' (Finset.mem_filter.mp hp'_mem).2 hp'_sq⟩,
    ⟨mixedSqPrime n, n / (mixedSqPrime n) ^ 2, hp_mem.2, hq_pr, hne, hp_ioc.1, hq_hz, hp_ioc.2, hnpq⟩,
    fun p₁ q₁ p₂ q₂ hp₁ hq₁ hne₁ hn₁ hp₂ hq₂ hne₂ hn₂ => by
      have hp12 : p₁ = p₂ := unique_sq_prime_of_mixed hp₂ hq₂ hne₂ hn₂ hp₁ ⟨q₁, hn₁⟩
      exact ⟨hp12, Nat.mul_left_cancel (pow_pos hp₁.pos 2) (by rw [← hn₁, hn₂, hp12])⟩⟩

-- ============================================================================
-- SECTION 3: CELLWISE PARITY-LOSS FORMULA, `T_K ≤ 2` RIGIDITY & HIERARCHY
-- ============================================================================

private lemma cellwise_parityLoss_core (T_K Q_K P_K M_K D_K : ℕ)
    (hrel : (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ))) :
    let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
    phiCell c_K = max c_K (c_K % 2) ∧ (P_K : ℤ) - phiCell c_K = 2 * min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) := by
  dsimp only; set c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
  have hc_eq : c_K = (P_K : ℤ) - 2 * (D_K : ℤ) := by linarith
  have hphi : phiCell c_K = max c_K (c_K % 2) := by unfold phiCell; rw [int_emod_two_add_two_emod_two]
  have hmod_P : c_K % 2 = (P_K : ℤ) % 2 := by rw [hc_eq]; exact int_sub_two_mul_emod_two (P_K : ℤ) (D_K : ℤ)
  have hdiv_Z : 2 * ((P_K / 2 : ℕ) : ℤ) + ((P_K % 2 : ℕ) : ℤ) = (P_K : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod P_K 2); rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
  have hmod_Z : (P_K : ℤ) % 2 = ((P_K % 2 : ℕ) : ℤ) := (Int.natCast_emod P_K 2).symm
  refine ⟨hphi, ?_⟩; rw [hphi]
  rcases le_or_gt D_K (P_K / 2) with hle | hgt
  · have hleZ : (D_K : ℤ) ≤ ((P_K / 2 : ℕ) : ℤ) := by exact_mod_cast hle
    rw [min_eq_left hleZ, max_eq_left (by rw [hmod_P, hmod_Z]; linarith)]; linarith
  · have hgtZ : ((P_K / 2 : ℕ) : ℤ) < (D_K : ℤ) := by exact_mod_cast hgt
    have hgt1 : ((P_K / 2 : ℕ) : ℤ) + 1 ≤ (D_K : ℤ) := by exact_mod_cast hgt
    rw [min_eq_right hgtZ.le, max_eq_right (by rw [hmod_P, hmod_Z]; linarith), hmod_P, hmod_Z]; linarith

private lemma cellwise_zeroLoss_core {T_K Q_K P_K M_K D_K : ℕ}
    (hrel : (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ))) (hdisj : P_K ≤ 1 ∨ D_K = 0) :
    let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
    min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) = 0 ∧ (P_K : ℤ) - phiCell c_K = 0 ∧ phiCell c_K = (P_K : ℤ) := by
  dsimp only; have hloss := (cellwise_parityLoss_core T_K Q_K P_K M_K D_K hrel).2
  have hmin0 : min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) = 0 := by
    rcases hdisj with hP1 | hD0
    · rw [Nat.div_eq_of_lt (Nat.lt_succ_of_le hP1), Nat.cast_zero]; exact min_eq_right (Int.natCast_nonneg D_K)
    · rw [hD0, Nat.cast_zero]; exact min_eq_left (Int.natCast_nonneg (P_K / 2))
  rw [hmin0, mul_zero] at hloss; exact ⟨hmin0, hloss, by linarith⟩

private lemma zeroLoss_disj_of_T_le_two {P_K D_K T_K : ℕ} (hPD : P_K + D_K ≤ T_K) (hT : T_K ≤ 2) :
    P_K ≤ 1 ∨ D_K = 0 :=
  (Nat.eq_zero_or_pos D_K).elim Or.inr (fun _ => Or.inl (by linarith))

private lemma prime_not_isDistinctTriprime {n : ℕ} (hp : Nat.Prime n) : ¬ isDistinctTriprime n := by
  intro hd
  have hsub : n.primeFactorsList.toFinset ⊆ {n} := fun x hx => by
    rw [List.mem_toFinset] at hx; rw [Finset.mem_singleton]
    exact (hp.eq_one_or_self_of_dvd x (Nat.dvd_of_mem_primeFactorsList hx)).resolve_left
      (Nat.prime_of_mem_primeFactorsList hx).ne_one
  have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle; have h3 := hd.2; linarith

/-- **Exact Cellwise Parity Loss, `T_K ≤ 2` (`A = 12`) Zero-Loss Rigidity, `3 ≤ T_K` Support
    Reduction & Full 3-Step Hierarchy:** -/
theorem legendre_cellwise_parityLoss_exact_and_T_le_two_zeroLoss :
    (∀ (T_K Q_K P_K M_K D_K : ℕ),
      (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ)) →
      let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
      phiCell c_K = max c_K (c_K % 2) ∧
      (P_K : ℤ) - phiCell c_K = 2 * min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) ∧
      ((P_K ≤ 1 ∨ D_K = 0) → (P_K : ℤ) - phiCell c_K = 0) ∧
      ((P_K + D_K ≤ T_K ∧ T_K ≤ 2) → phiCell c_K = (P_K : ℤ))) ∧
    (∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K + D_K K ≤ T_K K ∧ T_K K ≤ 2) →
      let c_K := fun K => (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
      ∑ K ∈ Cells, phiCell (c_K K) = ∑ K ∈ Cells, (P_K K : ℤ)) ∧
    (∀ {β : Type} [DecidableEq β] (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ),
      2 ≤ S → 2 ≤ h →
      (∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      (∀ K ∈ Cells, (C K).card ≤ 2) →
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      let T_K := fun K => (C K).card; let Q_K := fun K => ∑ n ∈ C K, m n
      let P_K := fun K => ((C K).filter Nat.Prime).card
      let M_K := fun K => ((C K).filter isMixedTriprime).card
      let c_K := fun K => (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
      ∑ K ∈ Cells, phiCell (c_K K) = ∑ K ∈ Cells, (P_K K : ℤ)) ∧
    (∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K + D_K K ≤ T_K K) →
      let c_K := fun K => (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
      ∑ K ∈ Cells, ((P_K K : ℤ) - phiCell (c_K K)) =
        ∑ K ∈ Cells.filter (fun K => 3 ≤ T_K K), (2 * min (D_K K : ℤ) ((P_K K / 2 : ℕ) : ℤ))) ∧
    (∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      let oddExcessCells := Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      let c_K := fun K => (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
      (∑ K ∈ Cells, (T_K K : ℤ)) - (∑ K ∈ Cells, (Q_K K : ℤ)) ≤
        max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) +
          ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ∧
      max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) +
          ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤ ∑ K ∈ Cells, phiCell (c_K K) ∧
      ∑ K ∈ Cells, phiCell (c_K K) ≤ ∑ K ∈ Cells, (P_K K : ℤ)) := by
  have hpart : ∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K + D_K K ≤ T_K K ∧ T_K K ≤ 2) →
      ∑ K ∈ Cells, phiCell ((T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)) = ∑ K ∈ Cells, (P_K K : ℤ) :=
    fun Cells T_K Q_K P_K M_K D_K hrel hle2 => Finset.sum_congr rfl fun K hK =>
      (cellwise_zeroLoss_core (hrel K hK) (zeroLoss_disj_of_T_le_two (hle2 K hK).1 (hle2 K hK).2)).2.2
  refine ⟨fun T_K Q_K P_K M_K D_K hrel => ?_, hpart, fun {β} _ S h Cells C hS hh hCells hC2 => ?_,
    fun {β} _ Cells T_K Q_K P_K M_K D_K hrel hPD => ?_, fun {β} _ Cells T_K Q_K P_K M_K D_K hrel => ?_⟩
  · have hcore := cellwise_parityLoss_core T_K Q_K P_K M_K D_K hrel
    exact ⟨hcore.1, hcore.2, fun hdisj => (cellwise_zeroLoss_core hrel hdisj).2.1,
      fun ⟨hPD, hT2⟩ => (cellwise_zeroLoss_core hrel (zeroLoss_disj_of_T_le_two hPD hT2)).2.2⟩
  · dsimp only; set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
    set T_K := fun K => (C K).card; set Q_K := fun K => ∑ n ∈ C K, m n
    set P_K := fun K => ((C K).filter Nat.Prime).card; set M_K := fun K => ((C K).filter isMixedTriprime).card
    set D_K := fun K => ((C K).filter isDistinctTriprime).card
    refine hpart Cells T_K Q_K P_K M_K D_K (shell_cell_rel S h Cells C hS hh hCells) fun K hK => ⟨?_, hC2 K hK⟩
    have hdisj : Disjoint ((C K).filter Nat.Prime) ((C K).filter isDistinctTriprime) :=
      Finset.disjoint_left.mpr fun n hn1 hn2 =>
        prime_not_isDistinctTriprime (Finset.mem_filter.mp hn1).2 (Finset.mem_filter.mp hn2).2
    dsimp only [P_K, D_K, T_K]; rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  · dsimp only
    have hsum_eq : ∑ K ∈ Cells, ((P_K K : ℤ) - phiCell ((T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ))) =
        ∑ K ∈ Cells, (2 * min (D_K K : ℤ) ((P_K K / 2 : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun K hK => (cellwise_parityLoss_core (T_K K) (Q_K K) (P_K K) (M_K K) (D_K K) (hrel K hK)).2
    have hsplit := (Finset.sum_filter_add_sum_filter_not Cells (fun K => 3 ≤ T_K K)
      (fun K => 2 * min (D_K K : ℤ) ((P_K K / 2 : ℕ) : ℤ))).symm
    have hzero : ∑ K ∈ Cells.filter (fun K => ¬ (3 ≤ T_K K)), (2 * min (D_K K : ℤ) ((P_K K / 2 : ℕ) : ℤ)) = 0 :=
      Finset.sum_eq_zero fun K hK => by
        obtain ⟨hKC, hnot⟩ := Finset.mem_filter.mp hK
        rw [(cellwise_zeroLoss_core (hrel K hKC)
          (zeroLoss_disj_of_T_le_two (hPD K hKC) (Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot)))).1, mul_zero]
    rw [hsum_eq, hsplit, hzero, add_zero]
  · dsimp only; set oddExcessCells := Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
    set c_K := fun K => (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
    have hlow : (∑ K ∈ Cells, (T_K K : ℤ)) - (∑ K ∈ Cells, (Q_K K : ℤ)) ≤
        max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) +
          ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      have h1 := Finset.sum_le_sum fun K (_ : K ∈ Cells) => le_max_right (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ))
      have h2 : (0 : ℤ) ≤ max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) := le_max_left _ _
      linarith
    have hpt_max : ∀ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤ phiCell (c_K K) := fun K _ => by
      have hmod_nn : (0 : ℤ) ≤ ((c_K K % 2 + 2) % 2) := by rw [int_emod_two_add_two_emod_two]; exact Int.emod_nonneg _ (by norm_num)
      have hM_nn : (0 : ℤ) ≤ (M_K K : ℤ) := Int.natCast_nonneg _
      unfold phiCell; exact max_le (le_max_of_le_right hmod_nn) (le_max_of_le_left (by dsimp only [c_K]; linarith))
    have hsum_max := Finset.sum_le_sum hpt_max
    have hpt_boost : ∀ K ∈ Cells,
        max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) + (if K ∈ oddExcessCells then (1 : ℤ) else 0) ≤ phiCell (c_K K) + (M_K K : ℤ) :=
      fun K hK => by
        by_cases hodd : K ∈ oddExcessCells
        · simp only [hodd, ↓reduceIte]; obtain ⟨_, hTQ_lt, hodd_mod⟩ := Finset.mem_filter.mp hodd
          rw [max_eq_left (by linarith), zero_add]
          rcases Nat.eq_zero_or_pos (M_K K) with hM0 | hMpos
          · have hc_eq : c_K K = 0 - ((Q_K K : ℤ) - (T_K K : ℤ)) := by dsimp only [c_K]; rw [hM0]; simp
            have hmod1 : c_K K % 2 = 1 := by rw [hc_eq, Int.sub_emod, hodd_mod]; norm_num
            have hge1 : (1 : ℤ) ≤ phiCell (c_K K) := by unfold phiCell; exact le_max_of_le_right (by rw [hmod1]; norm_num)
            linarith
          · have hM1 : (1 : ℤ) ≤ (M_K K : ℤ) := by exact_mod_cast hMpos
            have hge0 : (0 : ℤ) ≤ phiCell (c_K K) := by
              unfold phiCell; exact le_max_of_le_right (by rw [int_emod_two_add_two_emod_two]; exact Int.emod_nonneg _ (by norm_num))
            linarith
        · simp only [hodd, ↓reduceIte, add_zero]; have hM_nn : (0 : ℤ) ≤ (M_K K : ℤ) := Int.natCast_nonneg _; linarith [hpt_max K hK]
    have hsum_boost : (∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ))) + (oddExcessCells.card : ℤ) ≤
        (∑ K ∈ Cells, phiCell (c_K K)) + ((∑ K ∈ Cells, M_K K : ℕ) : ℤ) := by
      have h1 := Finset.sum_le_sum hpt_boost; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at h1
      have heq : Cells.filter (fun K => K ∈ oddExcessCells) = oddExcessCells := by
        ext K; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.filter_subset _ _) h, h⟩⟩
      rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one] at h1; rwa [Nat.cast_sum]
    have hmid : max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) +
        ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤ ∑ K ∈ Cells, phiCell (c_K K) := by
      rcases le_total (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) with hnn | hnp
      · rw [max_eq_right hnn]; linarith
      · rw [max_eq_left hnp, zero_add]; exact hsum_max
    have htop := Finset.sum_le_sum fun K hK =>
      (legendre_batch23_parityFloor_s10e11Cert_and_gateG6_transfer.2.1 (T_K K) (Q_K K) (P_K K) (M_K K) (D_K K) (hrel K hK)).2
    exact ⟨hlow, hmid, htop⟩

-- ============================================================================
-- SECTION 4: NON-CIRCULAR TYPE-II BRIDGE & ZERO-PRIME OBSTRUCTION
-- ============================================================================

/-- **Non-Circular Source-Side Type-II Bridge, Global `LegendreConjectureTarget` Discharge,
    `#128` Gate `G6` & Abstract + Concrete Zero-Prime Obstruction:** -/
theorem legendre_noncircular_typeII_bridge_and_zeroPrime_obstruction :
    (∀ (S h : ℕ) (C : Finset ℕ), 2 ≤ S → 2 ≤ h →
      (∀ n ∈ C, S * S < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      let T := C.card; let Q := ∑ n ∈ C, m n; let P := (C.filter Nat.Prime).card
      Q < T → 0 < P ∧ (∃ p ∈ C, Nat.Prime p ∧ S * S < p ∧ p < (S + 1) * (S + 1))) ∧
    (∀ {β : Type} [DecidableEq β] (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ),
      2 ≤ S → 2 ≤ h →
      (∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      let T_K := fun K => (C K).card; let Q_K := fun K => ∑ n ∈ C K, m n
      let P_K := fun K => ((C K).filter Nat.Prime).card
      ∑ K ∈ Cells, Q_K K < ∑ K ∈ Cells, T_K K →
      1 ≤ ∑ K ∈ Cells, P_K K ∧ ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p) ∧
    (((∀ S : ℕ, 2 ≤ S →
        ∃ (β : Type) (_ : DecidableEq β) (Cells : Finset β) (C : β → Finset ℕ) (h : ℕ), 2 ≤ h ∧
          (∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) ∧
          ∑ K ∈ Cells, (∑ n ∈ C K, (distinctSourceOffers (h * Nat.sqrt S) S n).card) < ∑ K ∈ Cells, (C K).card) →
        LegendreConjectureTarget) ∧
      (∀ S₀ : ℕ, S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget)) ∧
    ((∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K = 0) →
      let oddExcessCells := Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      let totalMixedMK := ∑ K ∈ Cells, M_K K
      oddExcessCells.card ≤ totalMixedMK ∧ (oddExcessCells.card : ℤ) ≤ ∑ K ∈ Cells, (M_K K : ℤ) ∧
      max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) = 0 ∧
      ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) = 0 ∧ ∑ K ∈ Cells, T_K K ≤ ∑ K ∈ Cells, Q_K K) ∧
     (∀ {β : Type} [DecidableEq β] (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ),
      2 ≤ S → 2 ≤ h →
      (∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      (∀ K ∈ Cells, ((C K).filter Nat.Prime).card = 0) →
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      let T_K := fun K => (C K).card; let Q_K := fun K => ∑ n ∈ C K, m n
      let M_K := fun K => ((C K).filter isMixedTriprime).card
      let oddExcessCells := Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      oddExcessCells.card ≤ ∑ K ∈ Cells, M_K K ∧
      max (0 : ℤ) ((oddExcessCells.card : ℤ) - ((∑ K ∈ Cells, M_K K : ℕ) : ℤ)) = 0 ∧
      ∑ K ∈ Cells, T_K K ≤ ∑ K ∈ Cells, Q_K K)) := by
  have hTypeII : ∀ {β : Type} [DecidableEq β] (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ),
      2 ≤ S → 2 ≤ h → (∀ K ∈ Cells, ∀ n ∈ C K, S ^ 2 < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      ∑ K ∈ Cells, (∑ n ∈ C K, (distinctSourceOffers (h * Nat.sqrt S) S n).card) < ∑ K ∈ Cells, (C K).card →
      1 ≤ ∑ K ∈ Cells, ((C K).filter Nat.Prime).card ∧ ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p := by
    intro β _ S h Cells C hS hh hCells hlt
    set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
    set T_K := fun K => (C K).card; set Q_K := fun K => ∑ n ∈ C K, m n
    set P_K := fun K => ((C K).filter Nat.Prime).card
    set M_K := fun K => ((C K).filter isMixedTriprime).card; set D_K := fun K => ((C K).filter isDistinctTriprime).card
    have hhier := legendre_cellwise_parityLoss_exact_and_T_le_two_zeroLoss.2.2.2.2
      Cells T_K Q_K P_K M_K D_K (shell_cell_rel S h Cells C hS hh hCells)
    have hsucc : ∑ K ∈ Cells, Q_K K + 1 ≤ ∑ K ∈ Cells, T_K K := hlt
    have hsuccZ : (∑ K ∈ Cells, (Q_K K : ℤ)) + 1 ≤ ∑ K ∈ Cells, (T_K K : ℤ) := by exact_mod_cast hsucc
    have hdiff_pos : (1 : ℤ) ≤ (∑ K ∈ Cells, (T_K K : ℤ)) - (∑ K ∈ Cells, (Q_K K : ℤ)) := by linarith
    have hsum_pos : 1 ≤ ∑ K ∈ Cells, P_K K := by
      exact_mod_cast (show (1 : ℤ) ≤ ((∑ K ∈ Cells, P_K K : ℕ) : ℤ) by
        rw [Nat.cast_sum]; exact le_trans hdiff_pos (le_trans hhier.1 (le_trans hhier.2.1 hhier.2.2)))
    have hex_K : ∃ K ∈ Cells, 1 ≤ P_K K := by
      by_contra hnone
      have hsum0 : ∑ K ∈ Cells, P_K K = 0 := Finset.sum_eq_zero fun K hK =>
        Nat.lt_one_iff.mp (Nat.lt_of_not_ge fun h1 => hnone ⟨K, hK, h1⟩)
      linarith
    obtain ⟨K, hK, hPK⟩ := hex_K; obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hPK
    obtain ⟨hp_C, hp_pr⟩ := Finset.mem_filter.mp hp_mem; obtain ⟨hlo, hhi, _⟩ := hCells K hK p hp_C
    exact ⟨hsum_pos, p, by simpa [sq] using hlo, by simpa [sq] using hhi, hp_pr⟩
  have hobs : ∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K = 0) →
      let oddExcessCells := Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      let totalMixedMK := ∑ K ∈ Cells, M_K K
      oddExcessCells.card ≤ totalMixedMK ∧ (oddExcessCells.card : ℤ) ≤ ∑ K ∈ Cells, (M_K K : ℤ) ∧
      max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) = 0 ∧
      ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) = 0 ∧ ∑ K ∈ Cells, T_K K ≤ ∑ K ∈ Cells, Q_K K := by
    intro β _ Cells T_K Q_K P_K M_K D_K hrel hP0; dsimp only
    set oddExcessCells := Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
    set totalMixedMK := ∑ K ∈ Cells, M_K K
    have hlane := legendre_batch23_parityFloor_s10e11Cert_and_gateG6_transfer.1 Cells T_K Q_K P_K M_K D_K hrel
    have hsum_P0 : ∑ K ∈ Cells, (P_K K : ℤ) = 0 := Finset.sum_eq_zero fun K hK => by rw [hP0 K hK]; rfl
    rw [hsum_P0] at hlane
    have hboost_nn : (0 : ℤ) ≤ max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) := le_max_left _ _
    have hex_nn := Finset.sum_nonneg fun K (_ : K ∈ Cells) => le_max_left (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ))
    have hboost0 : max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) = 0 := by linarith
    have hex0 : ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) = 0 := by linarith
    have hcard_leZ : (oddExcessCells.card : ℤ) ≤ (totalMixedMK : ℤ) := by
      by_contra hgt
      have hle_diff : (0 : ℤ) ≤ (oddExcessCells.card : ℤ) - (totalMixedMK : ℤ) := by linarith
      rw [max_eq_right hle_diff] at hboost0; linarith
    have hcard_le : oddExcessCells.card ≤ totalMixedMK := by exact_mod_cast hcard_leZ
    have hdiff_le0 : (∑ K ∈ Cells, (T_K K : ℤ)) - (∑ K ∈ Cells, (Q_K K : ℤ)) ≤ 0 := by
      rw [← Finset.sum_sub_distrib, ← hex0]; exact Finset.sum_le_sum fun K _ => le_max_right (0 : ℤ) _
    have hTQ : ∑ K ∈ Cells, T_K K ≤ ∑ K ∈ Cells, Q_K K := by
      exact_mod_cast (show ((∑ K ∈ Cells, T_K K : ℕ) : ℤ) ≤ ((∑ K ∈ Cells, Q_K K : ℕ) : ℤ) by
        rw [Nat.cast_sum, Nat.cast_sum]; linarith)
    have hsum_cast : (totalMixedMK : ℤ) = ∑ K ∈ Cells, (M_K K : ℤ) := Nat.cast_sum Cells M_K
    have hcard_sumZ : (oddExcessCells.card : ℤ) ≤ ∑ K ∈ Cells, (M_K K : ℤ) := by
      rw [← hsum_cast]; exact hcard_leZ
    exact ⟨hcard_le, hcard_sumZ, hboost0, hex0, hTQ⟩
  refine ⟨fun S h C hS hh hC => ?_, hTypeII,
    ⟨fun hAll S hS => ?_, fun S₀ hS₀ => legendre_conjecture_of_threeBandMargin hS₀⟩,
    hobs, fun {β} _ S h Cells C hS hh hCells hP0 => ?_⟩
  · dsimp only; set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
    set T := C.card; set Q := ∑ n ∈ C, m n; set P := (C.filter Nat.Prime).card
    set B := ∑ n ∈ C.filter (fun n => 0 < m n), (m n - 1); intro hQT
    have h2 := legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.2 S h C hS hh hC
    have hZ := (legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.1 C m h2.1).1
    change (T : ℤ) - (Q : ℤ) = (P : ℤ) - (B : ℤ) at hZ
    have hQT1 : Q + 1 ≤ T := hQT; have hsuccZ : (Q : ℤ) + 1 ≤ (T : ℤ) := by exact_mod_cast hQT1
    have hB_nn : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
    have hP_pos : 0 < P := by exact_mod_cast (by linarith : (0 : ℤ) < (P : ℤ))
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hP_pos; obtain ⟨hp_C, hp_pr⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨hlo, hhi, _⟩ := hC p hp_C; exact ⟨hP_pos, p, hp_C, hp_pr, hlo, by simpa [sq] using hhi⟩
  · rcases eq_or_lt_of_le hS with rfl | hS2
    · exact ⟨2, by norm_num, by norm_num, Nat.prime_two⟩
    · obtain ⟨β, _, Cells, C, h, hh, hCells, hlt⟩ := hAll S hS2; exact (hTypeII S h Cells C hS2 hh hCells hlt).2
  · dsimp only; set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
    set T_K := fun K => (C K).card; set Q_K := fun K => ∑ n ∈ C K, m n
    set P_K := fun K => ((C K).filter Nat.Prime).card; set M_K := fun K => ((C K).filter isMixedTriprime).card
    set D_K := fun K => ((C K).filter isDistinctTriprime).card
    have hres := hobs Cells T_K Q_K P_K M_K D_K (shell_cell_rel S h Cells C hS hh hCells) hP0
    exact ⟨hres.1, hres.2.2.1, hres.2.2.2.2⟩

-- ============================================================================
-- SECTION 5: SUBORDINATE SQUARE-CUTOFF CLARIFICATION & `#147` ROTOR BRIDGE
-- ============================================================================

private lemma bigOmega5UP_eq_primeFactorsList_length :
    ∀ n : ℕ, 1 ≤ n → bigOmega5UP n = n.primeFactorsList.length := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; rcases eq_or_lt_of_le hn with rfl | hn1
    · have hsupp : primeDivisorSupport 1 = ∅ := by
        ext p; simp only [mem_primeDivisorSupport_iff (le_refl 1), Finset.notMem_empty, iff_false, not_and]
        intro hp hdvd; exact hp.ne_one (Nat.eq_one_of_dvd_one hdvd)
      unfold bigOmega5UP bigOmega; rw [hsupp, Finset.sum_empty, Nat.primeFactorsList_one, List.length_nil]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, (Nat.sub_add_cancel (Nat.succ_le_of_lt hn1)).symm⟩
      set p := (k + 2).minFac; have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
      set m := (k + 2) / p
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.minFac_le (by linarith)) hp.pos
      have hm_lt : m < k + 2 := Nat.div_lt_self (by linarith) hp.one_lt
      have hmul : p * m = k + 2 := Nat.mul_div_cancel' (Nat.minFac_dvd (k + 2))
      have hp1 : bigOmega5UP p = 1 := by
        have hsupp : primeDivisorSupport p = {p} := by
          ext q; rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]
          exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2, fun h => by subst h; exact ⟨hp, dvd_refl p⟩⟩
        have hspec := eDepthExec_spec hp.pos hp.two_le
        have he_pos : 1 ≤ eDepthExec p p := by
          by_contra h0; have hz : eDepthExec p p = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
          have hnd := hspec.2; rw [hz, zero_add, pow_one] at hnd; exact hnd (dvd_refl p)
        have he_le1 : eDepthExec p p ≤ 1 := by
          by_contra hgt; have h2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
          have hle := Nat.le_of_dvd hp.pos (dvd_trans (Nat.pow_dvd_pow p h2) hspec.1)
          have hp2 := hp.two_le; nlinarith
        unfold bigOmega5UP bigOmega; rw [hsupp, Finset.sum_singleton, le_antisymm he_le1 he_pos]
      have hbig : bigOmega5UP (k + 2) = 1 + m.primeFactorsList.length := by
        rw [← hmul, bigOmega5UP_mul hp.pos hm_pos, hp1, ih m hm_lt hm_pos]
      rw [hbig, Nat.primeFactorsList_add_two k, List.length_cons, Nat.add_comm]

private lemma list_prod_ge_pow_local {b : ℕ} :
    ∀ L : List ℕ, (∀ r ∈ L, b ≤ r) → b ^ L.length ≤ L.prod
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h x (List.mem_cons_self ..)) (list_prod_ge_pow_local xs fun r hr => h r (List.mem_cons_of_mem _ hr))

private lemma prime_of_primeFactorsList_len_one {n : ℕ} (hn0 : n ≠ 0)
    (hlen1 : n.primeFactorsList.length = 1) : Nat.Prime n := by
  rcases hL : n.primeFactorsList with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [hL] at hlen1; simp at hlen1
  · have ha : a = n := by have hpr := Nat.prod_primeFactorsList hn0; rw [hL, List.prod_singleton] at hpr; exact hpr
    exact ha ▸ Nat.prime_of_mem_primeFactorsList (by rw [hL]; exact List.mem_cons.mpr (Or.inl rfl))
  · rw [hL] at hlen1; simp at hlen1

private lemma distinctTriprime_of_len_three_sf {n : ℕ} (hlen3 : n.primeFactorsList.length = 3)
    (hno_cube : n.primeFactorsList.toFinset.card ≠ 1) (hno_mix : n.primeFactorsList.toFinset.card ≠ 2) :
    isDistinctTriprime n := by
  have hc_le3 : n.primeFactorsList.toFinset.card ≤ 3 := hlen3 ▸ List.toFinset_card_le n.primeFactorsList
  have hc_pos : 1 ≤ n.primeFactorsList.toFinset.card := by
    rcases hL : n.primeFactorsList with _ | ⟨a, _⟩
    · rw [hL] at hlen3; simp at hlen3
    · exact Finset.card_pos.mpr ⟨a, List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl rfl))⟩
  rcases Nat.le_iff_lt_or_eq.mp hc_le3 with hlt3 | hc3
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt3) with hlt2 | hc2
    · exact absurd (le_antisymm (Nat.lt_succ_iff.mp hlt2) hc_pos) hno_cube
    · exact absurd hc2 hno_mix
  · exact ⟨hlen3, hc3⟩

/-- **Subordinate Square-Cutoff Clarification & `#147` Cube-Frontier Rotor Equivalence:** -/
theorem legendre_squareCutoff_subordination_and_cubeFrontier_rotor :
    (∀ S : ℕ, isqrtExec ((S + 1) ^ 2 - 1) = S) ∧
    (∀ (S h n : ℕ), 2 ≤ S → 2 ≤ h →
      Finset.Ioc 2 S ⊆ Finset.Icc 2 (isqrtExec ((S + 1) ^ 2 - 1)) ∧
      Finset.Ioc (h * Nat.sqrt S) S ⊆ Finset.Icc 2 (isqrtExec ((S + 1) ^ 2 - 1)) ∧
      distinctSourceOffers (h * Nat.sqrt S) S n ⊆ (Finset.Icc 2 (isqrtExec ((S + 1) ^ 2 - 1))).filter Nat.Prime ∧
      (S ^ 2 < n → n < (S + 1) ^ 2 → ¬ Nat.Prime n → n.minFac ≤ isqrtExec ((S + 1) ^ 2 - 1))) ∧
    (∀ (S h n : ℕ), 2 ≤ S → 2 ≤ h → S ^ 2 < n → n < (S + 1) ^ 2 → h * Nat.sqrt S < n.minFac → Squarefree n →
      ¬ isMixedTriprime n ∧ ¬ (∃ p : ℕ, Nat.Prime p ∧ n = p ^ 3) ∧ bigOmega5UP n ≤ 3 ∧
      ((distinctSourceOffers (h * Nat.sqrt S) S n).card = 0 ↔ Nat.Prime n) ∧
      ((distinctSourceOffers (h * Nat.sqrt S) S n).card = 1 ↔ bigOmega5UP n = 2) ∧
      ((distinctSourceOffers (h * Nat.sqrt S) S n).card = 3 ↔ isDistinctTriprime n)) ∧
    (∀ (S h n : ℕ), 2 ≤ S → 2 ≤ h → S ^ 2 < n → n < (S + 1) ^ 2 → h * Nat.sqrt S < n.minFac →
      (n < (h * Nat.sqrt S + 1) ^ 3 ∨ (Squarefree n ∧ ¬ isDistinctTriprime n)) →
      bigOmega5UP n ≤ 2 ∧ (Nat.Prime n ↔ (omegaQuarterTurnRotor (bigOmega5UP n)).im = 1)) := by
  have hisqrt : ∀ S : ℕ, isqrtExec ((S + 1) ^ 2 - 1) = S := fun S => by
    have hsq_le : S * S ≤ (S + 1) ^ 2 - 1 := Nat.le_sub_one_of_lt (by nlinarith)
    have hlt : (S + 1) ^ 2 - 1 < (S + 1) ^ 2 := Nat.sub_lt (pow_pos (Nat.succ_pos S) 2) Nat.one_pos
    rw [isqrtExec_eq_sqrt]
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt)) (Nat.le_sqrt.mpr hsq_le)
  have hsf_props : ∀ (S h n : ℕ), 2 ≤ S → 2 ≤ h → S ^ 2 < n → n < (S + 1) ^ 2 →
      h * Nat.sqrt S < n.minFac → Squarefree n →
      ¬ isMixedTriprime n ∧ ¬ (∃ p : ℕ, Nat.Prime p ∧ n = p ^ 3) ∧ bigOmega5UP n ≤ 3 ∧
      ((distinctSourceOffers (h * Nat.sqrt S) S n).card = 0 ↔ Nat.Prime n) ∧
      ((distinctSourceOffers (h * Nat.sqrt S) S n).card = 1 ↔ bigOmega5UP n = 2) ∧
      ((distinctSourceOffers (h * Nat.sqrt S) S n).card = 3 ↔ isDistinctTriprime n) := by
    intro S h n hS hh hlo hhi hclear hsf; have hlo' : S * S < n := by simpa [sq] using hlo
    have hn1 : 1 ≤ n := by nlinarith
    have hlen_le3 := (legendre_openShell_fourthPower_chiralTable_and_cofactorRearrangement.1 S h n hS hh).2.2.2 hlo' hhi hclear
    have hbo_eq := bigOmega5UP_eq_primeFactorsList_length n hn1
    have hc := legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.1 S h n hS hh hlo' hhi hclear
    have hno_mix : ¬ isMixedTriprime n := fun hmix => by
      obtain ⟨⟨p, q, hp, _, _, _, _, hnpq⟩, _⟩ := hc.2.2.2.1 hmix
      exact hp.ne_one (Nat.isUnit_iff.1 (hsf p ⟨q, by rw [hnpq]; ring⟩))
    have hno_cube : ¬ (∃ p : ℕ, Nat.Prime p ∧ n = p ^ 3) := fun ⟨p, hp, hnp⟩ =>
      hp.ne_one (Nat.isUnit_iff.1 (hsf p ⟨p, by rw [hnp]; ring⟩))
    have hno_c1 : n.primeFactorsList.length = 3 → n.primeFactorsList.toFinset.card ≠ 1 := fun hlen3 hc1 => by
      obtain ⟨⟨p, hp, _, hnp⟩, _⟩ := hc.2.2.1 ⟨hlen3, hc1⟩
      exact hno_cube ⟨p, hp, hnp⟩
    have hno_c2 : n.primeFactorsList.length = 3 → n.primeFactorsList.toFinset.card ≠ 2 := fun hlen3 hc2 => hno_mix ⟨hlen3, hc2⟩
    have hm0_iff : (distinctSourceOffers (h * Nat.sqrt S) S n).card = 0 ↔ Nat.Prime n :=
      ((legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.2 S h {n} hS hh
        (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ⟨hlo', hhi, hclear⟩)).1 n
          (Finset.mem_singleton_self n)).symm
    have hlen_pos : 1 ≤ n.primeFactorsList.length := by
      by_contra h0
      rcases (Nat.primeFactorsList_eq_nil n).mp (List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0))) with
        rfl | rfl <;> nlinarith
    have hm1_iff : (distinctSourceOffers (h * Nat.sqrt S) S n).card = 1 ↔ bigOmega5UP n = 2 := by
      rw [hbo_eq]; constructor
      · intro hm1; rcases Nat.le_iff_lt_or_eq.mp hlen_le3 with hlt3 | hlen3
        · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt3) with hlt2 | hlen2
          · have hm0 := hc.1 (prime_of_primeFactorsList_len_one (by linarith) (le_antisymm (Nat.lt_succ_iff.mp hlt2) hlen_pos)); linarith
          · exact hlen2
        · have hm3 := (hc.2.2.2.2 (distinctTriprime_of_len_three_sf hlen3 (hno_c1 hlen3) (hno_c2 hlen3))).2; linarith
      · intro hlen2; exact (hc.2.1 hlen2).2
    have hm3_iff : (distinctSourceOffers (h * Nat.sqrt S) S n).card = 3 ↔ isDistinctTriprime n := by
      constructor
      · intro hm3; rcases Nat.le_iff_lt_or_eq.mp hlen_le3 with hlt3 | hlen3
        · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt3) with hlt2 | hlen2
          · have hm0 := hc.1 (prime_of_primeFactorsList_len_one (by linarith) (le_antisymm (Nat.lt_succ_iff.mp hlt2) hlen_pos)); linarith
          · have hm1 := (hc.2.1 hlen2).2; linarith
        · exact distinctTriprime_of_len_three_sf hlen3 (hno_c1 hlen3) (hno_c2 hlen3)
      · intro hdist; exact (hc.2.2.2.2 hdist).2
    exact ⟨hno_mix, hno_cube, by rw [hbo_eq]; exact hlen_le3, hm0_iff, hm1_iff, hm3_iff⟩
  refine ⟨hisqrt, fun S h n hS hh => ?_, hsf_props, fun S h n hS hh hlo hhi hclear hcase => ?_⟩
  · have hcut := hisqrt S
    have hz_pos : 1 ≤ Nat.sqrt S := by
      by_contra h0; have hzeq : Nat.sqrt S = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      have hlt := Nat.lt_succ_sqrt S; rw [hzeq] at hlt; linarith
    have h2_le_hz : 2 ≤ h * Nat.sqrt S := by have := Nat.mul_le_mul hh hz_pos; linarith
    refine ⟨fun p hp => by rw [Finset.mem_Ioc] at hp; rw [hcut, Finset.mem_Icc]; exact ⟨hp.1.le, hp.2⟩,
      fun p hp => by rw [Finset.mem_Ioc] at hp; rw [hcut, Finset.mem_Icc]; exact ⟨le_trans h2_le_hz hp.1.le, hp.2⟩,
      fun p hp => by simp only [distinctSourceOffers, Finset.mem_filter, Finset.mem_Ioc] at hp
                     rw [hcut, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hp.1.2.two_le, hp.1.1.2⟩, hp.1.2⟩,
      fun hlo hhi hnp => ?_⟩
    have hn2 : 2 ≤ n := by nlinarith
    have hsq_mf : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnp
    rw [isqrtExec_eq_sqrt]; exact Nat.le_sqrt.mpr (le_trans hsq_mf (Nat.le_sub_one_of_lt hhi))
  · have hn1 : 1 ≤ n := by nlinarith
    have hn2 : 2 ≤ n := by nlinarith
    have hbo_eq := bigOmega5UP_eq_primeFactorsList_length n hn1
    have hle2 : bigOmega5UP n ≤ 2 := by
      rcases hcase with hcube | ⟨hsf, hndist⟩
      · rw [hbo_eq]; by_contra hgt
        have h3 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hprod_lb := list_prod_ge_pow_local n.primeFactorsList fun r hr => Nat.succ_le_of_lt (lt_of_lt_of_le hclear
          (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hr).two_le (Nat.dvd_of_mem_primeFactorsList hr)))
        rw [Nat.prod_primeFactorsList (by linarith)] at hprod_lb
        have hpow_le := Nat.pow_le_pow_right (Nat.succ_pos (h * Nat.sqrt S)) h3; linarith
      · obtain ⟨hno_mix, hno_cube, hbo_le3, _⟩ := hsf_props S h n hS hh hlo hhi hclear hsf
        rcases Nat.le_iff_lt_or_eq.mp hbo_le3 with hlt3 | hbo3
        · exact Nat.lt_succ_iff.mp hlt3
        · exfalso; have hlen3 : n.primeFactorsList.length = 3 := by rw [← hbo_eq]; exact hbo3
          have hnot1 : n.primeFactorsList.toFinset.card ≠ 1 := fun hc1 => by
            obtain ⟨⟨p, hp, _, hnp⟩, _⟩ :=
              (legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.1
                S h n hS hh (by simpa [sq] using hlo) hhi hclear).2.2.1 ⟨hlen3, hc1⟩
            exact hno_cube ⟨p, hp, hnp⟩
          exact hndist (distinctTriprime_of_len_three_sf hlen3 hnot1 (fun hc2 => hno_mix ⟨hlen3, hc2⟩))
    exact ⟨hle2, screened_cube_frontier_prime_iff_rotor_im_one hn2 hle2⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch24LegendreTriprimeCeilingAndZeroLossRigidity
