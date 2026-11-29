module

public import Goldbach.Research.PairedContinuation.Batch23LegendreConstructiveCofactorAndParityFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch24LegendreTriprimeCeilingAndZeroLossRigidity

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch23LegendreConstructiveCofactorAndParityFloor
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (LegendreConjectureTarget LegendreThreeBandMarginAbove)

@[expose] public section

/-!
# `G2.63` — Batch 24 Legendre Triprime Ceiling & Zero-Loss Parity Rigidity (`LAW-4` Pure Discrete)
Pure discrete `ℕ / ℤ` (`LAW-4` & `LAW-5` clean: zero continuous imports):
1. `mixedTriprimeCap`, `phiCell`: truncation ceiling for mixed triprimes `p^2 * q` and cellwise
   parity-boosted floor operator.
2. `legendre_mixedTriprime_singleHit_and_natTruncation_ceiling`: single-hit uniqueness of `q` given
   `p > h * Nat.sqrt S` on `(S^2, (S+1)^2)`, unique squared prime `p ∈ (hz, mixedTriprimeCap S h]`,
   mixed-triprime cardinality ceiling & extinction, plus explicit witnesses (`S = 81, 4119, 262239`).
3. `legendre_cellwise_parityLoss_exact_and_T_le_two_zeroLoss`: exact cellwise parity-loss identity
   `P_K - phiCell c_K = 2 * min D_K (P_K / 2)`, `T_K ≤ 2` zero-loss rigidity, and `3 ≤ T_K` support
   reduction across cell partitions.
4. `legendre_noncircular_typeII_bridge_and_zeroPrime_obstruction`: non-circular source-side Type-II
   prime transfer (`Q < T → 0 < P`), `#128` Gate `G6`, and zero-prime parity-floor obstruction.
-/

-- ============================================================================
-- SECTION 1: DEFINITIONS & ELEMENTARY `ℕ / ℤ` HELPERS
-- ============================================================================

/-- Natural-truncation ceiling for the squared prime `p` of a mixed triprime `p^2 * q < (S+1)^2`
    whose primes satisfy `h * Nat.sqrt S < p, q`. -/
def mixedTriprimeCap (S h : ℕ) : ℕ :=
  Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1))

/-- Cellwise parity-boosted prime lower bound `max c ((c % 2 + 2) % 2)`. -/
def phiCell (c : ℤ) : ℤ :=
  max c ((c % 2 + 2) % 2)

private lemma int_sub_two_mul_emod_two (a b : ℤ) : (a - 2 * b) % 2 = a % 2 := by
  rw [Int.sub_emod, Int.mul_emod, show (2 : ℤ) % 2 = 0 by norm_num, zero_mul, Int.zero_emod, sub_zero,
    Int.emod_emod]

private lemma int_emod_two_add_two_emod_two (x : ℤ) : (x % 2 + 2) % 2 = x % 2 := by
  rw [Int.add_emod, Int.emod_emod, show (2 : ℤ) % 2 = 0 by norm_num, add_zero, Int.emod_emod]

private lemma headClear_sq_gt_twoS_add_one {S h p : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hp : h * Nat.sqrt S < p) : 2 * S + 1 < p ^ 2 := by
  set z := Nat.sqrt S
  have hz_lt : S < (z + 1) * (z + 1) := Nat.lt_succ_sqrt S
  have hz_pos : 1 ≤ z := by
    by_contra hz0; have hzeq : z = 0 := by lia
    rw [hzeq] at hz_lt; lia
  have h2z_le : 2 * z + 1 ≤ p := by have : 2 * z ≤ h * z := Nat.mul_le_mul_right z hh; lia
  have hp2_ge : (2 * z + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h2z_le 2
  have hS_le : S ≤ z * z + 2 * z := by lia
  have hzz : 1 ≤ z * z := by nlinarith
  have h2S : 2 * S + 1 < (2 * z + 1) ^ 2 := by nlinarith
  lia

private lemma mixedTriprime_singleHit_core {S h p q₁ q₂ : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hp : h * Nat.sqrt S < p)
    (hlo₁ : S * S < p ^ 2 * q₁) (hhi₁ : p ^ 2 * q₁ < (S + 1) ^ 2)
    (hlo₂ : S * S < p ^ 2 * q₂) (hhi₂ : p ^ 2 * q₂ < (S + 1) ^ 2) : q₁ = q₂ := by
  have hp2_gt := headClear_sq_gt_twoS_add_one hS hh hp
  have hstep : ∀ {a b : ℕ}, S * S < p ^ 2 * a → p ^ 2 * b < (S + 1) ^ 2 → a < b → False :=
    fun {a b} ha hb hab => by
      have hle : a + 1 ≤ b := hab
      have hmul : p ^ 2 * (a + 1) ≤ p ^ 2 * b := Nat.mul_le_mul_left (p ^ 2) hle
      have hsq : (S + 1) ^ 2 = S * S + (2 * S + 1) := by ring
      nlinarith
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · exact absurd hlt (fun h => hstep hlo₁ hhi₂ h)
  · exact heq
  · exact absurd hgt (fun h => hstep hlo₂ hhi₁ h)

private lemma unique_sq_prime_of_mixed {n p q p' : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hn : n = p ^ 2 * q)
    (hp' : Nat.Prime p') (hdvd : p' ^ 2 ∣ n) : p' = p := by
  rw [hn] at hdvd
  have hd1 : p' ∣ p ^ 2 * q := dvd_trans (dvd_pow_self p' (by norm_num)) hdvd
  rcases hp'.dvd_mul.mp hd1 with hpp | hpq_dvd
  · exact (hp.eq_one_or_self_of_dvd p' (hp'.dvd_of_dvd_pow hpp)).resolve_left hp'.ne_one
  · have heq : p' = q := (hq.eq_one_or_self_of_dvd p' hpq_dvd).resolve_left hp'.ne_one
    subst heq
    have hd2 : p' * p' ∣ p ^ 2 * p' := by simpa [sq] using hdvd
    have hd3 : p' ∣ p ^ 2 := (Nat.mul_dvd_mul_iff_right hp'.pos).mp hd2
    have hd4 : p' ∣ p := hp'.dvd_of_dvd_pow hd3
    exact absurd ((hp.eq_one_or_self_of_dvd p' hd4).resolve_left hp'.ne_one).symm hpq

private def mixedSqPrime (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ^ 2 ∣ n)).sum id

private lemma mixedSqPrime_spec {S h n : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hlo : S * S < n) (hhi : n < (S + 1) ^ 2) (hclear : h * Nat.sqrt S < n.minFac)
    (hmix : isMixedTriprime n) :
    let hz := h * Nat.sqrt S
    let p := mixedSqPrime n
    p ∈ (Finset.Ioc hz (mixedTriprimeCap S h)).filter Nat.Prime ∧
    p ∣ n ∧ p ^ 2 ∣ n ∧ Nat.Prime (n / p ^ 2) ∧ hz < n / p ^ 2 ∧
    n = p ^ 2 * (n / p ^ 2) ∧
    (∀ p' : ℕ, Nat.Prime p' → p' ^ 2 ∣ n → p' = p) := by
  dsimp only
  set hz := h * Nat.sqrt S
  obtain ⟨⟨p₀, q₀, hp₀_pr, hq₀_pr, hpq_ne, _, _, hnpq⟩, _⟩ :=
    (legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.1
      S h n hS hh hlo hhi hclear).2.2.2.1 hmix
  have hp₀_dvd_n : p₀ ∣ n := ⟨p₀ * q₀, by rw [hnpq]; ring⟩
  have hq₀_dvd_n : q₀ ∣ n := ⟨p₀ ^ 2, by rw [hnpq]; ring⟩
  have hp₀_hz : hz < p₀ := lt_of_lt_of_le hclear (Nat.minFac_le_of_dvd hp₀_pr.two_le hp₀_dvd_n)
  have hq₀_hz : hz < q₀ := lt_of_lt_of_le hclear (Nat.minFac_le_of_dvd hq₀_pr.two_le hq₀_dvd_n)
  have hp₀_sq_dvd : p₀ ^ 2 ∣ n := ⟨q₀, hnpq⟩
  have hp₀_le_n : p₀ ≤ n := by
    have hmul : 1 ≤ p₀ * q₀ := Nat.mul_pos hp₀_pr.pos hq₀_pr.pos
    have : p₀ * 1 ≤ p₀ * (p₀ * q₀) := Nat.mul_le_mul_left p₀ hmul
    rw [mul_one, show p₀ * (p₀ * q₀) = n by rw [hnpq]; ring] at this
    exact this
  have hfil_eq : (Finset.Icc 2 n).filter (fun r => Nat.Prime r ∧ r ^ 2 ∣ n) = {p₀} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨_, hr_pr, hr_sq⟩ => unique_sq_prime_of_mixed hp₀_pr hq₀_pr hpq_ne hnpq hr_pr hr_sq,
      fun h => h ▸ ⟨⟨hp₀_pr.two_le, hp₀_le_n⟩, hp₀_pr, hp₀_sq_dvd⟩⟩
  have hmsp_eq : mixedSqPrime n = p₀ := by
    change ((Finset.Icc 2 n).filter (fun r => Nat.Prime r ∧ r ^ 2 ∣ n)).sum id = p₀
    rw [hfil_eq, Finset.sum_singleton]
    rfl
  have hmul_le : p₀ ^ 2 * (hz + 1) ≤ (S + 1) ^ 2 := by
    have : p₀ ^ 2 * (hz + 1) ≤ p₀ ^ 2 * q₀ := Nat.mul_le_mul_left (p₀ ^ 2) hq₀_hz
    lia
  have hp₀_sq_le_div : p₀ ^ 2 ≤ (S + 1) ^ 2 / (hz + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos hz)).mpr hmul_le
  have hp₀_le_cap : p₀ ≤ mixedTriprimeCap S h :=
    Nat.le_sqrt.mpr (by rw [← sq]; exact hp₀_sq_le_div)
  have hdiv_eq : n / p₀ ^ 2 = q₀ := by
    rw [hnpq, Nat.mul_div_cancel_left q₀ (pow_pos hp₀_pr.pos 2)]
  rw [hmsp_eq]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp₀_hz, hp₀_le_cap⟩, hp₀_pr⟩,
    hp₀_dvd_n, hp₀_sq_dvd, hdiv_eq ▸ hq₀_pr, hdiv_eq ▸ hq₀_hz,
    by rw [hdiv_eq]; exact hnpq,
    fun p' hp' hdvd => unique_sq_prime_of_mixed hp₀_pr hq₀_pr hpq_ne hnpq hp' hdvd⟩

private lemma mixedTriprimeCap_le_of_witness {S h z : ℕ}
    (hz_lo : z * z ≤ S) (hz_hi : S < (z + 1) * (z + 1))
    (hcap : (S + 1) ^ 2 < (h * z + 1) * (h * z + 1) * (h * z + 1)) :
    mixedTriprimeCap S h ≤ h * Nat.sqrt S := by
  have hz_eq : Nat.sqrt S = z := by
    have h1 : z ≤ Nat.sqrt S := Nat.le_sqrt.mpr hz_lo
    have h2 : Nat.sqrt S ≤ z := by
      have hsq : Nat.sqrt S * Nat.sqrt S ≤ S := Nat.sqrt_le S
      by_contra hgt
      have : z + 1 ≤ Nat.sqrt S := by lia
      nlinarith
    lia
  change Nat.sqrt ((S + 1) ^ 2 / (h * Nat.sqrt S + 1)) ≤ h * Nat.sqrt S
  rw [hz_eq]
  set q := (S + 1) ^ 2 / (h * z + 1)
  have hdiv_mul : q * (h * z + 1) ≤ (S + 1) ^ 2 := Nat.div_mul_le_self _ _
  have hq_lt : q < (h * z + 1) * (h * z + 1) := by
    by_contra hge
    have hle : (h * z + 1) * (h * z + 1) ≤ q := by lia
    have : (h * z + 1) * (h * z + 1) * (h * z + 1) ≤ q * (h * z + 1) :=
      Nat.mul_le_mul_right (h * z + 1) hle
    lia
  have hsq : Nat.sqrt q * Nat.sqrt q ≤ q := Nat.sqrt_le q
  by_contra hgt
  have hle_sqrt : h * z + 1 ≤ Nat.sqrt q := by lia
  have hmul_sq : (h * z + 1) * (h * z + 1) ≤ Nat.sqrt q * Nat.sqrt q := Nat.mul_le_mul hle_sqrt hle_sqrt
  lia

-- ============================================================================
-- SECTION 2: MIXED TRIPRIME SINGLE-HIT & `ℕ`-TRUNCATION CEILING
-- ============================================================================

/-- **Mixed Triprime Single-Hit Uniqueness, `ℕ`-Truncation Ceiling & Concrete Witnesses:**
    1. For `S ≥ 2, h ≥ 2`, `p > h * Nat.sqrt S`, at most one prime `q > h * Nat.sqrt S` satisfies
       `p^2 * q ∈ (S^2, (S+1)^2)`.
    2. Every head-clear open-shell mixed triprime `n` has a unique prime `p ∈ (hz, mixedTriprimeCap S h]`
       with `p ∣ n`, `p^2 ∣ n`, and `n / p^2 > hz` prime.
    3. On any head-clear open-shell finset `C_shell`, `(C_shell.filter isMixedTriprime).card` is bounded
       by the number of primes in `(hz, mixedTriprimeCap S h]`, hence vanishes when
       `mixedTriprimeCap S h ≤ hz`.
    4. Explicit `Nat.sqrt` / `norm_num` certificates at `S = 81 (h=2)`, `S = 4119 (h=4)`,
       `S = 262239 (h=8)`. -/
theorem legendre_mixedTriprime_singleHit_and_natTruncation_ceiling :
    (∀ (S h p q₁ q₂ : ℕ), 2 ≤ S → 2 ≤ h →
      let hz := h * Nat.sqrt S
      hz < p → Nat.Prime p → hz < q₁ → Nat.Prime q₁ → hz < q₂ → Nat.Prime q₂ →
      S * S < p ^ 2 * q₁ → p ^ 2 * q₁ < (S + 1) ^ 2 →
      S * S < p ^ 2 * q₂ → p ^ 2 * q₂ < (S + 1) ^ 2 → q₁ = q₂) ∧
    (∀ (S h n : ℕ), 2 ≤ S → 2 ≤ h → S * S < n → n < (S + 1) ^ 2 →
      h * Nat.sqrt S < n.minFac → isMixedTriprime n →
      ∃! p : ℕ, p ∈ (Finset.Ioc (h * Nat.sqrt S) (mixedTriprimeCap S h)).filter Nat.Prime ∧
        p ∣ n ∧ p ^ 2 ∣ n ∧ Nat.Prime (n / p ^ 2) ∧ h * Nat.sqrt S < n / p ^ 2) ∧
    (∀ (S h : ℕ) (C_shell : Finset ℕ), 2 ≤ S → 2 ≤ h →
      (∀ n ∈ C_shell, S * S < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      (C_shell.filter isMixedTriprime).card ≤
        ((Finset.Ioc (h * Nat.sqrt S) (mixedTriprimeCap S h)).filter Nat.Prime).card ∧
      (mixedTriprimeCap S h ≤ h * Nat.sqrt S → (C_shell.filter isMixedTriprime).card = 0)) ∧
    (mixedTriprimeCap 81 2 ≤ 2 * Nat.sqrt 81 ∧
      mixedTriprimeCap 4119 4 ≤ 4 * Nat.sqrt 4119 ∧
      mixedTriprimeCap 262239 8 ≤ 8 * Nat.sqrt 262239) := by
  refine ⟨fun S h p q₁ q₂ hS hh hp _ hq₁ _ hq₂ _ hlo₁ hhi₁ hlo₂ hhi₂ =>
      mixedTriprime_singleHit_core hS hh hp hlo₁ hhi₁ hlo₂ hhi₂,
    fun S h n hS hh hlo hhi hclear hmix => ?_,
    fun S h C_shell hS hh hC => ?_,
    ⟨mixedTriprimeCap_le_of_witness (z := 9) (by norm_num) (by norm_num) (by norm_num),
     mixedTriprimeCap_le_of_witness (z := 64) (by norm_num) (by norm_num) (by norm_num),
     mixedTriprimeCap_le_of_witness (z := 512) (by norm_num) (by norm_num) (by norm_num)⟩⟩
  · obtain ⟨hmem, hdvd, hsq_dvd, hq_pr, hq_hz, _, huniq⟩ :=
      mixedSqPrime_spec hS hh hlo hhi hclear hmix
    refine ⟨mixedSqPrime n, ⟨hmem, hdvd, hsq_dvd, hq_pr, hq_hz⟩, ?_⟩
    rintro p' ⟨hp'_mem, _, hp'_sq, _, _⟩
    exact huniq p' (Finset.mem_filter.mp hp'_mem).2 hp'_sq
  · set hz := h * Nat.sqrt S
    have hmaps : ∀ n ∈ C_shell.filter isMixedTriprime,
        mixedSqPrime n ∈ (Finset.Ioc hz (mixedTriprimeCap S h)).filter Nat.Prime := fun n hn => by
      obtain ⟨hnC, hmix⟩ := Finset.mem_filter.mp hn
      obtain ⟨hlo, hhi, hclear⟩ := hC n hnC
      exact (mixedSqPrime_spec hS hh hlo hhi hclear hmix).1
    have hinj : Set.InjOn mixedSqPrime (C_shell.filter isMixedTriprime) := by
      intro n₁ hn₁ n₂ hn₂ heq
      obtain ⟨hn₁C, hmix₁⟩ := Finset.mem_filter.mp hn₁
      obtain ⟨hn₂C, hmix₂⟩ := Finset.mem_filter.mp hn₂
      obtain ⟨hlo₁, hhi₁, hclear₁⟩ := hC n₁ hn₁C
      obtain ⟨hlo₂, hhi₂, hclear₂⟩ := hC n₂ hn₂C
      obtain ⟨hmem₁, _, _, _, hq₁_hz, hn₁_eq, _⟩ := mixedSqPrime_spec hS hh hlo₁ hhi₁ hclear₁ hmix₁
      obtain ⟨hmem₂, _, _, _, hq₂_hz, hn₂_eq, _⟩ := mixedSqPrime_spec hS hh hlo₂ hhi₂ hclear₂ hmix₂
      set p := mixedSqPrime n₁
      have hp_hz : hz < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem₁).1).1
      have hq_eq : n₁ / p ^ 2 = n₂ / p ^ 2 := by
        refine mixedTriprime_singleHit_core hS hh hp_hz ?_ ?_ ?_ ?_
        · rw [← hn₁_eq]; exact hlo₁
        · rw [← hn₁_eq]; exact hhi₁
        · have h2 : n₂ = p ^ 2 * (n₂ / p ^ 2) := by simpa only [p, heq] using hn₂_eq
          rw [← h2]; exact hlo₂
        · have h2 : n₂ = p ^ 2 * (n₂ / p ^ 2) := by simpa only [p, heq] using hn₂_eq
          rw [← h2]; exact hhi₂
      rw [hn₁_eq, hn₂_eq, ← heq, hq_eq]
    have hcard_le := Finset.card_le_card_of_injOn mixedSqPrime hmaps hinj
    refine ⟨hcard_le, fun hle => ?_⟩
    have hempty : Finset.Ioc hz (mixedTriprimeCap S h) = ∅ := Finset.Ioc_eq_empty_of_le hle
    rw [hempty, Finset.filter_empty, Finset.card_empty] at hcard_le
    lia

-- ============================================================================
-- SECTION 3: CELLWISE PARITY-LOSS FORMULA & `T_K ≤ 2` ZERO-LOSS RIGIDITY
-- ============================================================================

private lemma cellwise_parityLoss_core (T_K Q_K P_K M_K D_K : ℕ)
    (hrel : (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ))) :
    let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
    phiCell c_K = max c_K (c_K % 2) ∧
    (P_K : ℤ) - phiCell c_K = 2 * min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) := by
  dsimp only
  set c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
  have hc_eq : c_K = (P_K : ℤ) - 2 * (D_K : ℤ) := by lia
  have hphi : phiCell c_K = max c_K (c_K % 2) := by
    unfold phiCell
    rw [int_emod_two_add_two_emod_two]
  have hmod_P : c_K % 2 = (P_K : ℤ) % 2 := by
    rw [hc_eq]
    exact int_sub_two_mul_emod_two (P_K : ℤ) (D_K : ℤ)
  have hdiv_Z : 2 * ((P_K / 2 : ℕ) : ℤ) + ((P_K % 2 : ℕ) : ℤ) = (P_K : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod P_K 2)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
    exact this
  have hmod_Z : (P_K : ℤ) % 2 = ((P_K % 2 : ℕ) : ℤ) := (Int.natCast_emod P_K 2).symm
  refine ⟨hphi, ?_⟩
  rw [hphi]
  rcases le_or_gt (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) with hle | hgt
  · have hmin : min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) = (D_K : ℤ) := min_eq_left hle
    have hmax : max c_K (c_K % 2) = c_K := by rw [hmod_P, hmod_Z]; exact max_eq_left (by lia)
    rw [hmin, hmax]; lia
  · have hmin : min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) = ((P_K / 2 : ℕ) : ℤ) := min_eq_right (le_of_lt hgt)
    have hmax : max c_K (c_K % 2) = c_K % 2 := by rw [hmod_P, hmod_Z]; exact max_eq_right (by lia)
    rw [hmin, hmax, hmod_P, hmod_Z]; lia

private lemma cellwise_zeroLoss_of_T_le_two {T_K Q_K P_K M_K D_K : ℕ}
    (hrel : (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ)))
    (hPD : P_K + D_K ≤ T_K) (hT : T_K ≤ 2) :
    min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) = 0 ∧
    phiCell ((T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)) = (P_K : ℤ) := by
  have hloss := (cellwise_parityLoss_core T_K Q_K P_K M_K D_K hrel).2
  have hmin0 : min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ) = 0 := by
    rcases Nat.eq_zero_or_pos D_K with hD0 | hDpos
    · rw [hD0, Nat.cast_zero]; exact min_eq_left (by positivity)
    · have hP_le1 : P_K ≤ 1 := by lia
      rw [Nat.div_eq_of_lt (by lia)]; simp
  refine ⟨hmin0, ?_⟩
  rw [hmin0, mul_zero] at hloss; lia

/-- **Exact Cellwise Parity Loss, `T_K ≤ 2` Zero-Loss Rigidity & `3 ≤ T_K` Support Reduction:**
    1. `(P_K : ℤ) - phiCell c_K = 2 * min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ)` and
       `phiCell c_K = max c_K (c_K % 2)`.
    2. Whenever `P_K + D_K ≤ T_K` and `T_K ≤ 2`, `phiCell c_K = (P_K : ℤ)` (`0` parity loss).
    3. Summing over `Cells`: if `∀ K ∈ Cells, P_K K + D_K K ≤ T_K K ∧ T_K K ≤ 2`, then
       `∑ K ∈ Cells, phiCell (c_K K) = ∑ K ∈ Cells, (P_K K : ℤ)` (`A = 12` exactness), and on
       general `Cells` with `P_K + D_K ≤ T_K`, total loss restricts to `Cells.filter (3 ≤ T_K ·)`. -/
theorem legendre_cellwise_parityLoss_exact_and_T_le_two_zeroLoss :
    (∀ (T_K Q_K P_K M_K D_K : ℕ),
      (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ)) →
      let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
      phiCell c_K = max c_K (c_K % 2) ∧
      (P_K : ℤ) - phiCell c_K = 2 * min (D_K : ℤ) ((P_K / 2 : ℕ) : ℤ)) ∧
    (∀ (T_K Q_K P_K M_K D_K : ℕ),
      (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ)) →
      P_K + D_K ≤ T_K → T_K ≤ 2 →
      let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
      phiCell c_K = (P_K : ℤ)) ∧
    (∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K + D_K K ≤ T_K K ∧ T_K K ≤ 2) →
      let c_K := fun K => (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
      ∑ K ∈ Cells, phiCell (c_K K) = ∑ K ∈ Cells, (P_K K : ℤ)) ∧
    (∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      (∀ K ∈ Cells, P_K K + D_K K ≤ T_K K) →
      let c_K := fun K => (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
      ∑ K ∈ Cells, ((P_K K : ℤ) - phiCell (c_K K)) =
        ∑ K ∈ Cells.filter (fun K => 3 ≤ T_K K), (2 * min (D_K K : ℤ) ((P_K K / 2 : ℕ) : ℤ))) := by
  refine ⟨cellwise_parityLoss_core,
    fun T_K Q_K P_K M_K D_K hrel hPD hT => (cellwise_zeroLoss_of_T_le_two hrel hPD hT).2,
    fun {β} _ Cells T_K Q_K P_K M_K D_K hrel hle2 => ?_,
    fun {β} _ Cells T_K Q_K P_K M_K D_K hrel hPD => ?_⟩
  · exact Finset.sum_congr rfl fun K hK =>
      (cellwise_zeroLoss_of_T_le_two (hrel K hK) (hle2 K hK).1 (hle2 K hK).2).2
  · dsimp only
    have hsum_eq : ∑ K ∈ Cells, ((P_K K : ℤ) - phiCell ((T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ))) =
        ∑ K ∈ Cells, (2 * min (D_K K : ℤ) ((P_K K / 2 : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun K hK =>
        (cellwise_parityLoss_core (T_K K) (Q_K K) (P_K K) (M_K K) (D_K K) (hrel K hK)).2
    have hsplit := (Finset.sum_filter_add_sum_filter_not Cells (fun K => 3 ≤ T_K K)
      (fun K => 2 * min (D_K K : ℤ) ((P_K K / 2 : ℕ) : ℤ))).symm
    have hzero : ∑ K ∈ Cells.filter (fun K => ¬ (3 ≤ T_K K)),
        (2 * min (D_K K : ℤ) ((P_K K / 2 : ℕ) : ℤ)) = 0 :=
      Finset.sum_eq_zero fun K hK => by
        obtain ⟨hKC, hnot⟩ := Finset.mem_filter.mp hK
        have hmin0 := (cellwise_zeroLoss_of_T_le_two (hrel K hKC) (hPD K hKC) (by lia)).1
        rw [hmin0, mul_zero]
    rw [hsum_eq, hsplit, hzero, add_zero]

-- ============================================================================
-- SECTION 4: NON-CIRCULAR TYPE-II BRIDGE & ZERO-PRIME PARITY OBSTRUCTION
-- ============================================================================

/-- **Non-Circular Source-Side Type-II Bridge, `#128` Gate `G6` & Zero-Prime Obstruction:**
    1. On any head-clear open shell `(S^2, (S+1)^2)`, strict positive Type-II margin `Q < T`
       (using only `distinctSourceOffers`) forces `0 < P` and yields an explicit shell prime.
    2. `#128` Gate `G6`: `S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget`.
    3. Zero-prime parity-floor obstruction: if `∀ K ∈ Cells, P_K K = 0` and
       `(Q_K K : ℤ) - (T_K K : ℤ) = (M_K K : ℤ) + 2 * (D_K K : ℤ)`, then every odd-excess cell must
       consume at least one mixed triprime, forcing `oddExcessCells.card ≤ totalMixedMK` and
       `max 0 (oddExcessCells.card - totalMixedMK) = 0`. -/
theorem legendre_noncircular_typeII_bridge_and_zeroPrime_obstruction :
    (∀ (S h : ℕ) (C : Finset ℕ), 2 ≤ S → 2 ≤ h →
      (∀ n ∈ C, S * S < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      let T := C.card
      let Q := ∑ n ∈ C, m n
      let P := (C.filter Nat.Prime).card
      Q < T → 0 < P ∧ (∃ p ∈ C, Nat.Prime p ∧ S * S < p ∧ p < (S + 1) * (S + 1))) ∧
    (∀ S₀ : ℕ, S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget) ∧
    (∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, P_K K = 0) →
      (∀ K ∈ Cells, (Q_K K : ℤ) - (T_K K : ℤ) = (M_K K : ℤ) + 2 * (D_K K : ℤ)) →
      let oddExcessCells :=
        Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      let totalMixedMK := ∑ K ∈ Cells, M_K K
      (oddExcessCells.card : ℤ) ≤ ∑ K ∈ Cells, (M_K K : ℤ) ∧
      max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) = 0 ∧
      oddExcessCells.card ≤ totalMixedMK) := by
  refine ⟨fun S h C hS hh hC => ?_,
    legendre_batch23_parityFloor_s10e11Cert_and_gateG6_transfer.2.2.2.2,
    fun {β} _ Cells T_K Q_K P_K M_K D_K hP0 hQT => ?_⟩
  · dsimp only
    set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
    set T := C.card
    set Q := ∑ n ∈ C, m n
    set P := (C.filter Nat.Prime).card
    set B := ∑ n ∈ C.filter (fun n => 0 < m n), (m n - 1)
    intro hQT
    have h2 := legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.2 S h C hS hh hC
    have hZ := (legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.1 C m h2.1).1
    change (T : ℤ) - (Q : ℤ) = (P : ℤ) - (B : ℤ) at hZ
    have hP_pos : 0 < P := by
      have : (1 : ℤ) ≤ (T : ℤ) - (Q : ℤ) := by lia
      have : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
      lia
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hP_pos
    obtain ⟨hp_C, hp_pr⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨hlo, hhi, _⟩ := hC p hp_C
    exact ⟨hP_pos, p, hp_C, hp_pr, hlo, by simpa [sq] using hhi⟩
  · dsimp only
    set oddExcessCells :=
      Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
    set totalMixedMK := ∑ K ∈ Cells, M_K K
    have hrel : ∀ K ∈ Cells,
        (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ)) := fun K hK => by
      have h1 := hP0 K hK
      have h2 := hQT K hK
      lia
    have hlane := legendre_batch23_parityFloor_s10e11Cert_and_gateG6_transfer.1
      Cells T_K Q_K P_K M_K D_K hrel
    have hsumP0 : ∑ K ∈ Cells, (P_K K : ℤ) = 0 :=
      Finset.sum_eq_zero fun K hK => by rw [hP0 K hK]; rfl
    have hsum_nn : (0 : ℤ) ≤ ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) :=
      Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hmax_nn : (0 : ℤ) ≤ max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) :=
      le_max_left _ _
    have hmax0 : max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) = 0 := by
      dsimp only at hlane
      lia
    have hle_Z : (oddExcessCells.card : ℤ) ≤ (totalMixedMK : ℤ) := by
      have : (oddExcessCells.card : ℤ) - (totalMixedMK : ℤ) ≤
          max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) := le_max_right _ _
      lia
    have hsum_cast : (totalMixedMK : ℤ) = ∑ K ∈ Cells, (M_K K : ℤ) :=
      Nat.cast_sum Cells M_K
    exact ⟨hsum_cast ▸ hle_Z, hmax0, by lia⟩

end

#print axioms mixedTriprimeCap
#print axioms phiCell
#print axioms legendre_mixedTriprime_singleHit_and_natTruncation_ceiling
#print axioms legendre_cellwise_parityLoss_exact_and_T_le_two_zeroLoss
#print axioms legendre_noncircular_typeII_bridge_and_zeroPrime_obstruction

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch24LegendreTriprimeCeilingAndZeroLossRigidity
