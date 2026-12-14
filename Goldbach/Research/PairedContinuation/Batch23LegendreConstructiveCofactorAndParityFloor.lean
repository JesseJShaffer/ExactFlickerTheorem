module

public import Goldbach.Research.PairedContinuation.Batch22PhysicalBankClipAndLegendreDispersion

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch23LegendreConstructiveCofactorAndParityFloor

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch22PhysicalBankClipAndLegendreDispersion
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (LegendreConjectureTarget LegendreThreeBandMarginAbove legendre_conjecture_of_threeBandMargin)

@[expose] public section

/-!
# `G2.61` — Batch 23 Legendre Constructive Cofactor & Parity Floor (`LAW-4` Pure Discrete)
Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero continuous/analytic imports):
1. `legendre_openShell_fourthPower_chiralTable_and_cofactorRearrangement`: fourth-power bounds,
   chiral `(p % 4, u % 4)` table, square immunity, constructive cofactor rearrangement (`G2.60` discharge).
2. `legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D`: exact cell miss identities,
   excess histogram sum, head-clear species classification, and `B_K = M_K + 2 * D_K`.
3. `legendre_batch23_parityFloor_s10e11Cert_and_gateG6_transfer`: lane-level parity boost,
   cellwise parity receiver, shell prime transfer, `S = 10^{11}` `8z/30` cert, `#128` Gate `G6`.
-/

-- ============================================================================
-- SECTION 1: CONSTRUCTIVE SOURCE-ONLY COFACTOR OFFERS & HELPERS
-- ============================================================================

/-- Constructive source-only accepted proper prime-source offers in `(z, Nat.sqrt n]` at `n`,
    rejecting a prime offer `p` whenever the cofactor `n / p` admits a divisor `d ∈ [2, K]`
    strictly below `p`. Uses zero destination-primality oracle. -/
def acceptedCofactorOffers (z K n : ℕ) : Finset ℕ :=
  ((Finset.Ioc z (Nat.sqrt n)).filter Nat.Prime).filter
    (fun p => p ∣ n ∧ ∀ d ∈ Finset.Icc 2 K, d < p → ¬ (d ∣ n / p))

/-- Distinct remaining prime-source offers in `(hz, S]` dividing `n` (`m(n)` in Batch 23 `T1`). -/
def distinctSourceOffers (hz S n : ℕ) : Finset ℕ :=
  ((Finset.Ioc hz S).filter Nat.Prime).filter (fun p => p ∣ n)

/-- Mixed triprime `p^2 * q` (`p ≠ q`): prime-factor list has length `3` and `2` distinct primes. -/
def isMixedTriprime (n : ℕ) : Prop :=
  n.primeFactorsList.length = 3 ∧ n.primeFactorsList.toFinset.card = 2

instance instDecidableIsMixedTriprime (n : ℕ) : Decidable (isMixedTriprime n) :=
  decidable_of_iff (n.primeFactorsList.length = 3 ∧ n.primeFactorsList.toFinset.card = 2) Iff.rfl

/-- Distinct triprime `p * q * r`: prime-factor list has length `3` and `3` distinct primes. -/
def isDistinctTriprime (n : ℕ) : Prop :=
  n.primeFactorsList.length = 3 ∧ n.primeFactorsList.toFinset.card = 3

instance instDecidableIsDistinctTriprime (n : ℕ) : Decidable (isDistinctTriprime n) :=
  decidable_of_iff (n.primeFactorsList.length = 3 ∧ n.primeFactorsList.toFinset.card = 3) Iff.rfl

private lemma list_prod_ge_pow_of_forall_ge {b : ℕ} :
    ∀ L : List ℕ, (∀ r ∈ L, b ≤ r) → b ^ L.length ≤ L.prod
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h x (List.mem_cons_self ..))
      (list_prod_ge_pow_of_forall_ge xs (fun r hr => h r (List.mem_cons_of_mem _ hr)))

private lemma list_len2_unpack {L : List ℕ} (hL : L.length = 2) : ∃ a b, L = [a, b] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hL
  exact ⟨a, b, rfl⟩

private lemma list_len3_unpack {L : List ℕ} (hL : L.length = 3) : ∃ a b c, L = [a, b, c] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hL
  exact ⟨a, b, c, rfl⟩

private lemma fourthPower_shell_bounds {S h : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h) :
    let z := Nat.sqrt S
    (S + 1) ^ 2 ≤ (z + 1) ^ 4 ∧
    (S + 1) ^ 2 < (h * z + 1) ^ 4 ∧
    S + 1 < (h * z + 1) ^ 2 := by
  dsimp only
  set z := Nat.sqrt S
  have hz_lt : S < (z + 1) * (z + 1) := Nat.lt_succ_sqrt S
  have hz_pos : 1 ≤ z := by
    by_contra hz0; have hzeq : z = 0 := Nat.le_zero.mp (Nat.le_of_not_lt hz0)
    rw [hzeq] at hz_lt; linarith
  have hS1_le : S + 1 ≤ (z + 1) ^ 2 := by rw [sq]; exact hz_lt
  have hS4_le : (S + 1) ^ 2 ≤ (z + 1) ^ 4 := by
    have h1 := Nat.pow_le_pow_left hS1_le 2
    rwa [show ((z + 1) ^ 2) ^ 2 = (z + 1) ^ 4 by ring] at h1
  have hzh : z + 1 < h * z + 1 := by have : 2 * z ≤ h * z := Nat.mul_le_mul_right z hh; linarith
  have hsq_lt : (z + 1) ^ 2 < (h * z + 1) ^ 2 := by nlinarith
  have hpow4_lt : (z + 1) ^ 4 < (h * z + 1) ^ 4 := by
    have h1 : ((z + 1) ^ 2) ^ 2 < ((h * z + 1) ^ 2) ^ 2 := by nlinarith
    have h2 : ((z + 1) ^ 2) ^ 2 = (z + 1) ^ 4 := by ring
    have h3 : ((h * z + 1) ^ 2) ^ 2 = (h * z + 1) ^ 4 := by ring
    linarith
  exact ⟨hS4_le, lt_of_le_of_lt hS4_le hpow4_lt, lt_of_le_of_lt hS1_le hsq_lt⟩

private lemma headClear_openShell_omega_le_three {S h n : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hlo : S * S < n) (hhi : n < (S + 1) ^ 2) (hclear : h * Nat.sqrt S < n.minFac) :
    n.primeFactorsList.length ≤ 3 := by
  have hpow4 := (fourthPower_shell_bounds hS hh).2.1
  by_contra hge4
  have hlen4 : 4 ≤ n.primeFactorsList.length := Nat.lt_of_not_le hge4
  have hmem_ge : ∀ r ∈ n.primeFactorsList, h * Nat.sqrt S + 1 ≤ r := fun r hr => by
    have hmin := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hr).two_le
      (Nat.dvd_of_mem_primeFactorsList hr)
    linarith
  have hprod_lb := list_prod_ge_pow_of_forall_ge n.primeFactorsList hmem_ge
  rw [Nat.prod_primeFactorsList (lt_of_le_of_lt (Nat.zero_le _) hlo).ne'] at hprod_lb
  have hpow_le : (h * Nat.sqrt S + 1) ^ 4 ≤ (h * Nat.sqrt S + 1) ^ n.primeFactorsList.length :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hlen4
  exact lt_irrefl _ ((hpow_le.trans hprod_lb).trans_lt (hhi.trans hpow4))

private lemma minFac_mem_acceptedCofactorOffers {z K n : ℕ} (hn2 : 2 ≤ n) (hz : z < n.minFac)
    (hnp : ¬ Nat.Prime n) : n.minFac ∈ acceptedCofactorOffers z K n := by
  set p₀ := n.minFac
  have hp₀ : Nat.Prime p₀ := Nat.minFac_prime (by linarith)
  have hp₀_dvd : p₀ ∣ n := Nat.minFac_dvd n
  have hp₀_sq : p₀ * p₀ ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnp
  simp only [acceptedCofactorOffers, Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨⟨hz, Nat.le_sqrt.mpr hp₀_sq⟩, hp₀⟩, hp₀_dvd, fun d hd_mem hd_lt hd_dvd => ?_⟩
  have hd_n : d ∣ n := dvd_trans hd_dvd ⟨p₀, by rw [mul_comm, Nat.mul_div_cancel' hp₀_dvd]⟩
  have hmin := Nat.minFac_le_of_dvd (Finset.mem_Icc.mp hd_mem).1 hd_n
  linarith

-- ============================================================================
-- SECTION 2: FOURTH-POWER BOUND, CHIRAL TABLE & COFACTOR REARRANGEMENT
-- ============================================================================

/-- **Open-Shell Fourth-Power Inequalities, Chiral `(p % 4, u % 4)` Table, Square Immunity
    & Constructive Source-Only Cofactor Rearrangement (`G2.61.1`):**
    Discharges `G2.60`'s assumed `(T_K.filter (¬ Nat.Prime)).card ≤ Q_K` constructively. -/
theorem legendre_openShell_fourthPower_chiralTable_and_cofactorRearrangement :
    (∀ (S h n : ℕ), 2 ≤ S → 2 ≤ h →
      let z := Nat.sqrt S
      (S + 1) ^ 2 ≤ (z + 1) ^ 4 ∧
      (S + 1) ^ 2 < (h * z + 1) ^ 4 ∧
      S + 1 < (h * z + 1) ^ 2 ∧
      (S * S < n → n < (S + 1) ^ 2 → h * z < n.minFac → n.primeFactorsList.length ≤ 3)) ∧
    ((∀ p u : ℕ,
      (p % 4 = 1 → u % 4 = 1 → (p * u) % 4 = 1) ∧
      (p % 4 = 1 → u % 4 = 3 → (p * u) % 4 = 3) ∧
      (p % 4 = 3 → u % 4 = 1 → (p * u) % 4 = 3) ∧
      (p % 4 = 3 → u % 4 = 3 → (p * u) % 4 = 1)) ∧
     (∀ S k : ℕ, ¬ (S ^ 2 < k ^ 2 ∧ k ^ 2 < (S + 1) ^ 2))) ∧
    (∀ (z K n : ℕ), 2 ≤ n → z < n.minFac →
      (Nat.Prime n → (acceptedCofactorOffers z K n).card = 0) ∧
      (¬ Nat.Prime n →
        n.minFac ∈ acceptedCofactorOffers z K n ∧ 1 ≤ (acceptedCofactorOffers z K n).card) ∧
      (¬ Nat.Prime n → n.minFac ≤ K →
        acceptedCofactorOffers z K n = {n.minFac} ∧ (acceptedCofactorOffers z K n).card = 1)) ∧
    (∀ (T_K : Finset ℕ) (z K : ℕ),
      (∀ n ∈ T_K, 2 ≤ n ∧ z < n.minFac) →
      let Q_K := ∑ n ∈ T_K, (acceptedCofactorOffers z K n).card
      (T_K.filter (fun n => ¬ Nat.Prime n)).card ≤ Q_K ∧
      (T_K.card : ℤ) - (Q_K : ℤ) ≤ ((T_K.filter Nat.Prime).card : ℤ)) := by
  refine ⟨fun S h n hS hh => ?_, ⟨fun p u => ?_, fun S k => ?_⟩,
    fun z K n hn2 hz => ?_, fun T_K z K hT => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := fourthPower_shell_bounds hS hh
    exact ⟨h1, h2, h3, fun hlo hhi hclear => headClear_openShell_omega_le_three hS hh hlo hhi hclear⟩
  · exact ⟨fun hp hu => by rw [Nat.mul_mod, hp, hu], fun hp hu => by rw [Nat.mul_mod, hp, hu],
      fun hp hu => by rw [Nat.mul_mod, hp, hu], fun hp hu => by rw [Nat.mul_mod, hp, hu]⟩
  · rintro ⟨hlo, hhi⟩
    have hSk : S < k := by
      by_contra hle; have : k ≤ S := Nat.le_of_not_lt hle
      have : k ^ 2 ≤ S ^ 2 := by nlinarith
      linarith
    have : (S + 1) ^ 2 ≤ k ^ 2 := by nlinarith
    linarith
  · have hprime_empty : Nat.Prime n → acceptedCofactorOffers z K n = ∅ := fun hp => by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp_mem
      simp only [acceptedCofactorOffers, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
      rcases hp.eq_one_or_self_of_dvd p hp_mem.2.1 with rfl | rfl
      · exact hp_mem.1.2.ne_one rfl
      · have hsq : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p; have hle := hp_mem.1.1.2; nlinarith
    refine ⟨fun hp => by rw [hprime_empty hp, Finset.card_empty], fun hnp => ?_, fun hnp hleK => ?_⟩
    · exact ⟨minFac_mem_acceptedCofactorOffers hn2 hz hnp,
        Finset.card_pos.mpr ⟨n.minFac, minFac_mem_acceptedCofactorOffers hn2 hz hnp⟩⟩
    · have heq : acceptedCofactorOffers z K n = {n.minFac} := by
        ext p; simp only [Finset.mem_singleton]
        refine ⟨fun hp_mem => ?_, fun h => h ▸ minFac_mem_acceptedCofactorOffers hn2 hz hnp⟩
        simp only [acceptedCofactorOffers, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
        set p₀ := n.minFac; have hp₀ : Nat.Prime p₀ := Nat.minFac_prime (by linarith)
        have hle : p₀ ≤ p := Nat.minFac_le_of_dvd hp_mem.1.2.two_le hp_mem.2.1
        by_contra hne; have hlt : p₀ < p := lt_of_le_of_ne hle (Ne.symm hne)
        have hp₀_mul : p₀ ∣ p * (n / p) := (Nat.mul_div_cancel' hp_mem.2.1).symm ▸ Nat.minFac_dvd n
        have hp₀_div : p₀ ∣ n / p := by
          rcases hp₀.dvd_mul.mp hp₀_mul with hd | hd
          · rcases hp_mem.1.2.eq_one_or_self_of_dvd p₀ hd with h1 | heqp
            · exact absurd h1 hp₀.ne_one
            · exact absurd heqp hlt.ne
          · exact hd
        exact hp_mem.2.2 p₀ (Finset.mem_Icc.mpr ⟨hp₀.two_le, hleK⟩) hlt hp₀_div
      exact ⟨heq, by rw [heq, Finset.card_singleton]⟩
  · dsimp only
    have hcomp_card : (T_K.filter (fun n => ¬ Nat.Prime n)).card ≤
        ∑ n ∈ T_K, (acceptedCofactorOffers z K n).card := by
      calc (T_K.filter (fun n => ¬ Nat.Prime n)).card
          = ∑ _ ∈ T_K.filter (fun n => ¬ Nat.Prime n), 1 := by simp
        _ ≤ ∑ n ∈ T_K.filter (fun n => ¬ Nat.Prime n), (acceptedCofactorOffers z K n).card :=
            Finset.sum_le_sum fun n hn => by
              obtain ⟨hmemT, hnp⟩ := Finset.mem_filter.mp hn
              exact Finset.card_pos.mpr ⟨n.minFac, minFac_mem_acceptedCofactorOffers (hT n hmemT).1 (hT n hmemT).2 hnp⟩
        _ ≤ ∑ n ∈ T_K, (acceptedCofactorOffers z K n).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact ⟨hcomp_card, (legendre_depthK_sourceDebit_floorCollapse_and_subBucket_dispersion_gateG6.{0}).1
      T_K (∑ n ∈ T_K, (acceptedCofactorOffers z K n).card) hcomp_card⟩

-- ============================================================================
-- SECTION 3: CELL MISS IDENTITIES, TRIPRIME CLASSIFICATION & `B_K = M_K + 2 D_K`
-- ============================================================================

private lemma triprime_list_unpack {S h n a b c : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hlo : S * S < n) (hhi : n < (S + 1) ^ 2) (hclear : h * Nat.sqrt S < n.minFac)
    (hL : n.primeFactorsList = [a, b, c]) :
    Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧
    a ≤ S ∧ b ≤ S ∧ c ≤ S ∧ a * b * c = n ∧
    distinctSourceOffers (h * Nat.sqrt S) S n = n.primeFactorsList.toFinset := by
  have hn_ne0 : n ≠ 0 := by nlinarith
  have hsq2_gt : S + 1 < (h * Nat.sqrt S + 1) ^ 2 := (fourthPower_shell_bounds hS hh).2.2
  have ha_pr := Nat.prime_of_mem_primeFactorsList (hL ▸ List.mem_cons_self ..)
  have hb_pr := Nat.prime_of_mem_primeFactorsList (hL ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hc_pr := Nat.prime_of_mem_primeFactorsList
    (hL ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hprod : a * b * c = n := by
    have := Nat.prod_primeFactorsList hn_ne0; rw [hL] at this; simpa [mul_assoc] using this
  have hge : ∀ r ∈ [a, b, c], h * Nat.sqrt S + 1 ≤ r := fun r hr => by
    have hr' : r ∈ n.primeFactorsList := hL ▸ hr
    have hmin := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hr').two_le
      (Nat.dvd_of_mem_primeFactorsList hr'); linarith
  have hle_S : ∀ {x y w : ℕ}, n = x * (y * w) →
      h * Nat.sqrt S + 1 ≤ y → h * Nat.sqrt S + 1 ≤ w → x ≤ S := fun {x y w} hxyw hy hw => by
    have hmul_yw : (h * Nat.sqrt S + 1) ^ 2 ≤ y * w := by rw [sq]; exact Nat.mul_le_mul hy hw
    have hyw : S + 2 ≤ y * w := by linarith
    have hlt_sq : x * (S + 2) < (S + 1) ^ 2 :=
      lt_of_le_of_lt (by rw [hxyw]; exact Nat.mul_le_mul_left x hyw) hhi
    by_contra hgt
    have hmul_x : (S + 1) * (S + 2) ≤ x * (S + 2) := Nat.mul_le_mul_right (S + 2) (Nat.lt_of_not_le hgt)
    rw [sq] at hlt_sq; nlinarith
  have ha_ge := hge a (by simp); have hb_ge := hge b (by simp); have hc_ge := hge c (by simp)
  have ha_S : a ≤ S := hle_S (by rw [← hprod]; ring) hb_ge hc_ge
  have hb_S : b ≤ S := hle_S (by rw [← hprod]; ring) ha_ge hc_ge
  have hc_S : c ≤ S := hle_S (by rw [← hprod]; ring) ha_ge hb_ge
  have hset : distinctSourceOffers (h * Nat.sqrt S) S n = n.primeFactorsList.toFinset := by
    ext r; simp only [distinctSourceOffers, Finset.mem_filter, Finset.mem_Ioc, List.mem_toFinset]
    constructor
    · rintro ⟨⟨_, hrp⟩, hrd⟩; exact (Nat.mem_primeFactorsList hn_ne0).mpr ⟨hrp, hrd⟩
    · intro hr
      have hr_mem : r ∈ [a, b, c] := hL ▸ hr
      have hrp := Nat.prime_of_mem_primeFactorsList hr; have hrd := Nat.dvd_of_mem_primeFactorsList hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
      rcases hr_mem with rfl | rfl | rfl
      · exact ⟨⟨⟨by linarith, ha_S⟩, hrp⟩, hrd⟩
      · exact ⟨⟨⟨by linarith, hb_S⟩, hrp⟩, hrd⟩
      · exact ⟨⟨⟨by linarith, hc_S⟩, hrp⟩, hrd⟩
  exact ⟨ha_pr, hb_pr, hc_pr, ha_S, hb_S, hc_S, hprod, hset⟩

private lemma shell_headClear_species_classification {S h n : ℕ} (hS : 2 ≤ S) (hh : 2 ≤ h)
    (hlo : S * S < n) (hhi : n < (S + 1) ^ 2) (hclear : h * Nat.sqrt S < n.minFac) :
    let m := (distinctSourceOffers (h * Nat.sqrt S) S n).card
    (Nat.Prime n → m = 0) ∧
    (n.primeFactorsList.length = 2 →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p ≤ S ∧ S < q ∧ n = p * q) ∧ m = 1) ∧
    (n.primeFactorsList.length = 3 ∧ n.primeFactorsList.toFinset.card = 1 →
      (∃ p : ℕ, Nat.Prime p ∧ p ≤ S ∧ n = p ^ 3) ∧ m = 1) ∧
    (isMixedTriprime n →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p ≤ S ∧ q ≤ S ∧ n = p ^ 2 * q) ∧ m = 2) ∧
    (isDistinctTriprime n →
      (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ≤ S ∧ q ≤ S ∧ r ≤ S ∧ n = p * q * r) ∧ m = 3) ∧
    ((if 0 < m then m - 1 else 0) =
      (if isMixedTriprime n then 1 else 0) + 2 * (if isDistinctTriprime n then 1 else 0)) := by
  dsimp only; set z := Nat.sqrt S; set m := (distinctSourceOffers (h * z) S n).card
  have hn_ne0 : n ≠ 0 := by nlinarith
  have hS_lt_n : S < n := by nlinarith
  have hlen_le3 := headClear_openShell_omega_le_three hS hh hlo hhi hclear
  have h1 : Nat.Prime n → m = 0 := fun hp => by
    have hempty : distinctSourceOffers (h * z) S n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp_mem
      simp only [distinctSourceOffers, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
      rcases hp.eq_one_or_self_of_dvd p hp_mem.2 with rfl | rfl
      · exact hp_mem.1.2.ne_one rfl
      · exact (Nat.not_lt_of_ge hp_mem.1.1.2) hS_lt_n
    change (distinctSourceOffers (h * z) S n).card = 0; rw [hempty, Finset.card_empty]
  have h2 : n.primeFactorsList.length = 2 →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p ≤ S ∧ S < q ∧ n = p * q) ∧ m = 1 := by
    intro hlen2; obtain ⟨a, b, hL⟩ := list_len2_unpack hlen2
    have ha_pr := Nat.prime_of_mem_primeFactorsList (hL ▸ List.mem_cons_self ..)
    have hb_pr := Nat.prime_of_mem_primeFactorsList (hL ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hab_eq : a * b = n := by have := Nat.prod_primeFactorsList hn_ne0; rw [hL] at this; simpa using this
    have hab_ne : a ≠ b := by
      intro heq; subst heq
      have hS_lt_a : S < a := by
        by_contra hle
        have hmul : a * a ≤ S * S := Nat.mul_le_mul (Nat.le_of_not_lt hle) (Nat.le_of_not_lt hle)
        linarith
      have hmul : (S + 1) * (S + 1) ≤ a * a := Nat.mul_le_mul hS_lt_a hS_lt_a
      rw [sq] at hhi; linarith
    have hord : ∀ x y : ℕ, Nat.Prime x → Nat.Prime y → x < y → x * y = n →
        x ≤ S ∧ S < y := fun x y _ _ hlt hxy => by
      have hxS : x ≤ S := by
        by_contra hgt
        have hmul : (S + 1) * (S + 1) ≤ x * y := Nat.mul_le_mul (Nat.lt_of_not_le hgt) (lt_trans (Nat.lt_of_not_le hgt) hlt)
        rw [sq] at hhi; linarith
      have hyS : S < y := by
        by_contra hle
        have hmul : x * y ≤ S * S := Nat.mul_le_mul hxS (Nat.le_of_not_lt hle)
        linarith
      exact ⟨hxS, hyS⟩
    have hpair : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p ≤ S ∧ S < q ∧ n = p * q := by
      rcases lt_or_gt_of_ne hab_ne with hlt | hlt
      · obtain ⟨hpS, hqS⟩ := hord a b ha_pr hb_pr hlt hab_eq
        exact ⟨a, b, ha_pr, hb_pr, hlt, hpS, hqS, hab_eq.symm⟩
      · obtain ⟨hpS, hqS⟩ := hord b a hb_pr ha_pr hlt (by rw [mul_comm, hab_eq])
        exact ⟨b, a, hb_pr, ha_pr, hlt, hpS, hqS, by rw [← hab_eq, mul_comm]⟩
    rcases hpair with ⟨p, q, hp_pr, hq_pr, hpq, hpS, hSq, hnpq⟩
    have hp_dvd : p ∣ n := ⟨q, hnpq⟩
    have hp_hz : h * z < p := by have := Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd; linarith
    have hset : distinctSourceOffers (h * z) S n = {p} := by
      ext r; simp only [distinctSourceOffers, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hrS⟩, hr_pr⟩, hr_dvd⟩; rw [hnpq] at hr_dvd
        rcases hr_pr.dvd_mul.mp hr_dvd with hrp | hrq
        · exact (hp_pr.eq_one_or_self_of_dvd r hrp).resolve_left hr_pr.ne_one
        · have := (hq_pr.eq_one_or_self_of_dvd r hrq).resolve_left hr_pr.ne_one; linarith
      · rintro rfl; exact ⟨⟨⟨hp_hz, hpS⟩, hp_pr⟩, hp_dvd⟩
    exact ⟨⟨p, q, hp_pr, hq_pr, hpq, hpS, hSq, hnpq⟩,
      by change (distinctSourceOffers (h * z) S n).card = 1; rw [hset, Finset.card_singleton]⟩
  have h3_cube : n.primeFactorsList.length = 3 ∧ n.primeFactorsList.toFinset.card = 1 →
      (∃ p : ℕ, Nat.Prime p ∧ p ≤ S ∧ n = p ^ 3) ∧ m = 1 := by
    rintro ⟨hlen3, hcard1⟩; obtain ⟨a, b, c, hL⟩ := list_len3_unpack hlen3
    obtain ⟨ha_pr, _, _, ha_S, _, _, hprod, hset⟩ := triprime_list_unpack hS hh hlo hhi hclear hL
    have heq_mem : ∀ x ∈ [a, b, c], x = a := fun x hx => by
      by_contra hne
      have hsub : {a, x} ⊆ n.primeFactorsList.toFinset := fun y hy => by
        rw [List.mem_toFinset, hL]; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> [simp; simpa using hx]
      have h2le := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne]), Finset.card_singleton] at h2le; linarith
    have hab := (heq_mem b (by simp)).symm; have hac := (heq_mem c (by simp)).symm
    rw [← hab, ← hac] at hprod
    exact ⟨⟨a, ha_pr, ha_S, by rw [← hprod]; ring⟩,
      by change (distinctSourceOffers (h * z) S n).card = 1; rw [hset, hcard1]⟩
  have h3_mixed : isMixedTriprime n →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p ≤ S ∧ q ≤ S ∧ n = p ^ 2 * q) ∧ m = 2 := by
    rintro ⟨hlen3, hcard2⟩; obtain ⟨a, b, c, hL⟩ := list_len3_unpack hlen3
    obtain ⟨ha_pr, hb_pr, hc_pr, ha_S, hb_S, hc_S, hprod, hset⟩ :=
      triprime_list_unpack hS hh hlo hhi hclear hL
    have hwit : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p ≤ S ∧ q ≤ S ∧ n = p ^ 2 * q := by
      by_cases hab : a = b
      · have hac : a ≠ c := fun heq => by
          have hs : n.primeFactorsList.toFinset = {a} := by
            ext x; rw [List.mem_toFinset, hL]; simp [← hab, ← heq]
          rw [hs, Finset.card_singleton] at hcard2; linarith
        exact ⟨a, c, ha_pr, hc_pr, hac, ha_S, hc_S, by rw [← hprod, hab]; ring⟩
      · by_cases hac : a = c
        · exact ⟨a, b, ha_pr, hb_pr, hab, ha_S, hb_S, by rw [← hprod, hac]; ring⟩
        · have hbc : b = c := by
            by_contra hbc_ne
            have hs : n.primeFactorsList.toFinset = {a, b, c} := by ext x; rw [List.mem_toFinset, hL]; simp
            rw [hs, Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton] at hcard2; linarith
          exact ⟨b, a, hb_pr, ha_pr, Ne.symm hab, hb_S, ha_S, by rw [← hprod, hbc]; ring⟩
    exact ⟨hwit, by change (distinctSourceOffers (h * z) S n).card = 2; rw [hset, hcard2]⟩
  have h3_dist : isDistinctTriprime n →
      (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ≤ S ∧ q ≤ S ∧ r ≤ S ∧ n = p * q * r) ∧ m = 3 := by
    rintro ⟨hlen3, hcard3⟩; obtain ⟨a, b, c, hL⟩ := list_len3_unpack hlen3
    obtain ⟨ha_pr, hb_pr, hc_pr, ha_S, hb_S, hc_S, hprod, hset⟩ :=
      triprime_list_unpack hS hh hlo hhi hclear hL
    have hne_pair : ∀ x y : ℕ, (n.primeFactorsList.toFinset ⊆ {x, y}) → False := fun x y hsub => by
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two; linarith
    have hab : a ≠ b := fun heq => hne_pair a c fun x hx => by
      rw [List.mem_toFinset, hL] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp [heq]
    have hac : a ≠ c := fun heq => hne_pair a b fun x hx => by
      rw [List.mem_toFinset, hL] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp [heq]
    have hbc : b ≠ c := fun heq => hne_pair a b fun x hx => by
      rw [List.mem_toFinset, hL] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp [heq]
    exact ⟨⟨a, b, c, ha_pr, hb_pr, hc_pr, hab, hac, hbc, ha_S, hb_S, hc_S, hprod.symm⟩,
      by change (distinctSourceOffers (h * z) S n).card = 3; rw [hset, hcard3]⟩
  have hpt : (if 0 < m then m - 1 else 0) =
      (if isMixedTriprime n then 1 else 0) + 2 * (if isDistinctTriprime n then 1 else 0) := by
    rcases hL : n.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · have := Nat.prod_primeFactorsList hn_ne0; rw [hL, List.prod_nil] at this; nlinarith
    · have ha_eq : a = n := by have := Nat.prod_primeFactorsList hn_ne0; rw [hL, List.prod_singleton] at this; exact this
      have hm0 := h1 (ha_eq ▸ Nat.prime_of_mem_primeFactorsList (hL ▸ List.mem_cons_self ..))
      have hnm : ¬ isMixedTriprime n := fun hm => by unfold isMixedTriprime at hm; rw [hL] at hm; simp at hm
      have hnd : ¬ isDistinctTriprime n := fun hd => by unfold isDistinctTriprime at hd; rw [hL] at hd; simp at hd
      simp [hm0, hnm, hnd]
    · have hm1 := (h2 (by rw [hL]; rfl)).2
      have hnm : ¬ isMixedTriprime n := fun hm => by unfold isMixedTriprime at hm; rw [hL] at hm; simp at hm
      have hnd : ¬ isDistinctTriprime n := fun hd => by unfold isDistinctTriprime at hd; rw [hL] at hd; simp at hd
      simp [hm1, hnm, hnd]
    · have hlen3 : n.primeFactorsList.length = 3 := by rw [hL]; rfl
      by_cases hc1 : n.primeFactorsList.toFinset.card = 1
      · have hm1 := (h3_cube ⟨hlen3, hc1⟩).2
        have hnm : ¬ isMixedTriprime n := fun hm => by unfold isMixedTriprime at hm; exact absurd hm.2 (by rw [hc1]; norm_num)
        have hnd : ¬ isDistinctTriprime n := fun hd => by unfold isDistinctTriprime at hd; exact absurd hd.2 (by rw [hc1]; norm_num)
        simp [hm1, hnm, hnd]
      · by_cases hc2 : n.primeFactorsList.toFinset.card = 2
        · have hm : isMixedTriprime n := ⟨hlen3, hc2⟩
          have hnd : ¬ isDistinctTriprime n := fun hd => by unfold isDistinctTriprime at hd; exact absurd hd.2 (by rw [hc2]; norm_num)
          simp [(h3_mixed hm).2, hm, hnd]
        · have hc_le3 : n.primeFactorsList.toFinset.card ≤ 3 := by have := List.toFinset_card_le n.primeFactorsList; linarith
          have hc_pos : 1 ≤ n.primeFactorsList.toFinset.card :=
            Finset.card_pos.mpr ⟨a, List.mem_toFinset.mpr (hL ▸ List.mem_cons_self ..)⟩
          have hd : isDistinctTriprime n := ⟨hlen3, by
            rcases Nat.eq_or_lt_of_le hc_pos with h1 | hgt1
            · exact absurd h1.symm hc1
            · rcases Nat.eq_or_lt_of_le hgt1 with h2 | _
              · exact absurd h2.symm hc2
              · linarith⟩
          have hnm : ¬ isMixedTriprime n := fun hm => by unfold isMixedTriprime at hm; unfold isDistinctTriprime at hd; linarith
          simp [(h3_dist hd).2, hnm, hd]
    · have hlen4 : 4 ≤ n.primeFactorsList.length := by rw [hL]; simp
      linarith
  exact ⟨h1, h2, h3_cube, h3_mixed, h3_dist, hpt⟩

/-- **Batch 23 Exact Cell Miss, Excess-Histogram Sum, Triprime Classification &
    `B_K = M_K + 2 * D_K` (`G2.61.2`):** -/
theorem legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D :
    (∀ (C_K : Finset ℕ) (m : ℕ → ℕ),
      (∀ n ∈ C_K, Nat.Prime n ↔ m n = 0) →
      let T_K := C_K.card
      let P_K := (C_K.filter Nat.Prime).card
      let Q_K := ∑ n ∈ C_K, m n
      let B_K := ∑ n ∈ C_K.filter (fun n => 0 < m n), (m n - 1)
      (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - (B_K : ℤ) ∧
      (P_K : ℤ) - max (0 : ℤ) ((T_K : ℤ) - (Q_K : ℤ)) = min (P_K : ℤ) (B_K : ℤ)) ∧
    (∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T Q : β → ℕ) (E_vals : Finset ℕ),
      (∀ K ∈ Cells, (T K : ℤ) < (Q K : ℤ) → Int.toNat ((Q K : ℤ) - (T K : ℤ)) ∈ E_vals) →
      let H : ℕ → ℕ := fun e => (Cells.filter (fun K => (Q K : ℤ) - (T K : ℤ) = (e : ℤ))).card
      ∑ K ∈ Cells, max (0 : ℤ) ((T K : ℤ) - (Q K : ℤ)) =
        (∑ K ∈ Cells, (T K : ℤ)) - (∑ K ∈ Cells, (Q K : ℤ)) +
          ∑ e ∈ E_vals.filter (0 < ·), (e : ℤ) * (H e : ℤ)) ∧
    (∀ (S h n : ℕ), 2 ≤ S → 2 ≤ h → S * S < n → n < (S + 1) ^ 2 →
      h * Nat.sqrt S < n.minFac →
      let m := (distinctSourceOffers (h * Nat.sqrt S) S n).card
      (Nat.Prime n → m = 0) ∧
      (n.primeFactorsList.length = 2 →
        (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p ≤ S ∧ S < q ∧ n = p * q) ∧ m = 1) ∧
      (n.primeFactorsList.length = 3 ∧ n.primeFactorsList.toFinset.card = 1 →
        (∃ p : ℕ, Nat.Prime p ∧ p ≤ S ∧ n = p ^ 3) ∧ m = 1) ∧
      (isMixedTriprime n →
        (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p ≤ S ∧ q ≤ S ∧ n = p ^ 2 * q) ∧ m = 2) ∧
      (isDistinctTriprime n →
        (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
          p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ≤ S ∧ q ≤ S ∧ r ≤ S ∧ n = p * q * r) ∧ m = 3)) ∧
    (∀ (S h : ℕ) (C_K : Finset ℕ), 2 ≤ S → 2 ≤ h →
      (∀ n ∈ C_K, S * S < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      let B_K := ∑ n ∈ C_K.filter (fun n => 0 < m n), (m n - 1)
      let M_K := (C_K.filter isMixedTriprime).card
      let D_K := (C_K.filter isDistinctTriprime).card
      (∀ n ∈ C_K, Nat.Prime n ↔ m n = 0) ∧ B_K = M_K + 2 * D_K) := by
  refine ⟨fun C_K m hm => ?_, fun {β} _ Cells T Q E_vals hcov => ?_,
    fun S h n hS hh hlo hhi hclear => ?_, fun S h C_K hS hh hC => ?_⟩
  · dsimp only
    have hP_eq : (C_K.filter Nat.Prime).card = (C_K.filter (fun n => m n = 0)).card := by
      congr 1; ext n; simp only [Finset.mem_filter]; exact and_congr_right (hm n)
    have hsplit_T : (C_K.filter (fun n => m n = 0)).card + (C_K.filter (fun n => 0 < m n)).card = C_K.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := C_K) (p := fun n => m n = 0)
      have h2 : C_K.filter (fun n => ¬ (m n = 0)) = C_K.filter (fun n => 0 < m n) := by
        ext n; simp only [Finset.mem_filter, Nat.pos_iff_ne_zero]
      rwa [← h2]
    have hsplit_Q : ∑ n ∈ C_K, m n =
        (∑ n ∈ C_K.filter (fun n => 0 < m n), (m n - 1)) + (C_K.filter (fun n => 0 < m n)).card := by
      have h0 := (Finset.sum_filter_add_sum_filter_not C_K (fun n => 0 < m n) m).symm
      have hzero : ∑ n ∈ C_K.filter (fun n => ¬ (0 < m n)), m n = 0 :=
        Finset.sum_eq_zero fun n hn => Nat.le_zero.mp (Nat.le_of_not_lt (Finset.mem_filter.mp hn).2)
      have hpos : ∑ n ∈ C_K.filter (fun n => 0 < m n), m n =
          (∑ n ∈ C_K.filter (fun n => 0 < m n), (m n - 1)) + (C_K.filter (fun n => 0 < m n)).card := by
        have hcon : ∑ n ∈ C_K.filter (fun n => 0 < m n), m n =
            ∑ n ∈ C_K.filter (fun n => 0 < m n), ((m n - 1) + 1) :=
          Finset.sum_congr rfl fun n hn => (Nat.sub_add_cancel (Finset.mem_filter.mp hn).2).symm
        rw [hcon, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      linarith
    have heq_N : C_K.card + (∑ n ∈ C_K.filter (fun n => 0 < m n), (m n - 1)) =
        (C_K.filter Nat.Prime).card + (∑ n ∈ C_K, m n) := by linarith
    have hcast := congrArg (Nat.cast (R := ℤ)) heq_N
    rw [Nat.cast_add, Nat.cast_add] at hcast
    have heq_Z : (C_K.card : ℤ) - ((∑ n ∈ C_K, m n : ℕ) : ℤ) =
        ((C_K.filter Nat.Prime).card : ℤ) -
          ((∑ n ∈ C_K.filter (fun n => 0 < m n), (m n - 1) : ℕ) : ℤ) := by linarith
    refine ⟨heq_Z, ?_⟩
    rcases le_total ((∑ n ∈ C_K.filter (fun n => 0 < m n), (m n - 1) : ℕ) : ℤ)
        ((C_K.filter Nat.Prime).card : ℤ) with hle | hle
    · rw [heq_Z, max_eq_right (sub_nonneg.mpr hle), min_eq_right hle]; ring
    · rw [heq_Z, max_eq_left (sub_nonpos.mpr hle), min_eq_left hle, sub_zero]
  · dsimp only
    set PosExc := Cells.filter (fun K => (T K : ℤ) < (Q K : ℤ))
    set f : β → ℕ := fun K => Int.toNat ((Q K : ℤ) - (T K : ℤ))
    have hsum1 : ∑ K ∈ Cells, max (0 : ℤ) ((T K : ℤ) - (Q K : ℤ)) =
        ((∑ K ∈ Cells, (T K : ℤ)) - (∑ K ∈ Cells, (Q K : ℤ))) +
          ∑ K ∈ Cells, max (0 : ℤ) ((Q K : ℤ) - (T K : ℤ)) := by
      have hcon : ∑ K ∈ Cells, max (0 : ℤ) ((T K : ℤ) - (Q K : ℤ)) =
          ∑ K ∈ Cells, (((T K : ℤ) - (Q K : ℤ)) + max (0 : ℤ) ((Q K : ℤ) - (T K : ℤ))) :=
        Finset.sum_congr rfl fun K _ => by
          rcases le_total (T K : ℤ) (Q K : ℤ) with hle | hle
          · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]; ring
          · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle), add_zero]
      rw [hcon, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hpos_sum : ∑ K ∈ Cells, max (0 : ℤ) ((Q K : ℤ) - (T K : ℤ)) = ∑ K ∈ PosExc, ((Q K : ℤ) - (T K : ℤ)) := by
      have hsp := (Finset.sum_filter_add_sum_filter_not Cells
        (fun K => (T K : ℤ) < (Q K : ℤ)) (fun K => max (0 : ℤ) ((Q K : ℤ) - (T K : ℤ)))).symm
      have hzero : ∑ K ∈ Cells.filter (fun K => ¬ ((T K : ℤ) < (Q K : ℤ))),
          max (0 : ℤ) ((Q K : ℤ) - (T K : ℤ)) = 0 :=
        Finset.sum_eq_zero fun K hK => max_eq_left (sub_nonpos.mpr (le_of_not_gt (Finset.mem_filter.mp hK).2))
      have hpos : ∑ K ∈ PosExc, max (0 : ℤ) ((Q K : ℤ) - (T K : ℤ)) = ∑ K ∈ PosExc, ((Q K : ℤ) - (T K : ℤ)) :=
        Finset.sum_congr rfl fun K hK => max_eq_right (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hK).2))
      linarith
    have hmaps : ∀ K ∈ PosExc, f K ∈ E_vals.filter (0 < ·) := fun K hK => by
      obtain ⟨hKC, hTQ⟩ := Finset.mem_filter.mp hK
      have hcast : ((f K : ℕ) : ℤ) = (Q K : ℤ) - (T K : ℤ) := Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_lt hTQ))
      exact Finset.mem_filter.mpr ⟨hcov K hKC hTQ, by exact_mod_cast (by linarith : (0 : ℤ) < ((f K : ℕ) : ℤ))⟩
    have hfiber : ∑ K ∈ PosExc, ((Q K : ℤ) - (T K : ℤ)) =
        ∑ e ∈ E_vals.filter (0 < ·),
          (e : ℤ) * ((Cells.filter (fun K => (Q K : ℤ) - (T K : ℤ) = (e : ℤ))).card : ℤ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_pos : 0 < e := (Finset.mem_filter.mp he).2
      have hfil_eq : PosExc.filter (fun K => f K = e) =
          Cells.filter (fun K => (Q K : ℤ) - (T K : ℤ) = (e : ℤ)) := by
        ext K; simp only [PosExc, Finset.mem_filter, f]
        constructor
        · rintro ⟨⟨hKC, hTQ⟩, hfe⟩
          have hcast : ((Int.toNat ((Q K : ℤ) - (T K : ℤ)) : ℕ) : ℤ) = (Q K : ℤ) - (T K : ℤ) :=
            Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_lt hTQ))
          exact ⟨hKC, by rw [← hcast, hfe]⟩
        · rintro ⟨hKC, hQT⟩
          have heZ : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he_pos
          exact ⟨⟨hKC, by linarith⟩, by rw [hQT]; exact Int.ofNat.inj (Int.toNat_of_nonneg (Int.natCast_nonneg e))⟩
      rw [hfil_eq]
      have hconst : ∑ K ∈ Cells.filter (fun K => (Q K : ℤ) - (T K : ℤ) = (e : ℤ)), ((Q K : ℤ) - (T K : ℤ)) =
          ∑ _ ∈ Cells.filter (fun K => (Q K : ℤ) - (T K : ℤ) = (e : ℤ)), (e : ℤ) :=
        Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum1, hpos_sum, hfiber]
  · have hc := shell_headClear_species_classification hS hh hlo hhi hclear
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
  · dsimp only
    have hm_iff : ∀ n ∈ C_K, Nat.Prime n ↔ (distinctSourceOffers (h * Nat.sqrt S) S n).card = 0 := by
      intro n hn; obtain ⟨hlo, hhi, hclear⟩ := hC n hn
      constructor
      · exact (shell_headClear_species_classification hS hh hlo hhi hclear).1
      · intro hm0; by_contra hnp
        have hn2 : 2 ≤ n := by nlinarith
        set p₀ := n.minFac; have hp₀ : Nat.Prime p₀ := Nat.minFac_prime (by linarith)
        have hp₀_sq : p₀ * p₀ ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnp
        have hp₀_S : p₀ ≤ S := by
          by_contra hgt
          have hmul : (S + 1) * (S + 1) ≤ p₀ * p₀ := Nat.mul_le_mul (Nat.lt_of_not_le hgt) (Nat.lt_of_not_le hgt)
          rw [sq] at hhi; linarith
        have hpos : 0 < (distinctSourceOffers (h * Nat.sqrt S) S n).card :=
          Finset.card_pos.mpr ⟨p₀, by
            simp only [distinctSourceOffers, Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨⟨⟨hclear, hp₀_S⟩, hp₀⟩, Nat.minFac_dvd n⟩⟩
        linarith
    have hB_eq : ∑ n ∈ C_K.filter (fun n => 0 < (distinctSourceOffers (h * Nat.sqrt S) S n).card),
          ((distinctSourceOffers (h * Nat.sqrt S) S n).card - 1) =
        (C_K.filter isMixedTriprime).card + 2 * (C_K.filter isDistinctTriprime).card := by
      rw [Finset.sum_filter]
      have hcongr : ∑ n ∈ C_K, (if 0 < (distinctSourceOffers (h * Nat.sqrt S) S n).card
            then (distinctSourceOffers (h * Nat.sqrt S) S n).card - 1 else 0) =
          ∑ n ∈ C_K, ((if isMixedTriprime n then 1 else 0) + 2 * (if isDistinctTriprime n then 1 else 0)) :=
        Finset.sum_congr rfl fun n hn => by
          obtain ⟨hlo, hhi, hclear⟩ := hC n hn
          exact (shell_headClear_species_classification hS hh hlo hhi hclear).2.2.2.2.2
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_filter, Finset.card_filter]
    exact ⟨hm_iff, hB_eq⟩

-- ============================================================================
-- SECTION 4: PARITY FLOOR REFINEMENTS, `S = 10^{11}` CERT & `#128` GATE `G6`
-- ============================================================================

private lemma int_sub_two_mul_emod_two (a b : ℤ) : (a - 2 * b) % 2 = a % 2 := by
  rw [Int.sub_emod, Int.mul_emod]; have h2 : (2 : ℤ) % 2 = 0 := by norm_num
  rw [h2, zero_mul, Int.zero_emod, sub_zero, Int.emod_emod]

private lemma int_emod_two_add_two_emod_two (x : ℤ) : (x % 2 + 2) % 2 = x % 2 := by
  rw [Int.add_emod, Int.emod_emod]; have h2 : (2 : ℤ) % 2 = 0 := by norm_num
  rw [h2, add_zero, Int.emod_emod]

/-- **Batch 23 Parity Floor Refinements (Lane-Level Boost & Sharp Cellwise Receiver),
    Head-Clear Shell Transfer, `S = 10^{11}` `8z/30` Parity Certificate & `#128` Gate `G6`
    (`G2.61.3`):** -/
theorem legendre_batch23_parityFloor_s10e11Cert_and_gateG6_transfer :
    (∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      let oddExcessCells :=
        Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      let totalMixedMK := ∑ K ∈ Cells, M_K K
      max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) +
        ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤ ∑ K ∈ Cells, (P_K K : ℤ)) ∧
    (∀ (T_K Q_K P_K M_K D_K : ℕ),
      (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ)) →
      let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
      ((c_K % 2 + 2) % 2) = c_K % 2 ∧ max c_K ((c_K % 2 + 2) % 2) ≤ (P_K : ℤ)) ∧
    (∀ {β : Type} [DecidableEq β] (S h : ℕ) (Cells : Finset β) (C : β → Finset ℕ),
      2 ≤ S → 2 ≤ h →
      (∀ K ∈ Cells, ∀ n ∈ C K, S * S < n ∧ n < (S + 1) ^ 2 ∧ h * Nat.sqrt S < n.minFac) →
      let m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
      let T_K := fun K => (C K).card
      let Q_K := fun K => ∑ n ∈ C K, m n
      let P_K := fun K => ((C K).filter Nat.Prime).card
      let M_K := fun K => ((C K).filter isMixedTriprime).card
      let oddExcessCells :=
        Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      (max (0 : ℤ) ((oddExcessCells.card : ℤ) - (∑ K ∈ Cells, (M_K K : ℤ))) +
          ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤ ∑ K ∈ Cells, (P_K K : ℤ)) ∧
      (∀ K ∈ Cells,
        let c_K : ℤ := (T_K K : ℤ) - (Q_K K : ℤ) + (M_K K : ℤ)
        max c_K ((c_K % 2 + 2) % 2) ≤ (P_K K : ℤ)) ∧
      (1 ≤ max (0 : ℤ) ((oddExcessCells.card : ℤ) - (∑ K ∈ Cells, (M_K K : ℤ))) +
          ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) →
        ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p)) ∧
    (((13306371 : ℕ) - 129) + (13304834 - 129) = 26610947 ∧
      3917618913 + 26610947 = 3944229860 ∧ 3944229860 ≤ 3948160838 ∧ (129 : ℕ) + 129 = 258 ∧
      (999 : ℚ) / 1000 < (3944229860 : ℚ) / 3948160838 ∧
      (999004 : ℚ) / 1000000 < (3944229860 : ℚ) / 3948160838) ∧
    (∀ S₀ : ℕ, S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget) := by
  have hlane : ∀ {β : Type} [DecidableEq β] (Cells : Finset β) (T_K Q_K P_K M_K D_K : β → ℕ),
      (∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ))) →
      let oddExcessCells :=
        Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
      let totalMixedMK := ∑ K ∈ Cells, M_K K
      max (0 : ℤ) ((oddExcessCells.card : ℤ) - (totalMixedMK : ℤ)) +
        ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤ ∑ K ∈ Cells, (P_K K : ℤ) := by
    intro β _ Cells T_K Q_K P_K M_K D_K hrel; dsimp only
    set oddExcessCells :=
      Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧ ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)
    have hpt_ord : ∀ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤ (P_K K : ℤ) := fun K hK => by
      have hrelK := hrel K hK
      have hM0 : (0 : ℤ) ≤ M_K K := Int.natCast_nonneg _
      have hD0 : (0 : ℤ) ≤ D_K K := Int.natCast_nonneg _
      have hP0 : (0 : ℤ) ≤ P_K K := Int.natCast_nonneg _
      exact max_le hP0 (by linarith)
    have hpt_boost : ∀ K ∈ Cells,
        max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) + (if K ∈ oddExcessCells then (1 : ℤ) else 0) ≤
          (P_K K : ℤ) + (M_K K : ℤ) := by
      intro K hK; by_cases hodd : K ∈ oddExcessCells
      · simp only [hodd, ↓reduceIte]
        have hmem := (Finset.mem_filter.mp hodd).2
        have hmax0 : max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) = 0 := max_eq_left (by linarith)
        rw [hmax0, zero_add]; by_contra hlt
        have hPM0 : P_K K + M_K K = 0 := Nat.lt_one_iff.mp (by exact_mod_cast lt_of_not_ge hlt)
        have hPK0 : (P_K K : ℤ) = 0 := by exact_mod_cast Nat.eq_zero_of_add_eq_zero_right hPM0
        have hMK0 : (M_K K : ℤ) = 0 := by exact_mod_cast Nat.eq_zero_of_add_eq_zero_left hPM0
        have hQT : (Q_K K : ℤ) - (T_K K : ℤ) = 2 * (D_K K : ℤ) := by have := hrel K hK; linarith
        have heven : ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 0 := by rw [hQT, Int.mul_emod]; norm_num
        linarith
      · simp only [hodd, ↓reduceIte, add_zero]
        have := hpt_ord K hK; have hM0 : (0 : ℤ) ≤ M_K K := Int.natCast_nonneg _; linarith
    have hsum_boost : (∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ))) + (oddExcessCells.card : ℤ) ≤
        (∑ K ∈ Cells, (P_K K : ℤ)) + (∑ K ∈ Cells, (M_K K : ℤ)) := by
      have h1 := Finset.sum_le_sum hpt_boost
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at h1
      have heq : Cells.filter (fun K => K ∈ oddExcessCells) = oddExcessCells := by
        ext K; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.filter_subset _ _) h, h⟩⟩
      rwa [heq, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [Nat.cast_sum]
    rcases le_total (0 : ℤ) ((oddExcessCells.card : ℤ) - ∑ K ∈ Cells, (M_K K : ℤ)) with hnn | hnp
    · rw [max_eq_right hnn]; linarith
    · rw [max_eq_left hnp, zero_add]; exact Finset.sum_le_sum hpt_ord
  have hcell : ∀ (T_K Q_K P_K M_K D_K : ℕ),
      (T_K : ℤ) - (Q_K : ℤ) = (P_K : ℤ) - ((M_K : ℤ) + 2 * (D_K : ℤ)) →
      let c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
      ((c_K % 2 + 2) % 2) = c_K % 2 ∧ max c_K ((c_K % 2 + 2) % 2) ≤ (P_K : ℤ) := by
    intro T_K Q_K P_K M_K D_K hrel; dsimp only
    set c_K : ℤ := (T_K : ℤ) - (Q_K : ℤ) + (M_K : ℤ)
    have hc_eq : c_K = (P_K : ℤ) - 2 * (D_K : ℤ) := by dsimp only [c_K]; linarith
    have hmod_add := int_emod_two_add_two_emod_two c_K
    have hmod_P : c_K % 2 = (P_K : ℤ) % 2 := by rw [hc_eq]; exact int_sub_two_mul_emod_two (P_K : ℤ) (D_K : ℤ)
    have hmod_le_P : c_K % 2 ≤ (P_K : ℤ) := by
      rw [hmod_P]; rcases Nat.eq_zero_or_pos P_K with h0 | hpos
      · rw [h0]; norm_num
      · have hlt : (P_K : ℤ) % 2 < 2 := Int.emod_lt_of_pos (P_K : ℤ) (by norm_num)
        have hposZ : (1 : ℤ) ≤ (P_K : ℤ) := by exact_mod_cast hpos
        linarith
    have hD0 : (0 : ℤ) ≤ D_K := Int.natCast_nonneg _
    refine ⟨hmod_add, max_le (by linarith) ?_⟩; rw [hmod_add]; exact hmod_le_P
  refine ⟨hlane, hcell, fun {β} _ S h Cells C hS hh hCells => ?_, ?_,
    fun S₀ hS₀ => legendre_conjecture_of_threeBandMargin hS₀⟩
  · dsimp only
    set m := fun n => (distinctSourceOffers (h * Nat.sqrt S) S n).card
    set T_K := fun K => (C K).card; set Q_K := fun K => ∑ n ∈ C K, m n
    set P_K := fun K => ((C K).filter Nat.Prime).card; set M_K := fun K => ((C K).filter isMixedTriprime).card
    set D_K := fun K => ((C K).filter isDistinctTriprime).card
    have hrel : ∀ K ∈ Cells, (T_K K : ℤ) - (Q_K K : ℤ) = (P_K K : ℤ) - ((M_K K : ℤ) + 2 * (D_K K : ℤ)) := fun K hK => by
      have h2 := legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.2.2.2 S h (C K) hS hh (hCells K hK)
      have hZ := (legendre_batch23_cellMiss_triprimeClassification_and_B_eq_M_add_2D.1 (C K) m h2.1).1
      rw [h2.2] at hZ; dsimp only [T_K, Q_K, P_K, M_K, D_K]; push_cast at hZ ⊢; exact hZ
    have hboost_cast : max (0 : ℤ) (((Cells.filter (fun K => (T_K K : ℤ) < (Q_K K : ℤ) ∧
            ((Q_K K : ℤ) - (T_K K : ℤ)) % 2 = 1)).card : ℤ) - (∑ K ∈ Cells, (M_K K : ℤ))) +
          ∑ K ∈ Cells, max (0 : ℤ) ((T_K K : ℤ) - (Q_K K : ℤ)) ≤ ∑ K ∈ Cells, (P_K K : ℤ) := by
      simpa [Nat.cast_sum] using hlane Cells T_K Q_K P_K M_K D_K hrel
    refine ⟨hboost_cast, fun K hK => (hcell (T_K K) (Q_K K) (P_K K) (M_K K) (D_K K) (hrel K hK)).2, fun hpos => ?_⟩
    have hsum_pos : (1 : ℤ) ≤ ∑ K ∈ Cells, (P_K K : ℤ) := le_trans hpos hboost_cast
    have hex_K : ∃ K ∈ Cells, 1 ≤ P_K K := by
      by_contra hnone
      have hsum0 : ∑ K ∈ Cells, (P_K K : ℤ) = 0 := Finset.sum_eq_zero fun K hK => by
        have hPK0 : P_K K = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le fun h1 => hnone ⟨K, hK, h1⟩)
        rw [hPK0, Nat.cast_zero]
      linarith
    obtain ⟨K, hK, hPK⟩ := hex_K; obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hPK
    obtain ⟨hp_C, hp_pr⟩ := Finset.mem_filter.mp hp_mem
    exact ⟨p, (hCells K hK p hp_C).1, by simpa [sq] using (hCells K hK p hp_C).2.1, hp_pr⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch23LegendreConstructiveCofactorAndParityFloor
