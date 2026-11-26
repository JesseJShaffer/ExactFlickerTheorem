module

public import Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
public import Operations.MUR.MURVariableWindowRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12CubeRoughAllStrike

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37

@[expose] public section

instance instDecidableIsCarrierPrime (n : ℕ) : Decidable (IsCarrierPrime n) :=
  Nat.decidablePrime n

/-!
# Resonant-Merged All-Strike, `#094 R011` Receiver & Post-Cube-Root `V_z` Conservation

Discrete pure-`ℕ`/`ℤ` All-Strike engine implementing Rule 5 (square-root prime tail filter
`z < p ≤ √(E - 3)` placed atop the cube-root survivor set `V_z` where `E - 3 < (z + 1)^3`),
proving exact zero intra-arm overlap (`R_L_intra = R_U_intra = 0`) and exact conservation:
  `|G(V_z)| + ∑_{p ∈ tailPrimes} |H_p^pair(V_z)| = |V_z| + |N_CC(V_z)|`.
-/

-- ============================================================================
-- Section 1: Resonant-Merged All-Strike Conservation & `#094 R011` Receiver
-- ============================================================================

/-- Resonant-merged square-onset strike predicate on lower address `a` at target `E`. -/
abbrev resonantMergedHit (E p a : ℕ) : Prop :=
  (p ∣ E ∧ p * p ≤ E - a ∧ p ∣ (E - a)) ∨
  (¬ (p ∣ E) ∧ ((p * p ≤ a ∧ p ∣ a) ∨ (p * p ≤ E - a ∧ p ∣ (E - a))))

/-- Hit set `H_p^pair(C)` of a prime `p` on odd carrier `C`. -/
def mergedHitSet (E : ℕ) (C : Finset ℕ) (p : ℕ) : Finset ℕ :=
  C.filter (fun a => resonantMergedHit E p a)

/-- Merged active prime multiplicity `m_pair(a)` at address `a`. -/
def mergedHitMult (E : ℕ) (activePrimes : Finset ℕ) (a : ℕ) : ℕ :=
  (activePrimes.filter (fun p => resonantMergedHit E p a)).card

/-- Rowwise exact equivalence: an odd address `a ∈ [3, E / 2]` wins iff `m_pair(a) = 0`. -/
theorem mergedHitMult_eq_zero_iff_goldbach_row {E a : ℕ}
    (activePrimes : Finset ℕ)
    (_hE6 : 6 ≤ E) (hEven : 2 ∣ E)
    (ha3 : 3 ≤ a) (haM : a ≤ E / 2) (haOdd : a % 2 = 1)
    (hP_prime : ∀ p ∈ activePrimes, Nat.Prime p ∧ 3 ≤ p)
    (hP_cover : ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p * p ≤ E - 3 → p ∈ activePrimes) :
    mergedHitMult E activePrimes a = 0 ↔ (IsCarrierPrime a ∧ IsCarrierPrime (E - a)) := by
  have haE : a ≤ E := Nat.le_trans haM (Nat.div_le_self E 2)
  have h2aE : 2 * a ≤ E := Nat.le_trans (Nat.mul_le_mul_left 2 haM) (Nat.mul_div_le E 2)
  have ha_le_u : a ≤ E - a := Nat.le_sub_of_add_le (by rw [← Nat.two_mul]; exact h2aE)
  have hu3 : 3 ≤ E - a := Nat.le_trans ha3 ha_le_u
  have hu_le : E - a ≤ E - 3 := Nat.sub_le_sub_left ha3 E
  have ha_le : a ≤ E - 3 := Nat.le_trans ha_le_u hu_le
  have huOdd : (E - a) % 2 = 1 := odd_sub_of_even_odd hEven haOdd haE
  constructor
  · intro hzero
    have hnone : ∀ p ∈ activePrimes, ¬ resonantMergedHit E p a := by
      intro p hp hhit
      have hpos : 0 < mergedHitMult E activePrimes a :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hhit⟩⟩
      rw [hzero] at hpos; exact Nat.not_lt_zero 0 hpos
    have hp_a : Nat.Prime a := by
      by_contra hna
      let q := a.minFac
      have hq_p : Nat.Prime q := Nat.minFac_prime (by linarith)
      have hq_d : q ∣ a := Nat.minFac_dvd a
      have hq_sq : q * q ≤ a := by
        simpa [pow_two] using Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (Nat.succ_pos 2) ha3) hna
      have hq3 : 3 ≤ q := by
        cases Nat.eq_or_lt_of_le hq_p.two_le with
        | inl heq =>
          rw [← heq] at hq_d
          have hm := Nat.mod_eq_zero_of_dvd hq_d; rw [haOdd] at hm; cases hm
        | inr hlt => exact hlt
      have hq_mem : q ∈ activePrimes := hP_cover q hq_p hq3 (Nat.le_trans hq_sq ha_le)
      by_cases hqE : q ∣ E
      · exact hnone q hq_mem (Or.inl ⟨hqE, Nat.le_trans hq_sq ha_le_u, dvd_sub_of_le haE hqE hq_d⟩)
      · exact hnone q hq_mem (Or.inr ⟨hqE, Or.inl ⟨hq_sq, hq_d⟩⟩)
    have hp_u : Nat.Prime (E - a) := by
      by_contra hnu
      let q := (E - a).minFac
      have hq_p : Nat.Prime q := Nat.minFac_prime (by linarith)
      have hq_d : q ∣ E - a := Nat.minFac_dvd (E - a)
      have hq_sq : q * q ≤ E - a := by
        simpa [pow_two] using Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hu3) hnu
      have hq3 : 3 ≤ q := by
        cases Nat.eq_or_lt_of_le hq_p.two_le with
        | inl heq =>
          rw [← heq] at hq_d
          have hm := Nat.mod_eq_zero_of_dvd hq_d; rw [huOdd] at hm; cases hm
        | inr hlt => exact hlt
      have hq_mem : q ∈ activePrimes := hP_cover q hq_p hq3 (Nat.le_trans hq_sq hu_le)
      by_cases hqE : q ∣ E
      · exact hnone q hq_mem (Or.inl ⟨hqE, hq_sq, hq_d⟩)
      · exact hnone q hq_mem (Or.inr ⟨hqE, Or.inr ⟨hq_sq, hq_d⟩⟩)
    exact ⟨hp_a, hp_u⟩
  · intro ⟨hpa, hpu⟩
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp hhit
    have hpp : Nat.Prime p := (hP_prime p hp).1
    rcases hhit with ⟨_, hsq, hdvd⟩ | ⟨_, (⟨hsq, hdvd⟩ | ⟨hsq, hdvd⟩)⟩
    · exact prime_no_proper_sq_dvd hpu hpp hsq hdvd
    · exact prime_no_proper_sq_dvd hpa hpp hsq hdvd
    · exact prime_no_proper_sq_dvd hpu hpp hsq hdvd

/-- Exact Resonant-Merged All-Strike Conservation Law on any odd carrier `C ⊆ [3, E / 2]`. -/
theorem resonant_merged_allStrike_conservation {E : ℕ}
    (C activePrimes : Finset ℕ)
    (hE6 : 6 ≤ E) (hEven : 2 ∣ E)
    (hC : ∀ a ∈ C, 3 ≤ a ∧ a ≤ E / 2 ∧ a % 2 = 1)
    (hP_prime : ∀ p ∈ activePrimes, Nat.Prime p ∧ 3 ≤ p)
    (hP_cover : ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p * p ≤ E - 3 → p ∈ activePrimes) :
    let winners := C.filter (fun a => mergedHitMult E activePrimes a = 0)
    winners.card + (∑ p ∈ activePrimes, (mergedHitSet E C p).card) =
      C.card + (∑ a ∈ C, (mergedHitMult E activePrimes a - 1)) ∧
    (∀ a ∈ winners, IsCarrierPrime a ∧ IsCarrierPrime (E - a)) := by
  have hrow : ∀ a ∈ C,
      (if mergedHitMult E activePrimes a = 0 then 1 else 0) +
      mergedHitMult E activePrimes a =
      1 + (mergedHitMult E activePrimes a - 1) := by
    intro a _
    match hm : mergedHitMult E activePrimes a with
    | 0 => rfl
    | k + 1 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.zero_add, Nat.add_sub_cancel]
      exact Nat.add_comm k 1
  have hsum_row :
      (∑ a ∈ C, (if mergedHitMult E activePrimes a = 0 then 1 else 0)) +
      (∑ a ∈ C, mergedHitMult E activePrimes a) =
      (∑ _a ∈ C, (1 : ℕ)) + (∑ a ∈ C, (mergedHitMult E activePrimes a - 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hrow
  have hwin_eq : (C.filter (fun a => mergedHitMult E activePrimes a = 0)).card =
      ∑ a ∈ C, (if mergedHitMult E activePrimes a = 0 then 1 else 0) := Finset.card_filter _ C
  have hcard_eq : C.card = ∑ _a ∈ C, (1 : ℕ) := by
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]
  have hswap : (∑ a ∈ C, mergedHitMult E activePrimes a) =
      ∑ p ∈ activePrimes, (mergedHitSet E C p).card := by
    calc
      ∑ a ∈ C, mergedHitMult E activePrimes a
          = ∑ a ∈ C, ∑ p ∈ activePrimes, (if resonantMergedHit E p a then 1 else 0) :=
              Finset.sum_congr rfl (fun a _ => Finset.card_filter _ activePrimes)
      _ = ∑ p ∈ activePrimes, ∑ a ∈ C, (if resonantMergedHit E p a then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ activePrimes, (mergedHitSet E C p).card :=
            Finset.sum_congr rfl (fun p _ => (Finset.card_filter _ C).symm)
  refine ⟨by rw [hwin_eq, hcard_eq, ← hswap]; exact hsum_row, ?_⟩
  intro a ha
  have hmem := Finset.mem_filter.mp ha
  rcases hC a hmem.1 with ⟨ha3, haM, haOdd⟩
  exact (mergedHitMult_eq_zero_iff_goldbach_row activePrimes hE6 hEven ha3 haM haOdd hP_prime hP_cover).mp hmem.2

/-- Unfolding-free Resonant-Merged All-Strike + `#094 R011` Disjoint-Matching Certificate. -/
structure PhaseInvertedAllStrikeCert (E : ℕ) where
  carrier : Finset ℕ
  activePrimes : Finset ℕ
  matchedPairs : Finset (ℕ × ℕ)
  hE6 : 6 ≤ E
  hEven : 2 ∣ E
  h_odd_carrier : ∀ a ∈ carrier, 3 ≤ a ∧ a ≤ E / 2 ∧ a % 2 = 1
  h_primes_valid : ∀ p ∈ activePrimes, Nat.Prime p ∧ 3 ≤ p
  h_primes_cover : ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p * p ≤ E - 3 → p ∈ activePrimes
  h_disjoint_match :
    Operations.MUR.MURVariableWindowRules.IsDisjointLabelMatching activePrimes matchedPairs
  mergedHitBound : ℕ → ℕ
  matchedCreditFloor : ℕ × ℕ → ℕ
  h_hit_sound : ∀ p ∈ activePrimes, (mergedHitSet E carrier p).card ≤ mergedHitBound p
  h_credit_sound : ∀ pq ∈ matchedPairs,
    matchedCreditFloor pq ≤ ((mergedHitSet E carrier pq.1) ∩ (mergedHitSet E carrier pq.2)).card
  h_strict_margin :
    (∑ p ∈ activePrimes, mergedHitBound p) <
      carrier.card + (∑ pq ∈ matchedPairs, matchedCreditFloor pq)

theorem goldbach_of_phaseInvertedAllStrikeCert {E : ℕ} (cert : PhaseInvertedAllStrikeCert E) :
    HasGoldbachPair E := by
  let A := fun p : ℕ => mergedHitSet E cert.carrier p
  have hK_pos : 1 ≤ cert.activePrimes.card + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hK_cap : ∀ x ∈ cert.carrier,
      (cert.activePrimes.filter (fun p => x ∈ A p)).card ≤ cert.activePrimes.card + 1 :=
    fun _ _ => Nat.le_trans (Finset.card_filter_le _ _) (Nat.le_succ _)
  have hR011 :=
    (Operations.MUR.MURVariableWindowRules.matched_overlap_certificate_and_second_moment_floor
      cert.carrier cert.activePrimes A cert.matchedPairs cert.h_disjoint_match hK_pos hK_cap).2.2.2.1
  have hHitSum : (∑ p ∈ cert.activePrimes, (cert.carrier ∩ A p).card) ≤
      ∑ p ∈ cert.activePrimes, cert.mergedHitBound p := by
    refine Finset.sum_le_sum fun p hp => ?_
    dsimp only [A, mergedHitSet]
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact cert.h_hit_sound p hp
  have hCredSum : (∑ pq ∈ cert.matchedPairs, cert.matchedCreditFloor pq) ≤
      ∑ pq ∈ cert.matchedPairs, (cert.carrier ∩ A pq.1 ∩ A pq.2).card := by
    refine Finset.sum_le_sum fun pq hpq => ?_
    dsimp only [A, mergedHitSet]
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact cert.h_credit_sound pq hpq
  have hpos_int :
      1 ≤ Operations.MUR.MURVariableWindowRules.matchedWindowCertificateInt
        cert.carrier cert.activePrimes A cert.matchedPairs := by
    unfold Operations.MUR.MURVariableWindowRules.matchedWindowCertificateInt
    have hnat_lt :
        (∑ p ∈ cert.activePrimes, (cert.carrier ∩ A p).card) <
          cert.carrier.card + (∑ pq ∈ cert.matchedPairs, (cert.carrier ∩ A pq.1 ∩ A pq.2).card) :=
      Nat.lt_of_le_of_lt hHitSum (Nat.lt_of_lt_of_le cert.h_strict_margin (Nat.add_le_add_left hCredSum _))
    have hcast :
        (((∑ p ∈ cert.activePrimes, (cert.carrier ∩ A p).card) + 1 : ℕ) : ℤ) ≤
          (((cert.carrier.card + (∑ pq ∈ cert.matchedPairs, (cert.carrier ∩ A pq.1 ∩ A pq.2).card)) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hnat_lt
    push_cast at hcast
    linarith
  rcases hR011 hpos_int with ⟨a, ha⟩
  have hmem := Finset.mem_filter.mp ha
  have haC : a ∈ cert.carrier := hmem.1
  rcases cert.h_odd_carrier a haC with ⟨ha3, haM, haOdd⟩
  have hmult0 : mergedHitMult E cert.activePrimes a = 0 := by
    have heq_f : cert.activePrimes.filter (fun p => a ∈ A p) =
        cert.activePrimes.filter (fun p => resonantMergedHit E p a) :=
      Finset.filter_congr fun p _ => by simp only [A, mergedHitSet, Finset.mem_filter, haC, true_and]
    unfold mergedHitMult
    rw [← heq_f]; exact hmem.2
  have hpairs := (mergedHitMult_eq_zero_iff_goldbach_row cert.activePrimes
    cert.hE6 cert.hEven ha3 haM haOdd cert.h_primes_valid cert.h_primes_cover).mp hmult0
  exact ⟨a, two_le_of_three_le ha3, haM, hpairs.1, hpairs.2⟩

-- ============================================================================
-- Section 2: Post-Cube-Root `V_z` Exact Conservation & Square-Root Tail Filter
-- ============================================================================

/-- Proper `z`-roughness predicate: `n` has no proper prime divisor `≤ z` (prime seeds preserved). -/
def IsProperZRough (z n : ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → q ≤ z → q < n → ¬ (q ∣ n)

/-- On any proper `z`-rough integer `n < (z + 1)^3`, at most ONE prime `p` satisfies `p^2 ≤ n ∧ p ∣ n`
    (proving `R_L_intra = R_U_intra = 0` unconditionally on `V_z`). -/
theorem subcubic_proper_zRough_unique_sq_divisor {z n p₁ p₂ : ℕ}
    (hrough : IsProperZRough z n) (hcube : n < (z + 1) ^ 3)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hsq₁ : p₁ * p₁ ≤ n) (hsq₂ : p₂ * p₂ ≤ n)
    (hdvd₁ : p₁ ∣ n) (hdvd₂ : p₂ ∣ n) :
    p₁ = p₂ := by
  have haux : ∀ {q₁ q₂ : ℕ}, Nat.Prime q₁ → Nat.Prime q₂ → q₁ < q₂ →
      q₁ * q₁ ≤ n → q₂ * q₂ ≤ n → q₁ ∣ n → q₂ ∣ n → False := by
    intro q₁ q₂ hq₁ hq₂ hlt hsq1 hsq2 hd1 hd2
    have hq1_lt_n : q₁ < n := Nat.lt_of_lt_of_le (by
      calc q₁ = q₁ * 1 := (Nat.mul_one q₁).symm
        _ < q₁ * q₁ := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hq₁.two_le) hq₁.pos) hsq1
    have hq1_gt_z : z + 1 ≤ q₁ := by
      cases Nat.lt_or_ge z q₁ with
      | inl h => exact h
      | inr h => exact False.elim (hrough q₁ hq₁ h hq1_lt_n hd1)
    have hq2_gt_z : z + 1 ≤ q₂ := Nat.le_trans hq1_gt_z (Nat.le_of_lt hlt)
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr (Nat.ne_of_lt hlt)
    rcases hcop.mul_dvd_of_dvd_of_dvd hd1 hd2 with ⟨c, hc⟩
    have hc_ne0 : c ≠ 0 := by
      intro hc0; rw [hc0, Nat.mul_zero] at hc
      have hpos : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos hq₁.pos hq₁.pos) hsq1
      rw [hc] at hpos; exact Nat.lt_irrefl 0 hpos
    have hc_ne1 : c ≠ 1 := by
      intro hc1; rw [hc1, Nat.mul_one] at hc
      have hlt_sq : q₁ * q₂ < q₂ * q₂ := Nat.mul_lt_mul_of_pos_right hlt hq₂.pos
      rw [← hc] at hlt_sq; exact Nat.not_lt_of_ge hsq2 hlt_sq
    have hr_prime : Nat.Prime c.minFac := Nat.minFac_prime hc_ne1
    have hr_dvd_n : c.minFac ∣ n := by rw [hc]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd c) (q₁ * q₂)
    have hr_le_c : c.minFac ≤ c := Nat.minFac_le (Nat.pos_of_ne_zero hc_ne0)
    have hq12_ge4 : 2 ≤ q₁ * q₂ := Nat.le_trans hq₁.two_le (Nat.le_mul_of_pos_right q₁ hq₂.pos)
    have hr_lt_n : c.minFac < n := by
      rw [hc]
      calc c.minFac ≤ c := hr_le_c
        _ = 1 * c := (Nat.one_mul c).symm
        _ < (q₁ * q₂) * c := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hq12_ge4) (Nat.pos_of_ne_zero hc_ne0)
    have hr_gt_z : z + 1 ≤ c.minFac := by
      cases Nat.lt_or_ge z c.minFac with
      | inl h => exact h
      | inr h => exact False.elim (hrough c.minFac hr_prime h hr_lt_n hr_dvd_n)
    have hcube_le : (z + 1) ^ 3 ≤ n := by
      have h3 : (z + 1) ^ 3 = (z + 1) * (z + 1) * (z + 1) := by rw [pow_succ, pow_two]
      rw [h3, hc]
      exact Nat.mul_le_mul (Nat.mul_le_mul hq1_gt_z hq2_gt_z) (Nat.le_trans hr_gt_z hr_le_c)
    exact Nat.not_lt_of_ge hcube_le hcube
  cases Nat.lt_trichotomy p₁ p₂ with
  | inl hlt => exact False.elim (haux hp₁ hp₂ hlt hsq₁ hsq₂ hdvd₁ hdvd₂)
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt => exact False.elim (haux hp₂ hp₁ hgt hsq₂ hsq₁ hdvd₂ hdvd₁)

/-- Exact post-cube-root `V_z` All-Strike Conservation Theorem (`R_L_intra = R_U_intra = 0`):
    Placing the square-root filter (`z < p ≤ √(E - 3)`) onto the cube-root survivor set `V_z`
    eliminates all intra-arm overlaps identically, yielding
    `|G(V_z)| + ∑ p ∈ tailPrimes, |H_p^pair(V_z)| = |V_z| + |N_CC(V_z)|`. -/
theorem cubeRoughVz_exact_allStrike_conservation {E z : ℕ}
    (V_z tailPrimes : Finset ℕ)
    (h_subcubic : E - 3 < (z + 1) ^ 3)
    (h_Vz_bounds : ∀ a ∈ V_z, 3 ≤ a ∧ a ≤ E / 2 ∧ a % 2 = 1 ∧ Nat.Coprime a E)
    (h_Vz_rough : ∀ a ∈ V_z, IsProperZRough z a ∧ IsProperZRough z (E - a))
    (h_tail_valid : ∀ p ∈ tailPrimes, Nat.Prime p ∧ z < p ∧ ¬ (p ∣ E))
    (h_tail_cover : ∀ p : ℕ, Nat.Prime p → z < p → ¬ (p ∣ E) → p * p ≤ E - 3 → p ∈ tailPrimes) :
    let winners := V_z.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a))
    let nccSet := V_z.filter (fun a => ¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a))
    winners.card + (∑ p ∈ tailPrimes, (mergedHitSet E V_z p).card) = V_z.card + nccSet.card ∧
    (∀ a ∈ V_z, mergedHitMult E tailPrimes a = 0 ↔ (IsCarrierPrime a ∧ IsCarrierPrime (E - a))) := by
  dsimp only
  let winners := V_z.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a))
  let nccSet := V_z.filter (fun a => ¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a))
  have hrow_exact : ∀ a ∈ V_z,
      (mergedHitMult E tailPrimes a = 0 ↔ (IsCarrierPrime a ∧ IsCarrierPrime (E - a))) ∧
      (mergedHitMult E tailPrimes a - 1 = if ¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a) then 1 else 0) := by
    intro a ha
    rcases h_Vz_bounds a ha with ⟨ha3, haM, _, hcopE⟩
    rcases h_Vz_rough a ha with ⟨hroughL, hroughU⟩
    have haE : a ≤ E := Nat.le_trans haM (Nat.div_le_self E 2)
    have ha_le_u : a ≤ E - a := Nat.le_sub_of_add_le (by
      rw [← Nat.two_mul]; exact Nat.le_trans (Nat.mul_le_mul_left 2 haM) (Nat.mul_div_le E 2))
    have hu3 : 3 ≤ E - a := Nat.le_trans ha3 ha_le_u
    have hu_le : E - a ≤ E - 3 := Nat.sub_le_sub_left ha3 E
    have ha_le : a ≤ E - 3 := Nat.le_trans ha_le_u hu_le
    have ha_cube : a < (z + 1) ^ 3 := Nat.lt_of_le_of_lt ha_le h_subcubic
    have hu_cube : E - a < (z + 1) ^ 3 := Nat.lt_of_le_of_lt hu_le h_subcubic
    have hL_set : ∀ p, p ∈ tailPrimes.filter (fun p => p * p ≤ a ∧ p ∣ a) ↔
        (¬ Nat.Prime a ∧ p = a.minFac) := by
      intro p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hpT, hsq, hd⟩
        have hpp := (h_tail_valid p hpT).1
        have hna : ¬ Nat.Prime a := fun hpa => prime_no_proper_sq_dvd hpa hpp hsq hd
        have hqp : Nat.Prime a.minFac := Nat.minFac_prime (by linarith)
        have hqsq : a.minFac * a.minFac ≤ a := by
          simpa [pow_two] using Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (Nat.succ_pos 2) ha3) hna
        exact ⟨hna, subcubic_proper_zRough_unique_sq_divisor hroughL ha_cube hpp hqp hsq hqsq hd (Nat.minFac_dvd a)⟩
      · rintro ⟨hna, rfl⟩
        have hqp : Nat.Prime a.minFac := Nat.minFac_prime (by linarith)
        have hqd : a.minFac ∣ a := Nat.minFac_dvd a
        have hqsq : a.minFac * a.minFac ≤ a := by
          simpa [pow_two] using Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (Nat.succ_pos 2) ha3) hna
        have hqlt : a.minFac < a := Nat.lt_of_lt_of_le (by
          calc a.minFac = a.minFac * 1 := (Nat.mul_one _).symm
            _ < a.minFac * a.minFac := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hqp.two_le) hqp.pos) hqsq
        have hqz : z < a.minFac := by
          cases Nat.lt_or_ge z a.minFac with
          | inl h => exact h
          | inr h => exact False.elim (hroughL a.minFac hqp h hqlt hqd)
        have hqnE : ¬ (a.minFac ∣ E) := by
          intro hdE; have h1 := Nat.dvd_gcd hqd hdE; rw [hcopE.gcd_eq_one] at h1; exact hqp.not_dvd_one h1
        exact ⟨h_tail_cover a.minFac hqp hqz hqnE (Nat.le_trans hqsq ha_le), hqsq, hqd⟩
    have hU_set : ∀ p, p ∈ tailPrimes.filter (fun p => p * p ≤ E - a ∧ p ∣ E - a) ↔
        (¬ Nat.Prime (E - a) ∧ p = (E - a).minFac) := by
      intro p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hpT, hsq, hd⟩
        have hpp := (h_tail_valid p hpT).1
        have hnu : ¬ Nat.Prime (E - a) := fun hpu => prime_no_proper_sq_dvd hpu hpp hsq hd
        have hqp : Nat.Prime (E - a).minFac := Nat.minFac_prime (by linarith)
        have hqsq : (E - a).minFac * (E - a).minFac ≤ E - a := by
          simpa [pow_two] using Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hu3) hnu
        exact ⟨hnu, subcubic_proper_zRough_unique_sq_divisor hroughU hu_cube hpp hqp hsq hqsq hd (Nat.minFac_dvd (E - a))⟩
      · rintro ⟨hnu, rfl⟩
        have hqp : Nat.Prime (E - a).minFac := Nat.minFac_prime (by linarith)
        have hqd : (E - a).minFac ∣ E - a := Nat.minFac_dvd (E - a)
        have hqsq : (E - a).minFac * (E - a).minFac ≤ E - a := by
          simpa [pow_two] using Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hu3) hnu
        have hqlt : (E - a).minFac < E - a := Nat.lt_of_lt_of_le (by
          calc (E - a).minFac = (E - a).minFac * 1 := (Nat.mul_one _).symm
            _ < (E - a).minFac * (E - a).minFac := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hqp.two_le) hqp.pos) hqsq
        have hqz : z < (E - a).minFac := by
          cases Nat.lt_or_ge z (E - a).minFac with
          | inl h => exact h
          | inr h => exact False.elim (hroughU (E - a).minFac hqp h hqlt hqd)
        have hqnE : ¬ ((E - a).minFac ∣ E) := by
          intro hdE
          have hqa : (E - a).minFac ∣ a := by
            have hs := dvd_sub_of_le (Nat.sub_le E a) hdE hqd; rwa [Nat.sub_sub_self haE] at hs
          have h1 := Nat.dvd_gcd hqa hdE; rw [hcopE.gcd_eq_one] at h1; exact hqp.not_dvd_one h1
        exact ⟨h_tail_cover (E - a).minFac hqp hqz hqnE (Nat.le_trans hqsq hu_le), hqsq, hqd⟩
    have hunion : tailPrimes.filter (fun p => resonantMergedHit E p a) =
        tailPrimes.filter (fun p => p * p ≤ a ∧ p ∣ a) ∪
        tailPrimes.filter (fun p => p * p ≤ E - a ∧ p ∣ E - a) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hpT, hhit⟩
        have hpnE := (h_tail_valid p hpT).2.2
        rcases hhit with ⟨hpE, _⟩ | ⟨_, hL | hU⟩
        · exact False.elim (hpnE hpE)
        · exact Or.inl ⟨hpT, hL⟩
        · exact Or.inr ⟨hpT, hU⟩
      · rintro (⟨hpT, hL⟩ | ⟨hpT, hU⟩)
        · exact ⟨hpT, Or.inr ⟨(h_tail_valid p hpT).2.2, Or.inl hL⟩⟩
        · exact ⟨hpT, Or.inr ⟨(h_tail_valid p hpT).2.2, Or.inr hU⟩⟩
    have hdisj : Disjoint (tailPrimes.filter (fun p => p * p ≤ a ∧ p ∣ a))
        (tailPrimes.filter (fun p => p * p ≤ E - a ∧ p ∣ E - a)) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have hpT := (Finset.mem_filter.mp h1).1
      have hda := (Finset.mem_filter.mp h1).2.2
      have hdu := (Finset.mem_filter.mp h2).2.2
      have hdE : p ∣ E := by
        have h := Nat.dvd_add hda hdu; rwa [Nat.add_sub_of_le haE] at h
      exact (h_tail_valid p hpT).2.2 hdE
    have hcard_L : (tailPrimes.filter (fun p => p * p ≤ a ∧ p ∣ a)).card =
        if Nat.Prime a then 0 else 1 := by
      by_cases hpa : Nat.Prime a
      · simp only [hpa, ↓reduceIte]
        apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp; exact (hL_set p).mp hp |>.1 hpa
      · simp only [hpa, ↓reduceIte]
        have heq : tailPrimes.filter (fun p => p * p ≤ a ∧ p ∣ a) = {a.minFac} := by
          ext p; rw [hL_set p, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨hpa, h⟩⟩
        rw [heq, Finset.card_singleton]
    have hcard_U : (tailPrimes.filter (fun p => p * p ≤ E - a ∧ p ∣ E - a)).card =
        if Nat.Prime (E - a) then 0 else 1 := by
      by_cases hpu : Nat.Prime (E - a)
      · simp only [hpu, ↓reduceIte]
        apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp; exact (hU_set p).mp hp |>.1 hpu
      · simp only [hpu, ↓reduceIte]
        have heq : tailPrimes.filter (fun p => p * p ≤ E - a ∧ p ∣ E - a) = {(E - a).minFac} := by
          ext p; rw [hU_set p, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨hpu, h⟩⟩
        rw [heq, Finset.card_singleton]
    have hmult_eq : mergedHitMult E tailPrimes a =
        (if Nat.Prime a then 0 else 1) + (if Nat.Prime (E - a) then 0 else 1) := by
      unfold mergedHitMult
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_L, hcard_U]
    rw [hmult_eq]
    by_cases hpa : Nat.Prime a <;> by_cases hpu : Nat.Prime (E - a)
    · have hnot : ¬ (¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a)) := fun h => h.1 hpa
      simp only [hpa, hpu, hnot, ↓reduceIte]
      exact ⟨⟨fun _ => ⟨hpa, hpu⟩, fun _ => trivial⟩, trivial⟩
    · have hnot1 : ¬ (IsCarrierPrime a ∧ IsCarrierPrime (E - a)) := fun h => hpu h.2
      have hnot2 : ¬ (¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a)) := fun h => h.1 hpa
      simp only [hpa, hpu, hnot2, ↓reduceIte]
      refine ⟨⟨fun h => ?_, fun h => False.elim (hnot1 h)⟩, trivial⟩
      cases h
    · have hnot1 : ¬ (IsCarrierPrime a ∧ IsCarrierPrime (E - a)) := fun h => hpa h.1
      have hnot2 : ¬ (¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a)) := fun h => h.2 hpu
      simp only [hpa, hpu, hnot2, ↓reduceIte]
      refine ⟨⟨fun h => ?_, fun h => False.elim (hnot1 h)⟩, trivial⟩
      cases h
    · simp only [hpa, hpu, ↓reduceIte]
      refine ⟨⟨fun h => ?_, fun h => False.elim (hpa h.1)⟩, by simp; exact ⟨hpa, hpu⟩⟩
      cases h
  have hrow_bal : ∀ a ∈ V_z,
      (if IsCarrierPrime a ∧ IsCarrierPrime (E - a) then 1 else 0) +
      mergedHitMult E tailPrimes a =
      1 + (if ¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a) then 1 else 0) := by
    intro a ha
    have h1 := (hrow_exact a ha).1
    have h2 := (hrow_exact a ha).2
    rw [← h2]
    have hcond : (if IsCarrierPrime a ∧ IsCarrierPrime (E - a) then 1 else 0) =
        (if mergedHitMult E tailPrimes a = 0 then 1 else 0) := by
      by_cases hm : mergedHitMult E tailPrimes a = 0
      · have hp := h1.mp hm
        simp only [hm, hp, and_self, ↓reduceIte]
      · have hnp : ¬ (IsCarrierPrime a ∧ IsCarrierPrime (E - a)) := fun h => hm (h1.mpr h)
        simp only [hm, hnp, ↓reduceIte]
    rw [hcond]
    match mergedHitMult E tailPrimes a with
    | 0 => rfl
    | k + 1 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.zero_add, Nat.add_sub_cancel]
      exact Nat.add_comm k 1
  have hsum_bal :
      (∑ a ∈ V_z, (if IsCarrierPrime a ∧ IsCarrierPrime (E - a) then 1 else 0)) +
      (∑ a ∈ V_z, mergedHitMult E tailPrimes a) =
      (∑ _a ∈ V_z, (1 : ℕ)) +
      (∑ a ∈ V_z, (if ¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a) then 1 else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hrow_bal
  have hswap : (∑ a ∈ V_z, mergedHitMult E tailPrimes a) =
      ∑ p ∈ tailPrimes, (mergedHitSet E V_z p).card := by
    calc
      ∑ a ∈ V_z, mergedHitMult E tailPrimes a
          = ∑ a ∈ V_z, ∑ p ∈ tailPrimes, (if resonantMergedHit E p a then 1 else 0) :=
              Finset.sum_congr rfl (fun a _ => Finset.card_filter _ tailPrimes)
      _ = ∑ p ∈ tailPrimes, ∑ a ∈ V_z, (if resonantMergedHit E p a then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ tailPrimes, (mergedHitSet E V_z p).card :=
            Finset.sum_congr rfl (fun p _ => (Finset.card_filter _ V_z).symm)
  have hwin_c : winners.card = ∑ a ∈ V_z, (if IsCarrierPrime a ∧ IsCarrierPrime (E - a) then 1 else 0) :=
    Finset.card_filter _ V_z
  have hncc_c : nccSet.card = ∑ a ∈ V_z, (if ¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a) then 1 else 0) :=
    Finset.card_filter _ V_z
  have hv_c : V_z.card = ∑ _a ∈ V_z, (1 : ℕ) := by
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]
  refine ⟨by rw [hwin_c, hncc_c, hv_c, ← hswap]; exact hsum_bal, fun a ha => (hrow_exact a ha).1⟩

/-- Post-cube-root `V_z` All-Strike Certificate (`E - 3 < (z + 1)^3`, coprime to `E`):
    combines the cube-root survivor set `V_z` with the square-root prime filter `z < p ≤ √(E - 3)`. -/
structure CubeRoughVzAllStrikeCert (E z : ℕ) where
  V_z : Finset ℕ
  tailPrimes : Finset ℕ
  hE6 : 6 ≤ E
  hEven : 2 ∣ E
  h_subcubic : E - 3 < (z + 1) ^ 3
  h_Vz_bounds : ∀ a ∈ V_z, 3 ≤ a ∧ a ≤ E / 2 ∧ a % 2 = 1 ∧ Nat.Coprime a E
  h_Vz_rough : ∀ a ∈ V_z, IsProperZRough z a ∧ IsProperZRough z (E - a)
  h_tail_valid : ∀ p ∈ tailPrimes, Nat.Prime p ∧ z < p ∧ ¬ (p ∣ E)
  h_tail_cover : ∀ p : ℕ, Nat.Prime p → z < p → ¬ (p ∣ E) → p * p ≤ E - 3 → p ∈ tailPrimes
  tailHitBound : ℕ → ℕ
  bilateralCreditFloor : ℕ
  h_hit_sound : ∀ p ∈ tailPrimes, (mergedHitSet E V_z p).card ≤ tailHitBound p
  h_ncc_sound : bilateralCreditFloor ≤
    (V_z.filter (fun a => ¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a))).card
  h_strict_margin : (∑ p ∈ tailPrimes, tailHitBound p) < V_z.card + bilateralCreditFloor

theorem goldbach_of_cubeRoughVzAllStrikeCert {E z : ℕ} (cert : CubeRoughVzAllStrikeCert E z) :
    HasGoldbachPair E := by
  have hcons := (cubeRoughVz_exact_allStrike_conservation cert.V_z cert.tailPrimes
    cert.h_subcubic cert.h_Vz_bounds cert.h_Vz_rough cert.h_tail_valid cert.h_tail_cover).1
  have hhits_le : (∑ p ∈ cert.tailPrimes, (mergedHitSet E cert.V_z p).card) ≤
      ∑ p ∈ cert.tailPrimes, cert.tailHitBound p :=
    Finset.sum_le_sum (fun p hp => cert.h_hit_sound p hp)
  have hwin_pos : 0 < (cert.V_z.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a))).card := by
    linarith [cert.h_ncc_sound, cert.h_strict_margin]
  rcases Finset.card_pos.mp hwin_pos with ⟨a, ha⟩
  have hmem := Finset.mem_filter.mp ha
  rcases cert.h_Vz_bounds a hmem.1 with ⟨ha3, haM, _, _⟩
  exact ⟨a, two_le_of_three_le ha3, haM, hmem.2.1, hmem.2.2⟩

end

#print axioms resonant_merged_allStrike_conservation
#print axioms goldbach_of_phaseInvertedAllStrikeCert
#print axioms subcubic_proper_zRough_unique_sq_divisor
#print axioms cubeRoughVz_exact_allStrike_conservation
#print axioms goldbach_of_cubeRoughVzAllStrikeCert

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12CubeRoughAllStrike
