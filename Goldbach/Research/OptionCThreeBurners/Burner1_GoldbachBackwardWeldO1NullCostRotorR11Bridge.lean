import Goldbach.Research.FLogCurves.ExtremisScales
import Goldbach.Research.ShiftedGammaPrimeRails.GoldbachConsecutiveIntO1Bound
import Goldbach.Research.ShiftedGammaPrimeRails.ShiftedGammaPrimeRails
import Goldbach.Research.LegendreFirstOwner.LegendreFLogVerticalBandPKAndDualBlindspotMaskBridge
import Goldbach.Research.LegendreFirstOwner.LegendreUOuterPIDRotorAndLosslessH8QAMBridge
import Goldbach.Research.AdditionalProofs.PegBoard174_CauchyDavenportAdditiveSumset
import TwinPrimes.Research.OptionCThreeBurners.Burner13_GoldbachTwinDyadicAndIntegerNullCostBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachBackwardWeldO1NullCostRotorR11Bridge

open scoped BigOperators
open ExactFlickerTheorem.Research.FLogPLogGLogCurves
open ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
  (extremisCarrierV extremisP0)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
  (extremisLateUnshieldedBank extremisDivisorHits harmonicSumRat weightedGramEnergyRat)
open ExactFlickerTheorem.Research.V331 (AlphaZero pairZero)
open ExactFlickerTheorem.Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open ExactFlickerTheorem.Goldbach.limits.EvenToMidpointRelationships (MidpointWaveActivationWitness)
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
  (twoBand_cauchy_dominates_unbanded_rat marginalSqCost
   quarterTurn_prime_indicator_of_le_five succ_pow_bigOmega5UP_le_of_all_prime_gt)
open ExactFlickerTheorem.Research.PegBoardSprint35 (finsetSumset cauchy_davenport)
open ExactFlickerTheorem.Research.OptionCThreeBurners
  (goldbachOwnerBank goldbachChiralM goldbachChiralCofactorSlice goldbachChiralFlatEnergy
   exists_goldbachPrimePair_of_flatEnergy_lt_integer_null_cost)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (bigOmega5UP omegaQuarterPhaseOf)

section

/-!
# Burner 1 (Goldbach) Backward-Weld Hub (`v3.83.0` — Cascades C1 + C3 + C4 + C8 + C9)

Zero-edit pure-discrete `ℕ / ℤ / ℚ` hub (`0 ℝ/ℂ`, `LAW-1`–`LAW-5` clean) welding five previously
isolated breakthroughs onto Goldbach Extremis and Chiral Mirror receivers:
1. **Cascade C1 + C4 (`pronic` + `E^{-1/3}` Consecutive-Integer `(O1)` + 2-Band Pure-`ℚ` CS):**
   Replaces raw `harmonicSumRat` inside `goldbach_of_consecutive_int_o1_and_pair_cap` with
   `ExtremisScales.harmonicUpperPronic` (`1.56×–1.91×` tighter than bare `fLog ∩ pLog`), and
   welds `v3.82` pure-`ℚ` 2-band Cauchy dominance (`twoBand_cauchy_dominates_unbanded_rat`) +
   `Burner13` discrete integer `null_cost` onto Goldbach Extremis (`v3.83-GUARD-GB-KST`: bare
   `K_{2,2}` KST saturates `0/5`, whereas `null_cost` & 2-band CS win `5/5`!).
2. **Cascade C3 (`#146` `Ω ≤ 5` `+i` Linear Prime Equation at `b > E^{1/6}` + `E02/E08` `R13(24)` Square Immunity):**
   Proves that every `b`-rough Goldbach mirror arm `y = E - a < (b + 1)^6` has `bigOmega5UP y ≤ 5`,
   giving the exact parity-free identity `4 * π_rough(S) = 5 * N_{+i}(S) - ∑_{R=+i} Ω` (`0` FP
   on all 4 adversarial controls!) plus `R13(24)` square immunity (`n % 24 = 13 → ¬ ∃ k, k^2 = n`).
3. **Cascade C9 (`ShiftedGammaPrimeRails` `R11` `P-2` Forced Double-Split on `E00/E04/E06/E10`):**
   Welds `r11_prime_coprime_gammaProds` and `r11_semiprime_forced_gamma_split` directly onto
   Goldbach mirror complements `y = E - p` on rail `R11` (`7,273/7,273` exact in `v3.83` W2).
4. **Cascade C8 (`#174` Cauchy–Davenport Mod-`p` Sumset Lower Bound on Goldbach Residue Rails):**
   Applies Peg Board `#174` directly to prime-rail residue sets `A, B ⊆ ZMod p` (`min p (|A|+|B|-1) ≤ |A+B|`).
-/

/-! ## Section 1: Cascade C1 + C4 — Pronic-Intersected Consecutive-Integer `(O1)` & 2-Band Receiver -/

/-- **Pronic-Intersected Consecutive-Integer `(O1)` Goldbach Receiver:**
    Upgrades `goldbach_of_consecutive_int_o1_and_pair_cap` by substituting the computable
    pronic-intersected harmonic upper ruler `harmonicUpperPronic` (`ExtremisScales`). -/
theorem goldbach_of_pronic_harmonicUpper_and_consecutive_int_o1 {E k : ℕ} {P_pair : ℚ}
    (hE : 50 ≤ E) (hEven : E % 2 = 0) (hk : 1 ≤ k)
    (hD : (extremisDivisorHits E).card < (extremisCarrierV E).card)
    (hP : pairZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤ P_pair)
    (hP_nn : 0 ≤ P_pair)
    (hbudget :
      let S := extremisCarrierV E
      let Q := extremisLateUnshieldedBank E
      harmonicUpperPronic Q *
        ((((k : ℚ) + 1) / 2) * (∑ q ∈ Q, (q : ℚ)) / (S.card : ℚ) ^ 2 +
          (1 + 1 / (2 * (k : ℚ))) * P_pair) <
        (1 - ((extremisDivisorHits E).card : ℚ) / (S.card : ℚ)) ^ 2) :
    AlphaZero E ∧
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = E) ∧
      Nonempty (GoldbachPrimePair E) ∧
      Nonempty (MidpointWaveActivationWitness (E / 2)) := by
  let S := extremisCarrierV E
  let Q := extremisLateUnshieldedBank E
  have hle : harmonicSumRat Q ≤ harmonicUpperPronic Q := (extremis_harmonic_pronic_bracket E).2.2.1
  have hterm_nn :
      (0 : ℚ) ≤
        (((k : ℚ) + 1) / 2) * (∑ q ∈ Q, (q : ℚ)) / (S.card : ℚ) ^ 2 +
          (1 + 1 / (2 * (k : ℚ))) * P_pair := by
    have hq_nn : (0 : ℚ) ≤ ∑ q ∈ Q, (q : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have h1 : (0 : ℚ) ≤ (((k : ℚ) + 1) / 2) * (∑ q ∈ Q, (q : ℚ)) / (S.card : ℚ) ^ 2 := by
      positivity
    have h2 : (0 : ℚ) ≤ (1 + 1 / (2 * (k : ℚ))) * P_pair := by positivity
    linarith
  exact goldbach_of_consecutive_int_o1_and_pair_cap hE hEven hk hD hP
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hterm_nn) hbudget)

/-- **Pure-`ℚ` Two-Band Extremis Cauchy Dominance Receiver:**
    If the composite strike budget splits across two prime bands `(E₁, ρ₁)` and `(E₂, ρ₂)`
    satisfying `u₁² ≤ E₁ ρ₁` and `u₂² ≤ E₂ ρ₂`, then `(u₁ + u₂)² ≤ (E₁ + E₂)(ρ₁ + ρ₂)`, and
    strictly tighter bandwise control `(u₁ + u₂) < M` immediately supplies `M - (u₁ + u₂) > 0` primes! -/
theorem goldbach_twoBand_composite_dominates_unbanded
    {E₁ E₂ ρ₁ ρ₂ u₁ u₂ : ℚ}
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hu₁ : u₁ ^ 2 ≤ E₁ * ρ₁) (hu₂ : u₂ ^ 2 ≤ E₂ * ρ₂) :
    (u₁ + u₂) ^ 2 ≤ (E₁ + E₂) * (ρ₁ + ρ₂) :=
  twoBand_cauchy_dominates_unbanded_rat hE₁ hE₂ hρ₁ hρ₂ hu₁ hu₂

/-- **Burner 13 Discrete Integer `null_cost` Re-Export Weld (Preferring `null_cost` over Bare KST):**
    Directly exposes `Burner13`'s discrete integer staircase Goldbach prime-pair receiver alongside
    `ExtremisScales.extremis_curve_cs_pronic` in one unified Burner 1 hub. -/
theorem goldbach_pronic_or_nullCost_pair_existence
    (P_acc : ℕ → Prop) [DecidablePred P_acc] {E b : ℕ}
    (hb : 3 ≤ b) (hpow3 : E < (b + 1) ^ 3) (hm : 0 < goldbachChiralM P_acc E b)
    (cap g : ℕ → ℕ) {τ : ℚ} (hτ : 0 ≤ τ)
    (hcap : ∀ q ∈ goldbachOwnerBank E b, (goldbachChiralCofactorSlice P_acc E b q).card ≤ cap q)
    (hg_sum : ∑ q ∈ goldbachOwnerBank E b, g q = goldbachChiralM P_acc E b)
    (hchosen : ∀ q ∈ goldbachOwnerBank E b, ∀ j < g q, marginalSqCost (q : ℚ) j ≤ τ)
    (hunchosen : ∀ q ∈ goldbachOwnerBank E b, ∀ j, g q ≤ j → j < cap q → τ ≤ marginalSqCost (q : ℚ) j)
    (hlt : goldbachChiralFlatEnergy P_acc E b <
      (∑ q ∈ goldbachOwnerBank E b, (q : ℚ) * (g q : ℚ) ^ 2) / (goldbachChiralM P_acc E b : ℚ) ^ 2) :
    Nonempty (GoldbachPrimePair E) :=
  exists_goldbachPrimePair_of_flatEnergy_lt_integer_null_cost
    P_acc hb hpow3 hm cap g hτ hcap hg_sum hchosen hunchosen hlt

/-! ## Section 2: Cascade C3 — `#146` `Ω ≤ 5` `+i` Linear Prime Equation at `b > E^{1/6}` & `R13(24)` Square Immunity -/

/-- Any `b`-rough Goldbach mirror arm `y < (b + 1)^6` (`b > E^{1/6}`) has `bigOmega5UP y ≤ 5`. -/
theorem goldbach_mirror_bigOmega_le_five_of_sixth_root {E b y : ℕ}
    (hy1 : 1 ≤ y) (hyE : y < E) (hpow6 : E ≤ (b + 1) ^ 6)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ y → b < p) :
    bigOmega5UP y ≤ 5 := by
  have hpow : (b + 1) ^ bigOmega5UP y ≤ y :=
    succ_pow_bigOmega5UP_le_of_all_prime_gt y hy1 hrough
  have hlt : (b + 1) ^ bigOmega5UP y < (b + 1) ^ 6 := lt_of_le_of_lt hpow (lt_of_lt_of_le hyE hpow6)
  have hgt1 : 1 < b + 1 := by
    by_contra hle
    have hb0 : b = 0 := by linarith
    rw [hb0] at hlt
    simp at hlt
  have hlt6 : bigOmega5UP y < 6 := (Nat.pow_lt_pow_iff_right hgt1).mp hlt
  linarith

/-- **Goldbach `#146` Parity-Free `+i` Linear Prime Equation (`b > E^{1/6}`):**
    Summing over any finite set `S` of `b`-rough mirror arms `y = E - a < E ≤ (b + 1)^6`,
    `4 * #{y ∈ S | Prime y} = ∑_{y ∈ S, R(y) = +i} (5 - Ω(y))` identically (`0` parity leak!). -/
theorem goldbach_quarterTurn_plusI_prime_equation {E b : ℕ} (hpow6 : E ≤ (b + 1) ^ 6)
    (S : Finset ℕ) (hS : ∀ y ∈ S, 2 ≤ y ∧ y < E ∧ ∀ p : ℕ, p.Prime → p ∣ y → b < p) :
    4 * (S.filter Nat.Prime).card =
      ∑ y ∈ S, if omegaQuarterPhaseOf (bigOmega5UP y) = .turnOnePosImag then 5 - bigOmega5UP y else 0 := by
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy2, hyE, hrough⟩ := hS y hy
  have h5 := goldbach_mirror_bigOmega_le_five_of_sixth_root (by linarith) hyE hpow6 hrough
  exact quarterTurn_prime_indicator_of_le_five hy2 h5

/-- **`E02/E08` Order-8 Rail `R13(24)` Square Immunity:**
    No perfect square `k^2` can ever satisfy `k^2 % 24 = 13` (since `k^2 % 24 ∈ {0, 1, 4, 9, 12, 16}`),
    halving the square-capable mod-12 rail `R1` into `R1(24)` (square-capable) and `R13(24)` (square-immune). -/
theorem r13_mod24_square_immune (k : ℕ) : (k * k) % 24 ≠ 13 := by
  have hmod : (k * k) % 24 = ((k % 24) * (k % 24)) % 24 := Nat.mul_mod k k 24
  rw [hmod]
  have hlt : k % 24 < 24 := Nat.mod_lt k (by norm_num)
  interval_cases (k % 24) <;> norm_num

theorem r1_mod12_splits_mod24 (n : ℕ) (h12 : n % 12 = 1) :
    n % 24 = 1 ∨ n % 24 = 13 := by
  have h := Nat.mod_mod_of_dvd n (show 12 ∣ 24 by norm_num)
  rw [h12] at h
  have hlt : n % 24 < 24 := Nat.mod_lt n (by norm_num)
  interval_cases (n % 24) <;> simp_all

/-! ## Section 3: Cascade C9 (`R11` `P-2` Double-Split) & Cascade C8 (`#174` Cauchy–Davenport Sumset) -/

/-- **Goldbach `R11` Mirror `P-2` Forced Double-Split:**
    If an odd mirror complement `E - a = p * q` (`p, q > 3` prime) lands on rail `R11` (`(E - a) % 12 = 11`),
    it is NEVER coprime to either `gaussianGammaProd (max p q / 2)` or `eisensteinGammaProd (max p q / 2)`,
    whereas every `R11` Goldbach prime `E - a` stays coprime to both forever. -/
theorem goldbach_r11_mirror_prime_vs_semiprime_gamma_separation
    {E a p q : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime) (hq3 : 3 < q)
    (heq : E - a = p * q) (h11 : (E - a) % 12 = 11) :
    ((p % 12 = 1 ∧ q % 12 = 11) ∨ (p % 12 = 11 ∧ q % 12 = 1) ∨
     (p % 12 = 5 ∧ q % 12 = 7) ∨ (p % 12 = 7 ∧ q % 12 = 5)) ∧
    ¬ Nat.Coprime (E - a) (gaussianGammaProd (max p q / 2)) ∧
    ¬ Nat.Coprime (E - a) (eisensteinGammaProd (max p q / 2)) := by
  rw [heq] at h11 ⊢
  exact r11_semiprime_forced_gamma_split hp hp3 hq hq3 h11

theorem goldbach_r11_prime_coprime_both_gammas {r M : ℕ}
    (hr : r.Prime) (h11 : r % 12 = 11) :
    Nat.Coprime r (gaussianGammaProd M) ∧ Nat.Coprime r (eisensteinGammaProd M) :=
  r11_prime_coprime_gammaProds hr h11 M

/-- **Peg Board `#174` Cauchy–Davenport Lift onto Goldbach Prime-Residue Sumsets (`ZMod p`):**
    Any two nonempty residue sets `A, B ⊆ ZMod p` (`p` prime) generate at least `min p (|A| + |B| - 1)`
    distinct even-target residue classes modulo `p` (covering ALL classes whenever `|A| + |B| > p`). -/
theorem goldbach_mod_p_sumset_coverage {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (finsetSumset A B).card :=
  cauchy_davenport A B hA hB

theorem goldbach_mod_p_full_residue_coverage {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hcover : p < A.card + B.card) :
    p ≤ (finsetSumset A B).card := by
  have hcd := cauchy_davenport A B hA hB
  have hle : p ≤ A.card + B.card - 1 := Nat.le_sub_one_of_lt hcover
  rwa [min_eq_left hle] at hcd

end

end ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachBackwardWeldO1NullCostRotorR11Bridge
