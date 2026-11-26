import MURClosure.NativePromotionMUR
import Goldbach.Research.PrimorialContinuation

/-!
# Reciprocal capacity of the last prime source

Earlier-owner clearance permits prime seeds as well as rough composites.
Only the composite branch is charged to the last source. Below the next
prime square, the native next-prime clamp makes every such charge an ordered
product of two primes. Its cofactor occupies the actual clipped reciprocal
interval, including the square once.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
  (earlierOwnersClear)
open ExactFlickerTheorem.Goldbach.Research.PairedFTDMWave (firstPulseOwner_eq)
open ExactFlickerTheorem.Goldbach.Research.PrimorialContinuation
  (finalPrimeCofactors finalOwner_composite_iff)
open ExactFlickerTheorem.LimitsAndBounds.PrimeProgressionPnPlusOneRules
  (exists_boundedNextPrimeClamp)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (IsNextPrimeAboveCutoff)

/-- The native consecutive-prime clamp supplies the cube bound without a new
prime-gap hypothesis. -/
theorem native_last_source_square_lt_cube (s : PnPlusOneEvolutionStep)
    (hq : 5 ≤ s.p_next) : s.p_after ^ 2 < s.p_next ^ 3 := by
  obtain ⟨C, hC⟩ := exists_boundedNextPrimeClamp s.hp_next (by linarith)
  have hlt : s.p_next < C.anchor.p_next := by simpa only [hC] using C.anchor.h_lt
  have hafter : s.p_after ≤ C.anchor.p_next := by
    by_contra h
    exact s.h_adj _ hlt (lt_of_not_ge h) C.anchor.h_next_prime
  have htwo : s.p_after < 2 * s.p_next := by
    exact hafter.trans_lt (by simpa only [hC] using C.h_bertrand)
  have hsq : s.p_after ^ 2 < 4 * s.p_next ^ 2 := by nlinarith
  have hcube : 4 * s.p_next ^ 2 ≤ s.p_next ^ 3 := by
    have hmul := Nat.mul_le_mul_right (s.p_next ^ 2) (show 4 ≤ s.p_next by linarith)
    simpa only [pow_succ, mul_comm] using hmul
  exact hsq.trans_le hcube

/-- A composite below the final square has the last source as its actual LPF
and a prime cofactor in the native reciprocal catalog. Prime seeds are not charged. -/
theorem native_last_source_composite_factor (s : PnPlusOneEvolutionStep)
    {A n H : ℕ} (hq : 5 ≤ s.p_next) (hstop : H < s.p_after ^ 2)
    (hn : 2 ≤ n) (hhi : n ≤ H) (hclear : earlierOwnersClear A s.p_next n)
    (hcomp : ¬ n.Prime) :
    n.minFac = s.p_next ∧ ∃ k ∈ finalPrimeCofactors s.p_next H, n = s.p_next * k := by
  have hrough : s.p_next ≤ n.minFac := by
    rw [earlierOwnersClear, firstPulseOwner_eq hn] at hclear
    rcases hclear with hself | hrough
    · exact False.elim (hcomp (Nat.prime_def_minFac.mpr ⟨hn, hself⟩))
    · exact hrough
  have hnext : IsNextPrimeAboveCutoff s.p_next s.p_after := ⟨s.hp_after, s.h_lt, s.h_adj⟩
  obtain ⟨k, hk, hprod⟩ := (finalOwner_composite_iff s.hp_next hnext hstop
    (hstop.trans (native_last_source_square_lt_cube s hq)) hn hrough hhi).mp hcomp
  have hkprime := (Finset.mem_filter.mp hk).2
  have hqk := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  exact ⟨by rw [hprod]; exact ordered_prime_product_minFac s.hp_next hkprime hqk,
    k, hk, hprod⟩

/-- Exact cardinality of the native last-source prime-cofactor catalog. -/
theorem card_native_finalPrimeCofactors (q H : ℕ) :
    (finalPrimeCofactors q H).card =
      Nat.primeCounting (H / q) - Nat.primeCounting (q - 1) := by
  exact prime_interval_card q (H / q)

private theorem native_promotion_upper_physical (s : PnPlusOneEvolutionStep)
    {A M g : ℕ} (hM : 6 ≤ M) (hg : g ∈ nativePromotionUpperCandidates s A M hM) :
    g.Prime ∧ g ≤ 2 * M ∧ 3 ≤ 2 * M - g ∧ 2 * M - g ≤ M - 1 ∧
      earlierOwnersClear A s.p_next (2 * M - g) := by
  classical
  obtain ⟨hgD, hclear⟩ := Finset.mem_filter.mp hg
  obtain ⟨hMg, hghi, hgPrime⟩ := (mem_murUpperPrimeBank (by linarith : 3 ≤ M)).mp hgD
  have hpred : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
  have hgE : g ≤ 2 * M := by linarith
  have hsum : 2 * M - g + g = 2 * M := Nat.sub_add_cancel hgE
  have hMpred : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
  exact ⟨hgPrime, hgE, by linarith, by linarith, hclear⟩

/-- Exact failure characterization inside the real upper candidate bank.
The prime-self case remains a winner and cannot enter this cofactor catalog. -/
theorem native_promotion_upper_failure_cofactor_iff (s : PnPlusOneEvolutionStep)
    {A M g : ℕ} (hA : 0 < A) (hM : 6 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2)
    (hg : g ∈ nativePromotionUpperCandidates s A M hM) :
    2 * M - g ∉ frameWinners A (2 * M) ↔
      ∃ k ∈ finalPrimeCofactors s.p_next (M - 1), 2 * M - g = s.p_next * k := by
  obtain ⟨hgprime, hgE, hn3, hhi, hclear⟩ := native_promotion_upper_physical s hM hg
  have hhalf : 2 * M - g ≤ (2 * M) / 2 := by
    rw [Nat.mul_div_cancel_left M (by norm_num : 0 < 2)]
    exact hhi.trans (Nat.sub_le M 1)
  have hwin : 2 * M - g ∈ frameWinners A (2 * M) ↔ (2 * M - g).Prime := by
    rw [mem_frameWinners hA, Nat.sub_sub_self hgE]
    simp only [show 2 ≤ 2 * M - g by linarith, hhalf, hgprime, and_true, true_and]
  rw [hwin]
  constructor
  · intro hcomp
    exact (native_last_source_composite_factor s hq hstop (by linarith) hhi hclear hcomp).2
  · rintro ⟨k, hk, hprod⟩
    rw [hprod]
    exact Nat.not_prime_mul s.hp_next.ne_one (Finset.mem_filter.mp hk).2.ne_one

/-- Two failed physical donors with the same last-source cofactor are equal. -/
theorem native_promotion_upper_failure_cofactor_injective (s : PnPlusOneEvolutionStep)
    {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2) :
    Set.InjOn (fun g => (2 * M - g) / s.p_next)
      (↑((nativePromotionUpperCandidates s A M hM).filter
        (fun g => 2 * M - g ∉ frameWinners A (2 * M))) : Set ℕ) := by
  intro g₁ hg₁ g₂ hg₂ heq
  obtain ⟨hg₁D, hfail₁⟩ := Finset.mem_filter.mp hg₁
  obtain ⟨hg₂D, hfail₂⟩ := Finset.mem_filter.mp hg₂
  obtain ⟨k₁, _, hprod₁⟩ := (native_promotion_upper_failure_cofactor_iff s hA hM hq hstop hg₁D).mp hfail₁
  obtain ⟨k₂, _, hprod₂⟩ := (native_promotion_upper_failure_cofactor_iff s hA hM hq hstop hg₂D).mp hfail₂
  change (2 * M - g₁) / s.p_next = (2 * M - g₂) / s.p_next at heq
  rw [hprod₁, hprod₂, Nat.mul_div_cancel_left _ s.hp_next.pos,
    Nat.mul_div_cancel_left _ s.hp_next.pos] at heq
  have hsum₁ := Nat.sub_add_cancel (native_promotion_upper_physical s hM hg₁D).2.1
  have hsum₂ := Nat.sub_add_cancel (native_promotion_upper_physical s hM hg₂D).2.1
  rw [hprod₁] at hsum₁
  rw [hprod₂, ← heq] at hsum₂
  linarith

/-- The only possible failed donors fit the clipped prime-cofactor capacity.
This is a bound on the actual native failures, not a full-period density. -/
theorem native_promotion_upper_failure_card_le (s : PnPlusOneEvolutionStep)
    {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2) :
    ((nativePromotionUpperCandidates s A M hM).filter
      (fun g => 2 * M - g ∉ frameWinners A (2 * M))).card ≤
      Nat.primeCounting ((M - 1) / s.p_next) - Nat.primeCounting (s.p_next - 1) := by
  classical
  rw [← card_native_finalPrimeCofactors]
  apply Finset.card_le_card_of_injOn (fun g => (2 * M - g) / s.p_next)
  · intro g hg
    obtain ⟨hgD, hfail⟩ := Finset.mem_filter.mp hg
    obtain ⟨k, hk, hprod⟩ := (native_promotion_upper_failure_cofactor_iff s hA hM hq hstop hgD).mp hfail
    change (2 * M - g) / s.p_next ∈ finalPrimeCofactors s.p_next (M - 1)
    simpa only [hprod, Nat.mul_div_cancel_left _ s.hp_next.pos] using hk
  · exact native_promotion_upper_failure_cofactor_injective s hA hM hq hstop

/-- Strict reciprocal capacity produces an actual native winner below the
midpoint; the candidate-bank margin is an explicit remaining input. -/
theorem native_promoted_upper_winner_of_last_source_capacity (s : PnPlusOneEvolutionStep)
    {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2)
    (hmargin : Nat.primeCounting ((M - 1) / s.p_next) - Nat.primeCounting (s.p_next - 1) <
      (nativePromotionUpperCandidates s A M hM).card) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  classical
  let D := nativePromotionUpperCandidates s A M hM
  have hfail := native_promotion_upper_failure_card_le s hA hM hq hstop
  have hsuccess : 0 < (D.filter (fun g => 2 * M - g ∈ frameWinners A (2 * M))).card := by
    have hbalance := Finset.card_filter_add_card_filter_not
      (s := D) (fun g => 2 * M - g ∈ frameWinners A (2 * M))
    change (D.filter (fun g => 2 * M - g ∉ frameWinners A (2 * M))).card ≤ _ at hfail
    change _ < D.card at hmargin
    linarith
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hsuccess
  obtain ⟨hgD, hwin⟩ := Finset.mem_filter.mp hg
  have hhi := (native_promotion_upper_physical s hM hgD).2.2.2.1
  have hMpred := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  exact ⟨2 * M - g, hwin, by linarith⟩

/-- Before the next distinct-prime product, the square is the only possible
last-source charge. This retains the square and handles an empty interval. -/
theorem native_promotion_upper_failure_card_le_one (s : PnPlusOneEvolutionStep)
    {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2) (hoff : M - 1 < s.p_next * s.p_after) :
    ((nativePromotionUpperCandidates s A M hM).filter
      (fun g => 2 * M - g ∉ frameWinners A (2 * M))).card ≤ 1 := by
  have hcap : (finalPrimeCofactors s.p_next (M - 1)).card ≤ 1 := by
    calc
      _ ≤ ({s.p_next} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro k hk
        obtain ⟨hkI, hkprime⟩ := Finset.mem_filter.mp hk
        obtain ⟨hqk, hkhi⟩ := Finset.mem_Icc.mp hkI
        have hprod : s.p_next * k ≤ M - 1 :=
          (le_floorDiv_iff s.hp_next.pos).mp hkhi
        have hka : k < s.p_after := by
          by_contra h
          exact hoff.not_ge ((Nat.mul_le_mul_left s.p_next (le_of_not_gt h)).trans hprod)
        have heq : k = s.p_next := (eq_or_lt_of_le hqk).elim Eq.symm
          (fun hlt => False.elim (s.h_adj k hlt hka hkprime))
        exact Finset.mem_singleton.mpr heq
      _ = 1 := Finset.card_singleton _
  rw [card_native_finalPrimeCofactors] at hcap
  exact (native_promotion_upper_failure_card_le s hA hM hq hstop).trans hcap

/-- A last source dividing the target cannot own a failure in this upper
prime bank. Such a failure would also make the larger prime donor equal to
its smaller, square-bounded source. -/
theorem native_promotion_upper_failures_eq_empty_of_resonant (s : PnPlusOneEvolutionStep)
    {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2) (hres : s.p_next ∣ 2 * M) :
    (nativePromotionUpperCandidates s A M hM).filter
      (fun g => 2 * M - g ∉ frameWinners A (2 * M)) = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro g hg
  obtain ⟨hgD, hfail⟩ := Finset.mem_filter.mp hg
  obtain ⟨k, hk, hprod⟩ :=
    (native_promotion_upper_failure_cofactor_iff s hA hM hq hstop hgD).mp hfail
  obtain ⟨hgprime, hgE, _, hhi, _⟩ := native_promotion_upper_physical s hM hgD
  have hqk := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hsq : s.p_next ^ 2 ≤ M - 1 := calc
    _ = s.p_next * s.p_next := sq _
    _ ≤ s.p_next * k := Nat.mul_le_mul_left _ hqk
    _ = 2 * M - g := hprod.symm
    _ ≤ M - 1 := hhi
  have hdiv : s.p_next ∣ 2 * M - g := ⟨k, hprod⟩
  have hsum : 2 * M - g + g = 2 * M := Nat.sub_add_cancel hgE
  have hsumdiv : s.p_next ∣ 2 * M - g + g := by rwa [hsum]
  have hgdiv : s.p_next ∣ g := (Nat.dvd_add_right hdiv).mp hsumdiv
  have heq : s.p_next = g := (Nat.prime_dvd_prime_iff_eq s.hp_next hgprime).mp hgdiv
  have hMpred := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  nlinarith

/-- The reciprocal capacity vanishes for a target-dividing final source. -/
theorem native_promotion_upper_failure_card_le_guarded (s : PnPlusOneEvolutionStep)
    {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2) :
    ((nativePromotionUpperCandidates s A M hM).filter
      (fun g => 2 * M - g ∉ frameWinners A (2 * M))).card ≤
      if s.p_next ∣ 2 * M then 0 else
        Nat.primeCounting ((M - 1) / s.p_next) - Nat.primeCounting (s.p_next - 1) := by
  by_cases hres : s.p_next ∣ 2 * M
  · rw [ite_eq_left hres, native_promotion_upper_failures_eq_empty_of_resonant s hA hM hq hstop hres]
    exact Nat.zero_le 0
  · simpa only [ite_eq_right hres] using native_promotion_upper_failure_card_le s hA hM hq hstop

/-- The target-aware capacity comparison yields an actual strict native
winner, including every nonempty candidate bank at a resonant final source. -/
theorem native_promoted_upper_winner_of_guarded_last_source_capacity (s : PnPlusOneEvolutionStep)
    {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M) (hq : 5 ≤ s.p_next)
    (hstop : M - 1 < s.p_after ^ 2)
    (hmargin : (if s.p_next ∣ 2 * M then 0 else
      Nat.primeCounting ((M - 1) / s.p_next) - Nat.primeCounting (s.p_next - 1)) <
      (nativePromotionUpperCandidates s A M hM).card) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  classical
  let D := nativePromotionUpperCandidates s A M hM
  have hfail := native_promotion_upper_failure_card_le_guarded s hA hM hq hstop
  have hsuccess : 0 < (D.filter (fun g => 2 * M - g ∈ frameWinners A (2 * M))).card := by
    have hbalance := Finset.card_filter_add_card_filter_not
      (s := D) (fun g => 2 * M - g ∈ frameWinners A (2 * M))
    change (D.filter (fun g => 2 * M - g ∉ frameWinners A (2 * M))).card ≤ _ at hfail
    change _ < D.card at hmargin
    linarith
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hsuccess
  obtain ⟨hgD, hwin⟩ := Finset.mem_filter.mp hg
  have hhi := (native_promotion_upper_physical s hM hgD).2.2.2.1
  have hMpred := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  exact ⟨2 * M - g, hwin, by linarith⟩

end FiveUP.MUR.ReciprocalCofactor
