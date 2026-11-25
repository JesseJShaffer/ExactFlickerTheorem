module

public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity
public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator

@[expose] public section

/-- Primorial-shifted Burau de-collimation anchor `N = X_0 * W_s` used to phase-shift `q ≥ q_up` onto `W_s`-rough slots. -/
structure DeCollimatedGapCandidate where
  W_s : ℕ
  X_0 : ℕ
  halfSpan : ℕ
  hW : 2 ≤ W_s
  hX : 1 ≤ X_0

/-- `BurauPrefixTensor_v4` §2: Odd coordinates in `[lo, hi]` surviving proper small-root strikes `q ≤ Q` (`q^2 ≤ n → ¬ q ∣ n`). -/
def smallRootSurvivorSetRQ (Q lo hi : ℕ) : Finset ℕ :=
  let P_sm := (Finset.Icc 3 Q).filter (fun q => Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅)
  (Finset.Icc lo hi).filter (fun n =>
    Nat.ble 2 n && (n % 2 == 1) &&
    (P_sm.filter (fun q => Nat.ble (q * q) n && (n % q == 0)) == ∅))

/-- Raw future-strike sum `T_Q(lo, hi) = ∑_{Q < q ≤ ⌊√hi⌋ prime} #{n ∈ R_Q | q * q ≤ n ∧ q ∣ n}`. -/
def rawFutureStrikeBudgetTQ (Q lo hi : ℕ) : ℕ :=
  let RQ := smallRootSurvivorSetRQ Q lo hi
  ∑ q ∈ (Finset.Icc (Q + 1) (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter
      (fun q => Nat.ble 2 q && (Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅)),
    (RQ.filter (fun n => Nat.ble (q * q) n && (n % q == 0))).card

attribute [local instance 10] Classical.propDecidable

theorem origin_collimated_vs_decollimated_crt_modulus
    (C : DeCollimatedGapCandidate) (strands : Finset ℕ)
    (h_cop : ∀ q ∈ strands, Nat.Prime q ∧ ¬ (q ∣ C.W_s)) :
    Nat.Coprime C.W_s (∏ q ∈ strands, q) :=
  Nat.coprime_prod_right_iff.mpr fun q hq =>
    ((h_cop q hq).1.coprime_iff_not_dvd.mpr (h_cop q hq).2).symm

private theorem card_filter_add_card_filter_not (s : Finset ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; by_cases hx : p x <;> simp [hx]

/-- `BurauPrefixTensor_v4` §2: Whenever `|R_Q| > T_Q`, `[lo, hi]` is guaranteed to contain at least `|R_Q| - T_Q` odd primes! -/
theorem rq_minus_tq_certifies_prime_survivors {Q lo hi : ℕ} :
    (smallRootSurvivorSetRQ Q lo hi).card - rawFutureStrikeBudgetTQ Q lo hi ≤
      ((Finset.Icc lo hi).filter (fun p => p % 2 = 1 ∧ Nat.Prime p)).card := by
  set RQ := smallRootSurvivorSetRQ Q lo hi
  set RQ_pr := RQ.filter Nat.Prime
  set RQ_comp := RQ.filter (fun n => ¬ Nat.Prime n)
  set P_fut := (Finset.Icc (Q + 1) (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter
    (fun q => Nat.ble 2 q && (Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅))
  have hpart : RQ_pr.card + RQ_comp.card = RQ.card := card_filter_add_card_filter_not _ _
  have hpr_sub : RQ_pr ⊆ (Finset.Icc lo hi).filter (fun p => p % 2 = 1 ∧ Nat.Prime p) := fun p hp => by
    obtain ⟨hp_rq, hp_pr⟩ := Finset.mem_filter.mp hp
    have hp_rq' : p ∈ smallRootSurvivorSetRQ Q lo hi := hp_rq
    obtain ⟨hp_icc, hb⟩ := Finset.mem_filter.mp hp_rq'
    obtain ⟨hb12, _⟩ := (Bool.and_eq_true _ _).mp hb
    obtain ⟨_, hp_odd_b⟩ := (Bool.and_eq_true _ _).mp hb12
    exact Finset.mem_filter.mpr ⟨hp_icc, beq_iff_eq.mp hp_odd_b, hp_pr⟩
  have hcomp_sub : RQ_comp ⊆ P_fut.biUnion (fun q => RQ.filter (fun n => Nat.ble (q * q) n && (n % q == 0))) := by
    intro n hn
    obtain ⟨hn_rq, hnp⟩ := Finset.mem_filter.mp hn
    have hn_rq' : n ∈ smallRootSurvivorSetRQ Q lo hi := hn_rq
    obtain ⟨hn_icc, hb⟩ := Finset.mem_filter.mp hn_rq'
    obtain ⟨hb12, hn_surv_b⟩ := (Bool.and_eq_true _ _).mp hb
    obtain ⟨hn2_b, hn_odd_b⟩ := (Bool.and_eq_true _ _).mp hb12
    have hn2 : 2 ≤ n := Nat.ble_eq.mp hn2_b
    have hn_odd : n % 2 = 1 := beq_iff_eq.mp hn_odd_b
    have hn_surv_emp := Finset.eq_empty_iff_forall_notMem.mp (beq_iff_eq.mp hn_surv_b)
    have hn_hi : n ≤ hi := (Finset.mem_Icc.mp hn_icc).2
    have hc : CompositeKnowledgeRules.IsProperComposite n := ⟨hn2, hnp⟩
    obtain ⟨hq_pr, hq_le_cof, hq_isqrt⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor hc
    set q := LPFownershipRules.lpfOf n
    have hq_dvd : q ∣ n := Nat.minFac_dvd n
    have hq_sq : q * q ≤ n :=
      (Nat.mul_le_mul_left q hq_le_cof).trans (LPFownershipRules.lpfOf_mul_lpfCofactor n).le
    have hq_ne2 : q ≠ 2 := fun h2 => by
      have := Nat.mod_eq_zero_of_dvd (h2 ▸ hq_dvd); linarith
    have hq3 : 3 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_ne hq_pr.two_le hq_ne2.symm)
    have hq_det0 : (Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅) = true :=
      beq_iff_eq.mpr ((Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hq_pr.two_le).1.mp hq_pr)
    have hq_hit : (Nat.ble (q * q) n && (n % q == 0)) = true :=
      (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq.mpr hq_sq, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hq_dvd)⟩
    have hq_gt_Q : Q + 1 ≤ q := by
      by_contra hle
      exact hn_surv_emp q (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)⟩, hq_det0⟩, hq_hit⟩)
    have hq_le_hi : q ≤ Topologies.Domains.NaturalNumbers.isqrtExec hi := by
      apply hq_isqrt.trans
      rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
        Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
      exact Nat.sqrt_le_sqrt hn_hi
    have hq_ble2 : Nat.ble 2 q = true := Nat.ble_eq.mpr hq_pr.two_le
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_gt_Q, hq_le_hi⟩,
      (Bool.and_eq_true _ _).mpr ⟨hq_ble2, hq_det0⟩⟩,
      Finset.mem_filter.mpr ⟨hn_rq, hq_hit⟩⟩
  have hcomp_le : RQ_comp.card ≤ rawFutureStrikeBudgetTQ Q lo hi :=
    (Finset.card_le_card hcomp_sub).trans Finset.card_biUnion_le
  have hpr_le : RQ_pr.card ≤ ((Finset.Icc lo hi).filter (fun p => p % 2 = 1 ∧ Nat.Prime p)).card :=
    Finset.card_le_card hpr_sub
  exact Nat.sub_le_of_le_add (by linarith)

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
