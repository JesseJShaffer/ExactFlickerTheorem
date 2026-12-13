module

public import PrimeSourcePhaseEnvelope
public import WaveCofactorMeanBalance
public import Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

@[expose] public section

def physicalDivisorCarry (L H d : ℕ) : ℚ :=
  (((L % d : ℕ) : ℚ) - ((L + H) % d : ℕ)) / d

def sharedBankSignedError (S : Finset ℕ) (L H a b : ℕ) : ℚ :=
  ((∑ p ∈ primeSourceClip a b, (sieveCoprimeCount S (L / p) ((L + H) / p) : ℚ)) -
    (H : ℚ) * sieveDensity S * primeSourceReciprocalMass a b) -
  ((sieveCoprimeCount S L (L + H) : ℚ) - (H : ℚ) * sieveDensity S)

def sharedPredecessorBank (K : ℕ) : Finset ℕ :=
  (Finset.Icc 2 K).filter Nat.Prime

/-- Above the shared cutoff, the actual Tail 4 predecessor waveform is
the same bank at every lifted source. The square birth lies below the clip. -/
theorem wave_cofactor_cell_card_eq_shared_bank {W K L U p : ℕ}
    (hW : 0 < W) (hp : p.Prime) (hK : K < p) (hLU : L ≤ U)
    (hbirth : p * p ≤ L) (hhead : ∀ r ∈ W.primeFactors, r ≤ K) :
    (waveCofactorCell W K (L + 1) U p).card =
      sieveCoprimeCount (sharedPredecessorBank K) (L / p) (U / p) := by
  have hp' : K ≤ p - 1 := Nat.le_sub_of_add_le hK
  have hbank : waveCofactorPrefixBank W K p = sharedPredecessorBank K := by
    rw [waveCofactorPrefixBank, min_eq_left hp']
    apply Finset.union_eq_right.mpr
    intro r hr
    obtain ⟨hrp, _, _⟩ := Nat.mem_primeFactors.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.two_le, hhead r hr⟩, hrp⟩
  have hpL := (Nat.le_div_iff_mul_le hp.pos).mpr hbirth
  have hclip : waveCofactorLowerClip L U p = L / p := by
    unfold waveCofactorLowerClip
    rw [max_eq_left ((Nat.sub_le p 1).trans hpL), min_eq_right (Nat.div_le_div_right hLU)]
  rw [wave_cofactor_cell_eq_prefix_filter hW hp, hclip, hbank]
  unfold sieveCoprimeCount
  congr 1

theorem wave_source_debit_eq_shared_bank {W q K L U a b : ℕ}
    (hW : 0 < W) (hK : K ≤ a) (hq : q ≤ a) (hLU : L ≤ U)
    (hbirth : b * b ≤ L) (hb : b ≤ Nat.sqrt U)
    (hhead : ∀ r ∈ W.primeFactors, r ≤ K) :
    waveSourceBandDebit W q K L U a b =
      ∑ p ∈ primeSourceClip a b, sieveCoprimeCount (sharedPredecessorBank K) (L / p) (U / p) := by
  have hsrc : (waveCofactorSources W q U).filter (fun p => a < p ∧ p ≤ b) =
      primeSourceClip a b := by
    ext p
    simp only [waveCofactorSources, primeSourceClip, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hp, _⟩, ha, hpb⟩
      exact ⟨⟨ha, hpb⟩, hp⟩
    · rintro ⟨⟨ha, hpb⟩, hp⟩
      have hcop : Nat.Coprime p W := by
        rw [hp.coprime_iff_not_dvd]
        intro hd
        exact (not_le_of_gt (lt_of_le_of_lt hK ha))
          (hhead p (Nat.mem_primeFactors.mpr ⟨hp, hd, hW.ne'⟩))
      exact ⟨⟨⟨hq.trans ha.le, hpb.trans hb⟩, hp, hcop⟩, ha, hpb⟩
  rw [waveSourceBandDebit, hsrc]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hspan, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpa, hpb⟩ := Finset.mem_Ioc.mp hspan
  exact wave_cofactor_cell_card_eq_shared_bank hW hpr (lt_of_le_of_lt hK hpa)
    hLU ((Nat.mul_le_mul hpb hpb).trans hbirth) hhead

/-- The supply term is the square-clipped head carrier after exactly
the same bank is applied to its physical addresses. -/
theorem wave_screened_supply_eq_shared_bank {W K L U : ℕ}
    (hL : 1 ≤ L) (hhead : ∀ r ∈ W.primeFactors, r ≤ K) (hW : 0 < W) :
    ((waveCofactorCarrier W (L + 1) U).filter (fun x => K < x.minFac)).card =
      sieveCoprimeCount (sharedPredecessorBank K) L U := by
  unfold sieveCoprimeCount
  congr 1
  ext x
  simp only [waveCofactorCarrier, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  constructor
  · rintro ⟨⟨⟨hx, hu⟩, _⟩, hclear⟩
    refine ⟨⟨hx, hu⟩, fun p hp hd => ?_⟩
    obtain ⟨hspan, hpr⟩ := Finset.mem_filter.mp hp
    exact (not_le_of_gt hclear)
      ((Nat.minFac_le_of_dvd hpr.two_le hd).trans (Finset.mem_Icc.mp hspan).2)
  · rintro ⟨⟨hx, hu⟩, hclear⟩
    have hx1 : x ≠ 1 := ne_of_gt (hL.trans_lt hx)
    have hmin : K < x.minFac := by
      by_contra! hk
      exact hclear x.minFac (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Nat.minFac_prime hx1).two_le, hk⟩, Nat.minFac_prime hx1⟩)
        (Nat.minFac_dvd x)
    have hcop : x.Coprime W := by
      by_contra hnot
      obtain ⟨p, hp, hpx, hpW⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      exact (not_le_of_gt hmin) ((Nat.minFac_le_of_dvd hp.two_le hpx).trans
        (hhead p (Nat.mem_primeFactors.mpr ⟨hp, hpW, hW.ne'⟩)))
    exact ⟨⟨⟨hx, hu⟩, hcop⟩, hmin⟩

private theorem bank_count_expansion (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (l u : ℕ) (hlu : l ≤ u) :
    (sieveCoprimeCount S l u : ℚ) =
      ∑ t ∈ S.powerset, (-1 : ℚ) ^ t.card *
        (((u / ∏ p ∈ t, p : ℕ) : ℚ) - ((l / ∏ p ∈ t, p : ℕ) : ℚ)) := by
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_sub] using
    congrArg (Int.cast (R := ℚ)) (sieveCoprimeCount_eq_inclusionExclusion S hS l u hlu)

private theorem bank_density_expansion (S : Finset ℕ) :
    sieveDensity S = ∑ t ∈ S.powerset, (-1 : ℚ) ^ t.card / ((∏ p ∈ t, p : ℕ) : ℚ) := by
  unfold sieveDensity
  calc
    _ = ∏ p ∈ S, (-(1 / (p : ℚ)) + 1) := Finset.prod_congr rfl fun _ _ => by ring
    _ = ∑ t ∈ S.powerset, (∏ p ∈ t, -(1 / (p : ℚ))) * (∏ p ∈ S \ t, (1 : ℚ)) :=
      Finset.prod_add _ _ S
    _ = _ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_div_distrib,
        Finset.prod_const_one, mul_one_div, Nat.cast_prod]

private theorem shared_bank_source_count (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (L H a b : ℕ) :
    (∑ p ∈ primeSourceClip a b, (sieveCoprimeCount S (L / p) ((L + H) / p) : ℚ)) =
      ∑ t ∈ S.powerset, (-1 : ℚ) ^ t.card *
        (primeSourceLiftedCount L (L + H) a b (∏ p ∈ t, p) : ℚ) := by
  simp_rw [bank_count_expansion S hS _ _ (Nat.div_le_div_right (Nat.le_add_right L H))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [primeSourceLiftedCount, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right L H))]
  simp only [Nat.div_div_eq_div_mul]

/-- Source debit and physical supply use identical divisors of the bank.
The source pulse is read at the lifted modulus on both endpoints. -/
theorem shared_bank_signed_error_eq_carries (S : Finset ℕ) (L H a b : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    sharedBankSignedError S L H a b =
      ∑ t ∈ S.powerset, (-1 : ℚ) ^ t.card *
        (primeSourceModulusCarry L H a b (∏ p ∈ t, p) -
          physicalDivisorCarry L H (∏ p ∈ t, p)) := by
  have hsupply := sieveCoprimeCount_centered_divisor_identity S hS L (L + H)
    (Nat.le_add_right L H)
  simp only [Nat.add_sub_cancel_left] at hsupply
  have hsupply' : (sieveCoprimeCount S L (L + H) : ℚ) - (H : ℚ) * sieveDensity S =
      ∑ t ∈ S.powerset, (-1 : ℚ) ^ t.card * physicalDivisorCarry L H (∏ p ∈ t, p) := by
    rw [mul_comm (H : ℚ), hsupply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [physicalDivisorCarry, Nat.cast_prod, sub_div]
  have hmain :
      (∑ t ∈ S.powerset, (-1 : ℚ) ^ t.card *
        ((H : ℚ) / (∏ p ∈ t, p : ℕ) * primeSourceReciprocalMass a b)) =
      (H : ℚ) * sieveDensity S * primeSourceReciprocalMass a b := by
    rw [bank_density_expansion, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  unfold sharedBankSignedError
  rw [hsupply', shared_bank_source_count S hS L H a b]
  have hweighted (t : Finset ℕ) (ht : t ∈ S.powerset) :
      (-1 : ℚ) ^ t.card * (primeSourceLiftedCount L (L + H) a b (∏ p ∈ t, p) : ℚ) =
        (-1 : ℚ) ^ t.card *
          ((H : ℚ) / (∏ p ∈ t, p : ℕ) * primeSourceReciprocalMass a b) +
        (-1 : ℚ) ^ t.card * primeSourceModulusCarry L H a b (∏ p ∈ t, p) := by
    have hd : 0 < ∏ p ∈ t, p :=
      Finset.prod_pos fun p hp => (hS p (Finset.mem_powerset.mp ht hp)).pos
    rw [prime_source_lifted_count_signed L H a b hd, mul_add]
  rw [Finset.sum_congr rfl hweighted, Finset.sum_add_distrib, hmain, add_sub_cancel_left,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [mul_sub]

/-- For a bank divisor above the cut, every physical hit occurs on
the short reciprocal coordinate of its lifted quotient cell. -/
theorem lifted_large_divisor_quotient_bound {L U p d Q v : ℕ}
    (hp : 0 < p) (hcut : Q < d) (hlo : L < p * d * v) (hhi : p * d * v ≤ U) :
    v ∈ Finset.Icc 1 (U / (p * (Q + 1))) := by
  have hpos : 0 < v := Nat.pos_of_ne_zero fun hv => by simp [hv] at hlo
  refine Finset.mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le (Nat.mul_pos hp (Nat.succ_pos Q))).mpr ?_⟩
  rw [mul_comm v]
  exact (Nat.mul_le_mul_right v (Nat.mul_le_mul_left p hcut)).trans hhi

/-- Reverse the order of reading the bank divisors and their physical
cofactor positions, with the short reciprocal horizon built in. -/
theorem lifted_large_divisor_dual_sum (S : Finset ℕ) (L U p Q : ℕ)
    (hp : 0 < p) (hlu : L ≤ U) :
    (∑ t ∈ S.powerset.filter (fun t => Q < ∏ s ∈ t, s),
      (-1 : ℤ) ^ t.card *
        (((U / (p * ∏ s ∈ t, s) : ℕ) : ℤ) - ((L / (p * ∏ s ∈ t, s) : ℕ) : ℤ))) =
      ∑ v ∈ Finset.Icc 1 (U / (p * (Q + 1))),
        ∑ t ∈ S.powerset.filter (fun t => Q < ∏ s ∈ t, s),
          if L < p * (∏ s ∈ t, s) * v ∧ p * (∏ s ∈ t, s) * v ≤ U
          then (-1 : ℤ) ^ t.card else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  let d := ∏ s ∈ t, s
  have hcut : Q < d := (Finset.mem_filter.mp ht).2
  have hpd : 0 < p * d := Nat.mul_pos hp (Nat.zero_le Q |>.trans_lt hcut)
  have hclip : Finset.Ioc (L / (p * d)) (U / (p * d)) =
      (Finset.Icc 1 (U / (p * (Q + 1)))).filter
        (fun v => L < p * d * v ∧ p * d * v ≤ U) := by
    ext v
    rw [Finset.mem_Ioc, Finset.mem_filter, Nat.div_lt_iff_lt_mul hpd, Nat.le_div_iff_mul_le hpd,
      mul_comm v]
    exact ⟨fun h => ⟨lifted_large_divisor_quotient_bound hp hcut h.1 h.2, h⟩, And.right⟩
  rw [← Finset.sum_filter, ← hclip, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc,
    Nat.cast_sub (Nat.div_le_div_right hlu), mul_comm]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
