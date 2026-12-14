import Goldbach.Research.PairedContinuation.CayleyShieldCensus
import Goldbach.Research.PairedContinuation.CayleyPeanoPromotion
import Goldbach.Research.CatalanCorrelatedOwners
import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

/-! Prefix-coset continuation of the full Cayley census at a prescribed target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CayleyShieldCensus

open FlickerFTDMTransmission (frameWinners)
open CatalanCorrelatedOwners (cleanJoint mem_cleanJoint)
open LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence
  (localRawShieldResidues localRawAntiShieldResidues)
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime primorialUpTo prime_dvd_primorialUpTo_iff)

/-- The two rays use homogeneous coordinates, including at a source dividing M. -/
theorem rawShieldRays {q : ℕ} (hq : 0 < q) (M r : ℕ) :
    r%q ∈ localRawShieldResidues M q ↔ (r : ZMod q) = M ∨ (r : ZMod q) = -M := by
  change (r%q ∈ (Finset.range q).filter (fun c => c = M%q ∨ c = (q-M%q)%q)) ↔ _
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mod_lt r hq, true_and]
  rw [← ZMod.natCast_eq_natCast_iff' r M q, ← ZMod.natCast_eq_natCast_iff' r (q-M%q) q,
    Nat.cast_sub (Nat.mod_lt M hq).le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

/-- The Cayley tangent tests both local masks when its denominator is invertible. -/
theorem shieldAngle {q : ℕ} [hq : Fact q.Prime] {M : ℕ} (hM : ¬q ∣ M) (r : ℕ) :
    let slope := (r : ZMod q) / (M : ZMod q)
    (r%q ∈ localRawShieldResidues M q ↔ slope = 1 ∨ slope = -1) ∧
    (r%q ∈ localRawAntiShieldResidues M q ↔ slope ≠ 1 ∧ slope ≠ -1) := by
  dsimp only
  have hu : (M : ZMod q) ≠ 0 := fun h => hM ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hit := rawShieldRays hq.out.pos M r
  simp only [localRawAntiShieldResidues, Finset.mem_sdiff, Finset.mem_range,
    Nat.mod_lt r hq.out.pos, true_and, hit, ne_eq, div_eq_iff hu, one_mul, neg_one_mul, not_or]

/-- First prime prefix at which both proper owners are present on this row. -/
def ownerThreshold (M a : ℕ) : ℕ := max a.minFac (2*M-a).minFac

def prefixCC (M z : ℕ) : Finset ℕ :=
  (bothComposite M).filter (fun a => ownerThreshold M a ≤ z)

/-- A placed row stays credited at every later prefix of the same target. -/
theorem monotonePrefix (M : ℕ) {z z' : ℕ} (hz : z ≤ z') :
    prefixCC M z ⊆ prefixCC M z' := by
  intro a ha
  obtain ⟨hc, ht⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hc, ht.trans hz⟩

/-- All prefix primes clear on the primitive rows of every target divisible
by the prefix primorial. Any composite credits there require a later owner. -/
theorem prefixEmptyOnPrimorial {M z : ℕ} (hW : primorialUpTo z ∣ 2*M) :
    prefixCC M z = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hc, ht⟩ := Finset.mem_filter.mp ha
  have hr := (Finset.mem_filter.mp hc).1
  have hl := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
  have hp := Nat.minFac_prime (show a ≠ 1 by linarith)
  have hz : a.minFac ≤ z := (le_max_left _ _).trans ht
  have hd := ((prime_dvd_primorialUpTo_iff hp).mpr hz).trans hW
  exact (targetDivisorsClear hr hp hd).1 (Nat.minFac_dvd a)

/-- Actual square-onset pulses on the lower address and its reflection.
The clean joint cell keeps the first owner on each endpoint. -/
theorem prefixFlickerCells {M a : ℕ} (ha : a ∈ primitiveRows M) (A z : ℕ) :
    a ∈ prefixCC M z ↔ ∃ p ∈ derivedGeneratorFinset z, ∃ q ∈ derivedGeneratorFinset z,
      a ∈ cleanJoint A (2*M) (primitiveRows M) p q := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
  have hu : 2 ≤ 2*M-a := Nat.le_sub_of_add_le (by linarith)
  constructor
  · intro h
    obtain ⟨hc,hz⟩ := Finset.mem_filter.mp h
    obtain ⟨_,hlc,huc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hpz,hqz⟩ := max_le_iff.mp hz
    have hp := Nat.minFac_prime (show a ≠ 1 by linarith)
    have hq := Nat.minFac_prime (show 2*M-a ≠ 1 by linarith)
    exact ⟨_,mem_derivedGeneratorFinset_iff_prime.mpr ⟨hpz,hp⟩,
      _,mem_derivedGeneratorFinset_iff_prime.mpr ⟨hqz,hq⟩,
      (mem_cleanJoint hp hq hl hu).mpr ⟨ha,⟨hlc,rfl⟩,huc,rfl⟩⟩
  · rintro ⟨p,hp,q,hq,h⟩
    obtain ⟨hpz,hpp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hp
    obtain ⟨hqz,hqp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hq
    obtain ⟨_,⟨hlc,hlp⟩,huc,huq⟩ := (mem_cleanJoint hpp hqp hl hu).mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,hlc,huc⟩,
      max_le (hlp ▸ hpz) (huq ▸ hqz)⟩

/-- Consecutive primes promote the entire CC set by a disjoint union at the
same target. The new rows have the incoming prime as their larger first owner. -/
theorem successivePrefix (stage : PnPlusOneEvolutionStep) (M : ℕ) :
    let fresh := (bothComposite M).filter (fun a => ownerThreshold M a = stage.p_after)
    prefixCC M stage.p_after = prefixCC M stage.p_next ∪ fresh ∧
    Disjoint (prefixCC M stage.p_next) fresh := by
  dsimp only
  have hlt := stage.h_lt
  constructor
  · ext a
    simp only [prefixCC, Finset.mem_filter, Finset.mem_union]
    by_cases hc : a ∈ bothComposite M
    · simp only [hc, true_and]
      have hb := (Finset.mem_filter.mp hc).1
      obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
      have hp : (ownerThreshold M a).Prime := by
        unfold ownerThreshold
        rcases le_total a.minFac (2*M-a).minFac with h | h
        · rw [max_eq_right h]
          have hu : 2 ≤ 2*M-a := Nat.le_sub_of_add_le (by linarith)
          exact Nat.minFac_prime (by linarith)
        · rw [max_eq_left h]
          exact Nat.minFac_prime (by linarith)
      constructor
      · intro he
        by_cases h : ownerThreshold M a ≤ stage.p_next
        · exact Or.inl h
        · exact Or.inr (he.eq_or_lt.resolve_right fun hb => stage.h_adj _ (Nat.lt_of_not_le h) hb hp)
      · rintro (h | h)
        · exact h.trans hlt.le
        · exact le_of_eq h
    · simp [hc]
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    rw [h2] at h1
    exact hlt.not_ge h1

/-- For each prescribed target a finite square-root stop already includes
every CC row. All longer prefixes give exactly the same CC set at that target. -/
theorem completePrefix {M z : ℕ} (hz : (2*M-2).sqrt ≤ z) :
    prefixCC M z = bothComposite M := by
  apply Finset.filter_true_of_mem
  intro a ha
  obtain ⟨hr,hlc,huc⟩ := Finset.mem_filter.mp ha
  obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1
  have cap {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ 2*M-2) (hc : ¬n.Prime) : n.minFac ≤ z := by
    apply le_trans (Nat.le_sqrt.mpr ?_) hz
    simpa only [sq] using (Nat.minFac_sq_le_self (by linarith) hc).trans hb
  exact max_le (cap hl (Nat.le_sub_of_add_le (by linarith)) hlc)
    (cap (Nat.le_sub_of_add_le (by linarith)) (Nat.sub_le_sub_left hl (2*M)) huc)

private theorem primeSupplyAsRange {M : ℕ} (hM : 2 ≤ M) :
    derivedGeneratorFinset (2*M-2) = (Finset.range (2*M-1)).filter Nat.Prime := by
  have hsub : 2*M-1 = (2*M-2)+1 := by
    have h2 : 2 ≤ 2*M := by linarith
    have h := Nat.sub_add_cancel h2
    exact Nat.sub_eq_of_eq_add (by linarith)
  ext p
  rw [mem_derivedGeneratorFinset_iff_prime, Finset.mem_filter, Finset.mem_range, hsub,
    Nat.lt_succ_iff]

/-- Each distinct physical overlap credits one pair in the lower bound. -/
theorem prefixPairCountLowerBound {A M : ℕ} (hA : 0 < A) (hM : 2 ≤ M) (z : ℕ) :
    (derivedGeneratorFinset (2*M-2)).card + (prefixCC M z).card ≤
    ((frameWinners A (2*M)).filter (· < M)).card + (primitiveRows M).card +
      (2*M).primeFactors.card := by
  rw [primeSupplyAsRange hM, offDiagonalCensus hA hM]
  exact Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset _ _)) _

/-- Exact equivalence for off-diagonal existence, expressed only with prime
generators and placed CC credit on the right. The witness for z may depend on M. -/
theorem prefixCertificateIff {A M : ℕ} (hA : 0 < A) (hM : 2 ≤ M) :
    ((frameWinners A (2*M)).filter (· < M)).Nonempty ↔
    ∃ z, (primitiveRows M).card + (2*M).primeFactors.card <
      (derivedGeneratorFinset (2*M-2)).card + (prefixCC M z).card := by
  rw [primeSupplyAsRange hM]
  constructor
  · intro h
    refine ⟨(2*M-2).sqrt, ?_⟩
    rw [completePrefix le_rfl]
    have hc := offDiagonalCensus hA hM
    have hpos := Finset.card_pos.mpr h
    linarith
  · rintro ⟨z,h⟩
    exact winnerOfPlacedOverlap hA hM _ (Finset.filter_subset _ _) h

/-- All translates of a prefix coset have the same raw divisibility pulses.
A raw source is harmless precisely when it equals the actual translated endpoint. -/
theorem primorialCopyClear {z n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    earlierOwnersClear (primorialUpTo z) (z+1) (n+t*primorialUpTo z) ↔
    ∀ p ≤ z, p.Prime → p ∣ n → p = n+t*primorialUpTo z := by
  rw [earlierOwnersClear_iff (hn.trans (Nat.le_add_right n (t*primorialUpTo z)))]
  have period {p : ℕ} (hp : p.Prime) (hz : p ≤ z) : p ∣ t*primorialUpTo z :=
    ((prime_dvd_primorialUpTo_iff hp).mpr hz).trans (dvd_mul_left _ _)
  constructor
  · intro clear p hz hp hd
    exact clear p (Nat.lt_succ_of_le hz) hp (dvd_add hd (period hp hz))
  · intro clear p hlt hp hd
    have hz : p ≤ z := Nat.le_of_lt_succ hlt
    have orig : p ∣ n := by simpa using Nat.dvd_sub hd (period hp hz)
    exact clear p hz hp orig

/-- Both endpoint masks replay on every translated physical pair past the
prefix's last prime seed. The target advances by the sum of the two shifts. -/
theorem reflectedCosetReplay {z E a : ℕ} (ha : 2 ≤ a) (hm : a ≤ E/2) (hz : z < a)
    (t u : ℕ) :
    let W := primorialUpTo z
    let E' := E+(t+u)*W
    let a' := a+t*W
    (earlierOwnersClear W (z+1) a' ↔ earlierOwnersClear W (z+1) a) ∧
    (earlierOwnersClear W (z+1) (E'-a') ↔ earlierOwnersClear W (z+1) (E-a)) := by
  dsimp only
  have replay {n : ℕ} (hn : 2 ≤ n) (hzn : z < n) (k : ℕ) :
      earlierOwnersClear (primorialUpTo z) (z+1) (n+k*primorialUpTo z) ↔
      earlierOwnersClear (primorialUpTo z) (z+1) n := by
    rw [primorialCopyClear hn, earlierOwnersClear_iff hn]
    constructor
    · intro clear p hlt hp hd
      have hle : p ≤ z := Nat.le_of_lt_succ hlt
      exact absurd (clear p hle hp hd)
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hle hzn)
          (Nat.le_add_right n (k*primorialUpTo z))))
    · intro clear p hle hp hd
      exact absurd (clear p (Nat.lt_succ_of_le hle) hp hd)
        (Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hzn))
  have h2le : 2*a ≤ E := (Nat.mul_le_mul_left 2 hm).trans (Nat.mul_div_le E 2)
  have haE : a ≤ E := by linarith
  have hlo_hi : a ≤ E-a := Nat.le_sub_of_add_le (by linarith)
  have upper : E+(t+u)*primorialUpTo z-(a+t*primorialUpTo z) = E-a+u*primorialUpTo z := by
    rw [Nat.add_mul, Nat.add_comm (t*primorialUpTo z) (u*primorialUpTo z), ← Nat.add_assoc,
      Nat.add_sub_add_right, Nat.sub_add_comm haE]
  rw [upper]
  exact ⟨replay ha hz t, replay (ha.trans hlo_hi) (Nat.lt_of_lt_of_le hz hlo_hi) u⟩

/-- All old-owner-clear slots of any actual primorial copy, with both prime-self
rescues. The square horizon is checked at the upper endpoint of each row. -/
theorem winnerSetOnCopy (s : PnPlusOneEvolutionStep) (T : Finset ℕ) (t E : ℕ)
    (bank : ∀ i ∈ T, let a := s.W_n*t+i
      i < s.W_n ∧ 2 ≤ a ∧ a ≤ E/2 ∧ E-a < s.p_after^2 ∧
      earlierOwnersClear s.W_n s.p_next a ∧ earlierOwnersClear s.W_n s.p_next (E-a)) :
    T.filter (fun i => s.W_n*t+i ∈ frameWinners s.W_n E) =
    T.filter (fun i => let a := s.W_n*t+i
      (a = s.p_next ∨ (s.W_n : ZMod s.p_next)*t+i ≠ 0) ∧
      (E-a = s.p_next ∨ (E : ZMod s.p_next)-((s.W_n : ZMod s.p_next)*t+i) ≠ 0)) := by
  apply Finset.filter_congr
  intro i hi
  obtain ⟨_,ha,hm,hs,hl,hu⟩ := bank i hi
  exact final_copy_row s ((Nat.zero_lt_two).trans_le s.hW_pos) ha hm hs hl hu

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CayleyShieldCensus
