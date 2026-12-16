import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.LegendreConicPairs.ParentSigns
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
variable {N x : ℕ}

/-- Only the short side of the reciprocal rectangle is read. -/
def oppositeMarks (x : ℕ) := (actualProperSources x).filter fun p => ¬ railAccept x p

/-- A long rejected factor would have a rejected factor on the other arm.
This assertion also applies before any small prime screen. -/
theorem short_acceptance (hx : x ∈ railRows N) :
    allAccepted x x ↔ oppositeMarks x = ∅ := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have h0 := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  constructor
  · intro ha
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    obtain ⟨hpr,_,hd⟩ := (proper_read_on_shell hi).mp hp
    exact hf (ha p (Nat.mem_primeFactors.mpr ⟨hpr,hd,h0.ne'⟩))
  intro hz
  have h (p : ℕ) (hp : p.Prime) (hd : p ∣ x) (hs : p ≤ N) : railAccept x p := by
    by_contra hh
    exact notMem_empty p (hz ▸ (show p ∈ oppositeMarks x from
      mem_filter.mpr ⟨(proper_read_on_shell hi).mpr ⟨hp,hs,hd⟩,hh⟩))
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rcases le_or_gt p N with hs|hs
  · exact h p hpr hd hs
  obtain ⟨u,he⟩ := hd
  have hu := Nat.pos_of_mul_pos_left (he ▸ h0 : 0 < p*u)
  have hl : u ≤ N := le_of_not_gt fun hg =>
    (show x < (N+1)*(N+1) by nlinarith only [(mem_Ioc.mp hi).2]).not_ge
      ((Nat.mul_le_mul hs hg).trans_eq he.symm)
  have hc : u.Coprime 6 := (rail_six_unit hr).of_dvd_left ⟨p,he.trans (mul_comm ..)⟩
  apply parent_return hr he
  refine (parent_product hr hu hc ?_).1
  intro q hq
  obtain ⟨hq,hqu,_⟩ := Nat.mem_primeFactors.mp hq
  exact h q hq (dvd_trans hqu ⟨p,he.trans (mul_comm ..)⟩) ((Nat.le_of_dvd hu hqu).trans hl)

def cubeFlag (x : ℕ) := ((Icc 2 x).filter fun p => Nat.Prime p ∧ x = p^3).Nonempty

instance cubeFlagRead (x : ℕ) : Decidable (cubeFlag x) := by
  unfold cubeFlag
  infer_instance

theorem lone_power (hx : x ∈ conicScreen N N.sqrt) (ho : x.primeFactors.card=1)
    (hn : ¬ x.Prime) : cubeFlag x := by
  obtain ⟨hr,hs⟩ := mem_filter.mp hx
  have hi := (mem_filter.mp hr).1
  obtain ⟨p,he⟩ := card_eq_one.mp ho
  have h : p ∈ x.primeFactors := by rw [he]; exact mem_singleton_self p
  obtain ⟨hp,hd,h0⟩ := Nat.mem_primeFactors.mp h
  let k := x.factorization p
  have hk : 0 < k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
    rw [Nat.support_factorization]; exact h))
  have hpow : p^k = x := by
    simpa only [Finsupp.prod,Nat.support_factorization,he,prod_singleton,k]
      using Nat.prod_factorization_pow_eq_self h0
  have hl : N.sqrt < p := lt_of_not_ge fun hh =>
    hs p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hh⟩,hp⟩) hd
  have hu : x < p^4 := by
    rw [show 4=2*2 by rfl,pow_mul]
    exact (show x < (N+1)^2 by nlinarith only [(mem_Ioc.mp hi).2]).trans_le
      (Nat.pow_le_pow_left ((Nat.lt_succ_sqrt' N).trans_le (Nat.pow_le_pow_left hl 2)) 2)
  have hk' : k < 4 := lt_of_not_ge fun hg =>
    hu.not_ge ((Nat.pow_le_pow_right hp.pos hg).trans_eq hpow)
  have h1 : k ≠ 1 := fun h => hn (by simpa [←hpow,h] using hp)
  have h2 : k ≠ 2 := fun h => (shell_bounds hi).2 p (by simpa [h,sq] using hpow)
  exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,Nat.le_of_dvd
    (Nat.zero_lt_of_lt (mem_Ioc.mp hi).1) hd⟩,hp,by rw [← hpow,show k=3 by interval_cases k <;> first | rfl | contradiction]⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
