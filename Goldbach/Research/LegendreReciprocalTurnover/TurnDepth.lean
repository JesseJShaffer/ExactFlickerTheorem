import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalDepthRead
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreWaveSurvival.CofactorRankWitness

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge

def struckLabels (S : Finset ℕ) (x : ℕ) := S.filter (· ∣ x)
def unstruck (A S : Finset ℕ) := A.filter (fun x => (struckLabels S x).card = 0)

variable {N x b k t r n W : ℕ} {S : Finset ℕ}

theorem generated_tile_cut (hb : N.sqrt ≤ (generatedStage n).bankLead)
    (hx : t*W+r ∈ shellSet N) :
    tileValue N (t*W+r) =
      if (∏ p ∈ bankStrikes n N.sqrt W t r, p ^ vpNat p (t*W+r)) ≤ N then
        lateValue N (t*W+r) else 0 := by
  rw [tileValue,bank_generated_read hb (Nat.one_le_of_lt (mem_Ioc.mp hx).1)]

theorem struck_prefix_bound (hx : x ∈ shellSet N) (hs : S ⊆ gapPrimes b N.sqrt) :
    let T := struckLabels S x
    bigOmega (∏ p ∈ T, p) = T.card ∧
    (b+1)^T.card ≤ ∏ p ∈ T, p ∧ (∏ p ∈ T, p) ∣ bankPart N.sqrt x := by
  intro T
  have h (p : ℕ) (hp : p ∈ T) : p.Prime ∧ b < p ∧ p ≤ N.sqrt ∧ p ∣ x := by
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨he,pp⟩ := mem_filter.mp (hs hp)
    exact ⟨pp,(mem_Ioc.mp he).1,(mem_Ioc.mp he).2,hd⟩
  refine ⟨source_set_rank T (fun p hp => (h p hp).1),?_,?_⟩
  · simpa only [prod_const] using (prod_le_prod (s := T) (f := fun _ => b+1)
      (g := fun i => i) fun i hi => (show b+1 ≤ i from (h i hi).2.1))
  have h1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hD : 0 < bankPart N.sqrt x := Nat.pos_of_dvd_of_pos (bank_dvd _ h1) h1
  have ht : T ⊆ (bankPart N.sqrt x).primeFactors := by
    intro p hp
    obtain ⟨pp,_,hu,hd⟩ := h p hp
    exact Nat.mem_primeFactors.mpr ⟨pp,(bank_support h1 pp).mpr ⟨hd,hu⟩,hD.ne'⟩
  exact (prod_dvd_prod_of_subset _ _ (fun i => i) ht).trans (Nat.prod_primeFactors_dvd _)

/-- Arbitrary root order. Distinct strikes give a sufficient cut even
    when the actual power product reaches the cut earlier. -/
theorem tile_depth (hx : x ∈ shellSet N) (hs : S ⊆ gapPrimes b N.sqrt)
    (hk : N < (b+1)^k) (hv : tileValue N x ≠ 0) :
    (struckLabels S x).card < k := by
  obtain ⟨_,hl,hd⟩ := struck_prefix_bound hx hs
  have ht : bankPart N.sqrt x ≤ N := le_of_not_gt fun h =>
    hv (by rw [tileValue,ite_eq_right h.not_ge])
  have h1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hD : 0 < bankPart N.sqrt x := Nat.pos_of_dvd_of_pos (bank_dvd _ h1) h1
  exact lt_of_not_ge fun he => hk.not_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos b) he).trans (hl.trans ((Nat.le_of_dvd hD hd).trans ht)))

theorem head_transfer (A : Finset ℕ) (hb : b ≤ N.sqrt) :
    unstruck (A.filter (isZRough b)) (gapPrimes b N.sqrt) = A.filter (isZRough N.sqrt) := by
  apply Finset.ext
  intro u
  rw [unstruck,mem_filter]
  simp only [struckLabels,card_eq_zero,eq_empty_iff_forall_notMem,
    mem_filter,above_bank_iff,gapPrimes,mem_Ioc]
  constructor
  · rintro ⟨⟨hw,hh⟩,hu⟩
    exact ⟨hw,fun p hp hd => lt_of_not_ge fun h => hu p ⟨⟨⟨hh p hp hd,h⟩,hp⟩,hd⟩⟩
  rintro ⟨hw,hh⟩
  exact ⟨⟨hw,fun p hp hd => hb.trans_lt (hh p hp hd)⟩,fun p hp =>
    (hh p hp.1.2 hp.2).not_ge hp.1.1.2⟩

theorem terminal_tile_read (hx : x ∈ shellSet N) (ho : Odd x)
    (hr : isZRough N.sqrt x) :
    tileValue N x = if x.Prime then 1 else 0 := by
  have hh := terminal_read hx ho hr
  have hn : bankPart N.sqrt x ≠ x := by
    intro h
    have hn := (shell_bounds hx).1
    have hp := Nat.minFac_prime (show x ≠ 1 by linarith)
    have hv := Nat.minFac_dvd x
    exact (above_bank_iff.mp hr _ hp hv).not_ge
      ((bank_support (by linarith : 1 ≤ x) hp).mp (by rwa [h])).2
  rwa [signed_bank_partition hx,ite_eq_right hn,add_zero] at hh

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
