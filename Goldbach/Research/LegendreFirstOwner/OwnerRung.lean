import Goldbach.Research.LegendreKorialRows.KorialRows
import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import LimitsAndBounds.LPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b p x y k P L M a d j : ℕ}
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
open LimitsAndBounds.LPFownershipRules PowerBitmapAndBackfillClock CubicRSCTrapezoidGrammar

def liveFiber (N b p : ℕ) :=
  sameArmLPFSlice (bundleRows N b) (gapPrimes b N) p

theorem live_fiber_exact (hp : p ∈ gapPrimes b N) :
    liveFiber N b p = (bundleRows N (p-1)).filter (p ∣ ·) := by
  obtain ⟨hi,hpr⟩ := mem_filter.mp hp
  obtain ⟨hb,hn⟩ := mem_Ioc.mp hi
  ext x
  simp only [liveFiber,sameArmLPFSlice,bundleRows,mem_filter]
  constructor
  · rintro ⟨⟨hs,hq⟩,hd,_,hu⟩
    refine ⟨⟨hs,above_bank_iff.mpr fun q hq' hdiv => ?_⟩,hd⟩
    have ht : b < q := above_bank_iff.mp hq q hq' hdiv
    apply Nat.sub_lt_left_of_lt_add (by linarith)
    by_contra! hr
    exact hu q (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,by linarith⟩,hq'⟩) (by linarith) hdiv
  rintro ⟨⟨hi,hq⟩,hd⟩
  have hm := above_bank_iff.mp hq
  refine ⟨⟨hi,above_bank_iff.mpr fun q hq' h => (Nat.le_sub_one_of_lt hb).trans_lt
    (hm q hq' h)⟩,hd,(Nat.mul_le_mul hn hn).trans (mem_Ioc.mp hi).1.le,?_⟩
  exact fun q ht h hdq => (hm q (mem_filter.mp ht).2 hdq).not_ge (Nat.le_sub_one_of_lt h)

theorem live_fiber_owner (hp : p ∈ gapPrimes b N) (hx : x ∈ liveFiber N b p) :
    x ∈ bundleRows N b ∧ lpfOf x = p ∧ x = p*lpfCofactor x := by
  have h0 := (mem_filter.mp hx).1
  rw [live_fiber_exact hp] at hx
  obtain ⟨hc,hd⟩ := mem_filter.mp hx
  have ht : 1 < x := by
    have hi := (mem_Ioc.mp (mem_filter.mp hc).1).1
    have hw := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hu := (mem_filter.mp hp).2.two_le
    nlinarith
  have he := above_bank_iff.mp (mem_filter.mp hc).2 _ (Nat.minFac_prime ht.ne') (Nat.minFac_dvd x)
  have hl : lpfOf x = p := le_antisymm (Nat.minFac_le_of_dvd (mem_filter.mp hp).2.two_le hd)
    (le_of_not_gt fun h => he.not_ge (Nat.le_sub_one_of_lt h))
  exact ⟨h0,hl,by rw [←hl,lpfOf_mul_lpfCofactor]⟩

theorem live_rung_tick (hp : p ∈ gapPrimes b N) :
    (bundleRows N p).card + (liveFiber N b p).card = (bundleRows N (p-1)).card := by
  have hp' := (mem_filter.mp hp).2
  have he : bundleRows N p = (bundleRows N (p-1)).filter (fun x => ¬p ∣ x) := by
    ext x
    simp only [bundleRows,mem_filter,above_bank_iff]
    constructor
    · rintro ⟨hi,hs⟩
      exact ⟨⟨hi,fun q h hd => (Nat.sub_le ..).trans_lt (hs q h hd)⟩,
        fun hd => (lt_irrefl p) (hs p hp' hd)⟩
    rintro ⟨⟨hi,hs⟩,hd⟩
    refine ⟨hi,fun q h hq => ?_⟩
    have hf : p ≤ q := le_of_not_gt (fun hu => (hs q h hq).not_ge (Nat.le_sub_one_of_lt hu))
    exact lt_of_le_of_ne hf (fun eq => hd (eq ▸ hq))
  rw [he,live_fiber_exact hp,add_comm,card_filter_add_card_filter_not]

theorem live_rung_skip (hp : ¬p.Prime) :
    bundleRows N (p-1) = bundleRows N p := by
  ext x
  simp only [bundleRows,mem_filter,above_bank_iff]
  apply and_congr_right
  intro _
  exact ⟨fun h q hq hd => lt_of_le_of_ne
    (le_of_not_gt fun hu => (h q hq hd).not_ge (Nat.le_sub_one_of_lt hu))
    (fun he => hp (he.symm ▸ hq)), fun h q hq hd => (Nat.sub_le ..).trans_lt (h q hq hd)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
