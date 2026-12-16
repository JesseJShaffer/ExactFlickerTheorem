import TierDigits
import TierThreshold
import PowerSubsets
import PowerGuard
import MirrorDigits
import MirrorInterior
import MirrorQuadratic
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

open PowerBitmapAndBackfillClock

theorem distinct_odd_heights (hx : x ∈ shellSet N) (hw : 2 ≤ smallOmega x)
    (ho : Odd (smallOmega x)) :
    ∃ p ∈ primeDivisorSupport x, ∃ q ∈ primeDivisorSupport x,
      oddHeight N (sourcePower x p) ≠ oddHeight N (sourcePower x q) := by
  obtain ⟨j,hj⟩ := ho
  have h1 : 1 ≤ j := by linarith
  obtain ⟨p,hp,q,hq,hl,hu⟩ := block_extrema hx (by linarith)
  have hv := Nat.zero_lt_of_lt (mem_Ioc.mp hx).1
  have hn := hv.trans_le (mem_Ioc.mp hx).2
  rw [hj] at hl hu
  have h := (odd_height_hit h1 (source_power_born hv hp).1 hn).mpr
    (hl.trans (mem_Ioc.mp hx).2)
  exact ⟨p,hp,q,hq,fun he => hu.not_ge
    ((odd_height_hit h1 (source_power_born hv hq).1 hn).mp (h.trans he.le))⟩

theorem two_occupied_tiers (hb : 1 ≤ b) (hx : x ∈ headRows N b)
    (hp : p ∈ primeDivisorSupport x) (hq : q ∈ primeDivisorSupport x)
    (hne : oddHeight N (sourcePower x p) ≠ oddHeight N (sourcePower x q)) :
    tierProduct N b x = 0 := by
  have hi := (mem_filter.mp hx).1
  have hz (r : ℕ) (hr : r ∈ primeDivisorSupport x)
      (hs : sourceProduct x (tierBlocks N x (oddHeight N (sourcePower x r))) ≤ N) :
      tierProduct N b x = 0 := by
    have hm := mem_Icc.mpr ⟨Nat.zero_le _,odd_height_bound hb hx hr⟩
    exact prod_eq_zero hm (by
      rw [tier_short_complete hi hs]
      exact prod_eq_zero (show r ∈ tierBlocks N x _ from mem_filter.mpr ⟨hr,rfl⟩) (by norm_num))
  exact (tier_other_side hi hne).elim (hz p hp) (hz q hq)

theorem one_occupied_tier (hb : 1 ≤ b) (hx : x ∈ headRows N b)
    (hp : p ∈ primeDivisorSupport x)
    (he : ∀ q ∈ primeDivisorSupport x, oddHeight N (sourcePower x p) =
        oddHeight N (sourcePower x q)) : tierProduct N b x = mirrorPhase N x := by
  have hi := (mem_filter.mp hx).1
  let i := oddHeight N (sourcePower x p)
  have ht : tierBlocks N x i = primeDivisorSupport x :=
    filter_eq_self.mpr (fun q hq => (he q hq).symm)
  rw [tierProduct,prod_eq_single_of_mem i
    (mem_Icc.mpr ⟨Nat.zero_le _,odd_height_bound hb hx hp⟩)]
  · rw [tierRead,ht,filter_eq_self (s:=shortPowers N x) |>.mpr (fun _ hs => mem_powerset.mp (mem_filter.mp hs).1)]
    rfl
  intro j _ hne
  have hh : tierBlocks N x j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨ha,hv⟩ := mem_filter.mp hq
    exact hne (hv.symm.trans (he q ha).symm)
  have hn : 1 ≤ N := Nat.pos_of_ne_zero fun h => by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    subst N
    simp at hl hu
    exact hl.not_ge hu.le
  rw [tier_short_complete hi (by simpa [hh,sourceProduct] using hn),hh,prod_empty]

/-- The alternating product detects exactly one prime base at every depth. -/
theorem tier_product_exact (hn : 1 ≤ N) (hb : 1 ≤ b) (hx : x ∈ headRows N b) :
    tierProduct N b x = if smallOmega x = 1 then 1 else 0 := by
  have hi := (mem_filter.mp hx).1
  have h2 := hn.trans_lt ((Nat.le_mul_self N).trans_lt (mem_Ioc.mp hi).1)
  have hw : 1 ≤ smallOmega x := clock_nonunit h2
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (primeDivisorSupport x).card from hw)
  by_cases he : ∀ q ∈ primeDivisorSupport x, oddHeight N (sourcePower x p) =
      oddHeight N (sourcePower x q)
  · rw [one_occupied_tier hb hx hp he]
    split
    · next h => exact mirror_single_read hi h
    next h =>
      refine mirror_even_zero hi hw ?_
      by_contra hne
      obtain ⟨r,hr,s,hs,hd⟩ := distinct_odd_heights hi (lt_of_le_of_ne hw (Ne.symm h))
        (Nat.not_even_iff_odd.mp hne)
      exact hd ((he r hr).symm.trans (he s hs))
  push Not at he
  obtain ⟨q,hq,hne⟩ := he
  have hm := one_lt_card.mpr ⟨p,hp,q,hq,fun he => hne (by rw [he])⟩
  rw [two_occupied_tiers hb hx hp hq hne,ite_eq_right (show smallOmega x ≠ 1 from hm.ne')]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
