import MirrorDigits
import PowerPhase
import PowerSubsets
import PowerBands
import PowerHalf
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

def upperSingles (N x : ℕ) :=
  (highPowers N x).filter fun p => sourcePower x p ≤ N

theorem two_high_long (h : S ⊆ highPowers N x) (hc : 2 ≤ S.card) :
    N < sourceProduct x S := by
  have h2 : N < (gridRoot N + 1)^2 := by
    apply lt_of_not_ge
    intro hh
    have hu : N*N+2*N < (gridRoot N + 1)^3 := (icbrtNat_spec _).2
    apply hu.not_ge
    exact (Nat.pow_le_pow_right (by positivity : 0 < gridRoot N + 1)
      (by norm_num : 3 ≤ 2+2)).trans (by rw [pow_add]; exact (Nat.mul_le_mul hh hh).trans (Nat.le_add_right ..))
  refine h2.trans_le ((Nat.pow_le_pow_right (by positivity) hc).trans ?_)
  rw [←prod_const]
  apply prod_le_prod
  intro p hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp (h hp)
  exact lt_of_not_ge fun he => h2 (mem_filter.mpr ⟨h1,he⟩)

theorem mixed_short_flip (hx : x ∈ shellSet N) (hs : S ∈ shortPowers N x)
    (h : ¬S ⊆ lowPowers N x) : (-1:ℤ)^S.card + powerPhase N x S = 0 := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hs
  have ht := mem_powerset.mp ha
  have hu := sdiff_subset_sdiff ht (Subset.refl (lowPowers N x))
  have hc : (S \ lowPowers N x).card = 1 := by
    refine le_antisymm (le_of_not_gt fun h2 => (two_high_long hu h2).not_ge ?_) ?_
    · exact (source_mono (Nat.one_le_of_lt (mem_Ioc.mp hx).1) sdiff_subset ht).trans hb
    exact card_pos.mpr (sdiff_nonempty.mpr h)
  obtain ⟨p,hp⟩ := card_eq_one.mp hc
  have hp' : p ∈ S \ lowPowers N x := hp.symm ▸ mem_singleton_self _
  have hm : S.erase p ⊆ lowPowers N x := by
    intro q hq
    obtain ⟨hne,hin⟩ := mem_erase.mp hq
    exact by_contra fun he => hne (mem_singleton.mp (hp ▸ mem_sdiff.mpr ⟨hin,he⟩ : q ∈ ({p}:Finset ℕ)))
  obtain ⟨hi,hj⟩ := mem_sdiff.mp (hu hp')
  have hg : ¬ sourcePower x p ≤ gridRoot N := fun hy => hj (mem_filter.mpr ⟨hi,hy⟩)
  have hs' := (mem_sdiff.mp hp').1
  have hr : (S.erase p).card + 1 = S.card := by
    rw [card_erase_of_mem hs',Nat.sub_add_cancel (card_pos.mpr ⟨p,hs'⟩)]
  have hf (q : ℕ) (hq : q ∈ S.erase p) : cubePhase N x q = -1 :=
    ite_eq_left (mem_filter.mp (hm hq)).2
  rw [powerPhase,←mul_prod_erase _ _ hs',prod_congr rfl hf,prod_const,←hr,pow_succ,cubePhase,ite_eq_right hg]
  ring

theorem low_short_read (h : S ⊆ lowPowers N x) : powerPhase N x S = (-1:ℤ)^S.card := by
  rw [powerPhase,←prod_const]
  exact prod_congr rfl fun _ hp => ite_eq_left (mem_filter.mp (h hp)).2

theorem mirror_filter_exact (hx : x ∈ shellSet N) :
    mirrorPhase N x + shortPhase N x =
      2 * ∑ S ∈ shortPowers N x with S ⊆ lowPowers N x, (-1:ℤ)^S.card := by
  rw [mirrorPhase,shortPhase,←sum_add_distrib,sum_filter,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  split
  · next h => rw [low_short_read h,two_mul]
  rw [mul_zero]
  exact mixed_short_flip hx ht (by assumption)


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
