import PowerPivot
import PowerPhase
import PowerSubsets
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}

open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

def leastBlock (x p : ℕ) := ∀ r ∈ primeDivisorSupport x, sourcePower x p ≤ sourcePower x r

theorem least_low_block (h : (lowPowers N x).Nonempty) :
    ∃ p ∈ lowPowers N x, leastBlock x p := by
  obtain ⟨p,hp,he⟩ := exists_min_image _ (sourcePower x) h
  refine ⟨p,hp,fun r hr => ?_⟩
  by_cases hl : sourcePower x r ≤ gridRoot N
  · exact he r (mem_filter.mpr ⟨hr,hl⟩)
  exact (mem_filter.mp hp).2.trans (le_of_not_ge hl)

theorem complementary_size (hs : S ∈ powerCrossings N x p) :
    (otherSources x p \ S).card + S.card = (otherSources x p).card := by
  have h := mem_powerset.mp (mem_filter.mp hs).1
  rw [card_sdiff_of_subset h,Nat.sub_add_cancel (card_le_card h)]

theorem power_pivot_ladder (hm : leastBlock x p)
    (hs : S ∈ powerCrossings N x p) : sourcePower x p ^ S.card ≤ N := by
  have ht := mem_powerset.mp (mem_filter.mp hs).1
  rw [←prod_const]
  exact (prod_le_prod fun r hr => hm r (mem_erase.mp (ht hr)).2).trans (mem_filter.mp hs).2.1

/-- A singleton crossing has no larger source in the reflected set if
    two or more sources remain on that side. -/
theorem singleton_above_rest (hx : x ∈ shellSet N) (hp : p ∈ lowPowers N x)
    (hm : leastBlock x p) (hs : {q} ∈ powerCrossings N x p)
    (hw : 3 ≤ (otherSources x p).card) :
    ∀ r ∈ otherSources x p \ {q}, sourcePower x r < sourcePower x q := by
  intro r hr
  let T := otherSources x p \ {q}
  have hh := power_crossing_flip hx hp hs
  have ht : 1 < T.card := by
    have h := complementary_size hs
    rw [card_singleton] at h
    unfold T
    linarith
  have hv : 1 ≤ (T.erase r).card := by
    rw [card_erase_of_mem hr]
    exact Nat.le_sub_one_of_lt ht
  have hv' : sourcePower x p ≤ sourceProduct x (T.erase r) := calc
    _ ≤ sourcePower x p ^ (T.erase r).card := Nat.le_self_pow (Nat.ne_of_gt hv) _
    _ = ∏ _j ∈ T.erase r, sourcePower x p := (prod_const ..).symm
    _ ≤ _ := prod_le_prod fun j hj =>
      hm j (mem_erase.mp (mem_sdiff.mp (mem_erase.mp hj).2).1).2
  have hvq := (mem_filter.mp hs).2.2
  rw [sourceProduct,prod_singleton] at hvq
  refine lt_of_not_ge fun h => hvq.not_ge ?_
  exact (Nat.mul_le_mul hv' h).trans ((prod_erase_mul T (sourcePower x) hr).le.trans
    (mem_filter.mp hh).2.1)

theorem singleton_above_cube (hx : x ∈ shellSet N) (hp : p ∈ lowPowers N x)
    (hm : leastBlock x p) (hs : {q} ∈ powerCrossings N x p)
    (hw : 4 ≤ (otherSources x p).card) : gridRoot N < sourcePower x q := by
  have ht := complementary_size hs
  rw [card_singleton] at ht
  have h := power_pivot_ladder hm (power_crossing_flip hx hp hs)
  have hu := (source_power_born (Nat.one_le_of_lt (mem_Ioc.mp hx).1) (mem_filter.mp hp).1).1
  have hh : sourcePower x p ^ 3 ≤ N :=
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hu) (by linarith)).trans h
  have hvq := (mem_filter.mp hs).2.2
  rw [sourceProduct,prod_singleton] at hvq
  apply lt_of_not_ge
  intro hlt
  have hc : sourcePower x q ^ 3 ≤ N*N+2*N :=
    (Nat.pow_le_pow_left hlt 3).trans (icbrtNat_spec _).1
  have he : (N+1)^3 ≤ N*(N*N+2*N) := by
    have hi := Nat.pow_le_pow_left hvq 3
    rw [mul_pow] at hi
    exact hi.trans (Nat.mul_le_mul hh hc)
  nlinarith only [he,Nat.zero_le N]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
