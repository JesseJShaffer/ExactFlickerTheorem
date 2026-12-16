import PowerHalf
import PowerSubsets

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

/-- The phase that turns at every whole block, on the same physical marks. -/
def mirrorPhase (N x : ℕ) : ℤ := ∑ T ∈ shortPowers N x, (-1:ℤ)^T.card

def shortSources (N x : ℕ) :=
  (primeDivisorSupport x).filter fun p => sourcePower x p ≤ N

theorem mirror_read (hx : x ∈ shellSet N) :
    (∑ d ∈ unitaryDigits N x, (-1:ℤ)^smallOmega d) = mirrorPhase N x := by
  exact sum_bij' (fun d _ => primeDivisorSupport d) (fun T _ => sourceProduct x T)
    (fun _ h => (unitary_source hx h).1) (fun _ h => (unitary_address hx h).1)
    (fun _ h => (unitary_source hx h).2) (fun _ h => (unitary_address hx h).2)
    (fun _ _ => rfl)

theorem source_mono (hx : 1 ≤ x) {A B : Finset ℕ} (ha : A ⊆ B)
    (hb : B ⊆ primeDivisorSupport x) : sourceProduct x A ≤ sourceProduct x B :=
  prod_le_prod_of_subset_of_one_le ha fun _ hi _ => (source_power_born hx (hb hi)).1.le

theorem source_at_most (hx : x ∈ shellSet N) (hs : S ∈ shortPowers N x)
    (hp : p ∈ S) : sourcePower x p ≤ N := by
  obtain ⟨h,hv⟩ := mem_filter.mp hs
  have ht := source_mono (Nat.one_le_of_lt (mem_Ioc.mp hx).1)
    (singleton_subset_iff.mpr hp) (mem_powerset.mp h)
  rw [sourceProduct,prod_singleton] at ht
  exact ht.trans hv

theorem exterior_subsets (hx : x ∈ shellSet N) (hp : p ∈ primeDivisorSupport x)
    (he : N < sourcePower x p) :
    shortPowers N x = ((primeDivisorSupport x).erase p).powerset := by
  ext T
  constructor
  · intro h
    refine mem_powerset.mpr fun q hq => mem_erase.mpr ⟨?_,mem_powerset.mp (mem_filter.mp h).1 hq⟩
    exact fun hqp => he.not_ge (source_at_most hx h (hqp ▸ hq))
  intro h
  have ht := (mem_powerset.mp h).trans (erase_subset ..)
  refine mem_filter.mpr ⟨mem_powerset.mpr ht,(power_horizon hx ht).mpr ?_⟩
  have hs : p ∈ primeDivisorSupport x \ T :=
    mem_sdiff.mpr ⟨hp,fun hv => notMem_erase _ _ (mem_powerset.mp h hv)⟩
  have hm := source_mono (Nat.one_le_of_lt (mem_Ioc.mp hx).1)
    (singleton_subset_iff.mpr hs) sdiff_subset
  rw [sourceProduct,prod_singleton] at hm
  exact he.trans_le hm

theorem sources_visible (hx : x ∈ shellSet N) (hw : 2 ≤ smallOmega x)
    (he : mirrorPhase N x ≠ 0) : shortSources N x = primeDivisorSupport x := by
  refine Subset.antisymm (filter_subset ..) fun p hp => mem_filter.mpr ⟨hp,le_of_not_gt fun h => he ?_⟩
  let A := (primeDivisorSupport x).erase p
  have ha : A.card + 1 = smallOmega x := by
    rw [show A = _ from rfl,card_erase_of_mem hp]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨_,hp⟩)
  have hs : 0 < A.card := by linarith
  obtain ⟨q,hq⟩ := card_pos.mp hs
  rw [mirrorPhase,exterior_subsets hx hp h]
  have hpw := prod_one_add (f:=fun _ : ℕ => (-1:ℤ)) A
  rw [prod_eq_zero hq (by norm_num)] at hpw
  simpa only [prod_const] using hpw.symm

theorem single_no_short (hx : x ∈ shellSet N) (hw : smallOmega x = 1) :
    shortSources N x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨h,hs⟩ := mem_filter.mp hp
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (primeDivisorSupport x).card = 1 from hw)
  rw [hq,mem_singleton] at h
  have hm := source_product_all (Nat.one_le_of_lt (mem_Ioc.mp hx).1)
  rw [hq,sourceProduct,prod_singleton,←h] at hm
  exact (mem_Ioc.mp hx).1.not_ge (hm.ge.trans (hs.trans (Nat.le_mul_self N)))


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
