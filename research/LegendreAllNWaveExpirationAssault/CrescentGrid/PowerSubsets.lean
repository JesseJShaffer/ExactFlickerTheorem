import LimitsAndBounds.CompositeKnowledgeRules
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
import AxisDepth

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.CompositeKnowledgeRules
variable {x d u p : ℕ} {S : Finset ℕ}

/-- A source is moved with its entire valuation. -/
def sourcePower (x p : ℕ) := p ^ eDepthExec x p
def sourceProduct (x : ℕ) (S : Finset ℕ) := ∏ p ∈ S, sourcePower x p

theorem source_product_all (hx : 1 ≤ x) :
    sourceProduct x (primeDivisorSupport x) = x := prod_primePower_eq_self hx

theorem source_power_born (hx : 1 ≤ x) (hp : p ∈ primeDivisorSupport x) :
    1 < sourcePower x p ∧ p ∣ sourcePower x p := by
  obtain ⟨pp,dp⟩ := (mem_primeDivisorSupport_iff hx).mp hp
  have he : 1 ≤ eDepthExec x p := (depth_gate pp hx).mpr (by rwa [pow_one])
  exact ⟨pp.one_lt.trans_le (Nat.le_self_pow (Nat.ne_of_gt he) p),dvd_pow_self p (Nat.ne_of_gt he)⟩

theorem source_product_split (hx : 1 ≤ x) (hs : S ⊆ primeDivisorSupport x) :
    sourceProduct x S * sourceProduct x (primeDivisorSupport x \ S) = x ∧
      (sourceProduct x S).Coprime (sourceProduct x (primeDivisorSupport x \ S)) := by
  constructor
  · rw [mul_comm]
    exact (prod_sdiff (f:=sourcePower x) hs).trans (source_product_all hx)
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  have pp := ((mem_primeDivisorSupport_iff hx).mp (hs hp)).1
  refine Nat.coprime_prod_right_iff.mpr fun q hq =>
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ?_)
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hq
  have pq := ((mem_primeDivisorSupport_iff hx).mp ha).1
  exact pp.coprime_iff_not_dvd.mpr fun h =>
    hb ((Nat.prime_dvd_prime_iff_eq pp pq).mp h ▸ hp)

theorem source_product_support (hx : 1 ≤ x) (hs : S ⊆ primeDivisorSupport x) :
    primeDivisorSupport (sourceProduct x S) = S := by
  obtain ⟨he,hc⟩ := source_product_split hx hs
  have hd : 1 ≤ sourceProduct x S := Nat.pos_of_dvd_of_pos ⟨_,he.symm⟩ hx
  ext p
  rw [mem_primeDivisorSupport_iff hd]
  constructor
  · rintro ⟨pp,dp⟩
    have hp := (mem_primeDivisorSupport_iff hx).mpr
      ⟨pp,dp.trans (show sourceProduct x S ∣ x from ⟨_,he.symm⟩)⟩
    by_contra h
    have hv : p ∣ sourceProduct x (primeDivisorSupport x \ S) :=
      (source_power_born hx hp).2.trans (dvd_prod_of_mem _ (mem_sdiff.mpr ⟨hp,h⟩))
    exact (pp.coprime_iff_not_dvd.mp (hc.of_dvd_left dp)) hv
  intro hp
  exact ⟨((mem_primeDivisorSupport_iff hx).mp (hs hp)).1,
    (source_power_born hx (hs hp)).2.trans (dvd_prod_of_mem _ hp)⟩

theorem whole_powers_read (hd : 1 ≤ d) (hu : 1 ≤ u) (hc : d.Coprime u)
    (hp : p ∈ primeDivisorSupport d) : sourcePower (d*u) p = sourcePower d p := by
  obtain ⟨pp,dp⟩ := (mem_primeDivisorSupport_iff hd).mp hp
  have hn := pp.coprime_iff_not_dvd.mp (hc.of_dvd_left dp)
  rw [sourcePower,eDepthExec_mul hd hu pp,zero_height_of_miss hu pp hn,add_zero]
  rfl

theorem whole_powers_recover (hd : 1 ≤ d) (hu : 1 ≤ u) (hc : d.Coprime u) :
    sourceProduct (d*u) (primeDivisorSupport d) = d := by
  exact (prod_congr rfl fun _ hp => whole_powers_read hd hu hc hp).trans (source_product_all hd)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
