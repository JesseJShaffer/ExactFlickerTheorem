import Goldbach.Research.LegendreKorialShear.MixedShearCells
import Goldbach.Research.LegendreKorialShear.PhaseSupply
import Goldbach.Research.LegendreKorialShear.LiftedSupply
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N b p q : ℕ}

def upperKorial (N : ℕ) := ∏ q ∈ gapPrimes (gridRoot N) N, q

def shearCofactors (N b p : ℕ) :=
  (strikeOn (headRows N b) p).image fun x => x/p

theorem shear_cofactor_count (N b p : ℕ) :
    (shearCofactors N b p).card = (strikeOn (headRows N b) p).card := by
  apply card_image_of_injOn
  intro x hx y hy e
  exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
    ((congrArg (p * ·) e).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2))

theorem upper_korial_support (hq : q.Prime) :
    q ∣ upperKorial N ↔ q ∈ gapPrimes (gridRoot N) N := by
  rw [upperKorial,hq.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨r,hr,h⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hq (mem_filter.mp hr).2).mp h]
  exact fun h => ⟨q,h,dvd_refl q⟩

theorem upper_product_support (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) :
    primeDivisorSupport (Nat.gcd (upperKorial N) (∏ u ∈ shearCofactors N b p, u)) =
      shearRow N b p := by
  have hK : 0 < upperKorial N := prod_pos fun _ h => (mem_filter.mp h).2.pos
  rw [shear_row_union h2 hb hp]
  ext q
  rw [mem_primeDivisorSupport_iff (Nat.gcd_pos_of_pos_left _ hK),Nat.dvd_gcd_iff,mem_biUnion]
  constructor
  · rintro ⟨hq,hK',hu⟩
    obtain ⟨u,hu,hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨ha,he⟩ := mem_filter.mp hx
    refine ⟨x,hx,?_⟩
    rw [←read_upper_band ha]
    exact mem_filter.mpr ⟨(upper_korial_support hq).mp hK',
      hd.trans (Nat.div_dvd_of_dvd he)⟩
  rintro ⟨x,hx,hq⟩
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  rw [←read_upper_band ha] at hq
  obtain ⟨hq,hqx⟩ := mem_filter.mp hq
  have pq := (mem_filter.mp hq).2
  have hlt := (mem_Ioc.mp (mem_filter.mp hp).1).2.trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hc := (Nat.coprime_primes (mem_filter.mp hp).2 pq).mpr hlt.ne
  refine ⟨pq,(upper_korial_support pq).mpr hq,(pq.prime.dvd_finsetProd_iff _).mpr ?_⟩
  exact ⟨x/p,mem_image_of_mem _ hx,
    (Nat.dvd_div_iff_mul_dvd hd).mpr (hc.mul_dvd_of_dvd_of_dvd hd hqx)⟩

/-- Signed column total from the two cofactor inventories, including the empty product. -/
theorem upper_inventory_charge (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) :
    strikeMass (upperSign N) (headRows N b) p =
      ((shearCofactors N b p).card : ℤ) -
        smallOmega (Nat.gcd (upperKorial N) (∏ u ∈ shearCofactors N b p, u)) := by
  rw [smallOmega,upper_product_support h2 hb hp,shear_cofactor_count,shear_strike_charge h2 hb hp]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
