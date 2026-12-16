import SquareBitmapCost
import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.LegendreReciprocalTurnover.TurnReturn

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx ExactSpecies.RSC_canonicalDefinitions
open LimitsAndBounds.GPFownershipRules
variable {N b x p q : ℕ}

theorem screened_depth (hb : N < (b+1)^3) (hx : x ∈ headRows N b) :
    bigOmega x ≤ 5 := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have ht : x < (b+1)^6 := by
    rw [show 6 = 3*2 by norm_num,pow_mul]
    exact lt_of_lt_of_le (show x < (N+1)^2 by nlinarith only [hu])
      (Nat.pow_le_pow_left hb 2)
  exact Nat.le_of_lt_succ
    (power_stretch_reverse_backfill_omega_lt (Nat.one_le_of_lt hl) hr ht)

/-- A repeated prime above z would leave a cofactor strictly below z+1.
    At rank four or five this cofactor must have at least two sources with multiplicity. -/
theorem heavy_pure_off_bitmap (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hd : 4 ≤ bigOmega x) (ho : x ∉ squareShadow N b (gridRoot N)) :
    IsPurePk (bigOmega x) x := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  refine (clock_pure_iff hx1).mpr ⟨(repeatIndexDelta_eq_zero_iff_all_exp_one hx1).mpr ?_,rfl⟩
  intro p hp
  obtain ⟨pp,dp⟩ := (mem_primeDivisorSupport_iff hx1).mp hp
  apply le_antisymm _ ((depth_gate pp hx1).mpr (by rwa [pow_one]))
  by_contra h
  have hsq := (depth_gate (k:=2) pp hx1).mp (lt_of_not_ge h)
  have hz : gridRoot N < p := lt_of_not_ge fun hle => ho
    (visible_square_row hm (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨above_bank_iff.mp hr _ pp dp,hle⟩,pp⟩) hsq)
  rw [sq] at hsq
  obtain ⟨u,hu⟩ := hsq
  have hu1 := Nat.pos_of_dvd_of_pos ((dvd_mul_left u (p*p)).trans (dvd_of_eq hu.symm)) hx1
  have hu2 : 2 ≤ bigOmega u := by
    rw [hu,(clock_hyperbola (Nat.mul_pos pp.pos pp.pos) hu1).1,
        (clock_hyperbola pp.pos pp.pos).1,bigOmega_prime_eq_one pp] at hd
    linarith
  have hur := (bilateral_read.mp (hu ▸ hr : isZRough b (p*p*u))).2
  have hu3 : (b+1)^2 ≤ u := le_of_not_gt fun hlt =>
    (power_stretch_reverse_backfill_omega_lt hu1 hur hlt).not_ge hu2
  have h0 : (gridRoot N+1)^3 ≤ x := by
    rw [hu,pow_succ,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hz hz) ((cube_separation hb).trans_le hu3)
  exact h0.not_gt ((mem_Ioc.mp hm).2.trans_lt (icbrtNat_spec _).2)

theorem edge_depth_read (hx : x ∈ headRows N b) (he : (p,q) ∈ shortEdges N b x) :
    3 ≤ bigOmega x ∧ (bigOmega x = 3 → (shortEdges N b x).card = 1) := by
  obtain ⟨hm,hpq,hu⟩ := mem_filter.mp he
  obtain ⟨ha,hc⟩ := mem_product.mp hm
  obtain ⟨pp,_,_,dp,_⟩ := digit_read ha
  obtain ⟨pq,_,_,dq,_⟩ := digit_read hc
  change p < q at hpq
  change p*q ≤ N at hu
  obtain ⟨r,hr⟩ := ((Nat.coprime_primes pp pq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd dp dq
  have hn := (shell_reciprocal_iff (mem_filter.mp hx).1 hr.symm).mp hu
  have h2 : 2 ≤ r := pq.two_le.trans (((Nat.le_mul_of_pos_left q pp.pos).trans hu).trans hn.le)
  have h1 : 1 ≤ r := Nat.one_le_of_lt hn
  have h3 : bigOmega x = 1+1+bigOmega r := by
    rw [hr,(clock_hyperbola (Nat.mul_pos pp.pos pq.pos) h1).1,
      (clock_hyperbola pp.pos pq.pos).1,bigOmega_prime_eq_one pp,bigOmega_prime_eq_one pq]
  refine ⟨by linarith only [h3,(clock_nonunit h2).trans (clock_bounds h1)],fun h => ?_⟩
  have pr := bigOmega_eq_one_imp_prime h2 (by linarith only [h,h3])
  have hd (a : ℕ) (ha : a ∈ digitSet N b x) : a = p ∨ a = q := by
    obtain ⟨pa,_,hN,da,_⟩ := digit_read ha
    rw [hr,pa.dvd_mul,pa.dvd_mul,Nat.prime_dvd_prime_iff_eq pa pp,
        Nat.prime_dvd_prime_iff_eq pa pq,Nat.prime_dvd_prime_iff_eq pa pr] at da
    exact da.resolve_right (fun harr => hn.not_ge (harr ▸ hN))
  refine card_eq_one.mpr ⟨(p,q),?_⟩
  ext ⟨a,c⟩
  rw [mem_singleton]
  refine ⟨fun hu => ?_,fun h => h.symm ▸ he⟩
  obtain ⟨hm,hac,_⟩ := mem_filter.mp hu
  change a < c at hac
  rcases hd a (mem_product.mp hm).1 with h|h <;>
    rcases hd c (mem_product.mp hm).2 with k|k
  · exfalso; linarith
  · exact Prod.ext h k
  · exfalso; linarith
  · exfalso; linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
