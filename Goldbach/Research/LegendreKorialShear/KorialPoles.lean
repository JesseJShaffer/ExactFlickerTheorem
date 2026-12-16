import Goldbach.Research.LegendreKorialShear.KorialInventory
import Goldbach.Research.LegendreKorialShear.PhaseSupply
import Goldbach.Research.LegendreKorialShear.LiftedSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N b p q u : ℕ}

theorem korial_squarefree (N : ℕ) : Squarefree (upperKorial N) := by
  have hk : 0 < upperKorial N := prod_pos fun _ h => (mem_filter.mp h).2.pos
  have he : (upperKorial N).primeFactors = gapPrimes (gridRoot N) N := by
    ext q
    rw [Nat.mem_primeFactors]
    exact ⟨fun h => (upper_korial_support h.1).mp h.2.1,fun h =>
      ⟨(mem_filter.mp h).2,(upper_korial_support (mem_filter.mp h).2).mpr h,hk.ne'⟩⟩
  have h := Nat.squarefree_prod_primeFactors (upperKorial N)
  rw [he] at h
  exact h

theorem korial_digit (hp : p ∈ gapPrimes b (gridRoot N)) (hx : p*u ∈ headRows N b) :
    q ∈ outerBand N (p*u) ↔ q ∈ gapPrimes (gridRoot N) N ∧ q ∣ u := by
  rw [←read_upper_band hx,mem_filter]
  refine and_congr_right fun hq => ?_
  have e := (mem_Ioc.mp (mem_filter.mp hp).1).2.trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
  exact ((Nat.coprime_primes (mem_filter.mp hq).2 (mem_filter.mp hp).2).mpr e.ne').dvd_mul_left

theorem korial_unit (hp : p ∈ gapPrimes b (gridRoot N)) (hx : p*u ∈ headRows N b) :
    (outerBand N (p*u)).card = 0 ↔ Nat.Coprime u (upperKorial N) := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra hc
    have hd := Nat.minFac_prime (show Nat.gcd u (upperKorial N) ≠ 1 from hc)
    obtain ⟨hu,hk⟩ := Nat.dvd_gcd_iff.mp (Nat.minFac_dvd (Nat.gcd u (upperKorial N)))
    exact h _ ((korial_digit hp hx).mpr ⟨(upper_korial_support hd).mp hk,hu⟩)
  intro h q hq
  obtain ⟨h',hu⟩ := (korial_digit hp hx).mp hq
  have hpr := (mem_filter.mp h').2
  have hd := Nat.dvd_gcd hu ((upper_korial_support hpr).mpr h')
  rw [h.gcd_eq_one] at hd
  exact hpr.not_dvd_one hd

/-- Every upper pair in a screened lower column exhausts its cofactor. -/
theorem korial_pair (hb : N < (b+1)^3) (hp : p ∈ gapPrimes b (gridRoot N))
    (hx : p*u ∈ headRows N b) (ht : 1 < (outerBand N (p*u)).card) :
    ∃ q r, q ∈ gapPrimes (gridRoot N) N ∧ r ∈ gapPrimes (gridRoot N) N ∧
      q ≠ r ∧ u = q*r := by
  obtain ⟨q,hq,r,hr,hn⟩ := one_lt_card.mp ht
  obtain ⟨hq,hqu⟩ := (korial_digit hp hx).mp hq
  obtain ⟨hr,hru⟩ := (korial_digit hp hx).mp hr
  obtain ⟨w,hw⟩ := ((Nat.coprime_primes (mem_filter.mp hq).2
    (mem_filter.mp hr).2).mpr hn).mul_dvd_of_dvd_of_dvd hqu hru
  obtain ⟨hs,hc⟩ := mem_filter.mp hx
  have hu := (reciprocal_shell_cut hs).mp ((mem_Ioc.mp (mem_filter.mp hp).1).2.trans (grid_root_le N))
  refine ⟨q,r,hq,hr,hn,?_⟩
  by_cases h : w = 1
  · simpa only [h,mul_one] using hw
  have hw' := above_bank_iff.mp hc _ (Nat.minFac_prime h)
    (dvd_mul_of_dvd_right ((Nat.minFac_dvd w).trans (show w ∣ u by rw [hw]; exact dvd_mul_left ..)) p)
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun e => by rw [hw,e,mul_zero] at hu; exact (Nat.not_lt_zero _ hu)
  have hc1 := (paired_cube_cut hb).trans_le (Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp hp).1).1
    (mem_Ioc.mp (mem_filter.mp hq).1).1)
  have hc2 := (paired_cube_cut hb).trans_le (Nat.mul_le_mul (hw'.trans_le (Nat.minFac_le hw0))
    (mem_Ioc.mp (mem_filter.mp hr).1).1)
  have hle := (mem_Ioc.mp hs).2
  rw [hw,show p*(q*r*w) = p*q*(w*r) by ring] at hle
  exact False.elim (by linarith only [(Nat.mul_le_mul hc1 hc2).trans hle])

theorem korial_divisor (hb : N < (b+1)^3) (hp : p ∈ gapPrimes b (gridRoot N))
    (hx : p*u ∈ headRows N b) :
    1 < (outerBand N (p*u)).card ↔ u ∣ upperKorial N := by
  constructor
  · intro ht
    obtain ⟨q,r,hq,hr,e,rfl⟩ := korial_pair hb hp hx ht
    have a := (mem_filter.mp hq).2
    have c := (mem_filter.mp hr).2
    exact ((Nat.coprime_primes a c).mpr e).mul_dvd_of_dvd_of_dvd
      ((upper_korial_support a).mpr hq) ((upper_korial_support c).mpr hr)
  intro hu
  have hN := (mem_Ioc.mp (mem_filter.mp hp).1).2.trans (grid_root_le N)
  have huN := (reciprocal_shell_cut (mem_filter.mp hx).1).mp hN
  have hu1 := (mem_filter.mp hp).2.one_lt.trans_le hN
  have hprod := Nat.prod_primeFactors_of_squarefree
    (Squarefree.squarefree_of_dvd hu (korial_squarefree N))
  have hs : u.primeFactors ⊆ outerBand N (p*u) := by
    intro q hq
    obtain ⟨a,c,_⟩ := Nat.mem_primeFactors.mp hq
    exact (korial_digit hp hx).mpr ⟨(upper_korial_support a).mp (c.trans hu),c⟩
  apply lt_of_lt_of_le _ (card_le_card hs)
  by_contra! hc
  rcases Nat.lt_or_eq_of_le hc with e | e
  · rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)),prod_empty] at hprod
    exact (hu1.trans huN).ne hprod
  obtain ⟨q,hq⟩ := card_eq_one.mp e
  have hm : q ∈ outerBand N (p*u) := hs (by simp [hq])
  rw [hq,prod_singleton] at hprod
  exact huN.not_ge (hprod ▸ (mem_Ioc.mp (mem_filter.mp ((korial_digit hp hx).mp hm).1).1).2)


theorem korial_polarity (hb : N < (b+1)^3) (hp : p ∈ gapPrimes b (gridRoot N))
    (hx : p*u ∈ headRows N b) :
    upperSign N (p*u) =
      (if Nat.Coprime u (upperKorial N) then 1 else 0) -
      (if u ∣ upperKorial N then 1 else 0) := by
  simp only [upperSign,←korial_unit hp hx,←korial_divisor hb hp hx]
  by_cases h : 1 < (outerBand N (p*u)).card
  · obtain ⟨q,r,hq,hr,e,hu⟩ := korial_pair hb hp hx h
    have hsub : outerBand N (p*u) ⊆ {q,r} := by
      intro a ha
      obtain ⟨ha,hd⟩ := (korial_digit hp hx).mp ha
      rw [hu] at hd
      have pa := (mem_filter.mp ha).2
      rw [mem_insert,mem_singleton]
      exact (pa.dvd_mul.mp hd).imp
        (Nat.prime_dvd_prime_iff_eq pa (mem_filter.mp hq).2).mp
        (Nat.prime_dvd_prime_iff_eq pa (mem_filter.mp hr).2).mp
    have he : (outerBand N (p*u)).card = 2 :=
      le_antisymm ((card_le_card hsub).trans (by simp [e])) h
    norm_num [he]
  rcases Nat.lt_or_eq_of_le (le_of_not_gt h) with h'|h'
  · simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h')]
  simp [h']

/-- Z minus T and the distinct inventory have exactly the same signed read. -/
theorem korial_inventory (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) :
    let V := shearCofactors N b p
    let K := upperKorial N
    ((V.filter (Nat.Coprime · K)).card : ℤ) - (V.filter (· ∣ K)).card =
      (V.card : ℤ) - smallOmega (Nat.gcd K (∏ u ∈ V, u)) := by
  dsimp only
  rw [←upper_inventory_charge h2 hb hp,←sum_boole,←sum_boole,←sum_sub_distrib,
    shearCofactors,sum_image,strikeMass]
  · apply sum_congr rfl
    intro x hx
    obtain ⟨ha,hd⟩ := mem_filter.mp hx
    have h := korial_polarity (u:=x/p) hb hp ((Nat.mul_div_cancel' hd).symm ▸ ha)
    rw [Nat.mul_div_cancel' hd] at h
    exact h.symm
  intro x hx y hy e
  exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
    ((congrArg (p * ·) e).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
