import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreShortGrid.ShortRotorInjection
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnReturn
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
variable {N c x p q d : ℕ}

def squareRemoved (N c : ℕ) :=
  (Ioc (gridRoot N) N).filter fun d => isZRough c d ∧ d.sqrt*d.sqrt ≠ d

def squareRemovedAt (N c x : ℕ) := (squareRemoved N c).filter (· ∣ x)

theorem short_product_nonsquare (pp : p.Prime) (pq : q.Prime) (hlt : p < q) :
    (p*q).sqrt * (p*q).sqrt ≠ p*q := by
  intro he
  let d := (p*q).sqrt
  have h0 : 0 < d := Nat.pos_of_ne_zero fun h =>
    (Nat.mul_pos pp.pos pq.pos).ne' (he.symm.trans (by change d*d = 0; rw [h,mul_zero]))
  have hd : q ∣ d*d := he.symm ▸ dvd_mul_left q p
  have hq := Nat.le_of_dvd h0 ((pq.dvd_mul.mp hd).elim id id)
  exact (Nat.mul_lt_mul_of_pos_right hlt pq.pos).not_ge
    ((Nat.mul_le_mul hq hq).trans he.le)

theorem square_removed_primes (hu : c ≤ gridRoot N) :
    (squareRemovedAt N c x).filter Nat.Prime = digitSet N (gridRoot N) x := by
  ext d
  simp only [squareRemovedAt,squareRemoved,digitSet,gapPrimes,mem_filter,mem_Ioc]
  refine ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,?_⟩
  rintro ⟨⟨⟨hl,hr⟩,pp⟩,hd⟩
  have h : isZRough c d := above_bank_iff.mpr fun _ hp hpd =>
    (Nat.prime_dvd_prime_iff_eq hp pp).mp hpd ▸ hu.trans_lt hl
  have hs : d.sqrt*d.sqrt ≠ d := by
    intro he
    have hh : d.sqrt ≠ 1 := fun ht => pp.ne_one (he.symm.trans (by rw [ht,one_mul]))
    exact Nat.not_prime_mul hh hh (he.symm ▸ pp)
  exact ⟨⟨⟨⟨hl,hr⟩,h,hs⟩,hd⟩,pp⟩

theorem square_removed_pairs (hc : N < (c+1)^3) (h1 : 1 ≤ gridRoot N) :
    (squareRemovedAt N c x).filter (fun d => ¬d.Prime) =
      (shortEdges N c x).image (fun e => e.1*e.2) := by
  ext d
  simp only [squareRemovedAt,squareRemoved,mem_filter,mem_Ioc,mem_image]
  constructor
  · rintro ⟨⟨⟨⟨hl,hu⟩,hr,hs⟩,hd⟩,hn⟩
    let p := d.minFac
    let q := d/p
    have he : p*q = d := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hp : p.Prime := Nat.minFac_prime (h1.trans_lt hl).ne'
    have hlt : p < q := lt_of_le_of_ne
      (Nat.minFac_le_div (by linarith only [h1,hl]) hn) (fun e => hs (by
        rw [←he,e,Nat.sqrt_eq]))
    have hq := (factor_forced hp.one_lt (hp.one_lt.trans hlt)
      (he ▸ hu.trans_lt hc : p*q < (c+1)^3) (he ▸ hr)).2
    have hv : c < p := above_head (h1.trans_lt hl) hr
    have hqu := (Nat.le_of_dvd (by linarith only [h1,hl] : 0 < d)
      ((dvd_mul_left q p).trans (dvd_of_eq he))).trans hu
    have hdx := (dvd_of_eq he).trans hd
    exact ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hv,hlt.le.trans hqu⟩,hp⟩,
        (dvd_mul_right ..).trans hdx⟩,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hv.trans hlt,hqu⟩,hq⟩,(dvd_mul_left ..).trans hdx⟩⟩,hlt,he.le.trans hu⟩,he⟩
  rintro ⟨⟨p,q⟩,h,rfl⟩
  obtain ⟨hm,hpq,he⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  obtain ⟨pp,hp,_,dp,_⟩ := digit_read hp
  obtain ⟨pq,hq,_,dq,_⟩ := digit_read hq
  have hprod : p*q ∣ x := ((Nat.coprime_primes pp pq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd dp dq
  have h0 : gridRoot N < p*q := (cube_separation hc).trans_le
    (by rw [sq]; exact Nat.mul_le_mul hp hq)
  have hr : isZRough c (p*q) := above_bank_iff.mpr fun _ ht hd =>
    (ht.dvd_mul.mp hd).elim (fun h => (Nat.prime_dvd_prime_iff_eq ht pp).mp h ▸ hp)
      (fun h => (Nat.prime_dvd_prime_iff_eq ht pq).mp h ▸ hq)
  exact ⟨⟨⟨⟨h0,he⟩,hr,short_product_nonsquare pp pq hpq⟩,hprod⟩,Nat.not_prime_mul pp.ne_one pq.ne_one⟩

theorem square_removed_card (hc : N < (c+1)^3) (hu : c ≤ gridRoot N)
    (h1 : 1 ≤ gridRoot N) :
    (squareRemovedAt N c x).card = (digitSet N (gridRoot N) x).card + (shortEdges N c x).card := by
  rw [←card_filter_add_card_filter_not (s:=squareRemovedAt N c x) Nat.Prime,
      square_removed_primes hu,square_removed_pairs hc h1]
  congr 1
  apply card_image_of_injOn
  rintro ⟨p,q⟩ h ⟨i,k⟩ hi he
  obtain ⟨h,hl,_⟩ := mem_filter.mp h
  obtain ⟨hi,hl',_⟩ := mem_filter.mp hi
  exact short_sorted_unique he (digit_read (mem_product.mp h).1).1
    (digit_read (mem_product.mp hi).1).1 (digit_read (mem_product.mp hi).2).1 hl hl'

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
