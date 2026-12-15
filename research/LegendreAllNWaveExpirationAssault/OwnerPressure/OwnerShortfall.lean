import OwnerResidualClock
import ContactCredit
import TurnProjected
import ContactPriorPrice
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

variable {N b y c q x : ℕ}

def ownerExtra (N b y c q : ℕ) :=
  priorOwner (shortRest ((shellSet N).filter (isZRough b)) N y c) q \
    rootWindow N b y

/-- A retained false hit has just one lower prime, even with all heights allowed.
    Both remaining primes are proper. They may coincide. -/
theorem owner_extra_pair (hq : q ∈ gapPrimes b y) (hc : N < (b+1)*(c+1))
    (hs : N < (c+1)^2) (hx : x ∈ ownerExtra N b y c q) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ c < p ∧ c < r ∧ p ≤ N ∧ r ≤ N ∧
      x = q*(p*r) ∧ upperBand y x = {p,r} := by
  obtain ⟨ha,ht⟩ := mem_sdiff.mp hx
  obtain ⟨ha,hqx⟩ := mem_filter.mp (prior_owner_support _ _ ha)
  obtain ⟨ha,hu⟩ := mem_filter.mp ha
  obtain ⟨hx',hb⟩ := mem_filter.mp ha
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx').1
  obtain ⟨hi,pq⟩ := mem_filter.mp hq
  obtain ⟨hbq,hqy⟩ := mem_Ioc.mp hi
  let s := bankPart y x
  have hqs : q ∣ s := (bank_support h0 pq).mpr ⟨hqx,hqy⟩
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos (bank_dvd y h0) h0
  have hsb := hbq.trans_le (Nat.le_of_dvd hs0 hqs)
  have hn : 0 < (upperBand y x).card :=
    Nat.pos_of_ne_zero fun he => ht (mem_filter.mpr ⟨hx',hb,he⟩)
  obtain ⟨p,hp⟩ := card_pos.mp hn
  obtain ⟨pp,hpn,_⟩ := (proper_read_on_shell hx').mp (mem_filter.mp hp).1
  have hp' := outer_dvd_residue hx' hp
  obtain ⟨hn',hv⟩ := hu.resolve_left (fun he => pp.not_dvd_one (he ▸ hp'))
  obtain ⟨r,he⟩ := hp'
  rw [he] at hn' hv
  have he' : x = s*(p*r) := by rw [←he]; exact (Nat.mul_div_cancel' (bank_dvd y h0)).symm
  have hl := above_bank_iff.mp hv p pp (dvd_mul_right ..)
  have hr1 : 1 < r := lt_of_not_ge fun h =>
    hn'.not_ge ((Nat.mul_le_mul hpn h).trans (by simp))
  have hr := (bilateral_read.mp hv).2
  have hrn : r ≤ N := by
    have hw : r*(s*p) ∈ shellSet N := by rw [mul_comm,mul_assoc,←he']; exact hx'
    exact (reciprocal_shell_cut hw).mpr (hc.trans_le (Nat.mul_le_mul hsb hl))
  have pr : r.Prime := by
    by_contra h
    exact hs.not_ge (((Nat.pow_le_pow_left (above_head hr1 hr) 2).trans
      (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hr1) h)).trans hrn)
  have hrc := above_bank_iff.mp hv r pr (dvd_mul_left ..)
  have hsmall : s < (b+1)^2 := by
    by_contra! hh
    have hx0 : x < (N+1)^2 := (mem_Ioc.mp hx').2.trans_lt (by nlinarith)
    apply hx0.not_ge
    refine (Nat.pow_le_pow_left hc 2).trans ?_
    rw [mul_pow,he']
    exact Nat.mul_le_mul hh (by rw [sq]; exact Nat.mul_le_mul hl hrc)
  have hb' : isZRough b s := fun p hp hd => hb p hp (hd.trans (bank_dvd y h0))
  have ps : s.Prime := by
    by_contra h
    have ht := pq.one_lt.trans_le (Nat.le_of_dvd hs0 hqs)
    exact hsmall.not_ge ((Nat.pow_le_pow_left (above_head ht hb') 2).trans
      (Nat.minFac_sq_le_self hs0 h))
  have heq := (Nat.prime_dvd_prime_iff_eq pq ps).mp hqs
  have hm : y < r := above_bank_iff.mp (bank_residual_clear y h0) r pr
    (he ▸ dvd_mul_left r p)
  have hr' : r ∈ upperBand y x := mem_filter.mpr ⟨(proper_read_on_shell hx').mpr
    ⟨pr,hrn,by rw [he']; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _⟩,hm⟩
  refine ⟨p,r,pp,pr,hl,hrc,hpn,hrn,by rw [heq,he'],?_⟩
  ext t
  rw [mem_insert,mem_singleton]
  refine ⟨fun ht => ?_,fun h => h.elim (fun h' => h'.symm ▸ hp) (fun h' => h'.symm ▸ hr')⟩
  have pt := ((proper_read_on_shell hx').mp (mem_filter.mp ht).1).1
  have hd := outer_dvd_residue hx' ht
  rwa [he,pt.dvd_mul,Nat.prime_dvd_prime_iff_eq pt pp,Nat.prime_dvd_prime_iff_eq pt pr] at hd

/-- A missing row without a duplicate strike is a square times q.
    At fixed q this happens at most once throughout the physical shell. -/
theorem owner_extra_single (hq : q ∈ gapPrimes b y) (hc : N < (b+1)*(c+1))
    (hs : N < (c+1)^2) :
    ((ownerExtra N b y c q).filter fun x => (upperBand y x).card ≤ 1).card ≤ 1 := by
  let A := (ownerExtra N b y c q).filter fun x => (upperBand y x).card ≤ 1
  have hp (x : ℕ) (h : x ∈ A) : ∃ p : ℕ, x = p^2*q ∧
      (N^2 < p^2*q ∧ p^2*q ≤ N^2+2*N) := by
    obtain ⟨ha,ht⟩ := mem_filter.mp h
    obtain ⟨p,r,_,_,_,_,_,_,he,hu⟩ := owner_extra_pair hq hc hs ha
    rw [hu] at ht
    have hpr : p = r := card_le_one.mp ht p (by simp) r (by simp)
    subst r
    have he' : x = p^2*q := by rw [he,sq,mul_comm q]
    have hx := (mem_sdiff.mp ha).1
    have hw : x ∈ shellSet N := (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    refine ⟨p,he',?_⟩
    rw [←he',sq]
    exact mem_Ioc.mp hw
  apply card_le_one.mpr
  intro x hx v hv
  obtain ⟨p,he,hp'⟩ := hp x hx
  obtain ⟨r,he',hr'⟩ := hp v hv
  rw [he,he',shell_fixed_cofactor_square_unique (mem_filter.mp hq).2.pos hp' hr']

/-- Charge extra addresses once by LPF. The upper credit pays distinct pairs,
    and only one equal pair per label needs a separate unit. -/
theorem owner_extra_cost (hc : N < (b+1)*(c+1)) (hs : N < (c+1)^2) (y : ℕ) :
    ∑ q ∈ gapPrimes b y, (ownerExtra N b y c q).card ≤
      (gapPrimes b y).card + contactCredit N b y := by
  let X := (shellSet N).filter (isZRough b)
  let f (x : ℕ) := (upperBand y x).card - 1
  have hq (q : ℕ) (hp : q ∈ gapPrimes b y) :
      (ownerExtra N b y c q).card ≤ 1 + ∑ x ∈ priorOwner X q, f x := by
    let A := ownerExtra N b y c q
    let M := A.filter (fun x => ¬ (upperBand y x).card ≤ 1)
    have hm : M ⊆ priorOwner X q := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,hb⟩
    have he : M.card ≤ ∑ x ∈ priorOwner X q, f x := calc
      _ = ∑ _x ∈ M, (1:ℕ) := by simp
      _ ≤ ∑ x ∈ M, f x := by
        refine sum_le_sum fun x hx => ?_
        exact Nat.le_sub_of_add_le (lt_of_not_ge (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => Nat.zero_le _)
    rw [←card_filter_add_card_filter_not (s:=A) (fun x => (upperBand y x).card ≤ 1)]
    exact Nat.add_le_add (owner_extra_single hp hc hs) he
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  unfold priorOwner
  rw [sum_fiberwise_eq_sum_filter]
  exact Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ X) (fun _ _ _ => Nat.zero_le _)) _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
