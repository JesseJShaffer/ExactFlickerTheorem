import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Operations.OMC.QuotientWaveShearCRT
import LimitsAndBounds.CompositeKnowledgeRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Topologies.Domains.ExactExponentDomains_PrimeEx
open Operations.OMC.QuotientWaveShearCRT LimitsAndBounds.CompositeKnowledgeRules

variable {x N p y z : ℕ}

/-- Full PrimeEX columns, with every height retained at each lower label. -/
def bankPart (z x : ℕ) := ∏ p ∈ primeDivisorSupport x with p ≤ z, p ^ eDepthExec x p

theorem bank_split (z : ℕ) (hx : 1 ≤ x) :
    bankPart z x * (∏ p ∈ primeDivisorSupport x with ¬ p ≤ z, p ^ eDepthExec x p) = x := by
  rw [bankPart,prod_filter_mul_prod_filter_not]
  exact prod_primePower_eq_self hx

theorem bank_dvd (z : ℕ) (hx : 1 ≤ x) : bankPart z x ∣ x :=
  ⟨_, (bank_split z hx).symm⟩

theorem bank_support (hx : 1 ≤ x) (hp : p.Prime) :
    p ∣ bankPart z x ↔ p ∣ x ∧ p ≤ z := by
  constructor
  · intro h
    have hmem := prime_dvd_finset_prod_pow (S := (primeDivisorSupport x).filter (· ≤ z))
      (f := eDepthExec x) hp
      (fun _ hm => ((mem_primeDivisorSupport_iff hx).mp (mem_filter.mp hm).1).1) h
    exact ⟨h.trans (bank_dvd z hx),(mem_filter.mp hmem).2⟩
  · rintro ⟨hd,hz⟩
    have he : 1 ≤ eDepthExec x p := Nat.pos_of_ne_zero fun h =>
      (eDepthExec_spec hx hp.two_le).2 (by simpa only [h,zero_add,pow_one] using hd)
    have hv : p ∣ p ^ eDepthExec x p := by simpa using Nat.pow_dvd_pow p he
    exact hv.trans (dvd_prod_of_mem (fun q => q ^ eDepthExec x q)
      (mem_filter.mpr ⟨(mem_primeDivisorSupport_iff hx).mpr ⟨hp,hd⟩,hz⟩))

theorem bank_residual_clear (z : ℕ) (hx : 1 ≤ x) : isZRough z (x / bankPart z x) := by
  have hb := Nat.pos_of_dvd_of_pos (bank_dvd z hx) hx
  have he := congrArg (· / bankPart z x) (bank_split z hx)
  rw [Nat.mul_div_cancel_left _ hb] at he
  rw [← he]
  refine above_bank_iff.mpr fun p hp hd => ?_
  have hmem := prime_dvd_finset_prod_pow (S := (primeDivisorSupport x).filter (fun r => ¬r ≤ z))
    (f := eDepthExec x) hp
    (fun _ hm => ((mem_primeDivisorSupport_iff hx).mp (mem_filter.mp hm).1).1) hd
  exact lt_of_not_ge (mem_filter.mp hmem).2

/-- The horizon is address dependent. No lower bound on the number of
    labels is necessary when their absorbed powers already meet it. -/
theorem bank_residual_prime (hx : 1 ≤ x) (hh : x < bankPart z x * (z+1)^2) :
    x / bankPart z x = 1 ∨ (x / bankPart z x).Prime := by
  have hprod := Nat.mul_div_cancel' (bank_dvd z hx)
  have hl : 0 < x / bankPart z x := Nat.pos_of_mul_pos_left (hprod.symm ▸ hx :
    0 < bankPart z x * (x / bankPart z x))
  have hu : x / bankPart z x < (z+1)^2 := Nat.lt_of_mul_lt_mul_left (hprod.trans_lt hh)
  rcases Nat.eq_or_lt_of_le hl with h | h
  · exact Or.inl h.symm
  right
  by_contra hn
  have hm := above_head h (bank_residual_clear z hx)
  exact hu.not_ge ((Nat.pow_le_pow_left (show z+1 ≤ _ from hm) 2).trans
    (Nat.minFac_sq_le_self hl hn))

theorem two_lower_bank_horizon (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hs : 1 < (lowerBand z x).card) :
    x < bankPart z x * (z+1)^2 := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hs
  obtain ⟨hp,ap⟩ := mem_filter.mp hp
  obtain ⟨hq,aq⟩ := mem_filter.mp hq
  obtain ⟨pp,_,dp⟩ := (proper_read_on_shell hx).mp hp
  obtain ⟨pq,_,dq⟩ := (proper_read_on_shell hx).mp hq
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hd := ((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd
    ((bank_support hx1 pp).mpr ⟨dp,ap⟩) ((bank_support hx1 pq).mpr ⟨dq,aq⟩)
  have hprod := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (bank_dvd z hx1) hx1) hd
  have hl := (Nat.mul_le_mul (above_bank_iff.mp hc p pp dp)
    (above_bank_iff.mp hc q pq dq)).trans hprod
  calc
    x ≤ N*N+2*N := (mem_Ioc.mp hx).2
    _ < (N+1)*(N+1) := by nlinarith
    _ ≤ ((y+1)*(z+1))*((y+1)*(z+1)) := Nat.mul_le_mul he he
    _ ≤ _ := by rw [mul_mul_mul_comm,sq]; exact Nat.mul_le_mul_right _ hl

theorem upper_band_from_bank (hx : x ∈ shellSet N)
    (hh : x < bankPart z x * (z+1)^2) :
    (upperBand z x).card = 0 ↔ bankPart z x ≤ N ∨ bankPart z x = x := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  let d := bankPart z x
  let v := x/d
  have he : d*v = x := Nat.mul_div_cancel' (bank_dvd z hx1)
  have hc := reciprocal_shell_cut (show d*v ∈ shellSet N by rwa [he])
  have mem (p : ℕ) (hp : p ∈ upperBand z x) : p ∣ v ∧ p ≤ N := by
    obtain ⟨hm,hz⟩ := mem_filter.mp hp
    obtain ⟨pp,hl,hd⟩ := (proper_read_on_shell hx).mp hm
    rw [← he] at hd
    exact ⟨(pp.dvd_mul.mp hd).resolve_left
      (fun h => hz.not_ge ((bank_support hx1 pp).mp h).2),hl⟩
  constructor
  · intro hu
    rcases bank_residual_prime hx1 hh with h|h
    · right; change v = 1 at h
      rwa [h,mul_one] at he
    left
    refine hc.mpr (lt_of_not_ge fun hle => ?_)
    have hv := above_bank_iff.mp (bank_residual_clear z hx1) v h (dvd_refl v)
    have hm : v ∈ upperBand z x := mem_filter.mpr ⟨(proper_read_on_shell hx).mpr
      ⟨h,hle,he ▸ (dvd_mul_left v d)⟩,hv⟩
    exact (card_pos.mpr ⟨v,hm⟩).ne' hu
  · intro h
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
    have pp := ((proper_read_on_shell hx).mp (mem_filter.mp hp).1).1
    obtain ⟨hd,hl⟩ := mem p hp
    rcases h with h | h
    · have hv := hc.mp h
      have hpv : v.Prime := (bank_residual_prime hx1 hh).resolve_left
        (fun ho => by change v = 1 at ho; rw [ho] at hd; exact pp.not_dvd_one hd)
      exact hv.not_ge (((Nat.prime_dvd_prime_iff_eq pp hpv).mp hd).symm.le.trans hl)
    · have hv : v = 1 := by unfold v d; rw [h,Nat.div_self hx1]
      exact pp.not_dvd_one (hv ▸ hd)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
