import MirrorDigits
import PowerHalf
import PowerSubsets

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

theorem mirror_even_zero (hx : x ∈ shellSet N) (hw : 0 < smallOmega x)
    (he : Even (smallOmega x)) : mirrorPhase N x = 0 := by
  let F := primeDivisorSupport x
  have hc : mirrorPhase N x = ∑ S ∈ longPowers N x, (-1:ℤ)^S.card := by
    refine sum_bij' (fun S _ => F \ S) (fun S _ => F \ S) ?_ ?_ ?_ ?_ ?_
    · intro T ht
      obtain ⟨ha,hb⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
        (power_horizon hx (mem_powerset.mp ha)).mp hb⟩
    · intro T ht
      obtain ⟨ha,hb⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(power_horizon hx sdiff_subset).mpr ?_⟩
      rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha)]
    · exact fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hs).1)
    · exact fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hs).1)
    intro T ht
    have h : (F \ T).card + T.card = smallOmega x :=
      card_sdiff_add_card_eq_card (mem_powerset.mp (mem_filter.mp ht).1)
    have hpow : (-1:ℤ)^((F \ T).card+T.card) = 1 := h.symm ▸ he.neg_one_pow
    rw [pow_add] at hpow
    calc
      _ = ((-1:ℤ)^(F \ T).card * (-1:ℤ)^T.card) * (-1:ℤ)^T.card := by rw [hpow,one_mul]
      _ = _ := by rw [mul_assoc,←pow_add,Even.neg_one_pow (Even.add_self _),mul_one]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < F.card from hw)
  have ht := prod_one_add (f:=fun _ : ℕ => (-1:ℤ)) F
  rw [prod_eq_zero hp (by norm_num)] at ht
  simp only [prod_const] at ht
  have hi := sum_filter_add_sum_filter_not (s:=F.powerset)
    (fun T => sourceProduct x T ≤ N) (fun T => (-1:ℤ)^T.card)
  simp only [not_le] at hi
  rw [←ht] at hi
  change mirrorPhase N x + ∑ T ∈ longPowers N x, (-1:ℤ)^T.card = 0 at hi
  linarith only [hi,hc]

/-- Individual source powers are the rank-one digits on the same short grid. -/
theorem source_count_grid (hx : x ∈ shellSet N) :
    (shortSources N x).card = ((unitaryDigits N x).filter fun d => smallOmega d = 1).card := by
  have hv (p : ℕ) (hp : p ∈ shortSources N x) :
      sourcePower x p ∈ unitaryDigits N x ∧ primeDivisorSupport (sourcePower x p) = {p} := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    have hh : ({p} : Finset ℕ) ∈ shortPowers N x :=
      mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),by simpa [sourceProduct]⟩
    simpa only [sourceProduct,prod_singleton] using unitary_address hx hh
  refine card_bij (fun p _ => sourcePower x p) ?_ ?_ ?_
  · exact fun p hp => mem_filter.mpr ⟨(hv p hp).1,by rw [smallOmega,(hv p hp).2,card_singleton]⟩
  · intro p hp q hq he
    have hm := (hv p hp).2
    rw [he,(hv q hq).2] at hm
    exact singleton_injective hm.symm
  intro d hd
  obtain ⟨ha,hb⟩ := mem_filter.mp hd
  obtain ⟨ht,hu⟩ := unitary_source hx ha
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (primeDivisorSupport d).card = 1 from hb)
  rw [hp] at ht hu
  obtain ⟨hq,hr⟩ := mem_filter.mp ht
  rw [sourceProduct,prod_singleton] at hr hu
  exact ⟨p,mem_filter.mpr ⟨singleton_subset_iff.mp (mem_powerset.mp hq),hr⟩,hu⟩


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
