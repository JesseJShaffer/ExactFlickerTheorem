import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
import Topologies.ModularTopologies
import FlickerWaveform.PrefixCoset_Definition
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion LegendreTail98LargeLcmAndBlockPure
open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
variable {n t m P : ℕ}

/-- Quotient and residue in any embedded ruler, with both end waves paid. -/
theorem wave_zero_clip (hm : 0 < m) (hp : 0 < P) (hd : P ∣ genPrimorial n) :
    m*P*(cap2ZeroFiber n t m).card ≤ (2*genPrimorial n + 2*m*P)*P.totient := by
  let W := genPrimorial n
  let l := t*W/(m*P)
  let u := (t+2)*W/(m*P)
  have h : (cap2ZeroFiber n t m).card ≤ ((Icc l u) ×ˢ (unitResidueFinset P)).card := by
    apply card_le_card_of_injOn (fun x => (x/m/P,x/m%P))
    · intro x hx
      obtain ⟨ha,hb,hc⟩ := mem_filter.mp hx
      obtain ⟨hl,hu⟩ := mem_Ico.mp ha
      refine mem_product.mpr ⟨mem_Icc.mpr ?_,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩⟩
      · change l ≤ x/m/P ∧ x/m/P ≤ u
        rw [Nat.div_div_eq_div_mul]
        exact ⟨Nat.div_le_div_right hl,Nat.div_le_div_right hu.le⟩
      · have ht := (hc.of_dvd_right hd).of_dvd_left (Nat.div_dvd_of_dvd hb)
        rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec, Nat.gcd_comm]
        exact ht
    · intro x hx y hy he
      obtain ⟨ha,hb⟩ := Prod.mk.inj he
      have hr := Nat.mod_add_div (x/m) P
      rw [ha,hb,Nat.mod_add_div] at hr
      exact (Nat.mul_div_cancel' (mem_filter.mp hx).2.1).symm.trans
        ((congrArg (m*·) hr.symm).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2.1))
  rw [card_product,unitResidueFinset_card_eq_totient,Nat.card_Icc] at h
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  have hc : l ≤ u := Nat.div_le_div_right (Nat.mul_le_mul_right W (Nat.le_add_right t 2))
  have hh : m*P*(u+1-l)+m*P*l=m*P*(u+1) := by
    rw [← mul_add,Nat.sub_add_cancel (hc.trans (Nat.le_succ _))]
  have hL : t*W < m*P*(l+1) := Nat.lt_mul_div_succ _ (Nat.mul_pos hm hp)
  have hU : m*P*u ≤ (t+2)*W := Nat.mul_div_le _ _
  change m*P*(u+1-l) ≤ 2*W+2*m*P
  linarith only [hh,hL,hU]

theorem wave_thirty_totient : Nat.totient 30 = 8 := by
  change Nat.totient (5*(3*2)) = 8
  rw [Nat.totient_mul (Nat.coprime_iff_gcd_eq_one.mpr rfl : Nat.Coprime 5 (3*2)),
    Nat.totient_mul (Nat.coprime_iff_gcd_eq_one.mpr rfl : Nat.Coprime 3 2)]
  norm_num [Nat.totient_prime]

/-- A small embedded ruler suffices when a long divisor has a unique mark. -/
theorem wave_zero_thirty (hn : 2 ≤ n) (hm : 0 < m) (hs : 3000*m ≤ genPrimorial n) :
    50*(m*(cap2ZeroFiber n t m).card) ≤ 27*genPrimorial n := by
  have hd := (show 30 ∣ genPrimorial 2 from dvd_of_eq rfl).trans (LegendreHeadCapAndAdaptiveGeode.earlier_mark_dvd hn)
  have he := wave_zero_clip (t := t) hm (by norm_num) hd
  rw [wave_thirty_totient] at he
  linarith only [he,hs]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
