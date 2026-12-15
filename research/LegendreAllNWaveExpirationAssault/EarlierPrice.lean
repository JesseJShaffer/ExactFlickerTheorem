import CoarseRatio
import FixedBankExchange
import WaveBirthDemand
import PriceShift
import OwnerPrice
import OrderedPayments
import ExteriorGrid
import PowerChange
import ExteriorFloor
import SignedCrest
import VerticalCrest
import SourceExchange
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem upper_ownership {N x y : ℕ} (hn : 0 < N) (hx : shellTop N / 6 ≤ x) (hl : N ≤ x)
    (he : x ≤ y) (hu : y ≤ shellTop N) :
    crestValue x * newSources x y * exteriorPhase N y ≤
      crestValue y * (shellTop N)^N * exteriorPhase N x := by
  have h1 : 0 < exteriorPhase N x := depth_pos _ _
  have h := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (crest_pos _) h1) (tower_pos _)) (fixed_exchange hx hl he hu)
  rw [mul_right_comm _ (exteriorPhase N x)] at h
  have ht := tower_limit (hn.trans_le (hl.trans (he.trans hu)))
  rw [shell_top_root] at ht
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))

theorem earlier_trace {N x : ℕ} (hl : 5*(shellTop N/6) ≤ x) (hu : x ≤ shellTop N) :
    priceTrace N x = (sumPrice N x : ℤ) - ∑ p ∈ oldExterior N, (ownerPrice p : ℤ) := by
  rw [priceTrace,sumPrice,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨_,hy,hp'⟩ := exterior_source hp
  have h1 := (Nat.le_div_iff_mul_le hp'.pos).mpr ((Nat.mul_le_mul_left 5 hy).trans hl)
  have h2 := (Nat.div_le_div_right hu).trans (exterior_ceiling hp).2
  rw [min_eq_right h2,max_eq_right h1,Nat.cast_mul,first_cast,mul_sub,mul_one]

theorem upper_movement {N x y : ℕ} (he : x ≤ y) (hu : y ≤ shellTop N) :
    ((oldExterior N).filter (fun p => firstMark x p ≠ firstMark y p)).card ≤ y-x := by
  rw [←Nat.card_Ioc]
  have loc (p : ℕ) (hp : p ∈ (oldExterior N).filter
      (fun p => firstMark x p ≠ firstMark y p)) :
      p*(y/p) ∈ Ioc x y := by
    obtain ⟨h,hne⟩ := mem_filter.mp hp
    have hl : x/p < y/p := lt_of_le_of_ne (Nat.div_le_div_right he)
      (fun hm => hne (by rw [firstMark,firstMark,hm]))
    rw [mul_comm]
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (exterior_source h).2.2.pos).mp hl,
      Nat.div_mul_le_self _ _⟩
  apply card_le_card_of_injOn (fun p => p*(y/p)) loc
  intro p hp q hq heq
  have hx := (mem_Ioc.mp (loc p hp)).1
  obtain ⟨_,_,hp'⟩ := exterior_source (mem_filter.mp hp).1
  obtain ⟨hn,_,hq'⟩ := exterior_source (mem_filter.mp hq).1
  have h : q ∣ p*(y/p) := by rw [show p*(y/p) = q*(y/q) from heq]; exact dvd_mul_right _ _
  rcases hq'.dvd_mul.mp h with h|h
  · exact (((Nat.dvd_prime hp').mp h).resolve_left hq'.ne_one).symm
  · have hpos : 0 < y/p := Nat.pos_of_ne_zero (fun e => by simp [e] at hx)
    exact False.elim (hn.not_ge ((Nat.le_of_dvd hpos h).trans
      ((Nat.div_le_div_right hu).trans (exterior_ceiling (mem_filter.mp hp).1).2)))

theorem earlier_charge {N x y : ℕ} (he : x ≤ y) (hu : y ≤ shellTop N) :
    (exteriorPhase N x)^20 * 2^sumPrice N y ≤
    (exteriorPhase N y)^20 * 2^(sumPrice N x + (y-x)) := by
  have h := prod_le_prod (s := oldExterior N)
    (fun p hp => single_charge (exterior_source hp).2.2.pos y x)
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_pow,
      prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,sum_add_distrib,sum_boole,Nat.cast_id] at h
  rw [prod_exterior,prod_exterior]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
    (Nat.add_le_add_left (upper_movement he hu) _)))

theorem earlier_fall {N x y m : ℕ} (hn : 2^25 ≤ N) (hl : N ≤ x)
    (hx : 5*(shellTop N/6) ≤ x) (he : x+m=y) (hu : y ≤ shellTop N)
    (hw : 1000*N*(Nat.log 2 N+2) ≤ m) (hp : 2^(36*m/25) ≤ newSources x y) :
    priceTrace N y - priceTrace N x + (m:ℤ) ≤ 18 := by
  have h : x ≤ y := by linarith
  have ha := upper_ownership (by linarith : 0 < N) (by linarith) hl h hu
  have hb := (coarse_charge hn hl he hu hw).trans (Nat.mul_le_mul_left _ hp)
  have ht := (Nat.mul_le_mul_right (exteriorPhase N y) hb).trans ha
  rw [mul_assoc (_ * (shellTop N)^N)] at ht
  have hd := Nat.le_of_mul_le_mul_left ht
    (Nat.mul_pos (crest_pos y) (pow_pos (show 0 < shellTop N by linarith) N))
  have hm := (Nat.mul_le_mul_right (2^sumPrice N y) (Nat.pow_le_pow_left hd 20)).trans
    (earlier_charge h hu)
  rw [mul_pow,mul_comm ((2^(m/10))^20),mul_assoc,←pow_mul,←pow_add] at hm
  have hh := Nat.le_of_mul_le_mul_left hm
    (pow_pos (show 0 < exteriorPhase N y from depth_pos _ _) 20)
  have hp' := (Nat.pow_le_pow_iff_right (by norm_num : 1<2)).mp hh
  have hm' : m%10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  rw [earlier_trace (hx.trans h) hu,earlier_trace hx (h.trans hu)]
  rw [show y-x=m by rw [←he,Nat.add_sub_cancel_left]] at hp'
  linarith only [hp',Nat.div_add_mod m 10,hm']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
