import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {N b x p q u : ℕ}

def cutCells (N b x : ℕ) :=
  (gapPrimes b N ×ˢ gapPrimes b N).filter fun c =>
    c.1 < c.2 ∧ (c.1*c.2)^6 ≤ N^7 ∧ c.1*c.2 ∣ x

def terminalCells (N b x : ℕ) :=
  (cutCells N b x).filter fun c => isZRough (gridRoot N) (x/(c.1*c.2))

theorem cut_label_power (hb : N < (b+1)^3)
    (hc : (p,q) ∈ cutCells N b x) : q^6 < N^5 := by
  obtain ⟨hh,_,he,_⟩ := mem_filter.mp hc
  obtain ⟨hp,hq⟩ := mem_product.mp hh
  have hg := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hn := (mem_filter.mp hp).2.pos.trans_le (mem_Ioc.mp (mem_filter.mp hp).1).2
  have ha := hb.trans_le (Nat.pow_le_pow_left (show b+1 ≤ p from hg) 3)
  have h2 : N^2 < p^6 := by
    rw [show 6 = 3*2 by norm_num, pow_mul]
    exact Nat.pow_lt_pow_left ha (by norm_num)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ N^2 by positivity)
  calc
    N^2*q^6 < p^6*q^6 := Nat.mul_lt_mul_of_pos_right h2 (pow_pos (mem_filter.mp hq).2.pos _)
    _ ≤ N^2*N^5 := by rw [←mul_pow,←pow_add]; exact he

theorem cut_quotient_range (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hc : (p,q) ∈ cutCells N b x) (hu : p*q*u = x) :
    N^5 < u^6 ∧ u < (gridRoot N+1)^2 ∧ (N < p*q ↔ u ≤ N) := by
  obtain ⟨hh,_,he,_⟩ := mem_filter.mp hc
  obtain ⟨hp,hq⟩ := mem_product.mp hh
  have hp1 := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hq1 := (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hm := (mem_filter.mp hx).1
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hm
  refine ⟨?_,?_,by simpa only [not_le,not_lt] using not_congr (reciprocal_shell_cut (d:=p*q) (u:=u) (hu.symm ▸ hm))⟩
  · have hl' := Nat.pow_lt_pow_left hl (by norm_num : (6:ℕ) ≠ 0)
    rw [←hu,mul_pow (p*q),←sq N,←pow_mul,show 2*6 = 7+5 by norm_num,pow_add] at hl'
    exact lt_of_mul_lt_mul_left (hl'.trans_le (Nat.mul_le_mul_right _ he)) (Nat.zero_le _)
  have hr : N+1 ≤ (b+1)*(gridRoot N+1) := paired_cube_cut hb
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p*q))
  rw [hu]
  calc
    x < (N+1)^2 := by nlinarith only [hh]
    _ ≤ ((b+1)*(gridRoot N+1))^2 := Nat.pow_le_pow_left hr 2
    _ ≤ p*q*(gridRoot N+1)^2 := by
      rw [mul_pow,sq (b+1)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hp1 hq1)

theorem terminal_prime (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hc : (p,q) ∈ terminalCells N b x) :
    let u := x/(p*q)
    p*q*u = x ∧ q < u ∧ u.Prime ∧ (N < p*q ↔ u ≤ N) := by
  obtain ⟨hh,hr⟩ := mem_filter.mp hc
  let u := x/(p*q)
  have he : p*q*u = x := Nat.mul_div_cancel' (mem_filter.mp hh).2.2.2
  obtain ⟨hl,hu,hcut⟩ := cut_quotient_range hb hx hh he
  have hq : q < u := lt_of_not_ge fun h =>
    (cut_label_power hb hh).not_ge (hl.le.trans (Nat.pow_le_pow_left h 6))
  have hv := (mem_filter.mp (mem_product.mp (mem_filter.mp hh).1).2).2.one_lt.trans hq
  refine ⟨he,hq,?_,hcut⟩
  by_contra hn
  exact hu.not_ge ((Nat.pow_le_pow_left
    (show gridRoot N+1 ≤ u.minFac from above_head hv hr) 2).trans
      (Nat.minFac_sq_le_self (by linarith) hn))

/-- Even a competing cell with no screening on its cofactor is excluded. -/
theorem terminal_unique (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hc : (p,q) ∈ terminalCells N b x) : cutCells N b x = {(p,q)} := by
  obtain ⟨he,hq,hpu,_⟩ := terminal_prime hb hx hc
  have hm := (mem_filter.mp hc).1
  obtain ⟨hmp,hlt,_,_⟩ := mem_filter.mp hm
  obtain ⟨pp,pq⟩ := mem_product.mp hmp
  ext ⟨i,j⟩
  rw [mem_singleton]
  refine ⟨fun hij => ?_,fun h => h.symm ▸ hm⟩
  have hsize := cut_label_power hb hij
  have hu := (cut_quotient_range hb hx hm he).1
  have hj : j < x/(p*q) := lt_of_not_ge fun h =>
    hsize.not_ge (hu.le.trans (Nat.pow_le_pow_left h 6))
  obtain ⟨hij,hlt',_,hd⟩ := mem_filter.mp hij
  obtain ⟨hi,hj'⟩ := mem_product.mp hij
  have go (a : ℕ) (ha : Nat.Prime a) (ht : a < x/(p*q)) (hv : a ∣ x) :
      a = p ∨ a = q := by
    have hm' : a ∣ p*q*(x/(p*q)) := he.symm ▸ hv
    rcases ha.dvd_mul.mp hm' with h | h
    · exact (ha.dvd_mul.mp h).imp
        (Nat.prime_dvd_prime_iff_eq ha (mem_filter.mp pp).2).mp
        (Nat.prime_dvd_prime_iff_eq ha (mem_filter.mp pq).2).mp
    exact (ht.ne ((Nat.prime_dvd_prime_iff_eq ha hpu).mp h)).elim
  have ha := go i (mem_filter.mp hi).2 (lt_trans hlt' hj) ((dvd_mul_right i j).trans hd)
  have hb' := go j (mem_filter.mp hj').2 hj ((dvd_mul_left j i).trans hd)
  change p < q at hlt
  change i < j at hlt'
  rcases ha with h|h <;> rcases hb' with k|k
  all_goals first | exact Prod.ext h k | linarith only [h,k,hlt,hlt']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
