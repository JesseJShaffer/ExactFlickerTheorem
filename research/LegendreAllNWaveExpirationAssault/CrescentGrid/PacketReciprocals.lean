import FactorialBand
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {a y s : ℕ}

def packetReciprocal (a y : ℕ) : ℚ :=
  ∑ p ∈ gapPrimes a y, (1 : ℚ)/p

def packetTowers (a y : ℕ) : ℚ :=
  ∑ p ∈ gapPrimes a y, (1 : ℚ)/((p : ℚ) - 1)

theorem packet_rounding (a y M : ℕ) :
    (M : ℚ)*packetReciprocal a y ≤
    (↑(∑ p ∈ gapPrimes a y, M/p) : ℚ) + (gapPrimes a y).card := by
  have hc : ((gapPrimes a y).card : ℚ) = ∑ _p ∈ gapPrimes a y, (1:ℚ) := by simp
  rw [packetReciprocal,mul_sum,Nat.cast_sum,hc,←sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hv := (mem_filter.mp hp).2.pos
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast hv : (0:ℚ)<p)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self (M/p))).le

theorem packet_span (ha : 1 ≤ a) (hy : a ≤ y) (h : (128*y)^12 ≤ (a+1)^(s+12)) :
    packetReciprocal a y ≤ (s:ℚ)/12 + 1/32 := by
  let j := Nat.log 2 (32*y/a) + 1
  have hp : 1 ≤ 32*y/a := (Nat.le_div_iff_mul_le ha).mpr (by linarith)
  have hm : 32*y < 2^j*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_pow_succ_log_self
    (by norm_num : 1 < 2) _)
  have hq : 2^j*a ≤ 64*y := by
    have hd := (Nat.mul_le_mul_right a (Nat.pow_log_le_self 2 (Nat.ne_of_gt hp))).trans
      (Nat.div_mul_le_self (32*y) a)
    dsimp only [j]
    rw [pow_succ]
    linarith only [hd]
  clear_value j
  have he : 2^j * (a+1) ≤ 128*y := by
    have h2 := Nat.mul_le_mul_left (2^j) ha
    nlinarith only [h2,hq]
  have hj : (2^j)^12 ≤ (a+1)^s := by
    have hh := (Nat.pow_le_pow_left he 12).trans h
    rw [mul_pow,pow_add _ s 12] at hh
    exact le_of_mul_le_mul_right hh (by positivity)
  have hs := factorial_band_payment (y:=y) ha hj
  have hc : (gapPrimes a y).card ≤ y := by
    refine (card_le_card (filter_subset _ (Ioc a y))).trans ?_
    rw [Nat.card_Ioc]
    exact Nat.sub_le _ _
  have hM : 0 < a*2^j := by positivity
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < ↑(a*2^j) by exact_mod_cast hM)
  refine (packet_rounding a y _).trans ?_
  have hlt : 32*(gapPrimes a y).card < a*2^j := by linarith only [hc,hm]
  have h1 : ((∑ p ∈ gapPrimes a y, a*2^j/p : ℕ) : ℚ)*12 ≤ ↑(a*2^j)*(s:ℚ) := by exact_mod_cast hs
  have h2 : (32:ℚ)*(gapPrimes a y).card < ↑(a*2^j) := by exact_mod_cast hlt
  linarith only [h1,h2]

theorem packet_triple (ha : 2^84 ≤ a+1) (hy : a ≤ y)
    (hh : y^3 ≤ (a+1)^5) :
    packetReciprocal a y ≤ 25/32 := by
  have h1 : 1 ≤ a := by linarith
  have h : (128*y)^12 ≤ (a+1)^(9+12) := by
    calc
      _ = 2^84*(y^3)^4 := by rw [mul_pow,←pow_mul]; norm_num
      _ ≤ (a+1)*((a+1)^5)^4 := Nat.mul_le_mul ha (Nat.pow_le_pow_left hh _)
      _ = _ := by ring
  exact (packet_span h1 hy h).trans (by norm_num)

theorem packet_double (ha : 2^84 ≤ a+1) (hh : y^2 ≤ (a+1)^3) :
    packetReciprocal a y ≤ 59/96 := by
  rcases le_or_gt a y with hy|hy
  · have h1 : 1 ≤ a := by linarith
    have h : (128*y)^12 ≤ (a+1)^(7+12) := by
      calc
        _ = 2^84*(y^2)^6 := by rw [mul_pow,←pow_mul]; norm_num
        _ ≤ (a+1)*((a+1)^3)^6 := Nat.mul_le_mul ha (Nat.pow_le_pow_left hh _)
        _ = _ := by ring
    exact (packet_span h1 hy h).trans (by norm_num)
  have he : Ioc a y = ∅ := Ioc_eq_empty_of_le hy.le
  norm_num [packetReciprocal,gapPrimes,he]

theorem tower_price (ha : 2^84 ≤ a+1) (hy : a ≤ y) (hh : y^3 ≤ (a+1)^5) :
    packetTowers a y ≤ 11/14 := by
  have h : packetTowers a y ≤ (257/256)*packetReciprocal a y := by
    rw [packetTowers,packetReciprocal,mul_sum]
    refine sum_le_sum fun p hp => ?_
    have ht : 257 ≤ p := by linarith only [(mem_Ioc.mp (mem_filter.mp hp).1).1,ha]
    have hv : (257:ℚ) ≤ p := by exact_mod_cast ht
    have hu : (0:ℚ) < (p:ℚ)-1 := by linarith
    have h0 : (0:ℚ) < p := by linarith
    field_simp
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_left (packet_triple ha hy hh)
    (by norm_num : (0:ℚ) ≤ 257/256)).trans (by norm_num))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
