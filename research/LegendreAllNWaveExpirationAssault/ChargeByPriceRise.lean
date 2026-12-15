import HighLabelReturn
import PulseBandLinearity
import LabelBandCuts
import OwnerTurnoverRead
import PricedCrestTurns
import OwnerPrice
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def priceRise (z : ℕ) := (ownerPrice (z+1):ℤ)-ownerPrice z

theorem price_rise_pos (z : ℕ) : 0 ≤ priceRise z :=
  sub_nonneg.mpr (Int.ofNat_le.mpr
    (Nat.log_mono_right (Nat.pow_le_pow_left (Nat.le_succ z) _)))

theorem price_rise_total (p : ℕ) : ∑ z ∈ range p, priceRise z = (ownerPrice p:ℤ) := by
  have he := sum_range_sub (fun i => (ownerPrice i:ℤ)) p
  have hz : ownerPrice 0 = 0 := by rw [ownerPrice,zero_pow (by norm_num),Nat.log_zero_right]
  rw [hz,Nat.cast_zero,sub_zero] at he
  exact he

theorem price_by_height {N p : ℕ} (hp : p ≤ N^2) (f : ℕ → ℤ) :
    (ownerPrice p:ℤ)*f p = ∑ z ∈ range (N^2), priceRise z * highLabel f (z+1) p := by
  have hs : (range (N^2)).filter (fun z => z+1≤p) = range p := by
    ext z
    simp only [mem_filter,mem_range,Nat.succ_le_iff]
    exact and_iff_right_of_imp (fun h => h.trans_le hp)
  simp only [highLabel,mul_ite,mul_zero,←sum_filter,hs,←sum_mul,price_rise_total]

theorem price_band_bound {N T A L D : ℕ} {f : ℕ → ℤ}
    (hd : 0 < D) (ht : D^2*30 ≤ T) (hn : 16*T^33 ≤ N)
    (ha : 6 ≤ A) (hh : N ≤ T*A) (he : A+L ≤ N+1)
    (hf : ∀ p, |f p| ≤ ((1:ℕ):ℤ)) (hper : ∀ p d, D ∣ d → f (p+d)=f p) :
    (T:ℤ)*|paidChunk crestSign (fun p => (ownerPrice p:ℤ)*f p) N A L| ≤
      1720*((Nat.log 2 N:ℤ)+1)*N^2 := by
  have ha' : 0 < A := by linarith
  have h1 : paidChunk crestSign (fun p => (ownerPrice p:ℤ)*f p) N A L =
      ∑ z ∈ range (N^2), priceRise z*paidChunk crestSign (highLabel f (z+1)) N A L := by
    simp_rw [←paid_scale]
    rw [←paid_sum crestSign (fun z p => priceRise z*highLabel f (z+1) p)]
    refine paid_rows_ext ha' he fun j p hj _ _ _ h => price_by_height ?_ f
    have ht' : 0 < T := (Nat.mul_pos (pow_pos hd _) (by norm_num : 0 < 30)).trans_le ht
    have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
    nlinarith only [h,Nat.mul_le_mul_left p (ha.trans hj),Nat.le_self_pow
      (by norm_num : (2:ℕ)≠0) N,hn']
  rw [h1]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Int.natCast_nonneg T)).trans
  rw [mul_sum]
  have h2 (z : ℕ) (_ : z ∈ range (N^2)) :
      (T:ℤ)*|priceRise z*paidChunk crestSign (highLabel f (z+1)) N A L| ≤
        priceRise z*(43*(N:ℤ)^2) := by
    rw [abs_mul,abs_of_nonneg (price_rise_pos z),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (high_band hd ht hn ha' hh he (Nat.succ_pos z) hf hper)
      (price_rise_pos z)
  apply (sum_le_sum h2).trans
  rw [←sum_mul,price_rise_total]
  have hc : ownerPrice (N^2) ≤ 40*(Nat.log 2 N+1) := by
    have hu := Nat.pow_le_pow_left (Nat.pow_le_pow_left
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le 2) 20
    unfold ownerPrice
    apply (Nat.log_mono_right hu).trans
    rw [←pow_mul,←pow_mul,Nat.log_pow (by norm_num : 1 < 2)]
    exact le_of_eq (by rw [Nat.succ_eq_add_one];ring)
  exact_mod_cast (show ownerPrice (N^2)*(43*N^2) ≤ 1720*(Nat.log 2 N+1)*N^2 by
    linarith only [Nat.mul_le_mul_right (43*N^2) hc])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
