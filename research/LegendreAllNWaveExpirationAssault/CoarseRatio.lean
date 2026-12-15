import AlignedSubinterval
import CrestRungs
import VerticalCrest
import ShellOctaves
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem crest_width {x y B : ℕ} (hl : 30 ≤ x) (he : x ≤ y) (hb : y+30 ≤ B) :
    let k := y/30+1-x/30
    crestValue y ≤ crestValue x * 2^(40*k) * B^211 := by
  intro k
  let i := x/30
  have hi : 0 < i := (Nat.le_div_iff_mul_le (by norm_num : 0 < 30)).mpr (by simpa)
  have hr : i+k = y/30+1 := Nat.add_sub_of_le
    ((Nat.div_le_div_right he).trans (Nat.le_succ _))
  have hv : 30*i ≤ x := Nat.mul_div_le x 30
  have hv' : x ≤ 30*i+30 := by
    have ht := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 30)).mp (Nat.lt_succ_self i)
    linarith
  have ha : y ≤ 30*(i+k) := by
    rw [hr,mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by norm_num : 0 < 30)).mp (Nat.lt_succ_self _)).le
  have hu : 30*(i+k) ≤ y+30 := by
    rw [hr,mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hu' : i+k ≤ B := by linarith
  have hp : 0 < B := by linarith
  have h := (crest_growth hi k).2
  have h' := (Nat.le_mul_of_pos_right _ (pow_pos hi 31)).trans h
  calc
    _ ≤ crestValue (30*(i+k)) * B^90 := crest_short ha (hu.trans hb) hp hu
    _ ≤ crestValue (30*i) * riseRate^k * (i+k)^31 * B^90 :=
      Nat.mul_le_mul_right _ h'
    _ ≤ crestValue x * B^90 * (2^40)^k * B^31 * B^90 := by
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
        (crest_short hv (by linarith) hp hv') ?_) (Nat.pow_le_pow_left hu' _))
      exact Nat.pow_le_pow_left (by norm_num [riseRate]) _
    _ = _ := by rw [show (211:ℕ) = 90+31+90 by norm_num,pow_add,pow_add B,←pow_mul]; ac_rfl

theorem coarse_charge {N x y m : ℕ} (hn : 2^25 ≤ N) (hl : N ≤ x)
    (he : x+m=y) (hu : y ≤ shellTop N) (hw : 1000*N*(Nat.log 2 N+2) ≤ m) :
    crestValue y * (shellTop N)^N * 2^(m/10) ≤ crestValue x * 2^(36*m/25) := by
  let l := Nat.log 2 N+2
  have h0 : 30 ≤ x := by linarith
  have hy : shellTop N ≤ 2^(2*l) := (shell_heights hn (show 0^3 ≤ shellTop N by simp)).1
  have hf : y+30 ≤ 2^(2*l+1) := by rw [pow_succ];linarith
  have h := crest_width h0 (show x ≤ y by linarith) hf
  let k := y/30+1-x/30
  have hh : 30*k ≤ m+60 := by
    have ht : x < (x/30+1)*30 :=
      (Nat.div_lt_iff_lt_mul (by norm_num : 0<30)).mp (Nat.lt_succ_self _)
    have hk : x/30+k=y/30+1 := Nat.add_sub_of_le
      ((Nat.div_le_div_right (show x ≤ y by linarith)).trans (Nat.le_succ _))
    linarith only [ht,hk,he,Nat.mul_div_le y 30]
  have hc : 40*k+(2*l+1)*211+2*l*N+m/10 ≤ 36*m/25 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 25)).mpr
    change 1000*N*l ≤ m at hw
    have hl' : 2 ≤ l := Nat.le_add_left _ _
    linarith only [hh,hw,hn,hl',Nat.mul_le_mul_right l hn,Nat.div_mul_le_self m 10]
  calc
    _ ≤ crestValue x*2^(40*k)*(2^(2*l+1))^211*(2^(2*l))^N*2^(m/10) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h (Nat.pow_le_pow_left hy N))
    _ ≤ _ := by
      rw [←pow_mul,←pow_mul,mul_assoc (crestValue x) _ (2^_),←pow_add,
          mul_assoc (crestValue x) _ (2^_),←pow_add,mul_assoc (crestValue x),←pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hc)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
