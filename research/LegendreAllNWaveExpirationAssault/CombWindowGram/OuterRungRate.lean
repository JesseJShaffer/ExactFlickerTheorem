import RungSummation
import KeyOctaves
import MiddleKeyRate
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {u v a d : ℕ}

def gapRate (u v : ℕ) : ℚ := ∑ p ∈ gapPrimes u v, (1:ℚ)/p

theorem outer_rung_fit (hu : 4 ≤ u) (ha : u < 2^(a+1))
    (hv : v^2 ≤ (u+1)^3) : v ≤ 2^((a+3)/2)*u := by
  have hd : a+2 ≤ (a+3)/2*2 := by
    have h := Nat.lt_div_mul_add (a:=a+3) (show 0 < 2 by norm_num)
    linarith
  have he : (u+1)^2 ≤ 2*u^2 := by nlinarith
  have ht := Nat.mul_le_mul he (show u+1 ≤ 2^(a+1) from ha)
  apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
  rw [mul_pow,←pow_mul]
  refine hv.trans ?_
  rw [pow_succ]
  apply ht.trans
  rw [show 2*u^2*2^(a+1) = 2^(a+2)*u^2 by rw [pow_succ 2 (a+1)];ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hd)

theorem outer_secant (ha : 4 ≤ a) (hd : 1 ≤ d) (hb : 2*d ≤ a+3) :
    12*(a:ℚ)*octaveRate a d ≤ 5*a+48 := by
  have h1 : (4:ℚ) ≤ a := by exact_mod_cast ha
  have h2 : 2*(d:ℚ) ≤ a+3 := by exact_mod_cast hb
  have hs := octave_secant (by linarith : 0 < a) hd
  apply le_of_mul_le_mul_left _ (show 0 < (a:ℚ)+d by positivity)
  linarith only [hs,h1,pow_le_pow_left₀ (by positivity) h2 2,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a : (0:ℚ) ≤ a),
    (Nat.cast_nonneg d : (0:ℚ) ≤ d)]

theorem gap_rate_octave (hu : 2^216 ≤ u) (hv : v^2 ≤ (u+1)^3) :
    gapRate u v ≤ 7/16 := by
  let a := Nat.log 2 u
  let d := (a+3)/2
  have ha : 216 ≤ a := Nat.le_log_of_pow_le (by norm_num) hu
  have h4 : 4 ≤ u := by linarith
  have hz := outer_rung_fit h4 (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) u) hv
  let S := (Ico u v).filter fun i => (i+1).Prime
  have hq : gapRate u v ≤ ∑ i ∈ S, (1:ℚ)/i := by
    apply sum_le_sum_of_injOn (fun p => p-1)
    · intro p hp q hq he
      have hp' := (mem_filter.mp hp).2.pos
      have hq' := (mem_filter.mp hq).2.pos
      simpa [Nat.sub_add_cancel hp',Nat.sub_add_cancel hq'] using congrArg Nat.succ he
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨h,hp⟩ := mem_filter.mp hp
      obtain ⟨hl,hr⟩ := mem_Ioc.mp h
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by linarith [Nat.sub_add_cancel hp.pos],
        by linarith [Nat.sub_add_cancel hp.pos]⟩,by rwa [Nat.sub_add_cancel hp.pos]⟩
    · intro p hp
      have h := (mem_filter.mp hp).2.two_le
      apply one_div_le_one_div_of_le
      · exact_mod_cast (by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ p)] : 0 < p-1)
      exact_mod_cast Nat.sub_le p 1
    exact fun _ _ _ => by positivity
  have hp := Nat.pow_log_le_self 2 (by linarith : u ≠ 0)
  have he := (octave_key_budget (d:=d) (by linarith : 0 < a) hp
    (show S ⊆ Ico u (2^d*u) from Subset.trans (filter_subset _ _) (Ico_subset_Ico le_rfl hz))
    (fun _ h => (mem_filter.mp h).2)).1
  have ht := outer_secant (show 4 ≤ a by linarith)
    (show 1 ≤ d by unfold d; rw [Nat.le_div_iff_mul_le (by norm_num)];linarith)
    (Nat.mul_div_le _ _)
  have h1 : (216:ℚ) ≤ a := by exact_mod_cast ha
  have hu' : (a:ℚ)+10 ≤ u := by
    exact_mod_cast (rung_slack (show 4 ≤ a by linarith)).trans hp
  apply hq.trans
  apply le_of_mul_le_mul_left _ (show 0 < (u:ℚ)*a by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg a : (0:ℚ) ≤ a),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ (u:ℚ)+1 by positivity),hu',h1,
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg u : (0:ℚ) ≤ u)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
