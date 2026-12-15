import AnalyticSignedHead
import AnalyticBandReserve
import Goldbach.Research.JhObstruction.JhMarkRelay
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar FirstWave
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

noncomputable section

variable {N y z : ℕ}

/-- Integer exponents control the continuous bracket even at a rounded head. -/
theorem band_ratio_room {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hy : 2 ≤ y) (hN : y ≤ N) (hs : N^a ≤ (y+1)^b) :
    1 - Real.log 2 - ((b:ℝ)/(2*a) - 1) - 5/Real.log y ≤
    1 - Real.log (Real.log N / Real.log y) - 4 / Real.log y := by
  have hl := Real.log_pos (show (1:ℝ) < y by exact_mod_cast (show 1 < y by linarith))
  have hn := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by linarith))
  have hN' : 0 < N := by linarith
  have he := Real.log_le_log (show (0:ℝ) < (N^a:ℕ) by positivity)
    (show ((N^a:ℕ):ℝ) ≤ (( (y+1)^b : ℕ) : ℝ) by exact_mod_cast hs)
  push_cast at he
  rw [Real.log_pow,Real.log_pow] at he
  have hc := Real.log_le_sub_one_of_pos (show 0 < ((y:ℝ)+1)/y by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hc
  have hd : (y:ℝ)+1 ≤ 2*y := by exact_mod_cast (show y+1 ≤ 2*y by linarith)
  have hg : Real.log ((y:ℝ)+1) ≤ Real.log y + 1 := by
    linarith only [hc,(div_le_iff₀ (by positivity : 0 < (y:ℝ))).mpr hd]
  have hq : Real.log N / Real.log y ≤ (b:ℝ)/a * (1+1/Real.log y) := by
    rw [div_le_iff₀ hl]
    have hj : ((b:ℝ)/a * (1+1/Real.log y))*Real.log y =
        b*(Real.log y+1)/a := by field_simp
    rw [hj,le_div_iff₀ (by positivity : (0:ℝ)<a)]
    linarith only [he,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg b : 0 ≤ (b:ℝ))]
  have hr := Real.log_le_log (div_pos hn hl) hq
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1+1/Real.log y by positivity)
  have hi := Real.log_le_sub_one_of_pos (show 0 < (b:ℝ)/(2*a) by positivity)
  rw [show (b:ℝ)/a = 2*(b/(2*(a:ℝ))) by field_simp,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at hr
  simp only [div_eq_mul_inv] at hr hu hi ⊢
  linarith only [hr,hu,hi]

def adverseChannels (N y z : ℕ) :=
  (pulseBank y).filter (fun p => 0 < signedChange N p (bandValue y z))

/-- Discard only channels that help. The weight stays inside each joint square. -/
def adverseEnergy (N y z : ℕ) : ℝ :=
  (∑ p ∈ adverseChannels N y z, 1/(p:ℝ)) *
    ∑ p ∈ adverseChannels N y z, (p:ℝ)*(signedChange N p (bandValue y z))^2

theorem adverse_energy_floor {D : ℝ} (hd : 0 < D)
    (h : D ≤ ∑ p ∈ pulseBank y, signedChange N p (bandValue y z)) :
    D^2 ≤ adverseEnergy N y z := by
  let S := adverseChannels N y z
  let f := fun p => signedChange N p (bandValue y z)
  have hs : D ≤ ∑ p ∈ S, f p := by
    rw [← sum_filter_add_sum_filter_not (pulseBank y) (fun p => 0 < f p)] at h
    exact h.trans (add_le_of_nonpos_right (sum_nonpos fun p hp =>
      le_of_not_gt (mem_filter.mp hp).2))
  have hne : S.Nonempty := nonempty_of_sum_ne_zero (hd.trans_le hs).ne'
  have hp (p : ℕ) (h : p ∈ S) : 0 < (p:ℝ) :=
    by exact_mod_cast (mem_filter.mp (mem_filter.mp h).1).2.pos
  have hw (p : ℕ) (h : p ∈ S) : 0 < 1/(p:ℝ) := one_div_pos.mpr (hp p h)
  have he := (div_le_iff₀ (sum_pos hw hne)).mp (sq_sum_div_le_sum_sq_div S f hw)
  simp only [one_div,div_inv_eq_mul] at he
  refine (pow_le_pow_left₀ hd.le hs 2).trans (he.trans_eq ?_)
  rw [mul_comm, show (∑ p ∈ S, (p:ℝ)⁻¹) = ∑ p ∈ S, 1/(p:ℝ) by simp only [one_div]]
  exact congrArg (_ * ·) (sum_congr rfl (fun _ _ => mul_comm _ _))

/-- Uniform lower bound on the frequency energy that a missed shell would
    require. Covers every head from the rounded four-ninths cut up to the square
    root. The mixed credit survives in full. -/
theorem pressure_four_ninths (hy : 2 ≤ y) (hl : 100 ≤ Real.log y)
    (hn : y ≤ N) (hz : y ≤ z) (hs : N^4 ≤ (y+1)^9) (he : N < (y+1)*(z+1))
    (hu : N*N+2*N < (z+1)^3) (hm : ¬ShellPrime N) :
    (2*(N:ℝ)/8 + ∑ x ∈ shellSet N, mixCredit y z x)^2 ≤ adverseEnergy N y z := by
  have hp : (shellSet N).filter Nat.Prime = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    have hu := (mem_Ioc.mp hx).2
    exact hm ⟨x,hp,(mem_Ioc.mp hx).1,by nlinarith⟩
  have hf := prime_mass_and_head_change hy hz hn he hu
  rw [hp,card_empty,Nat.cast_zero,mul_zero,zero_add] at hf
  have hpos : 0 < N := by linarith
  have hr := band_ratio_room (by norm_num : 0 < 4) (by norm_num : 0 < 9) hy hn hs
  have hi : 5/Real.log y ≤ 1/20 := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log y)]
    linarith
  have ht : 1/8 ≤ 1 - Real.log (Real.log N / Real.log y) - 4 / Real.log y := by
    norm_num at hr
    linarith only [hr,hi,log_two_atanh_threeTerm_sandwich.2]
  refine adverse_energy_floor (add_pos_of_pos_of_nonneg (by positivity)
    (sum_nonneg fun _ _ => by unfold mixCredit; positivity)) (le_trans ?_ hf)
  apply le_add_of_le_of_nonneg
  · linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*(N:ℝ))]
  exact mul_nonneg (gain_pos _).le (sum_nonneg fun _ _ => Nat.cast_nonneg _)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
