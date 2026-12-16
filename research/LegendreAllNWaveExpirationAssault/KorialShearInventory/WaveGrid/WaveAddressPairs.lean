import WaveTensor
import WaveTensorPrice
import WaveTensorScale
import WaveGridSplit
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t m c : ℕ}

abbrev WaveMark := Σ _ : ℕ, Σ _ : ℕ, ℕ

def waveAddress (v : WaveMark) := v.2.1*v.1*v.2.2

/-- Both readings on a twice marked address belong to this term. -/
noncomputable def waveRepeated (n t m : ℕ) : ℤ :=
  ∑ i ∈ cap2Rows n t, (((cap2Rows n t).filter fun j =>
    waveAddress j = waveAddress i).card:ℤ) * waveInteraction m (waveAddress i)^2

/-- Ordered pairs of distinct physical addresses, with both signs. -/
noncomputable def waveBetween (n t m : ℕ) : ℤ :=
  ∑ i ∈ cap2Rows n t, ∑ j ∈ (cap2Rows n t).filter (fun j => waveAddress j ≠ waveAddress i),
    waveInteraction m (waveAddress i) * waveInteraction m (waveAddress j)

theorem wave_address_split (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (m : ℕ) :
    waveTensorRead n t (waveExactRadius n) m ^ 2 =
      waveRepeated n t m + waveBetween n t m := by
  rw [waveTensorRead,(wave_grid_exact hn ht (wave_exact_radius_bound _)).2,pow_two,
    sum_mul,waveRepeated,waveBetween,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  let a (j : WaveMark) := waveInteraction m (waveAddress j)
  have h := sum_filter_add_sum_filter_not (cap2Rows n t) (fun j => waveAddress j = waveAddress i)
    (fun j => a i * a j)
  refine h.symm.trans (congrArg (· + _) ?_)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun j hj => ?_
  unfold a
  rw [(mem_filter.mp hj).2,pow_two]

theorem wave_address_read (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) {i : WaveMark}
    (hi : i ∈ cap2Rows n t) :
    waveInteraction m (waveAddress i) + 1 = if m ∣ i.2.2 then (m:ℤ) else 0 := by
  rw [← (wave_grid_exact hn ht (wave_exact_radius_bound _)).2] at hi
  exact wave_tensor_mark ht hm hi

theorem wave_repeated_cap (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) {K : ℕ}
    (h2 : ∀ x, ((cap2Rows n t).filter fun v => waveAddress v = x).card ≤ 2)
    (hk : ∀ x, (((cap2Rows n t).filter fun v => m ∣ v.2.2).filter
        fun v => waveAddress v = x).card ≤ K) :
    waveRepeated n t m ≤ (2*(cap2Card n t:ℤ)) + K*(m:ℤ)^2*cap2DivCount n t m := by
  let F := cap2Rows n t
  unfold waveRepeated
  calc
    _ ≤ ∑ i ∈ F, ((2:ℤ) + if m ∣ i.2.2 then K*(m:ℤ)^2 else 0) := by
      refine sum_le_sum fun i hi => ?_
      let x := waveAddress i
      have he := wave_address_read hn ht hm hi
      split
      next hd =>
        rw [ite_eq_left hd] at he
        have hF : F.filter (fun v => waveAddress v = x) ⊆
            (F.filter fun v => m ∣ v.2.2).filter (fun v => waveAddress v = x) := by
          intro j hj
          obtain ⟨h1,hx⟩ := mem_filter.mp hj
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨h1,?_⟩,hx⟩
          by_contra hv
          have hj' := wave_address_read hn ht hm h1
          rw [ite_eq_right hv,hx] at hj'
          exact (Nat.cast_pos.mpr (wave_lcm_support hm).1 : 0 < (m:ℤ)).ne'
            (he.symm.trans hj')
        have hK : (((F.filter fun v => waveAddress v = x).card):ℤ) ≤ K :=
          Nat.cast_le.mpr ((card_le_card hF).trans (hk x))
        rw [eq_sub_of_add_eq he]
        refine (mul_le_mul_of_nonneg_left (show ((m:ℤ)-1)^2 ≤ (m:ℤ)^2 by
          have hp : (1:ℤ) ≤ m := by exact_mod_cast (wave_lcm_support hm).1
          linarith) (Nat.cast_nonneg _)).trans ?_
        exact (mul_le_mul_of_nonneg_right hK (sq_nonneg _)).trans (le_add_of_nonneg_left (by norm_num))
      next hd =>
        rw [ite_eq_right hd] at he
        rw [eq_sub_of_add_eq he]
        norm_num
        exact h2 x
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      unfold cap2Card cap2DivCount F
      ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
