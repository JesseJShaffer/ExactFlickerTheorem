import OctaveCapacity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {i l : ℕ}

def laneKernel (i l : ℕ) : ℚ :=
  if i+l ≤ 19 then (i:ℚ)/37 else 0

def laneFlux (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Ico 6 18, ∑ l ∈ Ico 6 18, laneKernel i l * f i * f l

theorem lane_kernel_range (hi : i ∈ Ico 6 18) (hl : l ∈ Ico 6 18) :
    0 ≤ laneKernel i l ∧ laneKernel i l ≤ 13/37 := by
  have ht := (mem_Ico.mp hl).1
  have hs := (mem_Ico.mp hi).1
  unfold laneKernel
  split
  · rename_i h
    have hj : (i:ℚ) ≤ 13 := by exact_mod_cast (show i ≤ 13 by linarith)
    constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) i]
  · norm_num

theorem lane_cap_sum :
    ∑ i ∈ Ico 6 18, octaveCap i ≤ 11032/10000 := by
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,octaveCap]

theorem lane_cap_flux : 1099/10000 ≤ laneFlux octaveCap := by
  simp only [laneFlux,sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,octaveCap,laneKernel]

theorem lane_flux_mono {f : ℕ → ℚ} (hp : ∀ i ∈ Ico 6 18, 0 ≤ f i)
    (hb : ∀ i ∈ Ico 6 18, f i ≤ octaveCap i) :
    1 - (∑ i ∈ Ico 6 18, octaveCap i) + laneFlux octaveCap ≤
    1 - (∑ i ∈ Ico 6 18, f i) + laneFlux f := by
  let c : ℚ := 13/37
  have he (i : ℕ) (hi : i ∈ Ico 6 18) (l : ℕ) (hl : l ∈ Ico 6 18) :
      laneKernel i l * octaveCap i * octaveCap l - laneKernel i l * f i * f l ≤
        c * octaveCap i * octaveCap l - c * f i * f l := by
    have h1 := (lane_kernel_range hi hl).2
    have h2 := mul_le_mul (hb i hi) (hb l hl) (hp l hl) (octave_cap_pos _).le
    dsimp [c]
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have h := sum_le_sum fun i hi => sum_le_sum (he i hi)
  simp only [sum_sub_distrib,←mul_sum,←sum_mul] at h
  have h1 := sum_le_sum hb
  have h2 := lane_cap_sum
  have h3 := mul_nonneg (sub_nonneg.mpr h1)
    (show 0 ≤ 1-c*((∑ i ∈ Ico 6 18, octaveCap i)+(∑ i ∈ Ico 6 18, f i)) by
      dsimp [c];linarith)
  unfold laneFlux
  linarith only [h,h3]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
