import OctaveCapacity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def shortLane (i l : ℕ) : ℚ := if i+l ≤ 16 then 1/2 else 0

def shortFlux (f : ℕ → ℚ) :=
  ∑ i ∈ Ico 6 18, ∑ l ∈ Ico 6 18, shortLane i l * f i * f l

theorem short_flux_cap : 12835/100000 ≤ shortFlux octaveCap := by
  simp only [shortFlux,sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,octaveCap,shortLane]

theorem short_partner_cap {f : ℕ → ℚ} (hb : ∀ i ∈ Ico 6 18, f i ≤ octaveCap i)
    {i : ℕ} (hi : i ∈ Ico 6 18) :
    ∑ l ∈ Ico 6 18, shortLane i l * f l ≤ 1/2 := by
  have he (l : ℕ) (hl : l ∈ Ico 6 18) :
      shortLane i l * f l ≤ if l ≤ 10 then octaveCap l / 2 else 0 := by
    unfold shortLane
    have hg := (mem_Ico.mp hi).1
    split_ifs <;> linarith [hb l hl,octave_cap_pos l]
  refine (sum_le_sum he).trans ?_
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,octaveCap]

theorem short_flux_mono {f : ℕ → ℚ} (hb : ∀ i ∈ Ico 6 18, f i ≤ octaveCap i) :
    1 - (∑ i ∈ Ico 6 18, octaveCap i) + shortFlux octaveCap ≤
      1 - (∑ i ∈ Ico 6 18, f i) + shortFlux f := by
  let mix := ∑ i ∈ Ico 6 18, ∑ l ∈ Ico 6 18, shortLane i l * f i * octaveCap l
  have he (i : ℕ) (hi : i ∈ Ico 6 18) :
      (∑ l ∈ Ico 6 18, shortLane i l * octaveCap i * octaveCap l) -
      (∑ l ∈ Ico 6 18, shortLane i l * f i * octaveCap l) ≤
      (octaveCap i - f i)*(1/2) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (short_partner_cap (f:=octaveCap) (fun _ _ => le_rfl) hi) (sub_nonneg.mpr (hb i hi)))
    rw [←sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have ht (l : ℕ) (hl : l ∈ Ico 6 18) :
      (∑ i ∈ Ico 6 18, shortLane i l * f i * octaveCap l) -
      (∑ i ∈ Ico 6 18, shortLane i l * f i * f l) ≤
      (octaveCap l - f l)*(1/2) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (short_partner_cap hb hl) (sub_nonneg.mpr (hb l hl)))
    rw [←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show shortLane i l = shortLane l i by simp [shortLane,add_comm]]
    ring
  have e := sum_le_sum he
  have g := sum_le_sum ht
  rw [sum_sub_distrib,←sum_mul,sum_sub_distrib] at e g
  rw [sum_comm,sum_comm (f:=fun l i => shortLane i l * f i * f l)] at g
  change shortFlux octaveCap - mix ≤ _ at e
  change mix - shortFlux f ≤ _ at g
  linarith only [e,g]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
