module

public import RotationCycle

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def turnPhase (z : ℚ) (i : ℕ) := Int.fract (z/i) - 1/2

theorem turn_bend (f : ℕ → ℚ) (y u ε : ℚ)
    (he : ∀ i ∈ Finset.range u.den, |f i - (y+i*u)| ≤ ε) :
    |∑ i ∈ Finset.range u.den, (Int.fract (f i) - 1/2)| ≤ 1/2 + 2*u.den*ε := by
  have hm : (∑ i ∈ Finset.range u.den, (Int.fract (y+ε+i*u)-1/2 - 2*ε)) ≤
      ∑ i ∈ Finset.range u.den, (Int.fract (f i)-1/2) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := abs_le.mp (he i hi)
    have hh : (↑⌊f i⌋:ℚ) ≤ ↑⌊y+ε+i*u⌋ :=
      Int.cast_le.mpr (Int.floor_mono (by linarith only [h.2]))
    unfold Int.fract
    linarith only [hh,h.1]
  have hp : (∑ i ∈ Finset.range u.den, (Int.fract (f i)-1/2)) ≤
      ∑ i ∈ Finset.range u.den, (Int.fract (y-ε+i*u)-1/2 + 2*ε) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := abs_le.mp (he i hi)
    have hh : (↑⌊y-ε+i*u⌋:ℚ) ≤ ↑⌊f i⌋ :=
      Int.cast_le.mpr (Int.floor_mono (by linarith only [h.1]))
    unfold Int.fract
    linarith only [hh,h.2]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hm
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hp
  rw [abs_le]
  exact ⟨by linarith only [hm,(abs_le.mp (turn_complete_cycle (y+ε) u)).1],
    by linarith only [hp,(abs_le.mp (turn_complete_cycle (y-ε) u)).2]⟩

theorem turn_block {v J : ℕ} {z u : ℚ} (hv : 0 < v) (hz : 0 ≤ z)
    (hJ : 0 < J) (hd : u.den ≤ J)
    (he : |u.den*(-z / (v*v:ℚ))-u.num| ≤ 1/(J:ℚ)) :
    |∑ i ∈ Finset.range u.den, turnPhase z (v+i)| ≤
      1/2 + 2*u.den*(z*J*J/((v:ℚ)*v*v)+1/J) := by
  have ht := u.den_pos
  have hu : (u.den:ℚ)*u = u.num := by
    rw [← mul_div_cancel₀ (u.num:ℚ) (show (u.den:ℚ) ≠ 0 by exact_mod_cast u.den_ne_zero),
      Rat.num_div_den]
  have hh : |u+z/(v*v:ℚ)| ≤ 1/(J:ℚ)/u.den := by
    rw [le_div_iff₀ (by positivity : (0:ℚ)<u.den),mul_comm,
      ← abs_of_nonneg (Nat.cast_nonneg u.den : (0:ℚ) ≤ u.den),← abs_mul,
      ← abs_neg,show -((u.den:ℚ)*(u+z/(v*v:ℚ))) =
        u.den*(-z/(v*v:ℚ))-u.num by rw [← hu]; ring]
    exact he
  unfold turnPhase
  apply turn_bend (y:=z/v)
  intro i hi
  rw [Nat.cast_add]
  refine (reciprocal_phase_block_error hz (by positivity : 0 < (v:ℚ))
    (Nat.cast_nonneg i) (by exact_mod_cast (Finset.mem_range.mp hi).le : (i:ℚ) ≤ u.den) hh).trans ?_
  rw [mul_div_cancel₀ _ (by positivity : (u.den:ℚ) ≠ 0)]
  have hd' : (u.den:ℚ) ≤ J := by exact_mod_cast hd
  gcongr


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
