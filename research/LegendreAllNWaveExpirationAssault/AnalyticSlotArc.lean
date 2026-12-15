import AnalyticCrestMatch
import RemainderQuadratic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def slotArc (t : ℝ) := Int.fract t * (1-Int.fract t)

theorem slot_arc_exact {d : ℕ} (hd : 0 < d) (z : ℕ) :
    (slotCurve d z : ℝ) = (d:ℝ)^2*slotArc ((z:ℝ)/d) := by
  have he : (0:ℝ) < d := by exact_mod_cast hd
  rw [slotArc,grid_floor_mark z hd,add_comm,Int.fract_add_natCast,Int.fract_eq_self.mpr
    ⟨by positivity,(div_lt_one he).mpr (by exact_mod_cast Nat.mod_lt z hd)⟩,slotCurve]
  rw [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  field_simp

theorem slot_arc_distance (x : ℝ) :
    slotArc x = |x-round x| * (1-|x-round x|) := by
  rw [slotArc,abs_sub_round_eq_min]
  rcases min_choice (Int.fract x) (1-Int.fract x) with h|h <;> rw [h]
  ring

theorem slot_arc_range (x : ℝ) : 0 ≤ slotArc x ∧ slotArc x ≤ 1 := by
  rw [slot_arc_distance]
  have h := abs_sub_round x
  have h0 := abs_nonneg (x-↑(round x))
  constructor <;> nlinarith

theorem circle_triangle (x y : ℝ) (k : ℤ) :
    |x-round x| - |y-round y| ≤ |x-y-k| := by
  have hk := round_le x (round y+k)
  rw [Int.cast_add,show x-((round y:ℝ)+k) = x-y-k+(y-round y) by ring] at hk
  exact sub_le_iff_le_add.mpr (hk.trans (abs_add_le ..))

theorem slot_arc_lipschitz (x y : ℝ) (k : ℤ) :
    |slotArc x - slotArc y| ≤ |x-y-k| := by
  have he : abs (|x-round x| - |y-round y|) ≤ |x-y-k| := by
    refine abs_le.mpr ⟨?_,circle_triangle x y k⟩
    have hh := circle_triangle y x (-k)
    rw [Int.cast_neg,show y-x- - (k:ℝ)= -(x-y-k) by ring,abs_neg] at hh
    linarith only [hh]
  have hh : abs (1 - |x-round x| - |y-round y|) ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [abs_sub_round x,abs_sub_round y,abs_nonneg (x-↑(round x)),
      abs_nonneg (y-↑(round y))]
  rw [slot_arc_distance,slot_arc_distance,show
    |x-round x| * (1-|x-round x|)-|y-round y| * (1-|y-round y|) =
    (|x-round x| - |y-round y|)*(1-|x-round x| - |y-round y|) by ring,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
