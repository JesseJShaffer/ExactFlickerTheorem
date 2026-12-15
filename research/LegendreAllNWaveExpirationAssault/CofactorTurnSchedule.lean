import SquareRayCount
import PairedCofactorTurns
import PricedCrestTurns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def clippedTurns (N A L T W D : ℕ) :=
  (range L) \ slowBlocks N W (T^10) A (T^15) (D*T^2) T (range L)

def turnRead (c f : ℕ → ℤ) (N A B : ℕ) (S : Finset ℕ) (u d : ℕ → ℕ) :=
  ∑ i ∈ S, turnRow c f N (A+B*i) B (u i) (d i)

theorem turn_schedule {N W A T L D : ℕ}
    (hp : 0 < W) (hd : 0 < D) (ht : D^2*W ≤ T)
    (ha : 0 < A) (hh : N ≤ T*A) (he : A+T^15*L ≤ N+1) :
    ∃ u d : ℕ → ℕ, ∀ i ∈ clippedTurns N A L T W D,
      rayTurn N T W D (A+T^15*i) (u i) (d i) := by
  have ht' := (Nat.mul_pos (pow_pos hd 2) hp).trans_le ht
  have h (i : ℕ) : ∃ u d, i ∈ clippedTurns N A L T W D →
      rayTurn N T W D (A+T^15*i) u d := by
    by_cases hi : i ∈ clippedTurns N A L T W D
    · obtain ⟨hl,hs⟩ := mem_sdiff.mp hi
      have hy := Nat.add_le_add_left (Nat.mul_le_mul_left (T^15) (mem_range.mp hl)) A
      rw [Nat.mul_succ] at hy
      have hj := ha.trans_le (Nat.le_add_right A (T^15*i))
      have hu : A+T^15*i ≤ N := by linarith [show 0 < T^15 by positivity]
      have hv := hh.trans (Nat.mul_le_mul_left T (Nat.le_add_right A (T^15*i)))
      obtain ⟨m,hm,v,he⟩ := unexceptional_block hp (by positivity) (by positivity) hd hl hs hj hu hv
      obtain ⟨u,d,h⟩ := ray_turn_exists ht' ht hj hu hv hm he
      exact ⟨u,d,fun _ => h⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose u d h using h
  exact ⟨u,d,h⟩

theorem sum_clipped_turns (N W A T L D : ℕ) (c f : ℕ → ℤ) (u d : ℕ → ℕ) :
    turnRead c f N A (T^15) (clippedTurns N A L T W D) u d =
     ∑ i ∈ range L,
       if i ∈ slowBlocks N W (T^10) A (T^15) (D*T^2) T (range L) then 0
       else turnRow c f N (A+T^15*i) (T^15) (u i) (d i) := by
  unfold turnRead clippedTurns
  rw [sdiff_eq_filter,sum_filter]
  simp only [ite_not]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
