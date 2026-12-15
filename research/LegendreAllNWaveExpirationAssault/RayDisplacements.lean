import TerminalRays
import RayCleanup
import RemoteColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


/-- Label distance. Multiplying by j gives the physical displacement. -/
def rayDist (v w : ℕ × ℕ) := (v.1-w.1)+(w.1-v.1)

theorem ray_dist_le {v w : ℕ × ℕ} (h : v.1 ≤ w.1) :
    rayDist v w = w.1-v.1 := by simp [rayDist,Nat.sub_eq_zero_of_le h]

theorem ray_dist_ge {v w : ℕ × ℕ} (h : w.1 ≤ v.1) :
    rayDist v w = v.1-w.1 := by simp [rayDist,Nat.sub_eq_zero_of_le h]

def excessGaps (N z D j : ℕ) (v : ℕ × ℕ) (F : Finset ℕ) :=
  ((terminalRays N z D j).erase v).filter fun w => rayDist v w ∈ F

theorem ray_dist_count (N z D j : ℕ) (v : ℕ × ℕ) (F : Finset ℕ) :
    (excessGaps N z D j v F).card ≤ 2*F.card := by
  let S := excessGaps N z D j v F
  have hm {w : ℕ × ℕ} (hw : w ∈ S) : w ∈ terminalRays N z D j ∧ rayDist v w ∈ F :=
    ⟨mem_of_mem_erase (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  change S.card ≤ _
  rw [←card_filter_add_card_filter_not (s:=S) (fun w => v.1 ≤ w.1), two_mul]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (rayDist v) (fun _ h => (hm (mem_filter.mp h).1).2)
    intro a ha b hb he
    obtain ⟨ha,h₁⟩ := mem_filter.mp ha
    obtain ⟨hb,h₂⟩ := mem_filter.mp hb
    rw [ray_dist_le h₁,ray_dist_le h₂] at he
    exact ray_owner_injective N z D j (hm ha).1 (hm hb).1
      (by linarith only [he,Nat.sub_add_cancel h₁,Nat.sub_add_cancel h₂])
  apply card_le_card_of_injOn (rayDist v) (fun _ h => (hm (mem_filter.mp h).1).2)
  intro a ha b hb he
  obtain ⟨ha,h₁⟩ := mem_filter.mp ha
  obtain ⟨hb,h₂⟩ := mem_filter.mp hb
  have h₃ := le_of_not_ge h₁
  have h₄ := le_of_not_ge h₂
  rw [ray_dist_ge h₃,ray_dist_ge h₄] at he
  exact ray_owner_injective N z D j (hm ha).1 (hm hb).1
    (by linarith only [he,Nat.sub_add_cancel h₃,Nat.sub_add_cancel h₄])

theorem gap_budget_per_owner {N z D j J : ℕ} (hj : j ∈ remoteColumns N z J)
    (hz : 1 ≤ z.sqrt) (hl : Nat.log 2 N ≤ z.sqrt) (v : ℕ × ℕ) :
    z.sqrt*(excessGaps N z D j v (setAside (rayRange N j) z j)).card*j ≤ 20*N := by
  have h := set_aside_bound hj hz hl (rayRange N j)
  have hc := Nat.mul_le_mul_right j (Nat.mul_le_mul_left z.sqrt
    (ray_dist_count N z D j v (setAside (rayRange N j) z j)))
  have hm : rayRange N j*j ≤ 2*N := by
    rw [mul_comm]; exact (Nat.mul_div_le _ _).trans (Nat.sub_le _ _)
  linarith only [Nat.mul_le_mul_right j h,hc,hm]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
