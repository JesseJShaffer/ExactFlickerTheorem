import TrimTower
import CrescentRadius

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x B A M y : ℕ}

variable {L v : ℕ}

def cubeRead (M y : ℕ) := M*M + M*y + y*y

def fifthRead (M y : ℕ) := M^4 + M^3*y + M^2*y^2 + M*y^3 + y^4

/-- The triangular layers retain both factor coordinates. -/
theorem odd_layer_read (hy : y ≤ M) :
    (∑ m ∈ Ico y M, trimOdd 1 m) = (M-y)*cubeRead M y ∧
    (∑ m ∈ Ico y M, trimOdd 2 m) = (M-y)*fifthRead M y ∧
    fifthRead M y + M*y*(M+y)^2 = cubeRead M y ^ 2 := by
  have hc := (trim_power_layers 1 hy).1
  have hf := (trim_power_layers 2 hy).1
  have h := Nat.sub_add_cancel hy
  norm_num at hc hf
  unfold cubeRead fifthRead
  refine ⟨?_,?_,by ring⟩
  · linarith only [hc, congrArg (· * (M*M+M*y+y*y)) h]
  linarith only [hf, congrArg (· * (M^4+M^3*y+M^2*y^2+M*y^3+y^4)) h]

theorem radial_monotone (hy : y ≤ v) : radialMid N y ≤ radialMid N v :=
  Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.add_le_add_left (Nat.mul_self_le_mul_self hy) _))

theorem cube_read_mono (hm : M ≤ L) (hy : y ≤ v) : cubeRead M y ≤ cubeRead L v :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_self_le_mul_self hm) (Nat.mul_le_mul hm hy))
    (Nat.mul_self_le_mul_self hy)

/-- Same midpoint forces a skip of two in radius. A rise in midpoint
    compensates even when the radius advances by one. -/
theorem cube_local_spacing (hm : M ≤ L) (h : y < M) (hy : y < v)
    (ha : Odd (M+y)) (hb : Odd (L+v)) :
    cubeRead M y + (2*M+4*y+4) ≤ cubeRead L v := by
  rcases eq_or_lt_of_le hm with he|he
  · subst L
    have hv : y+2 ≤ v := by
      obtain ⟨s,hs⟩ := ha
      obtain ⟨t,ht⟩ := hb
      have ht' : s < t := by linarith
      linarith
    exact le_trans (by unfold cubeRead; nlinarith only [])
      (cube_read_mono (le_refl M) hv)
  exact le_trans (by unfold cubeRead; nlinarith only [h])
    (cube_read_mono he hy)

def cubePitch (N : ℕ) := 2*N + if Even N then 14 else 10

theorem shell_cube_spacing (hN : N < M) (hm : M ≤ L) (h : y < M)
    (hp : 1 ≤ y) (hy : y < v) (ha : Odd (M+y)) (hb : Odd (L+v))
    (hu : M*M ≤ N*N+2*N + y*y) :
    cubeRead M y + cubePitch N ≤ cubeRead L v := by
  refine le_trans (Nat.add_le_add_left ?_ _) (cube_local_spacing hm h hy ha hb)
  unfold cubePitch
  split
  · rename_i hn
    have h2 : 2 ≤ y := by
      refine lt_of_le_of_ne hp fun he => ?_
      have he' : M = N+1 := by
        apply le_antisymm _ hN
        exact le_of_not_gt fun h => by nlinarith only [hu,he,Nat.mul_self_le_mul_self h]
      obtain ⟨k,hk⟩ := hn
      obtain ⟨r,hr⟩ := ha
      have hh : k < r := by linarith
      linarith
    linarith
  linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
