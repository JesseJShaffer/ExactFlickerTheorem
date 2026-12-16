import TrimSeparation
import CrescentRadius
import ContactProjection
import Goldbach.Research.CubicRSC.OperationalBlockSums

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x B A M y : ℕ}

variable {b : ℕ} {v w : ℕ × ℕ}

def contactCube (N : ℕ) (v : ℕ × ℕ) := cubeRead (radialMid N (hitRadius v)) (hitRadius v)

theorem contact_cube_bounds (h2 : 2 ≤ b) (hv : v ∈ netHits N b) :
    let y := hitRadius v
    let M := radialMid N y
    N < M ∧ y < M ∧ 0 < y ∧ Odd (M+y) ∧ M*M ≤ N*N+2*N+y*y ∧
      (∑ m ∈ Ico y M, trimOdd 1 m) = v.2 * contactCube N v := by
  obtain ⟨x,d⟩ := v
  obtain ⟨hx,hz,_,_,ho⟩ := net_bounds h2 hv
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  intro y M
  have he : (trapezoidSum y M,M-y) = (x,d) := (net_radius_recovery h2 hv).1
  obtain ⟨he,hd⟩ := Prod.mk.inj he
  have h : y < M := lt_of_not_ge (fun h => (Nat.zero_lt_of_lt hz).ne ((Nat.sub_eq_zero_of_le h).symm.trans hd))
  have hs := trapezoidSum_eq_sq_diff h.le
  rw [he] at hs
  have hN : N < M := lt_of_not_ge fun h =>
    hl.not_ge ((Nat.le_add_right ..).trans (hs.le.trans (Nat.mul_self_le_mul_self h)))
  have hh : 0 < y := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hs
    nlinarith only [hs,hu,Nat.mul_self_le_mul_self hN]
  have ht : x = (M-y)*(M+y) := by
    have hm := congrArg (· * (M+y)) (Nat.sub_add_cancel h.le)
    nlinarith only [hm,hs]
  rw [ht] at ho
  refine ⟨hN,h,hh,(Nat.odd_mul.mp ho).2,by linarith only [hu,hs],?_⟩
  rw [(odd_layer_read h.le).1,hd]
  rfl

theorem contact_cube_spacing (h2 : 2 ≤ b) (hv : v ∈ netHits N b) (hw : w ∈ netHits N b)
    (hy : hitRadius v < hitRadius w) : contactCube N v + cubePitch N ≤ contactCube N w := by
  obtain ⟨hN,h,hp,ha,hu,_⟩ := contact_cube_bounds h2 hv
  have hb := (contact_cube_bounds h2 hw).2.2.2.1
  exact shell_cube_spacing hN (radial_monotone hy.le) h hp hy ha hb hu

theorem cube_bin_separation {c d L g : ℕ} (hg : 0 < g)
    (hc : L ≤ c) (hh : c + g ≤ d) : (c-L)/g < (d-L)/g := by
  apply lt_of_lt_of_le _ (Nat.div_le_div_right (show (c-L)+g ≤ d-L by
    have hd : L ≤ d := by linarith
    linarith only [hh,Nat.sub_add_cancel hc,Nat.sub_add_cancel hd]))
  rw [Nat.add_div_right _ hg]
  exact Nat.lt_succ_self _

/-- Uniform packing on the actual surviving marks, across different
    addresses as well as different factorizations of one address. -/
theorem cube_contact_packing (h2 : 2 ≤ b) (L U : ℕ) :
    ((netHits N b).filter fun v => contactCube N v ∈ Icc L U).card ≤
      (U-L) / cubePitch N + 1 := by
  rw [←card_range ((U-L) / cubePitch N + 1)]
  have hg : 0 < cubePitch N := by unfold cubePitch; split <;> linarith
  refine card_le_card_of_injOn (fun v => (contactCube N v - L) / cubePitch N) ?_ ?_
  · intro v hv
    have h := (mem_Icc.mp (mem_filter.mp hv).2).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right h _)))
  intro v hv w hw hx
  obtain ⟨hv,hi⟩ := mem_filter.mp hv
  obtain ⟨hw,hj⟩ := mem_filter.mp hw
  rcases lt_trichotomy (hitRadius v) (hitRadius w) with h|h|h
  · exact False.elim ((cube_bin_separation hg (mem_Icc.mp hi).1
      (contact_cube_spacing h2 hv hw h)).ne hx)
  · exact net_radius_injective h2 hv hw h
  exact False.elim ((cube_bin_separation hg (mem_Icc.mp hj).1
    (contact_cube_spacing h2 hw hv h)).ne hx.symm)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
