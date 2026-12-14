module

public import Goldbach.Research.Park01Legendre942.Park01SymmetricPrimeBridgeAndMod24Lock
public import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode

@[expose] public section

open Finset Park01Legendre942
open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

variable {C S n s t : ℕ}

theorem odd_cube_mod24 (ho : C%2 = 1) : C^3 ≡ C [MOD 24] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by rfl : Nat.Coprime 8 3)).mp
  constructor
  · have h := (Nat.mod_mod_of_dvd C (by norm_num : 2 ∣ 8)).trans ho
    have l := Nat.mod_lt C (by norm_num : 0 < 8)
    change C^3%8 = C%8
    rw [Nat.pow_mod]
    generalize C%8 = x at *
    interval_cases x <;> norm_num at h <;> rfl
  · have l := Nat.mod_lt C (by norm_num : 0 < 3)
    change C^3%3 = C%3
    rw [Nat.pow_mod]
    generalize C%3 = x at *
    interval_cases x <;> rfl

theorem even_cube_mod24 (he : C%2 = 0) : C^3 ≡ 4*C [MOD 24] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by rfl : Nat.Coprime 8 3)).mp
  constructor
  · have hd := Nat.dvd_of_mod_eq_zero he
    have hl : 8 ∣ C^3 := pow_dvd_pow_of_dvd hd 3
    have hr : 8 ∣ 4*C := Nat.mul_dvd_mul_left 4 hd
    exact (Nat.mod_eq_zero_of_dvd hl).trans (Nat.mod_eq_zero_of_dvd hr).symm
  · have l := Nat.mod_lt C (by norm_num : 0 < 3)
    change C^3%3 = (4*C)%3
    rw [Nat.pow_mod, Nat.mul_mod]
    generalize C%3 = x at *
    interval_cases x <;> rfl

/-- Squarefreeness enters only in the exclusion of the unscaled even residue. -/
theorem doll2_even_odd_mod24_cube_dichotomy (C : ℕ) :
    (C%2 = 1 → C^3 ≡ C [MOD 24]) ∧
    (Squarefree C → C%2 = 0 → C^3 ≡ 4*C [MOD 24] ∧ ¬ C^3 ≡ C [MOD 24]) := by
  refine ⟨odd_cube_mod24,fun sf he => ⟨even_cube_mod24 he,fun e => ?_⟩⟩
  exact Nat.zero_ne_one (he.symm.trans ((squarefree_cube_mod24_iff sf).mp e))

def cubeSlot24 (C : ℕ) := if C%2 = 0 then 4*C else C

theorem doll2_residue (hS : 1 ≤ S) (hC : 1 ≤ C) (hs : S.Coprime 6) :
    S^2*C^3 ≡ cubeSlot24 C [MOD 24] := by
  have h := (park01_symmetric_prime_bridge_mod24 hS hC hs).2.1
  refine (Nat.ModEq.of_dvd (dvd_mul_right 24 _) h).trans ?_
  rcases Nat.mod_two_eq_zero_or_one C with he|ho
  · rw [cubeSlot24,ite_eq_left he]
    exact even_cube_mod24 he
  · rw [cubeSlot24,ite_eq_right (by rw [ho]; norm_num)]
    exact (doll2_even_odd_mod24_cube_dichotomy C).1 ho

theorem doll2_residue_iff_odd (hS : 1 ≤ S) (hC : 1 ≤ C) (hs : S.Coprime 6)
    (sf : Squarefree C) : S^2*C^3 ≡ C [MOD 24] ↔ C%2 = 1 := by
  have h := Nat.ModEq.of_dvd (dvd_mul_right 24 _) (park01_symmetric_prime_bridge_mod24 hS hC hs).2.1
  rw [← squarefree_cube_mod24_iff sf]
  exact ⟨fun t => h.symm.trans t,fun t => h.trans t⟩

/-- Keep the quotient against C³ distinct from the wave on 24 C³. -/
theorem placed_cube_slot (hS : 1 ≤ S) (hC : 1 ≤ C) (hs : S.Coprime 6) :
    ∃ w : WaveShearQuotientWitness, w.A = 24*C^3 ∧ w.d = C^3 ∧
      w.r_slot = C^3 ∧ w.u_cof = S^2 ∧ w.d ∣ w.cardinal ∧
      w.cardinal = S^2*C^3 ∧ w.cardinal % 24 = cubeSlot24 C % 24 := by
  obtain ⟨w,ha,hd,hr,hu,hz,hx⟩ := placed_doll_lock hS hC hs
  refine ⟨w,ha,hd,hr,hu,(zeroFiberHit_iff_dvd w).mp hz,hx,?_⟩
  rw [hx]
  exact doll2_residue hS hC hs

/-- For any positive multiplier, consecutive scaled squares cannot both
occur strictly between the same two consecutive unscaled squares. -/
theorem scaled_square_step {D : ℕ} (hd : 1 ≤ D) (lo : n^2 < s^2*D) (st : s < t) :
    (n+1)^2 ≤ t^2*D := by
  have h : n < s*D := by
    apply (Nat.pow_lt_pow_iff_left (by norm_num : (2:ℕ) ≠ 0)).mp
    rw [mul_pow, sq D]
    exact lo.trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hd))
  apply le_trans _ (Nat.mul_le_mul_right D (Nat.pow_le_pow_left st 2))
  nlinarith only [lo,hd,h]

theorem erdos942_cube_core_shell_exclusivity (n C : ℕ) (_hn : 1 ≤ n) (hc : 2 ≤ C) :
    (cubeRows n C).card ≤ 1 := by
  have hd := Nat.one_le_pow 3 C (show 1 ≤ C by linarith)
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨il,iu⟩ := (mem_filter.mp hi).2
  obtain ⟨jl,ju⟩ := (mem_filter.mp hj).2
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (ju.not_ge (scaled_square_step hd il h))
  · exact h
  · exact False.elim (iu.not_ge (scaled_square_step hd jl h))

theorem erdos942H_eq_one_add_hit_cores (n : ℕ) (hn : 1 ≤ n) :
    erdos942H n = 1 + ((cubeCores n).filter fun c => (cubeRows n c).Nonempty).card := by
  rw [erdos942H_eq_one_add_cube_shells hn,card_filter]
  change 1 + ∑ c ∈ cubeCores n, (cubeRows n c).card = _
  congr 1
  apply sum_congr rfl
  intro c hc
  have lo := (mem_Ico.mp (mem_filter.mp hc).1).1
  by_cases hit : (cubeRows n c).Nonempty
  · rw [ite_eq_left hit]
    exact le_antisymm (erdos942_cube_core_shell_exclusivity n c hn lo) (card_pos.mpr hit)
  · rw [ite_eq_right hit,not_nonempty_iff_eq_empty.mp hit,card_empty]

end
end ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode
