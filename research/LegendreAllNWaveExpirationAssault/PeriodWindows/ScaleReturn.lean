import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import TrimAddresses
import KernelCut

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar LimitsAndBounds.GPFownershipRules

variable {N x a b m : ℕ}

/-- Inverting two power scales in succession is exact even after rounding. -/
theorem root_nesting (ha : 0 < a) (hb : 0 < b) (X : ℕ) :
    irootExec (irootExec X a) b = irootExec X (a*b) := by
  have h (t : ℕ) : t ≤ irootExec (irootExec X a) b ↔ t ≤ irootExec X (a*b) := by
    rw [le_irootExec_iff hb,le_irootExec_iff ha,le_irootExec_iff (Nat.mul_pos ha hb),
      mul_comm a b,pow_mul]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

/-- Addition of exponents has a different inverse. Send one arm into
the denominator before testing the remaining power on the same base. -/
theorem root_reciprocal_cut (ha : 0 < a) (hm : 0 < m) (b X : ℕ) :
    m ≤ irootExec X (a+b) ↔ m ≤ irootExec (X/m^b) a := by
  rw [le_irootExec_iff (Nat.add_pos_left ha b),le_irootExec_iff ha,
    Nat.le_div_iff_mul_le (pow_pos hm _),pow_add]

/-- At the first uncovered odd prime exponent use 11 = 5 + 2*3. -/
theorem eleventh_scale (hm : 0 < m) (X : ℕ) :
    m ≤ irootExec X 11 ↔ m ≤ irootExec (X/(m^2)^3) 5 := by
  rw [←pow_mul]
  exact root_reciprocal_cut (by norm_num) hm (2*3) X

def shellPowerSlot (N e : ℕ) := irootExec (N*N+2*N) e ^ e

/-- The image removes multiple routes to the same physical address. -/
def rootSlots (N : ℕ) :=
  ((gapPrimes 2 (Nat.log 2 (N*N+2*N))).image (shellPowerSlot N)) ∩ shellSet N

theorem shell_power_slot_dvd (he : 2 ≤ a) (hd : a ∣ b)
    (hm : 0 < m) (hx : m^b ∈ shellSet N) : shellPowerSlot N a = m^b := by
  obtain ⟨j,rfl⟩ := hd
  rw [mul_comm a j,pow_mul] at hx ⊢
  rw [shellPowerSlot,← shell_power_base he (pow_pos hm j) hx]

theorem tip_root_slots (hx : x ∈ shellSet N) (ht : x ∈ tipSlots N) : x ∈ rootSlots N := by
  obtain ⟨j,hj,hv⟩ := mem_image.mp ht
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hj
  let k := 2*j+1
  have hk : 2 < k := by unfold k; linarith
  have hp := Nat.minFac_prime (show k ≠ 1 by linarith)
  have hd := Nat.minFac_dvd k
  have h3 : 2 < k.minFac := by
    refine lt_of_le_of_ne hp.two_le fun h => ?_
    rw [←h] at hd
    exact (show Odd k from ⟨j,rfl⟩).not_two_dvd_nat hd
  have hu : k ≤ Nat.log 2 (N*N+2*N) := by
    have hg := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp h2
    have hs : 0 < j*2 := by linarith
    have hh := Nat.add_le_of_le_sub (by
      by_contra! hc
      rw [Nat.sub_eq_zero_of_le hc.le] at hg
      exact hs.not_ge hg) hg
    unfold k
    linarith only [hh]
  refine mem_inter.mpr ⟨mem_image.mpr ⟨k.minFac,mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨h3,(Nat.le_of_dvd (by linarith : 0 < k) hd).trans hu⟩,hp⟩,?_⟩,hx⟩
  rw [tip_power] at hv
  let m := irootExec (N*N+2*N) k
  change m^k = x at hv
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_pow (by linarith : k ≠ 0)] at hv
    exact (Nat.zero_lt_of_lt (mem_Ioc.mp hx).1).ne' hv.symm
  exact (shell_power_slot_dvd hp.two_le hd hm (hv.symm ▸ hx : m^k ∈ shellSet N)).trans hv

theorem root_slots_sound (hx : x ∈ rootSlots N) : ¬x.Prime := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
  have hn := (mem_Ioc.mp (mem_filter.mp hk).1).1
  intro hp
  have hb : k = 1 := (hp.pow_eq_iff.mp (show
    irootExec (N*N+2*N) k ^ k = shellPowerSlot N k from rfl)).2
  linarith

theorem root_slot_count (N : ℕ) :
    (rootSlots N).card ≤ (gapPrimes 2 (Nat.log 2 (N*N+2*N))).card :=
  (card_le_card inter_subset_left).trans card_image_le

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
