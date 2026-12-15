import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar LimitsAndBounds.GPFownershipRules

def towerOutside (z : ℕ) :=
  (Icc 1 (z*z)).filter (fun x => ¬ x.primeFactors ⊆ pulseBank z)

def towerFibers (z : ℕ) :=
  (Icc 1 z).sigma fun u => (Ioc z (z*z/u)).filter Nat.Prime

def towerAddress (x : ℕ) : (Σ _ : ℕ, ℕ) := ⟨gpfCofactor x,gpfOf x⟩

theorem tower_gpf_address {x z : ℕ} (hx : x ∈ towerOutside z) :
    towerAddress x ∈ towerFibers z ∧ (towerAddress x).snd * (towerAddress x).fst = x := by
  obtain ⟨hi,hs⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  obtain ⟨p,hp,he⟩ := not_subset.mp hs
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hg := mem_primeSupport_le_gpfOf
    ((mem_primeSupportFinset_iff hl).mpr ⟨hpr,Nat.dvd_of_mem_primeFactors hp⟩)
  have hz : z < p := lt_of_not_ge fun h =>
    he (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,h⟩,hpr⟩)
  obtain ⟨hq,_,ha,_⟩ := gpfOf_prime_and_dvd (hpr.two_le.trans (Nat.le_of_mem_primeFactors hp))
  have hw := hz.trans_le hg
  have ht : 0 < gpfCofactor x := Nat.pos_of_ne_zero fun he => by
    rw [he,mul_zero] at ha
    exact (Nat.ne_of_gt hl) ha.symm
  have hm : gpfCofactor x ≤ z := by
    by_contra! h
    exact hu.not_gt (ha ▸ (Nat.mul_self_lt_mul_self (lt_min hw h)).trans_le
      (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)))
  exact ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨ht,hm⟩,mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨hw,(Nat.le_div_iff_mul_le ht).mpr (ha.le.trans hu)⟩,hq⟩⟩,ha⟩

theorem tower_address_injective (z : ℕ) :
    Set.InjOn towerAddress ↑(towerOutside z) := by
  intro x hx y hy he
  have h := (tower_gpf_address hx).2
  rw [he,(tower_gpf_address hy).2] at h
  exact h.symm

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
