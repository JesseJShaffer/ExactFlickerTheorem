import Topologies.Domains.ExactExponentDomains_PrimeEx
import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

def squareCost (d : ℕ) : ℚ := (4:ℚ)^bigOmega d / (d:ℚ)^2

def liftedRoots (N m : ℕ) := (Icc 1 N).filter fun d => d=1 ∨ m ≤ d.minFac

def rootMass (N m : ℕ) := ∑ d ∈ liftedRoots N m, squareCost d

theorem squareCost_nonneg (d : ℕ) : 0 ≤ squareCost d := by
  unfold squareCost
  positivity

theorem rootMass_nonneg (N m : ℕ) : 0 ≤ rootMass N m :=
  sum_nonneg fun d _ => squareCost_nonneg d

theorem unit_squareCost : squareCost 1 = 1 := by
  have h := (PowerBitmapAndBackfillClock.clock_hyperbola (d:=1) (u:=1) le_rfl le_rfl).1
  rw [mul_one] at h
  have h1 : bigOmega 1 = 0 := by linarith
  simp [squareCost,h1]

theorem frozen_squareCost {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    squareCost (p*d) = (4/(p:ℚ)^2)*squareCost d := by
  rw [squareCost,squareCost,bigOmega_mul_prime_gpf hp hd,pow_succ,Nat.cast_mul]
  ring

theorem lifted_lower {d N m : ℕ} (hd : d ∈ liftedRoots N m)
    (he : d ∉ liftedRoots N (m+1)) :
    d.minFac = m ∧ m.Prime ∧ m*(d/m) = d ∧ d/m ∈ liftedRoots (N/m) m := by
  obtain ⟨hb,hl⟩ := mem_filter.mp hd
  have h0 := (mem_Icc.mp hb).1
  have hm : d ≠ 1 := fun h => he (mem_filter.mpr ⟨hb,Or.inl h⟩)
  have hh : d.minFac = m := le_antisymm
    (le_of_not_gt fun ht => he (mem_filter.mpr ⟨hb,Or.inr ht⟩)) (hl.resolve_left hm)
  have hp := Nat.minFac_prime hm
  have hv := Nat.minFac_dvd d
  rw [hh] at hp hv
  have h1 : 1 ≤ d/m := Nat.div_pos (Nat.le_of_dvd h0 hv) hp.pos
  refine ⟨hh,hp,Nat.mul_div_cancel' hv,mem_filter.mpr ⟨mem_Icc.mpr
    ⟨h1,Nat.div_le_div_right (mem_Icc.mp hb).2⟩,?_⟩⟩
  by_cases h : d/m=1
  · exact Or.inl h
  right
  exact hh.ge.trans (Nat.minFac_le_of_dvd (Nat.minFac_prime h).two_le
    ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hv)))

theorem rootMass_strip {m : ℕ} (hm : 2 ≤ m) (N : ℕ) :
    rootMass N m ≤ rootMass N (m+1) + (4/(m:ℚ)^2)*rootMass (N/m) m := by
  have hs : liftedRoots N (m+1) ⊆ liftedRoots N m := by
    intro d hd
    obtain ⟨hb,h⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hb,h.imp_right fun he => by linarith⟩
  let S := liftedRoots N m \ liftedRoots N (m+1)
  have hi (d : ℕ) (hd : d ∈ S) := lifted_lower (mem_sdiff.mp hd).1 (mem_sdiff.mp hd).2
  unfold rootMass
  rw [← sum_sdiff hs,add_comm _ (∑ d ∈ liftedRoots N (m+1), squareCost d),mul_sum]
  apply add_le_add_right
  refine sum_le_sum_of_injOn (fun d => d/m) ?_ ?_ ?_ ?_
  · intro d hd b hb h
    exact (hi d hd).2.2.1.symm.trans ((congrArg (m*·) h).trans (hi b hb).2.2.1)
  · intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    exact (hi d hd).2.2.2
  · intro d hd
    obtain ⟨_,hp,hb,he⟩ := hi d hd
    exact le_of_eq ((congrArg squareCost hb.symm).trans
      (frozen_squareCost hp (mem_Icc.mp (mem_filter.mp he).1).1))
  · intro a _ _
    exact mul_nonneg (by positivity) (squareCost_nonneg a)

theorem rootMass_mono {N M : ℕ} (h : M ≤ N) (m : ℕ) : rootMass M m ≤ rootMass N m := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => squareCost_nonneg d)
  exact filter_subset_filter _ (Icc_subset_Icc_right h)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
