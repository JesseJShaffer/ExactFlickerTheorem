import Goldbach.Research.LegendreGammaReturn.ReturnPhase
import Goldbach.Research.LegendreGammaSigns.SlopeRead
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import ExactSpecies.PrimeEX.DehydratingPrimeEx
import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset ExactSpecies.PrimeEX.DehydratingPrimeEx Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N x : ℕ}

/-- Conditional on the rail of the whole address, the full-cell test uses
each source exactly once. Passing from a source to any higher power costs
no further phase condition. -/
theorem phase_spectrum (hx : x ∈ railRows N) :
    x ∈ fullRows N ↔ ∀ p ∈ primeSupportFinset x, phaseAllow x p := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have h0 := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  have hd (p : ℕ) (hp : p ∈ primeSupportFinset x) :=
    (mem_primeDivisorSupport_iff h0).mp hp
  have h3 (p : ℕ) (hp : p ∈ primeSupportFinset x) : 3 < p := by
    obtain ⟨ht,hv⟩ := hd p hp
    have hh := ht.coprime_iff_not_dvd.mp ((rail_six_unit hr).of_dvd_left hv)
    have h2 : 2 < p := lt_of_le_of_ne ht.two_le
      (fun hz => hh (by rw [←hz]; norm_num))
    exact lt_of_le_of_ne (show 3 ≤ p from h2) (fun hz => hh (by rw [←hz]; norm_num))
  rw [slope_read hx]
  constructor
  · intro h p hp
    exact (phase_allow_iff _ (hd p hp).1 (h3 p hp)).mpr (slope_restrict h (hd p hp).2)
  intro hs
  suffices ∀ m : ℕ, m ∣ x → slopeHit (railShift x) m from this x (dvd_refl _)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases h1 : m = 1
    · exact ⟨0,by simp [h1]⟩
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨t,rfl⟩ := hpm
    have ht := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hm h0)
    have hlt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ht
    have he : p ∈ primeSupportFinset x := (mem_primeDivisorSupport_iff h0).mpr
      ⟨hp,(dvd_mul_right p t).trans hm⟩
    have h4 := h3 p he
    have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by norm_num) (by linarith))
    have hk : ¬(p:ℤ) ∣ railShift x := by
      have hn : ¬(p:ℤ) ∣ 3 := by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by norm_num) h4
      unfold railShift
      split
      · rwa [dvd_neg]
      split
      · exact hn
      exact_mod_cast hp.not_dvd_one
    exact slope_shear_step (ih t hlt ((dvd_mul_left t p).trans hm))
      ((phase_allow_iff _ hp h4).mp (hs p he)) hp hc hk

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
