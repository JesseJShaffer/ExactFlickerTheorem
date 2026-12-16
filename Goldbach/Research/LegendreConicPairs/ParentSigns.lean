import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Topologies.PrimeModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.PrimeModularSignatures
variable {x p u : ℕ}

def allAccepted (x u : ℕ) : Prop := ∀ p ∈ u.primeFactors, railAccept x p

instance allAcceptedRead (x u : ℕ) : Decidable (allAccepted x u) := by
  unfold allAccepted
  infer_instance

def signedCopies (x u : ℕ) := if allAccepted x u then 2^u.primeFactors.card else 0

theorem joined_acceptance (x : ℕ) (hp : p.Prime) (hu : 0 < u) :
    allAccepted x (p*u) ↔ railAccept x p ∧ allAccepted x u := by
  simp only [allAccepted,Nat.primeFactors_mul hp.ne_zero hu.ne',hp.primeFactors,
    mem_union,mem_singleton]
  exact ⟨fun h => ⟨h _ (Or.inl rfl),fun q hq => h q (Or.inr hq)⟩,by
    rintro ⟨h,g⟩ q (rfl|hq)
    · exact h
    exact g _ hq⟩

theorem rail_prime_large (hp : p.Prime) (hc : p.Coprime 6) : 3 < p := by
  by_contra! h
  have hm := hp.two_le
  apply hp.coprime_iff_not_dvd.mp hc
  interval_cases p <;> norm_num

theorem parent_product (hr : x%12 ∈ mod12UnitRailsFinset)
    (hu : 0 < u) (hc : u.Coprime 6) (h : allAccepted x u) :
    railAccept x u ∧ slopeHit (railShift x) u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases he : u = 1
    · subst u
      exact ⟨Or.inl rfl,0,by simp⟩
    obtain ⟨p,hp,v,rfl⟩ := Nat.exists_prime_and_dvd he
    have hv := Nat.pos_of_mul_pos_left hu
    have hv' : v < p*v := by nlinarith [hp.two_le]
    obtain ⟨h1,h2⟩ := (joined_acceptance x hp hv).mp h
    have hp6 := hc.of_dvd_left (dvd_mul_right p v)
    have hv6 := hc.of_dvd_left (dvd_mul_left v p)
    obtain ⟨g1,g2⟩ := ih v hv' hv hv6 h2
    have ht := rail_prime_large hp hp6
    refine ⟨parent_closed hr h1 g1,slope_shear_step g2
      ((source_rail_iff hr hp ht).mpr h1) hp (hp6.of_dvd_right (by norm_num)) ?_⟩
    have hl : (railShift x).natAbs ≤ 3 := by
      unfold railShift
      split <;> try split
      all_goals norm_num
    have hm : 0 < (railShift x).natAbs := by
      unfold railShift
      split <;> try split
      all_goals norm_num
    exact fun hh => ht.not_ge ((Nat.le_of_dvd hm (Int.natCast_dvd.mp hh)).trans hl)

theorem parent_acceptance (hr : x%12 ∈ mod12UnitRailsFinset)
    (hp : p.Prime) (hu : 0 < u) (hc : u.Coprime 6) (he : x=p*u) :
    allAccepted x x ↔ allAccepted x u := by
  rw [show allAccepted x x = allAccepted x (p*u) from congrArg (allAccepted x) he,
    joined_acceptance x hp hu]
  exact and_iff_right_iff_imp.mpr fun h => parent_return hr he (parent_product hr hu hc h).1

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
