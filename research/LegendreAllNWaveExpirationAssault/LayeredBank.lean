import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import RulerPulsePromotion
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

def bankBetween (y z : ℕ) := derivedGeneratorFinset z \ derivedGeneratorFinset y

def bandProduct (S : Finset ℕ) := ∏ p ∈ S, p

def layerHits (y z j : ℕ) := (bankBetween y z).filter (· ∣ j)

def waveGate (y d : ℕ) := prefixPulse (primorialUpTo y) d

theorem mem_between {p y z : ℕ} : p ∈ bankBetween y z ↔ y < p ∧ p ≤ z ∧ p.Prime := by
  rw [bankBetween,mem_sdiff,mem_derivedGeneratorFinset_iff_prime,mem_derivedGeneratorFinset_iff_prime]
  exact ⟨fun h => ⟨lt_of_not_ge fun h' => h.2 ⟨h',h.1.2⟩,h.1⟩,
    fun h => ⟨h.2,fun h' => h.1.not_ge h'.1⟩⟩

theorem primorial_split {y z : ℕ} (hy : y ≤ z) :
    primorialUpTo z = bandProduct (bankBetween y z)*primorialUpTo y := by
  have h : derivedGeneratorFinset y ⊆ derivedGeneratorFinset z := by
    intro p hp
    have hh := mem_derivedGeneratorFinset_iff_prime.mp hp
    exact mem_derivedGeneratorFinset_iff_prime.mpr ⟨hh.1.trans hy,hh.2⟩
  exact (prod_sdiff h).symm

theorem band_product_bounds {S : Finset ℕ} {y z : ℕ} (hs : S ⊆ bankBetween y z) :
    1 ≤ bandProduct S ∧ bandProduct S ≤ z^S.card := by
  have ht := fun p hp => (mem_between.mp (hs (show p ∈ S from hp))).2
  refine ⟨prod_pos fun p hp => (ht p hp).2.pos, ?_⟩
  simpa only [prod_const,bandProduct] using
    (prod_le_prod (f:=fun p => p) (g:=fun _ => z) (s:=S) fun p hp => (ht p hp).1)

theorem band_product_coprime {S : Finset ℕ} {y z d : ℕ} (hs : S ⊆ bankBetween y z)
    (hy : y ≤ z) (hc : d.Coprime (primorialUpTo z)) :
    d.Coprime (bandProduct S) ∧ (d*bandProduct S).Coprime (primorialUpTo y)
      := by
  have h (p : ℕ) (hp : p ∈ S) := mem_between.mp (hs hp)
  have h1 : d.Coprime (bandProduct S) := Nat.coprime_prod_right_iff.mpr fun p hp =>
    hc.of_dvd_right ((prime_dvd_primorialUpTo_iff (h p hp).2.2).mpr (h p hp).2.1)
  refine ⟨h1,Nat.coprime_mul_iff_left.mpr ⟨?_,?_⟩⟩
  · exact hc.of_dvd_right (by rw [primorial_split hy];exact dvd_mul_left ..)
  exact Nat.coprime_prod_left_iff.mpr fun p hp =>
    (h p hp).2.2.coprime_iff_not_dvd.mpr fun he =>
      (h p hp).1.not_ge ((prime_dvd_primorialUpTo_iff (h p hp).2.2).mp he)

theorem band_dvd {S : Finset ℕ} {y z j : ℕ} (hj : 1 ≤ j)
    (hs : S ⊆ bankBetween y z) :
    bandProduct S ∣ j ↔ S ⊆ layerHits y z j := by
  constructor
  · exact fun h p hp => mem_filter.mpr ⟨hs hp,dvd_trans (dvd_prod_of_mem (fun i => i) hp) h⟩
  intro h
  have he : S ⊆ j.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨(mem_between.mp (hs hp)).2.2,(mem_filter.mp (h hp)).2, Nat.ne_of_gt hj⟩
  exact dvd_trans (prod_dvd_prod_of_subset _ _ _ he) (Nat.prod_primeFactors_dvd j)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
