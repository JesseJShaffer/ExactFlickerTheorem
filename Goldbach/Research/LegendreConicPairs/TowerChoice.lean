import LimitsAndBounds.GPFownershipRules
import ExactSpecies.PrimeEX.DehydratingPrimeEx

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset LimitsAndBounds.GPFownershipRules ExactSpecies.PrimeEX.DehydratingPrimeEx
variable {x p : ℕ} {S : Finset ℕ}

def towerProduct (x : ℕ) (S : Finset ℕ) := ∏ p ∈ S, p^x.factorization p

theorem eft_tower_support (hx : 0 < x) : primeSupportFinset x = x.primeFactors := by
  ext p
  rw [mem_primeSupportFinset_iff hx,Nat.mem_primeFactors,and_iff_left hx.ne']

theorem tower_product_read (h : S ⊆ x.primeFactors) (hp : p.Prime) :
    p ∣ towerProduct x S ↔ p ∈ S := by
  unfold towerProduct
  rw [(Nat.prime_iff.mp hp).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hd⟩
    have hq' := (Nat.mem_primeFactors.mp (h hq)).1
    exact (Nat.prime_dvd_prime_iff_eq hp hq').mp (hp.dvd_of_dvd_pow hd) ▸ hq
  intro h1
  obtain ⟨_,hd,hx⟩ := Nat.mem_primeFactors.mp (h h1)
  have hn : x.factorization p ≠ 0 := by
    rw [Ne,Nat.factorization_eq_zero_iff]
    exact not_or.mpr ⟨not_not.mpr hp,not_or.mpr ⟨not_not.mpr hd,hx⟩⟩
  exact ⟨_,h1,dvd_pow (dvd_refl _) hn⟩

/-- Select whole towers. This choice is indexed by distinct support alone. -/
theorem split_whole_towers (hx : 0 < x) (h : S ⊆ x.primeFactors) :
    ∃ m n, x=m*n ∧ m.Coprime n ∧ m.primeFactors=S := by
  have hf : x = towerProduct x S * towerProduct x (x.primeFactors \ S) :=
    (Nat.prod_primeFactors_pow_factorization hx.ne').trans
      ((prod_sdiff h).symm.trans (mul_comm ..))
  refine ⟨_,_,hf,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro q hq hm hn
    exact (mem_sdiff.mp ((tower_product_read sdiff_subset hq).mp hn)).2
      ((tower_product_read h hq).mp hm)
  have hm := Nat.pos_of_mul_pos_right (hf ▸ hx : 0 < towerProduct x S * _)
  ext q
  rw [Nat.mem_primeFactors,and_iff_left hm.ne']
  exact ⟨fun hh => (tower_product_read h hh.1).mp hh.2,fun hh =>
    let hq := (Nat.mem_primeFactors.mp (h hh)).1
    ⟨hq,(tower_product_read h hq).mpr hh⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
