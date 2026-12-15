import Topologies.Domains.ExactExponentDomains_PrimeEx
import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

open PowerBitmapAndBackfillClock

def divisorSkew (x d : ℕ) := 2*(bigOmega d:ℤ) - bigOmega x

theorem divisor_mirror {x d : ℕ} (hd : d ∈ x.divisors) :
    divisorSkew x (x/d) = -divisorSkew x d := by
  obtain ⟨hv,hx⟩ := Nat.mem_divisors.mp hd
  have hu : 1 ≤ x/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hv)
    (Nat.pos_of_mem_divisors hd)
  have ht := (clock_hyperbola (Nat.pos_of_mem_divisors hd) hu).1
  rw [Nat.mul_div_cancel' hv] at ht
  rw [divisorSkew,divisorSkew,ht,Nat.cast_add]
  ring

theorem centered_skew (x : ℕ) : ∑ d ∈ x.divisors, divisorSkew x d = 0 := by
  have he := Nat.sum_div_divisors x (divisorSkew x)
  have ht : ∑ d ∈ x.divisors, divisorSkew x (x/d) =
      -∑ d ∈ x.divisors, divisorSkew x d := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun _ hd => divisor_mirror hd
  linarith only [he,ht]

theorem divisor_pair_read {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (f : ℕ → ℤ) : ∑ d ∈ (a*b).divisors, f d =
    ∑ d ∈ a.divisors, ∑ e ∈ b.divisors, f (d*e) := by
  let S := a.divisors ×ˢ b.divisors
  let g := fun u : ℕ × ℕ => u.1*u.2
  have he : (a*b).divisors = S.image g := by
    ext d
    rw [Nat.mem_divisors]
    constructor
    · rintro ⟨h,_⟩
      obtain ⟨u,v,hu,hv,hs⟩ := Nat.dvd_mul.mp h
      exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,ha.ne'⟩,
        Nat.mem_divisors.mpr ⟨hv,hb.ne'⟩⟩,hs⟩
    · intro h
      obtain ⟨⟨u,v⟩,hh,rfl⟩ := mem_image.mp h
      obtain ⟨hu,hv⟩ := mem_product.mp hh
      exact ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv),
        (mul_pos ha hb).ne'⟩
  have hi : Set.InjOn g S := by
    rintro ⟨u,v⟩ hp ⟨s,t⟩ hq h
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨hs,ht⟩ := mem_product.mp hq
    change u*v=s*t at h
    have hvu := hc.coprime_dvd_left (Nat.dvd_of_mem_divisors hu)
    have hvs := hc.coprime_dvd_left (Nat.dvd_of_mem_divisors hs)
    have heq : u=s := Nat.dvd_antisymm
      ((hvu.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)).dvd_of_dvd_mul_right
        (show u ∣ s*t by rw [←h];exact dvd_mul_right _ _))
      ((hvs.coprime_dvd_right (Nat.dvd_of_mem_divisors hv)).dvd_of_dvd_mul_right
        (show s ∣ u*v by rw [h];exact dvd_mul_right _ _))
    subst s
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hu) h)
  rw [he,sum_image hi,sum_product]

theorem prime_tower_rank {p : ℕ} (hp : p.Prime) (i : ℕ) :
    bigOmega (p^i) = i := by
  induction i with
  | zero =>
    have h := (clock_hyperbola (d:=1) (u:=1) le_rfl le_rfl).1
    rw [mul_one] at h
    rw [pow_zero]
    linarith
  | succ i ih => rw [pow_succ',bigOmega_mul_prime_gpf hp (pow_pos hp.pos _),ih]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
