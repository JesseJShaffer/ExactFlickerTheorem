import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootTower
import LegendreClosure.KRootReciprocalTower

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open LegendreClosure.KRootReciprocalTower
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules
open ExactSpecies.RSC_canonicalDefinitions

variable {N x k j p a : ℕ}

/-- For any number of factors, a common upper cut requires that their full
    power reaches the physical address. Repeated prime sources count again. -/
theorem all_below_power (hk : IsKLike k x) (h1 : 1 ≤ k)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ a) : x ≤ a^k := by
  obtain ⟨_,hp,ht,_⟩ := peelTower_terminal_top_prime_and_le_kRoot hk h1
  have hd : peelCofactor x (k-1) ∣ x :=
    ⟨peelPrefixProd x (k-1),by rw [mul_comm]; exact
      (peelCofactor_bigOmega_sub hk (Nat.sub_le k 1)).2.2.symm⟩
  rw [peelPrime,hp.minFac_eq] at ht
  exact ht.trans (Nat.pow_le_pow_left (hs _ hp hd) k)

theorem screened_rank (hx : x ∈ shellSet N) (hc : isZRough j x) (hj : N < (j+1)^3) :
    bigOmega x ≤ 5 := by
  have he : x < (j+1)^6 := calc
    _ < (N+1)^2 := lt_of_le_of_lt (mem_Ioc.mp hx).2 (by nlinarith)
    _ ≤ ((j+1)^3)^2 := Nat.pow_le_pow_left hj _
    _ = _ := by rw [←pow_mul]
  exact Nat.le_of_lt_succ (power_stretch_reverse_backfill_omega_lt
    (Nat.one_le_of_lt (mem_Ioc.mp hx).1) hc he)

/-- An interior address with every source under the smaller cutoff
    has exactly five prime factors on this screen. -/
theorem five_small_only (hx : x ∈ shellSet N) (hn : 0 < N)
    (hc : isZRough j x) (hj : N < (j+1)^3)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ N.sqrt) :
    bigOmega x = 5 ∧ (j+1)^5 ≤ x := by
  have h2 : 2 ≤ x := lt_of_le_of_lt (Nat.mul_pos hn hn : 1 ≤ N*N) (mem_Ioc.mp hx).1
  have hk : IsKLike (bigOmega x) x := ⟨by linarith,rfl⟩
  have h1 : 1 ≤ bigOmega x := by linarith [clock_nonunit h2,clock_bounds hk.1]
  have h := all_below_power hk h1 hs
  have hi : 5 ≤ bigOmega x := by
    by_contra! ht
    have h4 := h.trans (Nat.pow_le_pow_right (Nat.sqrt_pos.mpr hn) (Nat.le_of_lt_succ ht))
    have hw := Nat.mul_le_mul (Nat.sqrt_le N) (Nat.sqrt_le N)
    exact (mem_Ioc.mp hx).1.not_ge (h4.trans (by convert hw using 1; ring))
  have h5 := le_antisymm (screened_rank hx hc hj) hi
  refine ⟨h5,le_of_not_gt fun ht => ?_⟩
  have he := power_stretch_reverse_backfill_omega_lt hk.1 hc ht
  exact hi.not_gt he

/-- A prescribed least proper source and an exterior source leave
    one unit or one prime. The latter is strictly below the cube cut. -/
theorem exterior_first_cut (hx : x ∈ shellSet N) (hn : 0 < N)
    (hp : p.Prime) (hd : p ∣ x) (he : N < a) (ha : a.Prime) (hd' : a ∣ x)
    (hpN : p ≤ N) (hj : N < p^3)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ x → p ≤ q) :
    x = a*p ∨ ∃ h, h.Prime ∧ p ≤ h ∧ h^3 < N*N ∧ h*p ≤ N ∧ x = a*(h*p) := by
  obtain ⟨b,rfl⟩ := hd'
  have hdB := (reciprocal_shell_cut (show b*a ∈ shellSet N by rwa [mul_comm])).mpr he
  have hne : ¬p ∣ a := fun h => (hpN.trans_lt he).ne ((Nat.prime_dvd_prime_iff_eq hp ha).mp h)
  obtain ⟨g,rfl⟩ := (hp.dvd_mul.mp hd).resolve_left hne
  have hg : 1 ≤ g := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.one_le_of_lt (mem_Ioc.mp hx).1 : 0 < a*(p*g)))
  rcases eq_or_lt_of_le hg with rfl|hg2
  · exact Or.inl (by simp)
  have hm (q : ℕ) (hq : q.Prime) (hdq : q ∣ g) : p ≤ q :=
    hmin q hq (hdq.trans ((dvd_mul_left g p).trans (dvd_mul_left (p*g) a)))
  have hs : isZRough (p-1) g := above_bank_iff.mpr fun q hq h =>
    lt_of_lt_of_le (Nat.sub_lt hp.pos Nat.one_pos) (hm q hq h)
  have ht : g < (p-1+1)^2 := by
    rw [Nat.sub_add_cancel hp.one_le]
    exact lt_of_not_ge fun h => (hdB.trans_lt hj).not_ge (by rw [pow_succ']; exact Nat.mul_le_mul_left p h)
  have hq := power_stretch_reverse_backfill_omega_lt hg hs ht
  have hg' := bigOmega_eq_one_imp_prime hg2 (by linarith [clock_nonunit hg2,clock_bounds hg])
  rw [mul_comm p g] at hx hdB
  exact Or.inr ⟨g,hg',hm g hg' (dvd_refl g),exterior_middle_cubic hx hn
    (hdB.trans he.le) hj,hdB,by rw [mul_comm p g]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
