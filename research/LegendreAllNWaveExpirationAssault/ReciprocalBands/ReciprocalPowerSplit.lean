import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules
open ExactSpecies.RSC_canonicalDefinitions

variable {N x u d p y k : ℕ}

/-- The square procession splits every factorization across the same integer cut. -/
theorem reciprocal_shell_cut (h : d*u ∈ shellSet N) : d ≤ N ↔ N < u := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h
  exact ⟨fun hd => lt_of_not_ge fun he => hl.not_ge (Nat.mul_le_mul hd he),
    fun he => le_of_not_gt fun hd =>
      (show N*N + 2*N < (N+1)*(N+1) by nlinarith).not_ge
        ((Nat.mul_le_mul hd he).trans hu)⟩

/-- For ordered factors put the j smallest into d and the l largest into u.
    A separator a between the groups gives both fractional powers by cross products. -/
theorem reciprocal_ordered_power_cut {j l a : ℕ} (hl : 0 < l)
    (h : d*u ∈ shellSet N) (hd : d ≤ a^j) (hu : a^l ≤ u) :
    d^(j+l) ≤ (N*N + 2*N)^j ∧ (N*N)^l < u^(j+l) := by
  obtain ⟨hb,ht⟩ := mem_Ioc.mp h
  have hc : d^l ≤ u^j := calc
    _ ≤ (a^j)^l := Nat.pow_le_pow_left hd _
    _ = (a^l)^j := by rw [← pow_mul, mul_comm j, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hu _
  constructor
  · refine le_trans ?_ (Nat.pow_le_pow_left ht j)
    rw [pow_add, mul_pow]
    exact Nat.mul_le_mul_left _ hc
  · refine lt_of_lt_of_le (Nat.pow_lt_pow_left hb hl.ne') ?_
    rw [pow_add, mul_pow]
    exact Nat.mul_le_mul_right _ hc

/-- A prime on the exterior leaves a cofactor on the short side. The
    short-side power horizon therefore acts on the full multiplicity clock. -/
theorem exterior_source_depth (hx : x ∈ shellSet N) (hr : isZRough y x)
    (hp : p.Prime) (hd : p ∣ x) (he : N < p) (hw : N < (y+1)^k) :
    bigOmega x ≤ k := by
  obtain ⟨u,rfl⟩ := hd
  have hu : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by
    have h2 := (shell_bounds hx).1
    simp [h0] at h2
  have huN := (reciprocal_shell_cut (show u*p ∈ shellSet N by rwa [mul_comm])).mpr he
  have hc := power_stretch_reverse_backfill_omega_lt hu (bilateral_read.mp hr).2
    (huN.trans_lt hw)
  rw [(clock_hyperbola hp.pos hu).1, bigOmega_prime_eq_one hp, add_comm]
  exact hc

theorem indexed_source_ceiling (hx : x ∈ shellSet N) (hr : isZRough y x)
    (hpk : IsPurePk (k+1) x) (hw : N < (y+1)^k) (hp : p.Prime) (hd : p ∣ x) :
    p ≤ N := by
  have he := ((clock_pure_iff (show 1 ≤ x by linarith [(shell_bounds hx).1])).mp hpk).2
  exact le_of_not_gt fun h => (Nat.lt_succ_self k).not_ge
    (he.symm.trans_le (exterior_source_depth hx hr hp hd h hw))

/-- On the fourth-root carrier an exterior prime on a composite
    determines both factors. There is no repeated-factor exception. -/
theorem exterior_factor_pair (hx : x ∈ shellSet N) (hr : isZRough y x)
    (hw : N < (y+1)^2) (hp : p.Prime) (hd : p ∣ x) (he : N < p)
    (hc : ¬x.Prime) :
    ∃ d, d.Prime ∧ y < d ∧ d ≤ N ∧ d < p ∧ x = d*p := by
  obtain ⟨d,rfl⟩ := hd
  have hdN := (reciprocal_shell_cut (show d*p ∈ shellSet N by rwa [mul_comm])).mpr he
  have h2 : 2 ≤ d := by
    have hpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
      have := (shell_bounds hx).1
      simp [h0] at this
    have hn : d ≠ 1 := fun e => hc (by rwa [e,mul_one])
    exact lt_of_le_of_ne hpos (Ne.symm hn)
  have hrd := (bilateral_read.mp hr).2
  have h1 : 1 ≤ d := by linarith
  have hlt := power_stretch_reverse_backfill_omega_lt h1 hrd (hdN.trans_lt hw)
  have hdp := bigOmega_eq_one_imp_prime h2 (by linarith [clock_bounds h1, clock_nonunit h2])
  exact ⟨d,hdp,above_bank_iff.mp hrd d hdp (dvd_refl d),hdN,hdN.trans_lt he,mul_comm _ _⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
