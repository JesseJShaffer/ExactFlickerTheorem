module

public import Goldbach.limits.MidpointToPrimeComplementRelationships
public import Operations.OMC.QuotientWaveShearCRT

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.limits.PrimeToPrimeComplementRelationships

@[expose] public section

/-- Certified Binary Goldbach prime–prime target witness `(p₁, p₂)` (`p₁ ≤ p₂`, both in `UnifiedPrimeCarrier`, `p₁ + p₂ = E`). -/
structure GoldbachPrimePair (E : ℕ) where
  p₁ : ℕ
  p₂ : ℕ
  hp₁ : p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  hp₂ : p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  h_le : p₁ ≤ p₂
  h_sum : p₁ + p₂ = E

theorem goldbachPrimePair_of_mur_radius {M r : ℕ}
    (hr_le : r < M) (hp_lo : Nat.Prime (M - r)) (hp_hi : Nat.Prime (M + r)) :
    ∃ G : GoldbachPrimePair (2 * M), G.p₁ = M - r ∧ G.p₂ = M + r := by
  have hsub : M - r + r = M := Nat.sub_add_cancel (le_of_lt hr_le)
  refine ⟨{
    p₁ := M - r
    p₂ := M + r
    hp₁ := hp_lo
    hp₂ := hp_hi
    h_le := (Nat.sub_le M r).trans (Nat.le_add_right M r)
    h_sum := by linarith
  }, rfl, rfl⟩

theorem goldbachPrimePair_of_subHalf_q_shear_unchanged
    {M r : ℕ} (hr : r ∈ MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
    (S : Operations.OMC.QuotientWaveShearCRT.QuotientShearPeelState (M + r))
    (h_sqrt : ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec (M + r) →
      ¬ (q ∣ S.q_shear))
    (h_unpeeled : S.d_peeled = 1) :
    ∃ G : GoldbachPrimePair (2 * M), G.p₁ = M - r ∧ G.p₂ = M + r := by
  obtain ⟨h2r, hp_lo, _, _⟩ :=
    MidpointToPrimeComplementRelationships.mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  have hq_eq : S.q_shear = M + r := by
    have hp := S.h_prod
    rwa [h_unpeeled, one_mul] at hp
  have hp_hi : Nat.Prime (M + r) :=
    (Operations.OMC.QuotientWaveShearCRT.q_shear_eq_n_iff_prime S (by linarith) h_sqrt).mp
      ⟨h_unpeeled, hq_eq⟩
  exact goldbachPrimePair_of_mur_radius (by linarith) hp_lo hp_hi

end
end ExactFlickerTheorem.Goldbach.limits.PrimeToPrimeComplementRelationships
