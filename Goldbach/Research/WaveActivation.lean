module

public import Goldbach.ExactFlickerGeneralizedGoldbachBinary

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.WaveActivation

@[expose] public section

open limits.EvenToMidpointRelationships
open ExactFlickerGeneralizedGoldbachBinary

/-- An ordered odd-prime pair activates its midpoint at the wave indexed by its upper prime. -/
theorem midpointWaveActivation_of_ordered_prime_pair
    {M p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3 ≤ p)
    (hpq : p ≤ q) (hsum : p + q = 2 * M) :
    ∃ W : MidpointWaveActivationWitness M, W.q_next = q := by
  have hq3 := hp3.trans hpq
  have hpred : q - 1 + 1 = q := Nat.sub_add_cancel (by linarith)
  have hcutoff : 2 ≤ q - 1 := by linarith
  have hnext : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff
      (q - 1) q := by
    refine ⟨hq, by linarith, ?_⟩
    intro m hlo hhi
    have hqm : q - 1 + 1 ≤ m := Nat.succ_le_of_lt hlo
    rw [hpred] at hqm
    exact False.elim (hhi.not_ge hqm)
  have hmem : M ∈ midpointGenerationWave q ((Finset.Icc 3 (q - 1)).filter Nat.Prime) := by
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, ?_⟩
    · rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp3, Nat.lt_succ_iff.mp (hpred.symm ▸ hlt)⟩, hp⟩)
    · rw [add_comm, hsum, Nat.mul_div_right M Nat.two_pos]
  obtain ⟨W, hqW, _⟩ := midpointWaveActivation_of_nextPrimeAboveCutoff hcutoff hnext hmem
  exact ⟨W, hqW⟩

/-- Activation by a given prime ceiling is equivalent to finding a prime and its prime mirror
    in the indicated range. In particular, an activating upper prime is at most `2 * M - 3`. -/
theorem midpointWaveActivation_through_iff_prime_mirror {M Q : ℕ} :
    (∃ W : MidpointWaveActivationWitness M, W.q_next ≤ Q) ↔
      ∃ q ∈ Finset.Icc M Q, q + 3 ≤ 2 * M ∧ Nat.Prime q ∧ Nat.Prime (2 * M - q) := by
  constructor
  · rintro ⟨W, hW⟩
    obtain ⟨p, _, hp, hq, hp3, _, hMq, hsum⟩ := midpointWaveActivation_recovers_prime_pair W
    have hmirror : 2 * M - W.q_next = p := Nat.sub_eq_of_eq_add (by linarith)
    exact ⟨W.q_next, Finset.mem_Icc.mpr ⟨hMq, hW⟩, by linarith, hq, hmirror.symm ▸ hp⟩
  · rintro ⟨q, hq, hbound, hprime, hmirror⟩
    obtain ⟨hMq, hqQ⟩ := Finset.mem_Icc.mp hq
    have hsum : 2 * M - q + q = 2 * M := Nat.sub_add_cancel (by linarith)
    obtain ⟨W, hW⟩ := midpointWaveActivation_of_ordered_prime_pair hmirror hprime
      (by linarith) (by linarith) hsum
    exact ⟨W, hW.symm ▸ hqQ⟩

/-- At each midpoint from three onward, a prime pair gives a wave witness and conversely. -/
theorem midpointWaveActivation_iff_goldbachPrimePair {M : ℕ} (hM : 3 ≤ M) :
    Nonempty (limits.EvenToMidpointRelationships.MidpointWaveActivationWitness M) ↔
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  constructor
  · rintro ⟨W⟩
    obtain ⟨p, _, hp, hq, _, hpM, hMq, hsum⟩ :=
      limits.EvenToMidpointRelationships.midpointWaveActivation_recovers_prime_pair W
    exact ⟨⟨p, W.q_next, hp, hq, hpM.trans hMq, hsum⟩⟩
  · rintro ⟨G⟩
    have hp : Nat.Prime G.p₁ := G.hp₁
    have hq : Nat.Prime G.p₂ := G.hp₂
    have hp3 : 3 ≤ G.p₁ := by
      rcases eq_or_lt_of_le hp.two_le with heq | hlt
      · have hMpred : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
        have hq_even : 2 ∣ G.p₂ := ⟨M - 1, by linarith [G.h_sum]⟩
        have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hq_even
        linarith [G.h_sum]
      · exact Nat.succ_le_of_lt hlt
    obtain ⟨W, _⟩ := midpointWaveActivation_of_ordered_prime_pair hp hq hp3 G.h_le G.h_sum
    exact ⟨W⟩

/-- With the constructive prefix, the wave-activation premise is equivalent to binary Goldbach. -/
theorem midpointWaveActivationAbove_30030_iff_binary_goldbach :
    MidpointWaveActivationAbove 30030 ↔
      ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
        Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  constructor
  · exact binary_goldbach_from_constructive_base_and_wave_activation
  · intro hGoldbach M _ hres
    have hM3 : 3 ≤ M := (show 3 ≤ 4 by norm_num).trans hres.1
    exact (midpointWaveActivation_iff_goldbachPrimePair hM3).mpr
      (hGoldbach (2 * M) (by linarith) (by simp))

/-- For any fixed lag, there are arbitrarily large residual midpoints whose activation
    would require an upper prime beyond that lag. -/
theorem exists_residualMidpoint_without_wave_within_fixed_lag (N L : ℕ) :
    ∃ M : ℕ, N < M ∧
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M ∧
      ∀ W : limits.EvenToMidpointRelationships.MidpointWaveActivationWitness M, M + L < W.q_next := by
  -- A translate of a factorial gives consecutive composite upper candidates.
  let b := 3 * (L + 1)
  let F := b.factorial * (N + 2 * b + 10)
  let M := F - b
  have hb : L + 3 ≤ b := by dsimp [b]; linarith
  have hF : N + 2 * b + 10 ≤ F := by
    exact le_mul_of_one_le_left' (Nat.factorial_pos b)
  have hFM : M + b = F := Nat.sub_add_cancel (by linarith)
  have hM4 : 4 ≤ M := by linarith
  have hcomposite : ∀ q : ℕ, M ≤ q → q ≤ M + L → ¬ Nat.Prime q := by
    intro q hMq hqL hprime
    let d := F - q
    have hdq : d + q = F := Nat.sub_add_cancel (by linarith)
    have hd3 : 3 ≤ d := by linarith
    have hdb : d ≤ b := by linarith
    have hdF : d ∣ F := dvd_mul_of_dvd_left (Nat.dvd_factorial (by linarith) hdb) _
    have hdq_dvd : d ∣ q := by
      have hq_eq : F - d = q := Nat.sub_eq_of_eq_add (by linarith)
      rw [← hq_eq]
      exact Nat.dvd_sub hdF (dvd_refl d)
    rcases hprime.eq_one_or_self_of_dvd d hdq_dvd with h1 | heq <;> linarith
  have h3F : 3 ∣ F := dvd_mul_of_dvd_left (Nat.dvd_factorial (by norm_num) (by linarith)) _
  have h3M : 3 ∣ M := Nat.dvd_sub h3F (dvd_mul_right 3 (L + 1))
  have h3mirror : 3 ∣ 2 * M - 3 := Nat.dvd_sub (dvd_mul_of_dvd_right h3M 2) (dvd_refl 3)
  have hmirror : ¬ Nat.Prime (2 * M - 3) := by
    intro hp
    have hsum : (2 * M - 3) + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
    rcases hp.eq_one_or_self_of_dvd 3 h3mirror with h1 | heq <;> linarith
  refine ⟨M, by linarith, ⟨hM4, hcomposite M le_rfl (Nat.le_add_right M L), hmirror⟩, ?_⟩
  intro W
  obtain ⟨_, _, _, hq, _, _, hMq, _⟩ :=
    limits.EvenToMidpointRelationships.midpointWaveActivation_recovers_prime_pair W
  exact lt_of_not_ge (fun hqL => hcomposite W.q_next hMq hqL hq)

end
end ExactFlickerTheorem.Goldbach.Research.WaveActivation
