module

public import AdjacentWaveShellReceiver

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- A live adjacent pair starting within an even displacement D
bounds a gap between consecutive odd primes. The first admissible start
may be the very next integer after the lower prime. -/
theorem staggered_adjacent_wave_gap_ceiling {W δ j D p₁ p₂ : ℕ}
    (hDe : D % 2 = 0) (hp₁ : p₁ % 2 = 1) (hp₂ : p₂ % 2 = 1) (hp12 : p₁ < p₂)
    (hconsec : ∀ x : ℕ, p₁ < x → x < p₂ → ¬ x.Prime)
    (hlo : p₁ < j * W + δ) (hhi : j * W + δ ≤ p₁ + D)
    (hlive : ¬ (waveIsDead W δ j ∧ waveIsDead W δ (j + 1))) :
    p₂ - p₁ ≤ 2 * W + D - 2 := by
  have h₁ : (j + 1) * W = j * W + W := by ring
  have h₂ : (j + 1 + 1) * W = j * W + 2 * W := by ring
  have ht : p₂ < j * W + δ + 2 * W := by
    by_contra! h
    apply hlive
    constructor
    · intro x hx
      obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hx
      exact hconsec x (hlo.trans_le ha) (by linarith)
    · intro x hx
      obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hx
      exact hconsec x (by linarith) (by linarith)
  have hgap_eq := Nat.sub_add_cancel hp12.le
  have hgap_even : (p₂ - p₁) % 2 = 0 := by
    have hm := congrArg (· % 2) hgap_eq
    rw [Nat.add_mod, hp₁, hp₂] at hm
    obtain h | h := Nat.mod_two_eq_zero_or_one (p₂ - p₁)
    · exact h
    · rw [h] at hm
      exact (Nat.zero_ne_one hm).elim
  have hgap_lt : p₂ - p₁ < 2 * W + D := by linarith
  have hgap_succ := Nat.succ_le_of_lt hgap_lt
  have hgap₂ : p₂ - p₁ + 2 ≤ 2 * W + D := by
    rcases lt_or_eq_of_le hgap_succ with h | h
    · exact Nat.succ_le_of_lt h
    · have hm := congrArg (· % 2) h
      change (p₂ - p₁ + 1) % 2 = (2 * W + D) % 2 at hm
      simp [Nat.add_mod, hgap_even, hDe] at hm
  exact Nat.le_sub_of_add_le hgap₂

/-- For offsets zero and two, the first admissible start strictly after
any address is at distance at most W minus two. -/
theorem two_phase_first_start {W : ℕ} (hW : 4 ≤ W) (p : ℕ) :
    ∃ j δ : ℕ, (δ = 0 ∨ δ = 2) ∧ p < j * W + δ ∧ j * W + δ ≤ p + (W - 2) := by
  let j := p / W
  let a := p % W
  have hp : j * W + a = p := by
    simpa [j, a, mul_comm] using Nat.div_add_mod p W
  have ha : a < W := Nat.mod_lt p (by linarith)
  have hsub := Nat.sub_add_cancel (by linarith : 2 ≤ W)
  by_cases h : a < 2
  · exact ⟨j, 2, Or.inr rfl, by linarith, by linarith⟩
  · have hh : 2 ≤ a := Nat.le_of_not_gt h
    have hstep : (j + 1) * W = j * W + W := by ring
    exact ⟨j + 1, 0, Or.inl rfl, by linarith, by linarith⟩

/-- Both selected waves lie in the certified physical clip.
The two live-pair phases then give the gap bound 3W minus four. -/
theorem two_phase_adjacent_wave_gap {W L U p₁ p₂ : ℕ} (hW : 4 ≤ W) (hWe : W % 2 = 0)
    (hp₁ : p₁ % 2 = 1) (hp₂ : p₂ % 2 = 1) (hp12 : p₁ < p₂)
    (hconsec : ∀ x : ℕ, p₁ < x → x < p₂ → ¬ x.Prime)
    (hclip₁ : L ≤ p₁ + 1) (hclip₂ : p₁ + (3 * W - 2) ≤ U)
    (hlive : ∀ j δ : ℕ, (δ = 0 ∨ δ = 2) → L ≤ j * W + δ → (j + 2) * W + δ ≤ U →
      ¬ (waveIsDead W δ j ∧ waveIsDead W δ (j + 1))) :
    p₂ - p₁ ≤ 3 * W - 4 := by
  obtain ⟨j, δ, hδ, hlo, hhi⟩ := two_phase_first_start hW p₁
  have hs := Nat.sub_add_cancel (by linarith : 2 ≤ W)
  have hs' := Nat.sub_add_cancel (by linarith : 2 ≤ 3 * W)
  have hm := congrArg (· % 2) hs
  have hD : (W - 2) % 2 = 0 := by
    rw [Nat.add_mod, hWe] at hm
    simpa using hm
  have hp := hlive j δ hδ (hclip₁.trans (Nat.succ_le_of_lt hlo))
    (by nlinarith [hhi, hclip₂, hs, hs'])
  have hgap := staggered_adjacent_wave_gap_ceiling hD hp₁ hp₂ hp12 hconsec hlo hhi hp
  have heq : 2 * W + (W - 2) = 3 * W - 2 := by linarith
  rw [heq, Nat.sub_sub] at hgap
  exact hgap

/-- The phase portfolio saves two physical slots when placing a live
adjacent pair inside the square shell. -/
theorem two_phase_adjacent_shell_receiver {N W : ℕ} (hW : 4 ≤ W)
    (hwidth : 3 * W - 2 ≤ 2 * N + 1)
    (hlive : ∀ j δ : ℕ, (δ = 0 ∨ δ = 2) → N * N < j * W + δ →
      (j + 2) * W + δ ≤ (N + 1) * (N + 1) →
      ¬ (waveIsDead W δ j ∧ waveIsDead W δ (j + 1))) :
    ∃ p : ℕ, p.Prime ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  obtain ⟨j, δ, hδ, hlo, hhi⟩ := two_phase_first_start hW (N * N)
  have hs := Nat.sub_add_cancel (by linarith : 2 ≤ W)
  have hs' := Nat.sub_add_cancel (by linarith : 2 ≤ 3 * W)
  have h₁ : (j + 2) * W + δ ≤ (N + 1) * (N + 1) := by nlinarith
  exact adjacent_wave_shell_receiver (by linarith) hlo h₁ (hlive j δ hδ hlo h₁)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
