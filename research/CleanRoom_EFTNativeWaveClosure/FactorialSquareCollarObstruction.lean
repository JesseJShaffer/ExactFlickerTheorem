module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- A strict divisor between one and the address rules out primality. -/
private theorem not_prime_of_strict_divisor {x k : ℕ}
    (hk : 2 ≤ k) (hproper : k < x) (hdiv : k ∣ x) : ¬ x.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd k hdiv with h1 | heq
  · nlinarith
  · nlinarith

/-- The factorial square can be placed so its successor also has a proper
factor. This is an exact integer factorization, with no prime oracle. -/
theorem factorial_square_successor_composite (M t : ℕ) (hM : 1 ≤ M)
    (ht : 1 ≤ t) :
    ¬ (M * (1 + t * (M * M + 1)) * (M * (1 + t * (M * M + 1))) + 1).Prime := by
  let Q := M * M + 1
  let R := 1 + 2 * M * M * t + M * M * t * t * Q
  have hfactor :
      M * (1 + t * Q) * (M * (1 + t * Q)) + 1 = Q * R := by
    dsimp [Q, R]
    ring
  have hterm : 0 < 2 * M * M * t := by positivity
  have hR : R ≠ 1 := by
    dsimp [R]
    nlinarith [Nat.zero_le (M * M * t * t * Q)]
  rw [hfactor]
  exact Nat.not_prime_mul (by dsimp [Q]; nlinarith) hR

/-- For every fixed width, a factorial multiple creates a composite collar
immediately after its own square, including offset one. -/
theorem factorial_square_collar_composite {A t : ℕ} (_hA : 1 ≤ A) (ht : 1 ≤ t) :
    let M := (3 * A).factorial
    let N := M * (1 + t * (M * M + 1))
    ∀ k : ℕ, 1 ≤ k → k < 3 * A → ¬ (N * N + k).Prime := by
  intro M N k hk hbound
  have hM : 1 ≤ M := Nat.factorial_pos _
  by_cases hk1 : k = 1
  · subst k
    exact factorial_square_successor_composite M t hM ht
  · have hk2 : 2 ≤ k := by
      by_contra h
      have hle : k ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
      exact hk1 (le_antisymm hle hk)
    have hdivM : k ∣ M := Nat.dvd_factorial hk (Nat.le_of_lt hbound)
    have hdivN : k ∣ N := dvd_mul_of_dvd_left hdivM _
    have hdiv : k ∣ N * N + k :=
      dvd_add (dvd_mul_of_dvd_left hdivN N) (dvd_refl k)
    have hNpos : 0 < N := Nat.mul_pos (Nat.factorial_pos _) (by positivity)
    exact not_prime_of_strict_divisor hk2 (by nlinarith) hdiv

/-- Even the first two phase-aligned full waves after some square can both die
for a fixed anchor. Their physical placement is inside that square shell. -/
theorem factorial_square_first_pair_dead {A δ t : ℕ}
    (hA : 1 ≤ A) (hδ : δ < A) (ht : 1 ≤ t) :
    let M := (3 * A).factorial
    let N := M * (1 + t * (M * M + 1))
    ∃ j : ℕ, 1 ≤ j ∧ N * N < j * A + δ ∧
      j * A + δ ≤ N * N + A ∧
      (j + 2) * A + δ ≤ (N + 1) * (N + 1) ∧
      waveIsDead A δ j ∧ waveIsDead A δ (j + 1) := by
  intro M N
  have hBpos : 0 < 3 * A := by positivity
  have hBdivM : 3 * A ∣ M := Nat.dvd_factorial hBpos le_rfl
  have hB_le_M : 3 * A ≤ M := Nat.le_of_dvd (Nat.factorial_pos _) hBdivM
  have hM_le_N : M ≤ N := by
    dsimp [N]
    nlinarith [Nat.zero_le (t * (M * M + 1))]
  have hB_le_N : 3 * A ≤ N := hB_le_M.trans hM_le_N
  have hAdivM : A ∣ M := Nat.dvd_factorial hA (by nlinarith)
  have hAdivN : A ∣ N := dvd_mul_of_dvd_left hAdivM _
  have hAdivN2 : A ∣ N * N := dvd_mul_of_dvd_left hAdivN N
  let j0 := N * N / A
  have hj0A : j0 * A = N * N := Nat.div_mul_cancel hAdivN2
  have hj0pos : 1 ≤ j0 := by
    by_contra h
    have hjzero : j0 = 0 := Nat.eq_zero_of_not_pos h
    nlinarith [hj0A]
  have hcollar {x : ℕ} (hlo : N * N < x) (hhi : x < N * N + 3 * A) :
      ¬ x.Prime := by
    let k := x - N * N
    have hsub : k + N * N = x := Nat.sub_add_cancel (Nat.le_of_lt hlo)
    have hk1 : 1 ≤ k := by nlinarith
    have hk3 : k < 3 * A := by nlinarith
    have hcomp := factorial_square_collar_composite hA ht k hk1 hk3
    change ¬ (N * N + k).Prime at hcomp
    rwa [show N * N + k = x by nlinarith [hsub]] at hcomp
  have hdead (j : ℕ) (hstart : N * N < j * A + δ)
      (hend : (j + 2) * A + δ ≤ N * N + 3 * A) :
      waveIsDead A δ j ∧ waveIsDead A δ (j + 1) := by
    constructor
    · intro x hx
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
      exact hcollar (lt_of_lt_of_le hstart hl) (by nlinarith)
    · intro x hx
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
      exact hcollar (by nlinarith) (by nlinarith)
  by_cases hz : δ = 0
  · let j := j0 + 1
    have hstart : j * A + δ = N * N + A := by dsimp [j]; rw [hz]; nlinarith [hj0A]
    have hend : (j + 2) * A + δ = N * N + 3 * A := by
      dsimp [j]; rw [hz]; nlinarith [hj0A]
    have hd := hdead j (by rw [hstart]; nlinarith) (by rw [hend])
    refine ⟨j, by dsimp [j]; nlinarith, ?_, ?_, ?_, hd.1, hd.2⟩
    · rw [hstart]; nlinarith
    · rw [hstart]
    · rw [hend]; nlinarith [hB_le_N]
  · let j := j0
    have hδpos : 1 ≤ δ := Nat.pos_of_ne_zero hz
    have hstart : j * A + δ = N * N + δ := by dsimp [j]; nlinarith [hj0A]
    have hend : (j + 2) * A + δ = N * N + 2 * A + δ := by
      dsimp [j]; nlinarith [hj0A]
    have hd := hdead j (by rw [hstart]; nlinarith) (by rw [hend]; nlinarith)
    refine ⟨j, by simpa only [j] using hj0pos, ?_, ?_, ?_, hd.1, hd.2⟩
    · rw [hstart]; nlinarith
    · rw [hstart]; nlinarith
    · rw [hend]; nlinarith [hB_le_N]

/-- The fixed-anchor failure occurs beyond every requested square-shell index.
The varying parameter changes the square root while retaining the same phase. -/
theorem arbitrarily_late_fixed_anchor_first_pair_dead {A δ B : ℕ}
    (hA : 1 ≤ A) (hδ : δ < A) :
    ∃ N j : ℕ, B < N ∧ 1 ≤ j ∧ N * N < j * A + δ ∧
      j * A + δ ≤ N * N + A ∧
      (j + 2) * A + δ ≤ (N + 1) * (N + 1) ∧
      waveIsDead A δ j ∧ waveIsDead A δ (j + 1) := by
  let M := (3 * A).factorial
  let N := M * (1 + (B + 1) * (M * M + 1))
  obtain ⟨j, hj, hlo, hnear, hhi, hdead, hnext⟩ :=
    factorial_square_first_pair_dead hA hδ (Nat.succ_pos B)
  have hMpos : 1 ≤ M := Nat.factorial_pos _
  have hNlower : B + 1 ≤ N := by
    dsimp [N]
    nlinarith [Nat.zero_le (M * M), Nat.zero_le (B * (M * M + 1))]
  exact ⟨N, j, by nlinarith, hj, hlo, hnear, hhi, hdead, hnext⟩

/-- Abstract square-collar transfer for an anchor dividing the shell index. -/
private theorem square_collar_pair_dead_of {N A δ : ℕ}
    (hA : 1 ≤ A) (hδ : δ < A) (hAN : 3 * A ≤ N)
    (hdiv : A ∣ N)
    (hcollar : ∀ k : ℕ, 1 ≤ k → k < 3 * A → ¬ (N * N + k).Prime) :
    ∃ j : ℕ, 1 ≤ j ∧ N * N < j * A + δ ∧
      j * A + δ ≤ N * N + A ∧
      (j + 2) * A + δ ≤ (N + 1) * (N + 1) ∧
      waveIsDead A δ j ∧ waveIsDead A δ (j + 1) := by
  have hdivN2 : A ∣ N * N := dvd_mul_of_dvd_left hdiv N
  let j0 := N * N / A
  have hj0A : j0 * A = N * N := Nat.div_mul_cancel hdivN2
  have hj0pos : 1 ≤ j0 := by
    by_contra h
    have hjzero : j0 = 0 := Nat.eq_zero_of_not_pos h
    nlinarith [hj0A]
  have hnot {x : ℕ} (hlo : N * N < x) (hhi : x < N * N + 3 * A) :
      ¬ x.Prime := by
    let k := x - N * N
    have hsub : k + N * N = x := Nat.sub_add_cancel (Nat.le_of_lt hlo)
    have hk1 : 1 ≤ k := by nlinarith
    have hk3 : k < 3 * A := by nlinarith
    have hcomp := hcollar k hk1 hk3
    rwa [show N * N + k = x by nlinarith [hsub]] at hcomp
  have hdead (j : ℕ) (hstart : N * N < j * A + δ)
      (hend : (j + 2) * A + δ ≤ N * N + 3 * A) :
      waveIsDead A δ j ∧ waveIsDead A δ (j + 1) := by
    constructor
    · intro x hx
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
      exact hnot (lt_of_lt_of_le hstart hl) (by nlinarith)
    · intro x hx
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
      exact hnot (by nlinarith) (by nlinarith)
  by_cases hz : δ = 0
  · let j := j0 + 1
    have hstart : j * A + δ = N * N + A := by dsimp [j]; rw [hz]; nlinarith [hj0A]
    have hend : (j + 2) * A + δ = N * N + 3 * A := by
      dsimp [j]; rw [hz]; nlinarith [hj0A]
    have hd := hdead j (by rw [hstart]; nlinarith) (by rw [hend])
    refine ⟨j, by dsimp [j]; nlinarith, ?_, ?_, ?_, hd.1, hd.2⟩
    · rw [hstart]; nlinarith
    · rw [hstart]
    · rw [hend]; nlinarith [hAN]
  · let j := j0
    have hδpos : 1 ≤ δ := Nat.pos_of_ne_zero hz
    have hstart : j * A + δ = N * N + δ := by dsimp [j]; nlinarith [hj0A]
    have hend : (j + 2) * A + δ = N * N + 2 * A + δ := by
      dsimp [j]; nlinarith [hj0A]
    have hd := hdead j (by rw [hstart]; nlinarith) (by rw [hend]; nlinarith)
    refine ⟨j, by simpa only [j] using hj0pos, ?_, ?_, ?_, hd.1, hd.2⟩
    · rw [hstart]; nlinarith
    · rw [hstart]; nlinarith
    · rw [hend]; nlinarith [hAN]

/-- One arbitrarily late shell defeats every first-pair choice from a bounded
portfolio of anchors and phases, even if the portfolio choice is adaptive. -/
theorem arbitrarily_late_bounded_anchor_first_pair_dead {K B : ℕ}
    (hK : 1 ≤ K) :
    ∃ N : ℕ, B < N ∧
      ∀ A δ : ℕ, 1 ≤ A → A ≤ K → δ < A →
        ∃ j : ℕ, 1 ≤ j ∧ N * N < j * A + δ ∧
          j * A + δ ≤ N * N + A ∧
          (j + 2) * A + δ ≤ (N + 1) * (N + 1) ∧
          waveIsDead A δ j ∧ waveIsDead A δ (j + 1) := by
  let M := (3 * K).factorial
  let N := M * (1 + (B + 1) * (M * M + 1))
  have hMpos : 1 ≤ M := Nat.factorial_pos _
  have h3Kpos : 0 < 3 * K := by positivity
  have h3Kdiv : 3 * K ∣ M := Nat.dvd_factorial h3Kpos le_rfl
  have h3KleM : 3 * K ≤ M := Nat.le_of_dvd (Nat.factorial_pos _) h3Kdiv
  have hMleN : M ≤ N := by
    dsimp [N]
    nlinarith [Nat.zero_le ((B + 1) * (M * M + 1))]
  have hBN : B < N := by
    dsimp [N]
    nlinarith [Nat.zero_le (M * M), Nat.zero_le (B * (M * M + 1))]
  refine ⟨N, hBN, ?_⟩
  intro A δ hA hAK hδ
  have hAN : 3 * A ≤ N :=
    (Nat.mul_le_mul_left 3 hAK).trans (h3KleM.trans hMleN)
  have hAdivM : A ∣ M := Nat.dvd_factorial hA (by nlinarith)
  have hAdivN : A ∣ N := dvd_mul_of_dvd_left hAdivM _
  have hcollar : ∀ k : ℕ, 1 ≤ k → k < 3 * A → ¬ (N * N + k).Prime := by
    intro k hk hbound
    have hlt : k < 3 * K := lt_of_lt_of_le hbound (Nat.mul_le_mul_left 3 hAK)
    exact factorial_square_collar_composite hK (Nat.succ_pos B) k hk hlt
  exact square_collar_pair_dead_of hA hδ hAN hAdivN hcollar

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
