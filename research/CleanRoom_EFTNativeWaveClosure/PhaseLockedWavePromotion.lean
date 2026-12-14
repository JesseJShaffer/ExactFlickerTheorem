module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- A doubled period is exactly two adjacent physical copies at the same
phase. This is an address equality, not an averaged residue statement. -/
theorem phase_locked_double_wave (A δ j : ℕ) :
    waveInterval (2 * A) δ j =
      waveInterval A δ (2 * j) ∪ waveInterval A δ (2 * j + 1) := by
  ext x
  simp only [waveInterval, Finset.mem_Ico, Finset.mem_union]
  have start : j * (2 * A) + δ = (2 * j) * A + δ := by ring
  have middle : (2 * j + 1) * A + δ = j * (2 * A) + δ + A := by ring
  have finish : (j + 1) * (2 * A) + δ = (2 * j + 1 + 1) * A + δ := by ring
  constructor
  · rintro ⟨lo, hi⟩
    by_cases hmid : x < (2 * j + 1) * A + δ
    · left
      exact ⟨by nlinarith [start], hmid⟩
    · right
      exact ⟨by nlinarith [middle], by nlinarith [finish]⟩
  · rintro (⟨lo, hi⟩ | ⟨lo, hi⟩)
    · exact ⟨by nlinarith [start], by nlinarith [middle, finish]⟩
    · exact ⟨by nlinarith [start, middle], by nlinarith [finish]⟩

/-- Exact single-expiration rule under a phase-locked width doubling. -/
theorem double_wave_dead_iff_adjacent_dead (A δ j : ℕ) :
    waveIsDead (2 * A) δ j ↔
      waveIsDead A δ (2 * j) ∧ waveIsDead A δ (2 * j + 1) := by
  rw [waveIsDead, phase_locked_double_wave]
  constructor
  · intro h
    constructor
    · intro x hx
      exact h x (Finset.mem_union_left _ hx)
    · intro x hx
      exact h x (Finset.mem_union_right _ hx)
  · rintro ⟨hl, hr⟩ x hx
    rcases Finset.mem_union.mp hx with hxl | hxr
    · exact hl x hxl
    · exact hr x hxr

/-- A certified adjacent-pair-free prefix promotes to live doubled waves.
The conclusion retains the same physical horizon. -/
theorem pair_free_prefix_promotes_double_live {A δ J : ℕ}
    (hpair : ∀ i : ℕ, i < J →
      ¬ (waveIsDead A δ i ∧ waveIsDead A δ (i + 1))) :
    ∀ j : ℕ, 2 * j < J → ¬ waveIsDead (2 * A) δ j := by
  intro j hj hdead
  exact hpair (2 * j) hj ((double_wave_dead_iff_adjacent_dead A δ j).mp hdead)

/-- Every phase-locked `q*A` wave contains its first two `A` waves when
`q ≥ 2`. This is a physical-copy inclusion at the same phase. -/
theorem multiplier_dead_implies_first_pair_dead {A δ q j : ℕ}
    (hq : 2 ≤ q) (hdead : waveIsDead (q * A) δ j) :
    waveIsDead A δ (q * j) ∧ waveIsDead A δ (q * j + 1) := by
  have start : j * (q * A) + δ = (q * j) * A + δ := by ring
  have finish : (j + 1) * (q * A) + δ = (q * j + q) * A + δ := by ring
  have upper : q * j + 2 ≤ q * j + q := Nat.add_le_add_left hq _
  have upperA := Nat.mul_le_mul_right A upper
  constructor
  · intro x hx
    apply hdead x
    simp only [waveInterval, Finset.mem_Ico] at hx ⊢
    constructor
    · simpa only [start] using hx.1
    · rw [finish]
      have hfirst : q * j + 1 ≤ q * j + 2 := Nat.le_succ _
      have hle := Nat.mul_le_mul_right A (hfirst.trans upper)
      nlinarith
  · intro x hx
    apply hdead x
    simp only [waveInterval, Finset.mem_Ico] at hx ⊢
    constructor
    · rw [start]
      have hle : q * j ≤ q * j + 1 := Nat.le_succ _
      have hleA := Nat.mul_le_mul_right A hle
      nlinarith
    · rw [finish]
      have hleA := Nat.mul_le_mul_right A upper
      nlinarith

/-- The exact arbitrary-multiplier prefix continuation. Its right endpoint
is inherited from the old certified prefix; it has not moved outward. -/
theorem pair_free_prefix_promotes_multiplier_live {A δ q J : ℕ}
    (hq : 2 ≤ q)
    (hpair : ∀ i : ℕ, i < J →
      ¬ (waveIsDead A δ i ∧ waveIsDead A δ (i + 1))) :
    ∀ j : ℕ, q * j < J → ¬ waveIsDead (q * A) δ j := by
  intro j hj hdead
  exact hpair (q * j) hj (multiplier_dead_implies_first_pair_dead hq hdead)

/-- A previously certified physical horizon can seed the next primorial's
two-square base. The strict old prefix bound must itself reach that new
physical threshold. -/
theorem next_two_square_base_from_old_pair_prefix {A δ q J j : ℕ}
    (hq : 2 ≤ q) (hj : 1 ≤ j)
    (hreach : 2 * (q * A) * (q * A) ≤ J * A + δ)
    (hstart : j * (q * A) + δ < 2 * (q * A) * (q * A))
    (hpair : ∀ i : ℕ, 1 ≤ i → i < J →
      ¬ (waveIsDead A δ i ∧ waveIsDead A δ (i + 1))) :
    ¬ waveIsDead (q * A) δ j := by
  have hqj : q * j < J := by
    by_contra hnot
    have hle : J ≤ q * j := Nat.le_of_not_gt hnot
    have hmul := Nat.mul_le_mul_right A hle
    nlinarith [hstart, hreach, hmul]
  intro hdead
  exact hpair (q * j) (by nlinarith [hq, hj]) hqj
    (multiplier_dead_implies_first_pair_dead hq hdead)

/-- For an even next width `B = 2b` with `b ≥ 6`, its full-shell pair
handoff threshold dominates its two-square first-wave base. This is the
quantitative link between one successful handoff and the next prefix. -/
theorem paired_handoff_reaches_next_two_square_base {A δ J b : ℕ}
    (hb : 6 ≤ b)
    (hhandoff : (3 * b - 1) * (3 * b - 1) + A < J * A + δ) :
    2 * (2 * b) * (2 * b) ≤ J * A + δ := by
  have hthree : 1 ≤ 3 * b := by nlinarith
  have hsub : 3 * b - 1 + 1 = 3 * b := Nat.sub_add_cancel hthree
  have hprod := Nat.mul_le_mul_right b hb
  nlinarith

/-- The symbolic induction step the wave relay actually supplies: if an old
adjacent-pair certificate clears the next width's full-shell handoff
threshold, then the next width has no dead wave starting before `2B²`.
Its premise is the old *physical* prefix certificate. -/
theorem successful_handoff_seeds_next_two_square_base
    {A δ J q b j : ℕ} (hq : 2 ≤ q) (hb : 6 ≤ b)
    (hB : q * A = 2 * b) (hj : 1 ≤ j)
    (hhandoff : (3 * b - 1) * (3 * b - 1) + A < J * A + δ)
    (hstart : j * (q * A) + δ < 2 * (q * A) * (q * A))
    (hpair : ∀ i : ℕ, 1 ≤ i → i < J →
      ¬ (waveIsDead A δ i ∧ waveIsDead A δ (i + 1))) :
    ¬ waveIsDead (q * A) δ j := by
  have hreach : 2 * (q * A) * (q * A) ≤ J * A + δ := by
    rw [hB]
    exact paired_handoff_reaches_next_two_square_base hb hhandoff
  exact next_two_square_base_from_old_pair_prefix hq hj hreach hstart hpair

/-- The measured width-30 prefix has enough physical range to seed the
width-210 two-square base. This proves the arithmetic comparison only. -/
theorem width30_to_width210_two_square_reach :
    2 * (7 * 30) * (7 * 30) ≤ 4484 * 30 + 1 := by
  norm_num

/-- The measured width-210 prefix likewise reaches the width-2310
two-square base. Its primality inputs remain finite certificate obligations. -/
theorem width210_to_width2310_two_square_reach :
    2 * (11 * 210) * (11 * 210) ≤ 57141 * 210 + 1 := by
  norm_num

/-- A two-square old physical horizon cannot contain a full next-width wave
when the multiplier is at least three. A stronger liveness horizon or an
intermediate width is required for a direct full-wave handoff. -/
theorem next_width_exceeds_old_two_square_horizon {A q N : ℕ}
    (hq : 3 ≤ q) (hold : N * N < 2 * A * A) :
    2 * N < q * A := by
  by_contra h
  have width : q * A ≤ 2 * N := Nat.le_of_not_gt h
  have three : 3 * A ≤ q * A := Nat.mul_le_mul_right A hq
  have sq := Nat.mul_le_mul (three.trans width) (three.trans width)
  nlinarith

/-- Therefore no phase of a full promoted wave fits in an old-horizon shell. -/
theorem no_full_next_width_wave_in_old_two_square_horizon {A q N δ j : ℕ}
    (hq : 3 ≤ q) (hold : N * N < 2 * A * A)
    (hlo : N * N < j * (q * A) + δ)
    (hhi : (j + 1) * (q * A) + δ ≤ (N + 1) * (N + 1)) : False := by
  have next : 2 * N < q * A := next_width_exceeds_old_two_square_horizon hq hold
  have endEq : (j + 1) * (q * A) + δ = j * (q * A) + δ + q * A := by ring
  rw [endEq] at hhi
  nlinarith

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
