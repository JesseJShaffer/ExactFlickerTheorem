module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import FlickerWaveform.WaveSegmentDefinition
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

/-!
# Clean Room: First Full-Wave Obstruction `J₁` and First Adjacent Double Obstruction `J₂`

Strictly isolated research module (outside every `lakefile.toml` library root). Pure `ℕ`.
It reuses the canonical `#172` wave API (`waveInterval`, `waveIsDead`, `translatedCoset`,
`phaseSlotCovered`, `dead_forces_slot_phase`, `wave_to_wave_handoff_legendre`) verbatim and never
restates it.

Convention: anchor `A ≥ 2`, phase `δ` (normally `δ < A`), starting index `j₀`, full wave
`I_j = [j * A + δ, (j + 1) * A + δ) = waveInterval A δ j`.

* `J₁(A, δ, j₀) = min {j ≥ j₀ : waveIsDead A δ j}` (`firstWaveObstruction`).
* `J₂(A, δ, j₀) = min {j ≥ j₀ : waveIsDead A δ j ∧ waveIsDead A δ (j + 1)}` (`firstDoubleObstruction`).

Epistemic tags used in the docstrings:
* **Exact identity** — unconditional theorem for all parameters.
* **Conditional receiver** — unconditional implication from explicitly stated hypotheses.
* **Finite certificate** — kernel-checked statement about concrete numerals.
-/

namespace ExactFlickerTheorem.Research.CleanRoom.FirstWaveObstruction

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open ExactFlickerTheorem.Topologies.CoordinateGridTopology (waveGridFinset)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves (waveIndex0)
open ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition (waveSurvivorSegment mem_waveSurvivorSegment_iff)

/-! ## Section 1: Wave convention and kernel crosswalk -/

/-- **Exact identity:** wave upper endpoint. -/
theorem fwo_wave_upper (A δ j : ℕ) : (j + 1) * A + δ = j * A + δ + A := by ring

/-- **Exact identity:** membership in the full wave `I_j`. -/
theorem fwo_mem_wave_iff {A δ j x : ℕ} :
    x ∈ waveInterval A δ j ↔ j * A + δ ≤ x ∧ x < j * A + δ + A := by
  rw [waveInterval, Finset.mem_Ico, fwo_wave_upper]

/-- **Exact identity:** physical slot `j * A + δ + a` (`a < A`) lies in `I_j`. -/
theorem fwo_slot_mem {A δ j a : ℕ} (ha : a < A) : j * A + δ + a ∈ waveInterval A δ j :=
  fwo_mem_wave_iff.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ha _⟩

/-- **Exact identity:** every point of `I_j` is a physical slot `j * A + δ + a`, `a < A`. -/
theorem fwo_exists_slot {A δ j x : ℕ} (hx : x ∈ waveInterval A δ j) :
    ∃ a, a < A ∧ x = j * A + δ + a := by
  obtain ⟨hlo, hhi⟩ := fwo_mem_wave_iff.mp hx
  exact ⟨x - (j * A + δ), Nat.sub_lt_left_of_lt_add hlo hhi, (Nat.add_sub_of_le hlo).symm⟩

/-- **Exact identity:** a full wave has exactly `A` physical positions. -/
theorem fwo_card_wave (A δ j : ℕ) : (waveInterval A δ j).card = A := by
  rw [waveInterval, Nat.card_Ico, fwo_wave_upper, Nat.add_sub_cancel_left]

/-- **Exact identity:** shifting by one anchor moves `I_j` onto `I_{j+1}`. -/
theorem fwo_add_mem_succ {A δ j x : ℕ} (hx : x ∈ waveInterval A δ j) :
    x + A ∈ waveInterval A δ (j + 1) := by
  obtain ⟨h1, h2⟩ := fwo_mem_wave_iff.mp hx
  rw [fwo_mem_wave_iff, fwo_wave_upper]
  exact ⟨by linarith, by linarith⟩

/-- **Exact identity:** coprimality of a physical slot depends only on its phase offset. -/
theorem fwo_coprime_slot_iff (A j n : ℕ) : Nat.Coprime (j * A + n) A ↔ Nat.Coprime n A :=
  Nat.coprime_mul_right_add_left n A j

/-- **Exact identity (kernel crosswalk):** `δ = 0` waves are `waveGridFinset`, every point of
`I_j` has `waveIndex0 A (x - δ) = j`, and `I_j` has `A` positions. -/
theorem fwo_wave_convention_crosswalk {A δ j : ℕ} (hA : 0 < A) :
    waveInterval A 0 j = waveGridFinset A j ∧
      (∀ x ∈ waveInterval A δ j, waveIndex0 A (x - δ) = j) ∧
      (waveInterval A δ j).card = A :=
  ⟨waveInterval_zero_eq_waveGridFinset A j, fun _ hx => mem_waveInterval_waveIndex0 hA hx,
    fwo_card_wave A δ j⟩

/-- **Exact identity (coprime lanes):** the coprime lanes of `I_j` are exactly the translated
coset slots `j * A + δ + a`, `a ∈ translatedCoset A δ`. -/
theorem fwo_coprime_lanes_eq_translatedCoset (A δ j : ℕ) :
    (waveInterval A δ j).filter (fun x => Nat.Coprime x A) =
      (translatedCoset A δ).image (fun a => j * A + δ + a) := by
  ext x
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hx, hcop⟩
    obtain ⟨a, ha, rfl⟩ := fwo_exists_slot hx
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, ?_⟩, rfl⟩
    rw [add_assoc] at hcop
    exact (fwo_coprime_slot_iff A j (δ + a)).mp hcop
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨haA, hcop⟩ := Finset.mem_filter.mp ha
    refine ⟨fwo_slot_mem (Finset.mem_range.mp haA), ?_⟩
    rw [add_assoc]
    exact (fwo_coprime_slot_iff A j (δ + a)).mpr hcop

/-- **Exact identity (Wave Segment crosswalk):** for `δ = 0`, `A ≥ 2`, `j ≥ 1` the kernel
`waveSurvivorSegment A j` is exactly the coprime-lane filter of `I_j`. -/
theorem fwo_waveSurvivorSegment_eq_lanes {A j : ℕ} (hA : 2 ≤ A) (hj : 1 ≤ j) :
    waveSurvivorSegment A j = (waveInterval A 0 j).filter (fun x => Nat.Coprime x A) := by
  ext n
  rw [mem_waveSurvivorSegment_iff hA hj, Finset.mem_filter, waveInterval_zero_eq_waveGridFinset]

/-! ## Section 2: Proper composite strikes and first ownership -/

/-- Proper composite strike of physical address `x` by prime `q`: square onset `q * q ≤ x` and
`q ∣ x`. A raw self-hit `q = x` is never proper (`fwo_selfHit_not_proper`). -/
def properStrike (x q : ℕ) : Prop := Nat.Prime q ∧ q * q ≤ x ∧ q ∣ x

/-- Every physical position of `I_j` carries a proper composite strike. -/
def waveFullyStruck (A δ j : ℕ) : Prop := ∀ x ∈ waveInterval A δ j, ∃ q, properStrike x q

/-- **Exact identity:** a proper strike lies strictly below its target. -/
theorem fwo_properStrike_lt {x q : ℕ} (h : properStrike x q) : q < x := by
  obtain ⟨hq, hqq, _⟩ := h
  have h2 := hq.two_le
  nlinarith

/-- **Exact identity:** a properly struck address is composite. -/
theorem fwo_properStrike_not_prime {x q : ℕ} (h : properStrike x q) : ¬ Nat.Prime x := by
  intro hx
  have hlt := fwo_properStrike_lt h
  obtain ⟨hq, _, hqx⟩ := h
  rcases hx.eq_one_or_self_of_dvd q hqx with h1 | h1
  · exact hq.one_lt.ne' h1
  · exact hlt.ne h1

/-- **Exact identity:** a raw divisor self-hit `q = x` never counts as a proper strike. -/
theorem fwo_selfHit_not_proper (x : ℕ) : ¬ properStrike x x := fun h =>
  lt_irrefl x (fwo_properStrike_lt h)

/-- **Exact identity (LPF first owner):** a composite `x ≥ 2` is properly struck by `minFac x`. -/
theorem fwo_lpf_properStrike {x : ℕ} (hx : 2 ≤ x) (hnp : ¬ Nat.Prime x) :
    properStrike x (Nat.minFac x) := by
  refine ⟨Nat.minFac_prime (lt_of_lt_of_le one_lt_two hx).ne', ?_, Nat.minFac_dvd x⟩
  have h := Nat.minFac_sq_le_self (by linarith) hnp
  rwa [sq] at h

/-- **Exact identity:** the LPF owner is the least proper striker (unique first ownership). -/
theorem fwo_lpf_first_owner {x q : ℕ} (h : properStrike x q) : Nat.minFac x ≤ q := by
  obtain ⟨hq, _, hqx⟩ := h
  exact Nat.minFac_le_of_dvd hq.two_le hqx

/-- **Exact identity:** above `2`, a wave is dead iff every physical position is properly struck. -/
theorem fwo_dead_iff_fullyStruck {A δ j : ℕ} (h2 : 2 ≤ j * A + δ) :
    waveIsDead A δ j ↔ waveFullyStruck A δ j := by
  constructor
  · intro hd x hx
    exact ⟨_, fwo_lpf_properStrike (le_trans h2 (fwo_mem_wave_iff.mp hx).1) (hd x hx)⟩
  · intro hs x hx
    obtain ⟨q, hq⟩ := hs x hx
    exact fwo_properStrike_not_prime hq

/-- **Conditional receiver:** a dead wave is obtained from explicit proper strikes. -/
theorem fwo_dead_of_strikes {A δ j : ℕ}
    (h : ∀ x, j * A + δ ≤ x → x < j * A + δ + A → ∃ q, properStrike x q) : waveIsDead A δ j := by
  intro x hx
  obtain ⟨h1, h2⟩ := fwo_mem_wave_iff.mp hx
  obtain ⟨q, hq⟩ := h x h1 h2
  exact fwo_properStrike_not_prime hq

/-- **Conditional receiver:** an explicit prime inside `I_j` certifies liveness. -/
theorem fwo_live_witness {A δ j x : ℕ} (hlo : j * A + δ ≤ x) (hhi : x < j * A + δ + A)
    (hp : Nat.Prime x) : ¬ waveIsDead A δ j := fun hd =>
  hd x (fwo_mem_wave_iff.mpr ⟨hlo, hhi⟩) hp

/-! ## Section 3: Native phase-cell obstruction equivalence (both directions) -/

/-- **Exact identity (two-sided phase-cell law):** with the complete square-horizon prime bank
`q * q ≤ B` (`(j + 1) * A + δ ≤ B + 1`) and every prime divisor of `A` strictly below the wave,
`I_j` is dead iff every translated coset slot carries a native phase strike. The forward
direction is `#172.dead_forces_slot_phase`; the converse is new. -/
theorem fwo_dead_iff_phaseSlotCovered {A δ B j : ℕ} (h2 : 2 ≤ j * A + δ)
    (hB : (j + 1) * A + δ ≤ B + 1) (hnc : ∀ r, Nat.Prime r → r ∣ A → r < j * A + δ) :
    waveIsDead A δ j ↔ ∀ a ∈ translatedCoset A δ, phaseSlotCovered A δ B a j := by
  constructor
  · intro hd a ha
    exact dead_forces_slot_phase h2 hB ha hd
  · intro hcov x hx hxp
    obtain ⟨a, ha, rfl⟩ := fwo_exists_slot hx
    by_cases hcop : Nat.Coprime (δ + a) A
    · obtain ⟨q, hq, _, _, hqx, hqd⟩ :=
        hcov a (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hcop⟩)
      exact fwo_properStrike_not_prime ⟨hq, hqx, hqd⟩ hxp
    · rcases Nat.coprime_or_dvd_of_prime hxp A with hc | hd
      · refine hcop ((fwo_coprime_slot_iff A j (δ + a)).mp ?_)
        rw [← add_assoc]
        exact hc
      · exact absurd (hnc _ hxp hd) (not_lt.mpr (Nat.le_add_right _ a))

/-- **Exact identity:** specialization of the two-sided law when `A < j * A + δ`. -/
theorem fwo_dead_iff_phaseSlotCovered_of_lt {A δ B j : ℕ} (hA : 2 ≤ A) (hAj : A < j * A + δ)
    (hB : (j + 1) * A + δ ≤ B + 1) :
    waveIsDead A δ j ↔ ∀ a ∈ translatedCoset A δ, phaseSlotCovered A δ B a j :=
  fwo_dead_iff_phaseSlotCovered (by linarith) hB fun _ _ hr =>
    lt_of_le_of_lt (Nat.le_of_dvd (by linarith) hr) hAj

/-- **Exact identity:** a live wave exposes an uncovered translated coset slot. -/
theorem fwo_live_has_uncovered_slot {A δ B j : ℕ} (h2 : 2 ≤ j * A + δ)
    (hB : (j + 1) * A + δ ≤ B + 1) (hnc : ∀ r, Nat.Prime r → r ∣ A → r < j * A + δ)
    (hlive : ¬ waveIsDead A δ j) : ∃ a ∈ translatedCoset A δ, ¬ phaseSlotCovered A δ B a j := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  exact hlive ((fwo_dead_iff_phaseSlotCovered h2 hB hnc).mpr hcon)

/-! ## Section 4: Consecutive-prime gap containment -/

/-- Consecutive primes `p < q` with no prime strictly between them. -/
def ConsecutivePrimes (p q : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ ∀ m, p < m → m < q → ¬ Nat.Prime m

/-- **Exact identity:** `I_j ⊆ (p, q)` iff `p + 1 ≤ j * A + δ` and `(j + 1) * A + δ ≤ q`. -/
theorem fwo_wave_subset_Ioo_iff {A δ j p q : ℕ} (hA : 0 < A) :
    waveInterval A δ j ⊆ Finset.Ioo p q ↔ p + 1 ≤ j * A + δ ∧ (j + 1) * A + δ ≤ q := by
  constructor
  · intro h
    have hf := Finset.mem_Ioo.mp (h (fwo_slot_mem (δ := δ) (j := j) hA))
    have hl := Finset.mem_Ioo.mp (h (fwo_slot_mem (δ := δ) (j := j) (Nat.sub_lt hA one_pos)))
    have hA1 : A - 1 + 1 = A := Nat.sub_add_cancel hA
    rw [fwo_wave_upper]
    exact ⟨by linarith [hf.1], by linarith [hl.2]⟩
  · rintro ⟨hlo, hhi⟩ x hx
    obtain ⟨h1, h2⟩ := fwo_mem_wave_iff.mp hx
    rw [fwo_wave_upper] at hhi
    exact Finset.mem_Ioo.mpr ⟨by linarith, by linarith⟩

/-- **Conditional receiver:** a wave inside a consecutive-prime gap is dead. -/
theorem fwo_dead_of_subset_gap {A δ j p q : ℕ} (hpq : ConsecutivePrimes p q)
    (h : waveInterval A δ j ⊆ Finset.Ioo p q) : waveIsDead A δ j := by
  intro x hx
  obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp (h hx)
  exact hpq.2.2.2 x h1 h2

/-- **Exact identity (gap transfer):** for `j * A + δ ≥ 3`, `I_j` is dead iff it lies inside the
open gap of some pair of consecutive primes. -/
theorem fwo_dead_iff_exists_gap {A δ j : ℕ} (hA : 0 < A) (h3 : 3 ≤ j * A + δ) :
    waveIsDead A δ j ↔
      ∃ p q, ConsecutivePrimes p q ∧ p + 1 ≤ j * A + δ ∧ (j + 1) * A + δ ≤ q := by
  constructor
  · intro hd
    have hex := Nat.exists_infinite_primes ((j + 1) * A + δ)
    set p := Nat.findGreatest Nat.Prime (j * A + δ - 1) with hp_def
    have hpP : Nat.Prime p := Nat.findGreatest_spec (Nat.le_sub_of_add_le (by linarith)) Nat.prime_two
    have hp_le : p ≤ j * A + δ - 1 := Nat.findGreatest_le _
    have hsub : j * A + δ - 1 + 1 = j * A + δ := Nat.sub_add_cancel (by linarith)
    have hq_spec := Nat.find_spec hex
    have hpq_lt : p < Nat.find hex := by
      have h1 := hq_spec.1
      have e := fwo_wave_upper A δ j
      linarith
    refine ⟨p, Nat.find hex, ⟨hpP, hq_spec.2, hpq_lt, fun m hpm hmq hmP => ?_⟩, by linarith,
      hq_spec.1⟩
    rcases Nat.lt_or_ge m (j * A + δ) with hm1 | hm1
    · exact Nat.findGreatest_is_greatest hpm (Nat.le_sub_of_add_le (by linarith)) hmP
    · rcases Nat.lt_or_ge m ((j + 1) * A + δ) with hm2 | hm2
      · rw [fwo_wave_upper] at hm2
        exact hd m (fwo_mem_wave_iff.mpr ⟨hm1, hm2⟩) hmP
      · exact absurd (Nat.find_min' hex ⟨hm2, hmP⟩) (not_le.mpr hmq)
  · rintro ⟨p, q, hpq, hlo, hhi⟩
    exact fwo_dead_of_subset_gap hpq ((fwo_wave_subset_Ioo_iff hA).mpr ⟨hlo, hhi⟩)

/-! ## Section 5: First single full-wave obstruction `J₁` -/

instance fwo_waveIsDead_decidable (A δ j : ℕ) : Decidable (waveIsDead A δ j) :=
  inferInstanceAs (Decidable (∀ x ∈ waveInterval A δ j, ¬ Nat.Prime x))

/-- **Exact identity (factorial corridor run):** if `A ∣ F`, `F > 0`, and every
`k ∈ [A + δ, (m + 1) * A + δ)` divides `F`, then the `m` consecutive waves starting at
`F / A + 1` are dead. -/
theorem fwo_corridor_run_dead {A δ F m : ℕ} (hA : 2 ≤ A) (hF : 0 < F) (hAF : A ∣ F)
    (hk : ∀ k, A + δ ≤ k → k < (m + 1) * A + δ → k ∣ F) :
    ∀ i, i < m → waveIsDead A δ (F / A + 1 + i) := by
  intro i hi x hx hxp
  obtain ⟨hlo, hhi⟩ := fwo_mem_wave_iff.mp hx
  have hFA : F / A * A = F := Nat.div_mul_cancel hAF
  have hs : (F / A + 1 + i) * A = F + A + i * A := by rw [add_mul, add_mul, hFA, one_mul]
  rw [hs] at hlo hhi
  have hm : (i + 2) * A ≤ (m + 1) * A := Nat.mul_le_mul_right A (by linarith)
  have e2 : (i + 2) * A = i * A + 2 * A := by ring
  have hiA := Nat.zero_le (i * A)
  have hFx : F ≤ x := by linarith
  have hk1 : A + δ ≤ x - F := Nat.le_sub_of_add_le (by linarith)
  have hk2 : x - F < (m + 1) * A + δ :=
    Nat.sub_lt_left_of_lt_add hFx (show x < F + ((m + 1) * A + δ) by linarith)
  have hxF := Nat.add_sub_of_le hFx
  have hdvd : x - F ∣ x := by
    have h := (Nat.dvd_add_right (hk _ hk1 hk2)).mpr (dvd_refl (x - F))
    rwa [hxF] at h
  rcases hxp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
  · linarith
  · rw [h1] at hxF
    linarith

/-- Explicit factorial corridor index `(j₀ + 1) * ((m + 1) * A + δ - 1)! / A + 1`. -/
def corridorIndex (A δ j₀ m : ℕ) : ℕ :=
  (j₀ + 1) * Nat.factorial ((m + 1) * A + δ - 1) / A + 1

/-- **Exact identity (constructive corridor):** for every anchor `A ≥ 2`, phase `δ`, start `j₀`
and run length `m ≥ 1`, the waves `corridorIndex A δ j₀ m + i` (`i < m`) are all dead and
`j₀ < corridorIndex A δ j₀ m`. -/
theorem fwo_corridor_run_from {A δ j₀ m : ℕ} (hA : 2 ≤ A) (hm : 1 ≤ m) :
    j₀ < corridorIndex A δ j₀ m ∧ ∀ i, i < m → waveIsDead A δ (corridorIndex A δ j₀ m + i) := by
  have hGpos : 0 < Nat.factorial ((m + 1) * A + δ - 1) := Nat.factorial_pos _
  have h2A : 2 * A ≤ (m + 1) * A := Nat.mul_le_mul_right A (by linarith)
  have hAle : A ≤ (m + 1) * A + δ - 1 := Nat.le_sub_of_add_le (by linarith)
  have hAG : A ∣ Nat.factorial ((m + 1) * A + δ - 1) := Nat.dvd_factorial (by linarith) hAle
  have hAF : A ∣ (j₀ + 1) * Nat.factorial ((m + 1) * A + δ - 1) := Dvd.dvd.mul_left hAG _
  have hFpos : 0 < (j₀ + 1) * Nat.factorial ((m + 1) * A + δ - 1) :=
    Nat.mul_pos (Nat.succ_pos _) hGpos
  have hkF : ∀ k, A + δ ≤ k → k < (m + 1) * A + δ →
      k ∣ (j₀ + 1) * Nat.factorial ((m + 1) * A + δ - 1) := fun k hk1 hk2 =>
    Dvd.dvd.mul_left (Nat.dvd_factorial (by linarith) (Nat.le_sub_of_add_le (by linarith))) _
  refine ⟨?_, fwo_corridor_run_dead hA hFpos hAF hkF⟩
  have hAG' : A ≤ Nat.factorial ((m + 1) * A + δ - 1) := Nat.le_of_dvd hGpos hAG
  have hmul : j₀ * A ≤ (j₀ + 1) * Nat.factorial ((m + 1) * A + δ - 1) :=
    Nat.mul_le_mul (Nat.le_succ j₀) hAG'
  have hdiv : j₀ ≤ (j₀ + 1) * Nat.factorial ((m + 1) * A + δ - 1) / A :=
    (Nat.le_div_iff_mul_le (by linarith)).mpr hmul
  show j₀ < (j₀ + 1) * Nat.factorial ((m + 1) * A + δ - 1) / A + 1
  linarith

/-- First full-wave obstruction predicate `J = J₁(A, δ, j₀)`. -/
def IsFirstFullWaveObstruction (A δ j₀ J : ℕ) : Prop :=
  IsLeast {j | j₀ ≤ j ∧ waveIsDead A δ j} J

/-- **Exact identity (existence):** a dead full wave exists beyond every start `j₀`. -/
theorem fwo_exists_dead_from {A : ℕ} (hA : 2 ≤ A) (δ j₀ : ℕ) :
    ∃ j, j₀ ≤ j ∧ waveIsDead A δ j := by
  obtain ⟨h1, h2⟩ := fwo_corridor_run_from (δ := δ) (j₀ := j₀) hA (le_refl 1)
  have h := h2 0 Nat.one_pos
  rw [Nat.add_zero] at h
  exact ⟨corridorIndex A δ j₀ 1, h1.le, h⟩

/-- `J₁(A, δ, j₀)`, computed constructively by `Nat.find` from the corridor witness. -/
def firstWaveObstruction (A δ j₀ : ℕ) (hA : 2 ≤ A) : ℕ :=
  Nat.find (fwo_exists_dead_from hA δ j₀)

/-- **Exact identity (existence and leastness of `J₁`).** -/
theorem fwo_firstWave_spec (A δ j₀ : ℕ) (hA : 2 ≤ A) :
    IsFirstFullWaveObstruction A δ j₀ (firstWaveObstruction A δ j₀ hA) :=
  ⟨Nat.find_spec (fwo_exists_dead_from hA δ j₀), fun _ hj => Nat.find_min' _ hj⟩

/-- **Exact identity (certification interface for `J₁`):** `J` is the first obstruction iff it is
dead, `J ≥ j₀`, and every earlier wave `j ∈ [j₀, J)` is live. -/
theorem fwo_isFirstWave_iff {A δ j₀ J : ℕ} :
    IsFirstFullWaveObstruction A δ j₀ J ↔
      j₀ ≤ J ∧ waveIsDead A δ J ∧ ∀ j, j₀ ≤ j → j < J → ¬ waveIsDead A δ j := by
  constructor
  · rintro ⟨⟨h1, h2⟩, hmin⟩
    refine ⟨h1, h2, fun j hj hjJ hd => ?_⟩
    have hmem : j ∈ {j | j₀ ≤ j ∧ waveIsDead A δ j} := ⟨hj, hd⟩
    exact absurd (hmin hmem) (not_le.mpr hjJ)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun j ⟨hj, hd⟩ => not_lt.mp fun hlt => h3 j hj hlt hd⟩

/-- **Exact identity:** `J₁` is uniquely characterized by its certificate. -/
theorem fwo_firstWave_eq_iff {A δ j₀ J : ℕ} (hA : 2 ≤ A) :
    firstWaveObstruction A δ j₀ hA = J ↔ IsFirstFullWaveObstruction A δ j₀ J :=
  ⟨fun h => h ▸ fwo_firstWave_spec A δ j₀ hA, fun h => (fwo_firstWave_spec A δ j₀ hA).unique h⟩

/-- **Exact identity (constructive upper bound for `J₁`):**
`J₁(A, δ, j₀) ≤ (j₀ + 1) * (2 * A + δ - 1)! / A + 1`. -/
theorem fwo_firstWave_le_corridor (A δ j₀ : ℕ) (hA : 2 ≤ A) :
    firstWaveObstruction A δ j₀ hA ≤ corridorIndex A δ j₀ 1 := by
  obtain ⟨h1, h2⟩ := fwo_corridor_run_from (δ := δ) (j₀ := j₀) hA (le_refl 1)
  have h := h2 0 Nat.one_pos
  rw [Nat.add_zero] at h
  exact Nat.find_min' _ ⟨h1.le, h⟩

/-! ## Section 6: First adjacent double obstruction `J₂` and the width-`2A` reduction -/

/-- Two physically adjacent dead waves `[j * A + δ, (j + 2) * A + δ)` (same anchor and phase). -/
def adjacentDoubleDead (A δ j : ℕ) : Prop := waveIsDead A δ j ∧ waveIsDead A δ (j + 1)

instance fwo_adjacentDoubleDead_decidable (A δ j : ℕ) : Decidable (adjacentDoubleDead A δ j) :=
  inferInstanceAs (Decidable (waveIsDead A δ j ∧ waveIsDead A δ (j + 1)))

/-- First adjacent double obstruction predicate `J = J₂(A, δ, j₀)`. -/
def IsFirstAdjacentDoubleObstruction (A δ j₀ J : ℕ) : Prop :=
  IsLeast {j | j₀ ≤ j ∧ adjacentDoubleDead A δ j} J

/-- **Exact identity:** two dead waves separated by a live wave never form a double obstruction. -/
theorem fwo_separated_dead_not_double {A δ j : ℕ} (hlive : ¬ waveIsDead A δ (j + 1)) :
    ¬ adjacentDoubleDead A δ j ∧ ¬ adjacentDoubleDead A δ (j + 1) :=
  ⟨fun h => hlive h.2, fun h => hlive h.1⟩

/-- **Exact identity (existence):** an adjacent dead pair exists beyond every start `j₀`. -/
theorem fwo_exists_double_from {A : ℕ} (hA : 2 ≤ A) (δ j₀ : ℕ) :
    ∃ j, j₀ ≤ j ∧ adjacentDoubleDead A δ j := by
  obtain ⟨h1, h2⟩ := fwo_corridor_run_from (δ := δ) (j₀ := j₀) hA (by norm_num : 1 ≤ 2)
  have h0 := h2 0 (by norm_num)
  rw [Nat.add_zero] at h0
  exact ⟨corridorIndex A δ j₀ 2, h1.le, h0, h2 1 (by norm_num)⟩

/-- `J₂(A, δ, j₀)`, computed constructively by `Nat.find` from the corridor witness. -/
def firstDoubleObstruction (A δ j₀ : ℕ) (hA : 2 ≤ A) : ℕ :=
  Nat.find (fwo_exists_double_from hA δ j₀)

/-- **Exact identity (existence and leastness of `J₂`).** -/
theorem fwo_firstDouble_spec (A δ j₀ : ℕ) (hA : 2 ≤ A) :
    IsFirstAdjacentDoubleObstruction A δ j₀ (firstDoubleObstruction A δ j₀ hA) :=
  ⟨Nat.find_spec (fwo_exists_double_from hA δ j₀), fun _ hj => Nat.find_min' _ hj⟩

/-- **Exact identity (certification interface for `J₂`):** no earlier adjacent pair in
`[j₀, J)` is fully obstructed. -/
theorem fwo_isFirstDouble_iff {A δ j₀ J : ℕ} :
    IsFirstAdjacentDoubleObstruction A δ j₀ J ↔
      j₀ ≤ J ∧ adjacentDoubleDead A δ J ∧ ∀ j, j₀ ≤ j → j < J → ¬ adjacentDoubleDead A δ j := by
  constructor
  · rintro ⟨⟨h1, h2⟩, hmin⟩
    refine ⟨h1, h2, fun j hj hjJ hd => ?_⟩
    have hmem : j ∈ {j | j₀ ≤ j ∧ adjacentDoubleDead A δ j} := ⟨hj, hd⟩
    exact absurd (hmin hmem) (not_le.mpr hjJ)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun j ⟨hj, hd⟩ => not_lt.mp fun hlt => h3 j hj hlt hd⟩

/-- **Exact identity:** `J₂` is uniquely characterized by its certificate. -/
theorem fwo_firstDouble_eq_iff {A δ j₀ J : ℕ} (hA : 2 ≤ A) :
    firstDoubleObstruction A δ j₀ hA = J ↔ IsFirstAdjacentDoubleObstruction A δ j₀ J :=
  ⟨fun h => h ▸ fwo_firstDouble_spec A δ j₀ hA, fun h => (fwo_firstDouble_spec A δ j₀ hA).unique h⟩

/-- **Exact identity (constructive upper bound for `J₂`, not `2 * J₁`):**
`J₂(A, δ, j₀) ≤ (j₀ + 1) * (3 * A + δ - 1)! / A + 1`. -/
theorem fwo_firstDouble_le_corridor (A δ j₀ : ℕ) (hA : 2 ≤ A) :
    firstDoubleObstruction A δ j₀ hA ≤ corridorIndex A δ j₀ 2 := by
  obtain ⟨h1, h2⟩ := fwo_corridor_run_from (δ := δ) (j₀ := j₀) hA (by norm_num : 1 ≤ 2)
  have h0 := h2 0 (by norm_num)
  rw [Nat.add_zero] at h0
  exact Nat.find_min' _ ⟨h1.le, h0, h2 1 (by norm_num)⟩

/-- **Exact identity:** `J₁ ≤ J₂`. -/
theorem fwo_firstWave_le_firstDouble {A δ j₀ J₁ J₂ : ℕ} (h1 : IsFirstFullWaveObstruction A δ j₀ J₁)
    (h2 : IsFirstAdjacentDoubleObstruction A δ j₀ J₂) : J₁ ≤ J₂ :=
  h1.2 (show J₂ ∈ {j | j₀ ≤ j ∧ waveIsDead A δ j} from ⟨h2.1.1, h2.1.2.1⟩)

/-- **Exact identity:** the wave containing `x ≥ δ` is `I_{(x - δ) / A}`. -/
theorem fwo_mem_wave_div {A δ x : ℕ} (hA : 0 < A) (hδ : δ ≤ x) :
    x ∈ waveInterval A δ ((x - δ) / A) := by
  rw [fwo_mem_wave_iff]
  have h1 : (x - δ) / A * A ≤ x - δ := Nat.div_mul_le_self _ _
  have h2 : x - δ < ((x - δ) / A + 1) * A := (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
  have h3 := Nat.sub_add_cancel hδ
  have e : ((x - δ) / A + 1) * A = (x - δ) / A * A + A := by ring
  exact ⟨by linarith, by linarith⟩

/-- **Exact identity (nested width transfer, arbitrary phase):** a width-`q * A` wave with phase
`δ + r * A` is dead iff the `q` consecutive width-`A` waves `q * k + r + i` (`i < q`) are dead.
This generalizes the `δ = 0` nested-width partition to every phase. -/
theorem fwo_dead_mul_iff {q A δ r k : ℕ} (hA : 0 < A) :
    waveIsDead (q * A) (δ + r * A) k ↔ ∀ i, i < q → waveIsDead A δ (q * k + r + i) := by
  have eL : k * (q * A) + (δ + r * A) = (q * k + r) * A + δ := by ring
  have eR : (k + 1) * (q * A) + (δ + r * A) = (q * k + r + q) * A + δ := by ring
  constructor
  · intro hd i hi x hx
    apply hd x
    obtain ⟨h1, h2⟩ := fwo_mem_wave_iff.mp hx
    have m1 : (q * k + r) * A ≤ (q * k + r + i) * A := Nat.mul_le_mul_right A (Nat.le_add_right _ _)
    have m2 : (q * k + r + i + 1) * A ≤ (q * k + r + q) * A := Nat.mul_le_mul_right A (by linarith)
    have e1 : (q * k + r + i + 1) * A = (q * k + r + i) * A + A := by ring
    rw [waveInterval, Finset.mem_Ico, eL, eR]
    exact ⟨by linarith, by linarith⟩
  · intro h x hx hxp
    rw [waveInterval, Finset.mem_Ico, eL, eR] at hx
    obtain ⟨h1, h2⟩ := hx
    have hδx : δ ≤ x := le_trans (Nat.le_add_left _ _) h1
    have hmem := fwo_mem_wave_div hA hδx
    have hsub := Nat.sub_add_cancel hδx
    have ht1 : q * k + r ≤ (x - δ) / A := (Nat.le_div_iff_mul_le hA).mpr (by linarith)
    have ht2 : (x - δ) / A < q * k + r + q := (Nat.div_lt_iff_lt_mul hA).mpr (by linarith)
    have hi : (x - δ) / A - (q * k + r) < q := Nat.sub_lt_left_of_lt_add ht1 ht2
    have heq : q * k + r + ((x - δ) / A - (q * k + r)) = (x - δ) / A := Nat.add_sub_of_le ht1
    have hd := h _ hi
    rw [heq] at hd
    exact hd x hmem hxp

/-- **Exact identity (even branch):** `J₂`-pairs at even index `2k` are width-`2A`, phase-`δ` waves. -/
theorem fwo_double_even_iff {A δ k : ℕ} (hA : 0 < A) :
    adjacentDoubleDead A δ (2 * k) ↔ waveIsDead (2 * A) δ k := by
  have h := fwo_dead_mul_iff (q := 2) (δ := δ) (r := 0) (k := k) hA
  simp only [zero_mul, add_zero] at h
  rw [h]
  constructor
  · rintro ⟨h0, h1⟩ i hi
    interval_cases i
    · simpa using h0
    · simpa using h1
  · intro hall
    exact ⟨by simpa using hall 0 (by norm_num), by simpa using hall 1 (by norm_num)⟩

/-- **Exact identity (odd branch):** pairs at odd index `2k + 1` are width-`2A`, phase-`A + δ`
waves. -/
theorem fwo_double_odd_iff {A δ k : ℕ} (hA : 0 < A) :
    adjacentDoubleDead A δ (2 * k + 1) ↔ waveIsDead (2 * A) (A + δ) k := by
  have h := fwo_dead_mul_iff (q := 2) (δ := δ) (r := 1) (k := k) hA
  rw [one_mul, add_comm δ A] at h
  rw [h]
  constructor
  · rintro ⟨h0, h1⟩ i hi
    interval_cases i
    · simpa using h0
    · simpa using h1
  · intro hall
    exact ⟨by simpa using hall 0 (by norm_num), by simpa using hall 1 (by norm_num)⟩

/-- **Exact identity:** even-branch start `k₀ = (j₀ + 1) / 2`. -/
theorem fwo_even_start_iff {j₀ k : ℕ} : j₀ ≤ 2 * k ↔ (j₀ + 1) / 2 ≤ k := by
  have h : (j₀ + 1) / 2 < k + 1 ↔ j₀ + 1 < (k + 1) * 2 := Nat.div_lt_iff_lt_mul (by norm_num)
  constructor
  · intro hj
    exact Nat.lt_succ_iff.mp (h.mpr (by linarith))
  · intro hk
    have := h.mp (Nat.lt_succ_iff.mpr hk)
    linarith

/-- **Exact identity:** odd-branch start `k₀ = j₀ / 2`. -/
theorem fwo_odd_start_iff {j₀ k : ℕ} : j₀ ≤ 2 * k + 1 ↔ j₀ / 2 ≤ k := by
  have h : j₀ / 2 < k + 1 ↔ j₀ < (k + 1) * 2 := Nat.div_lt_iff_lt_mul (by norm_num)
  constructor
  · intro hj
    exact Nat.lt_succ_iff.mp (h.mpr (by linarith))
  · intro hk
    have := h.mp (Nat.lt_succ_iff.mpr hk)
    linarith

/-- **Exact identity (two-phase width-`2A` reduction of `J₂`):**
`J₂(A, δ, j₀) = min (2 * J₁(2A, δ, (j₀ + 1) / 2)) (2 * J₁(2A, A + δ, j₀ / 2) + 1)`. -/
theorem fwo_firstDouble_of_branches {A δ j₀ Ke Ko : ℕ} (hA : 0 < A)
    (he : IsFirstFullWaveObstruction (2 * A) δ ((j₀ + 1) / 2) Ke)
    (ho : IsFirstFullWaveObstruction (2 * A) (A + δ) (j₀ / 2) Ko) :
    IsFirstAdjacentDoubleObstruction A δ j₀ (min (2 * Ke) (2 * Ko + 1)) := by
  obtain ⟨⟨he1, he2⟩, he3⟩ := he
  obtain ⟨⟨ho1, ho2⟩, ho3⟩ := ho
  have memE : 2 * Ke ∈ {j | j₀ ≤ j ∧ adjacentDoubleDead A δ j} :=
    ⟨fwo_even_start_iff.mpr he1, (fwo_double_even_iff hA).mpr he2⟩
  have memO : 2 * Ko + 1 ∈ {j | j₀ ≤ j ∧ adjacentDoubleDead A δ j} :=
    ⟨fwo_odd_start_iff.mpr ho1, (fwo_double_odd_iff hA).mpr ho2⟩
  refine ⟨?_, ?_⟩
  · rcases min_choice (2 * Ke) (2 * Ko + 1) with h | h
    · rw [h]; exact memE
    · rw [h]; exact memO
  · rintro j ⟨hj, hd⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · have hk : k ∈ {j | (j₀ + 1) / 2 ≤ j ∧ waveIsDead (2 * A) δ j} :=
        ⟨fwo_even_start_iff.mp hj, (fwo_double_even_iff hA).mp hd⟩
      have := he3 hk
      exact le_trans (min_le_left _ _) (by linarith)
    · have hk : k ∈ {j | j₀ / 2 ≤ j ∧ waveIsDead (2 * A) (A + δ) j} :=
        ⟨fwo_odd_start_iff.mp hj, (fwo_double_odd_iff hA).mp hd⟩
      have := ho3 hk
      exact le_trans (min_le_right _ _) (by linarith)

/-- **Exact identity:** the computed `J₂` equals the minimum over the two mapped branches. -/
theorem fwo_firstDouble_eq_min (A δ j₀ : ℕ) (hA : 2 ≤ A) :
    firstDoubleObstruction A δ j₀ hA =
      min (2 * firstWaveObstruction (2 * A) δ ((j₀ + 1) / 2) (by linarith))
        (2 * firstWaveObstruction (2 * A) (A + δ) (j₀ / 2) (by linarith) + 1) :=
  (fwo_firstDouble_eq_iff hA).mpr (fwo_firstDouble_of_branches (by linarith)
    (fwo_firstWave_spec _ _ _ _) (fwo_firstWave_spec _ _ _ _))

/-! ## Section 7: Explicit lower thresholds (square onset and joint phase) -/

/-- Square-onset horizon: `p` is prime and every prime below `p` divides `A`. For a primorial
`A = P_n#`, `p = P_{n+1}`. -/
def SquareOnsetHorizon (A p : ℕ) : Prop := Nat.Prime p ∧ ∀ r, Nat.Prime r → r < p → r ∣ A

/-- **Exact identity:** a prime factor of an address coprime to `A` is at least the horizon. -/
theorem fwo_prime_factor_ge_horizon {A p x m : ℕ} (hp : SquareOnsetHorizon A p)
    (hcop : Nat.Coprime x A) (hm : Nat.Prime m) (hmx : m ∣ x) : p ≤ m := by
  by_contra hlt
  exact hm.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hmx hcop)
    (hp.2 m hm (not_le.mp hlt)))

/-- **Exact identity:** every wave above `2` contains a unit slot `x ≡ 1 (mod A)`. -/
theorem fwo_exists_unit_slot {A δ j : ℕ} (hA : 2 ≤ A) (hδ : δ < A) (h2 : 2 ≤ j * A + δ) :
    ∃ x, x ∈ waveInterval A δ j ∧ 2 ≤ x ∧ Nat.Coprime x A := by
  rcases Nat.lt_or_ge δ 2 with hδ2 | hδ2
  · refine ⟨j * A + 1, fwo_mem_wave_iff.mpr ⟨by linarith, by linarith⟩, by linarith, ?_⟩
    exact (fwo_coprime_slot_iff A j 1).mpr (Nat.coprime_one_left A)
  · have e : (j + 1) * A = j * A + A := by ring
    refine ⟨(j + 1) * A + 1, fwo_mem_wave_iff.mpr ⟨by linarith, by linarith⟩, by linarith, ?_⟩
    exact (fwo_coprime_slot_iff A (j + 1) 1).mpr (Nat.coprime_one_left A)

/-- **Conditional receiver (square-onset lower threshold):** every wave above `2` ending by the
square of the horizon prime is live. -/
theorem fwo_live_below_square_onset {A δ j p : ℕ} (hA : 2 ≤ A) (hδ : δ < A)
    (hp : SquareOnsetHorizon A p) (h2 : 2 ≤ j * A + δ) (hhi : (j + 1) * A + δ ≤ p * p) :
    ¬ waveIsDead A δ j := by
  intro hd
  obtain ⟨x, hx, hx2, hcop⟩ := fwo_exists_unit_slot hA hδ h2
  obtain ⟨hmP, hmsq, hmx⟩ := fwo_lpf_properStrike hx2 (hd x hx)
  have hmp := fwo_prime_factor_ge_horizon hp hcop hmP hmx
  have hpp := Nat.mul_le_mul hmp hmp
  have hxlt := (fwo_mem_wave_iff.mp hx).2
  rw [fwo_wave_upper] at hhi
  linarith

/-- **Conditional receiver (lower bound on `J₁`):** `p * p < (J₁ + 1) * A + δ`. -/
theorem fwo_firstWave_square_onset_lower {A δ j₀ J p : ℕ} (hA : 2 ≤ A) (hδ : δ < A)
    (hp : SquareOnsetHorizon A p) (h2 : 2 ≤ j₀ * A + δ) (hJ : IsFirstFullWaveObstruction A δ j₀ J) :
    p * p < (J + 1) * A + δ := by
  by_contra hle
  have hJ2 : 2 ≤ J * A + δ := le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_right A hJ.1.1) δ)
  exact fwo_live_below_square_onset hA hδ hp hJ2 (not_lt.mp hle) hJ.1.2

/-- **Conditional receiver (joint-phase lower threshold for a double obstruction):** the unit slots
`x ∈ I_j` and `x + A ∈ I_{j+1}` have distinct least prime factors, both at least the horizon `p`.
If `p'` is a prime such that every prime below `p'` divides `A` or equals `p`, then
`p * p < (j + 1) * A + δ` and `p' * p' < (j + 2) * A + δ`. -/
theorem fwo_double_joint_square_onset {A δ j p p' : ℕ} (hA : 2 ≤ A) (hδ : δ < A)
    (hp : SquareOnsetHorizon A p) (hgap : ∀ r, Nat.Prime r → r < p' → r ∣ A ∨ r = p)
    (h2 : 2 ≤ j * A + δ) (hdd : adjacentDoubleDead A δ j) :
    p * p < (j + 1) * A + δ ∧ p' * p' < (j + 2) * A + δ := by
  obtain ⟨x, hx, hx2, hcop⟩ := fwo_exists_unit_slot hA hδ h2
  have hxA := fwo_add_mem_succ hx
  have hcop' : Nat.Coprime (x + A) A := by
    rw [show x + A = 1 * A + x by ring]
    exact (fwo_coprime_slot_iff A 1 x).mpr hcop
  obtain ⟨h1P, h1sq, h1x⟩ := fwo_lpf_properStrike hx2 (hdd.1 x hx)
  obtain ⟨h2P, h2sq, h2x⟩ := fwo_lpf_properStrike (by linarith) (hdd.2 (x + A) hxA)
  have hm1 := fwo_prime_factor_ge_horizon hp hcop h1P h1x
  have hxlt := (fwo_mem_wave_iff.mp hx).2
  have hxAlt := (fwo_mem_wave_iff.mp hxA).2
  have e1 : (j + 1) * A = j * A + A := by ring
  have e2 : (j + 2) * A = j * A + A + A := by ring
  have hnoA : ∀ m, Nat.Prime m → m ∣ x → ¬ m ∣ A := fun m hm hmx hmA =>
    hm.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hmx hcop) hmA)
  have hnoA' : ∀ m, Nat.Prime m → m ∣ x + A → ¬ m ∣ A := fun m hm hmx hmA =>
    hm.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hmx hcop') hmA)
  refine ⟨by nlinarith [Nat.mul_le_mul hm1 hm1], ?_⟩
  have hne : Nat.minFac x ≠ Nat.minFac (x + A) := fun heq => by
    have hd2 : Nat.minFac x ∣ x + A := heq ▸ h2x
    exact hnoA _ h1P h1x ((Nat.dvd_add_right h1x).mp hd2)
  have hbig : p' ≤ Nat.minFac x ∨ p' ≤ Nat.minFac (x + A) := by
    by_contra hcon
    simp only [not_or, not_le] at hcon
    rcases hgap _ h1P hcon.1 with hd1 | he1
    · exact hnoA _ h1P h1x hd1
    rcases hgap _ h2P hcon.2 with hd2 | he2
    · exact hnoA' _ h2P h2x hd2
    exact hne (he1.trans he2.symm)
  rcases hbig with h | h
  · nlinarith [Nat.mul_le_mul h h]
  · nlinarith [Nat.mul_le_mul h h]

/-- **Conditional receiver (joint lower bound on `J₂`).** -/
theorem fwo_firstDouble_joint_lower {A δ j₀ J p p' : ℕ} (hA : 2 ≤ A) (hδ : δ < A)
    (hp : SquareOnsetHorizon A p) (hgap : ∀ r, Nat.Prime r → r < p' → r ∣ A ∨ r = p)
    (h2 : 2 ≤ j₀ * A + δ) (hJ : IsFirstAdjacentDoubleObstruction A δ j₀ J) :
    p * p < (J + 1) * A + δ ∧ p' * p' < (J + 2) * A + δ :=
  fwo_double_joint_square_onset hA hδ hp hgap
    (le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_right A hJ.1.1) δ)) hJ.1.2

/-! ## Section 8: Behaviour under primorial promotion `A → q * A` -/

/-- **Exact identity (promotion-stable lower component):** a square-onset horizon for `A` remains
a horizon for every multiple `q * A`. -/
theorem fwo_horizon_mul (q : ℕ) {A p : ℕ} (hp : SquareOnsetHorizon A p) :
    SquareOnsetHorizon (q * A) p :=
  ⟨hp.1, fun r hr hrp => Dvd.dvd.mul_left (hp.2 r hr hrp) q⟩

/-- **Exact identity (primorial promotion `A → p * A`):** the horizon advances to the next prime. -/
theorem fwo_horizon_promote {A p p' : ℕ} (hp : SquareOnsetHorizon A p) (hp' : Nat.Prime p')
    (hnext : ∀ r, Nat.Prime r → p < r → r < p' → False) : SquareOnsetHorizon (p * A) p' := by
  refine ⟨hp', fun r hr hrp' => ?_⟩
  rcases lt_trichotomy r p with h | h | h
  · exact Dvd.dvd.mul_left (hp.2 r hr h) p
  · rw [h]
    exact dvd_mul_right p A
  · exact (hnext r hr h hrp').elim

/-- **Exact identity (exact promotion transfer):** the first obstruction of the promoted anchor
`q * A` (phase `δ + r * A`, start `k₀`) yields `q` consecutive dead width-`A` waves, and every
earlier promoted wave contains a live width-`A` sub-wave. No relation between first obstructions
at `A` and at `q * A` beyond this split is asserted (`R79-GUARD-PROMO-CYCLE`). -/
theorem fwo_promoted_transfer {q A δ r k₀ K : ℕ} (hA : 0 < A)
    (hK : IsFirstFullWaveObstruction (q * A) (δ + r * A) k₀ K) :
    (∀ i, i < q → waveIsDead A δ (q * K + r + i)) ∧
      ∀ k, k₀ ≤ k → k < K → ∃ i, i < q ∧ ¬ waveIsDead A δ (q * k + r + i) := by
  obtain ⟨_, h2, h3⟩ := fwo_isFirstWave_iff.mp hK
  refine ⟨(fwo_dead_mul_iff hA).mp h2, fun k hk hkK => ?_⟩
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  exact h3 k hk hkK ((fwo_dead_mul_iff hA).mpr hcon)

/-! ## Section 9: Legendre closure door -/

/-- **Conditional receiver (closure door):** every wave `j ∈ [1, J₁)` is live, so whenever
`J₁(A, δ, 1)` clears the handoff threshold `(B - 1)^2 + 1 ≤ A * (J₁ - 1) + δ`, Legendre holds for
every `N ∈ [A, nMaxHorizon A δ J₁]` via `#172.wave_to_wave_handoff_legendre`. -/
theorem fwo_firstWave_handoff_legendre {A B δ J : ℕ} (hA2 : 2 ≤ A) (hAB : A < B) (hδ : δ < A)
    (hJ : IsFirstFullWaveObstruction A δ 1 J)
    (hhandoff : (B - 1) * (B - 1) + 1 ≤ A * (J - 1) + δ) :
    ∀ N, A ≤ N → N ≤ nMaxHorizon A δ J →
      ∃ p, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  obtain ⟨hJ1, _, hlive⟩ := fwo_isFirstWave_iff.mp hJ
  have h := wave_to_wave_handoff_legendre hA2 hAB hδ hJ1 hhandoff hlive
  intro N hAN hN
  obtain ⟨_, _, _, _, hp⟩ := h.2 N hAN hN
  exact hp

/-! ## Section 10: Finite controls `A = 6`, `δ = 1`, `j₀ = 1` -/

/-- **Finite certificate:** `(23, 29)` is a consecutive-prime gap. -/
theorem fwo_consecutive_23_29 : ConsecutivePrimes 23 29 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun m h1 h2 => ?_⟩
  interval_cases m <;> norm_num

/-- **Finite certificate:** the gap `(23, 29)` contains no width-6, phase-1 full wave. -/
theorem fwo_gap_23_29_not_full_wave : ∀ j, ¬ waveInterval 6 1 j ⊆ Finset.Ioo 23 29 := by
  intro j h
  obtain ⟨h1, h2⟩ := (fwo_wave_subset_Ioo_iff (by norm_num)).mp h
  rw [fwo_wave_upper] at h2
  linarith

/-- **Finite certificate:** waves `j ∈ [1, 18] \ {15}` of width 6, phase 1 are live. -/
theorem fwo_wave_6_1_live : ∀ j, 1 ≤ j → j ≤ 18 → j ≠ 15 → ¬ waveIsDead 6 1 j := by
  intro j hj1 hj18 hj15
  interval_cases j
  · exact fwo_live_witness (x := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 19) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 29) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 31) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 37) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 43) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 53) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 59) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 61) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 67) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 73) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 79) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 89) (by norm_num) (by norm_num) (by norm_num)
  · exact absurd rfl hj15
  · exact fwo_live_witness (x := 97) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 103) (by norm_num) (by norm_num) (by norm_num)
  · exact fwo_live_witness (x := 109) (by norm_num) (by norm_num) (by norm_num)

/-- **Finite certificate:** `I₁₅ = [91, 97)` is fully obstructed by proper square-onset strikes
(`91 = 7·13`, `92 = 2·46`, `93 = 3·31`, `94 = 2·47`, `95 = 5·19`, `96 = 2·48`). -/
theorem fwo_wave_6_1_15_dead : waveIsDead 6 1 15 := by
  refine fwo_dead_of_strikes fun x h1 h2 => ?_
  norm_num at h1 h2
  interval_cases x
  · exact ⟨7, by norm_num, by norm_num, ⟨13, by norm_num⟩⟩
  · exact ⟨2, Nat.prime_two, by norm_num, ⟨46, by norm_num⟩⟩
  · exact ⟨3, Nat.prime_three, by norm_num, ⟨31, by norm_num⟩⟩
  · exact ⟨2, Nat.prime_two, by norm_num, ⟨47, by norm_num⟩⟩
  · exact ⟨5, Nat.prime_five, by norm_num, ⟨19, by norm_num⟩⟩
  · exact ⟨2, Nat.prime_two, by norm_num, ⟨48, by norm_num⟩⟩

/-- **Finite certificate:** `I₁₉ = [115, 121)` is fully obstructed by proper strikes. -/
theorem fwo_wave_6_1_19_dead : waveIsDead 6 1 19 := by
  refine fwo_dead_of_strikes fun x h1 h2 => ?_
  norm_num at h1 h2
  interval_cases x
  · exact ⟨5, Nat.prime_five, by norm_num, ⟨23, by norm_num⟩⟩
  · exact ⟨2, Nat.prime_two, by norm_num, ⟨58, by norm_num⟩⟩
  · exact ⟨3, Nat.prime_three, by norm_num, ⟨39, by norm_num⟩⟩
  · exact ⟨2, Nat.prime_two, by norm_num, ⟨59, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
  · exact ⟨2, Nat.prime_two, by norm_num, ⟨60, by norm_num⟩⟩

/-- **Finite certificate:** `I₂₀ = [121, 127)` is fully obstructed (`121 = 11·11` is a proper
square-onset strike). -/
theorem fwo_wave_6_1_20_dead : waveIsDead 6 1 20 := by
  refine fwo_dead_of_strikes fun x h1 h2 => ?_
  norm_num at h1 h2
  interval_cases x
  · exact ⟨11, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
  · exact ⟨2, Nat.prime_two, by norm_num, ⟨61, by norm_num⟩⟩
  · exact ⟨3, Nat.prime_three, by norm_num, ⟨41, by norm_num⟩⟩
  · exact ⟨2, Nat.prime_two, by norm_num, ⟨62, by norm_num⟩⟩
  · exact ⟨5, Nat.prime_five, by norm_num, ⟨25, by norm_num⟩⟩
  · exact ⟨2, Nat.prime_two, by norm_num, ⟨63, by norm_num⟩⟩

/-- **Finite certificate:** `J₁(6, 1, 1) = 15`. -/
theorem fwo_firstWave_6_1_1 : firstWaveObstruction 6 1 1 (by norm_num) = 15 := by
  rw [fwo_firstWave_eq_iff]
  exact fwo_isFirstWave_iff.mpr ⟨by norm_num, fwo_wave_6_1_15_dead, fun j hj hj15 =>
    fwo_wave_6_1_live j hj (by linarith) (ne_of_lt hj15)⟩

/-- **Finite certificate:** `J₂(6, 1, 1) = 19`; no earlier adjacent pair is double-dead (the dead
wave `I₁₅` is followed by the live wave `I₁₆ ∋ 97`). -/
theorem fwo_firstDouble_6_1_1 : firstDoubleObstruction 6 1 1 (by norm_num) = 19 := by
  rw [fwo_firstDouble_eq_iff]
  refine fwo_isFirstDouble_iff.mpr ⟨by norm_num, ⟨fwo_wave_6_1_19_dead, fwo_wave_6_1_20_dead⟩,
    fun j hj hj19 hdd => ?_⟩
  by_cases h15 : j = 15
  · subst h15
    exact fwo_wave_6_1_live 16 (by norm_num) (by norm_num) (by norm_num) hdd.2
  · exact fwo_wave_6_1_live j hj (by linarith) h15 hdd.1

/-- **Finite certificate:** the double obstruction at `19 = 2·9 + 1` is the width-12, phase-7
wave `[115, 127)` of the odd branch. -/
theorem fwo_double_6_1_19_width12 : waveIsDead (2 * 6) (6 + 1) 9 :=
  (fwo_double_odd_iff (by norm_num)).mp ⟨fwo_wave_6_1_19_dead, fwo_wave_6_1_20_dead⟩

/-- **Finite certificate:** native phase-cell certificate for `I₁₅` with bank horizon `B = 96`. -/
theorem fwo_wave_6_1_15_phase_cells :
    ∀ a ∈ translatedCoset 6 1, phaseSlotCovered 6 1 96 a 15 := fun _ ha =>
  dead_forces_slot_phase (by norm_num) (by norm_num) ha fwo_wave_6_1_15_dead

/-- **Finite certificate:** `5` is the square-onset horizon of `A = 6`. -/
theorem fwo_horizon_6_5 : SquareOnsetHorizon 6 5 :=
  ⟨by norm_num, fun r hr hr5 => by
    interval_cases r <;> revert hr <;> norm_num⟩

/-- **Finite certificate:** the lower thresholds are consistent with `J₁ = 15`, `J₂ = 19`
(`25 < 97`, `25 < 121`, `49 < 127`). -/
theorem fwo_lower_bounds_6_1 :
    5 * 5 < (15 + 1) * 6 + 1 ∧ 5 * 5 < (19 + 1) * 6 + 1 ∧ 7 * 7 < (19 + 2) * 6 + 1 := by
  have hJ1 := (fwo_firstWave_eq_iff (by norm_num : 2 ≤ 6)).mp fwo_firstWave_6_1_1
  have hJ2 := (fwo_firstDouble_eq_iff (by norm_num : 2 ≤ 6)).mp fwo_firstDouble_6_1_1
  have hgap : ∀ r, Nat.Prime r → r < 7 → r ∣ 6 ∨ r = 5 := fun r hr hr7 => by
    interval_cases r <;> revert hr <;> norm_num
  obtain ⟨h2, h3⟩ := fwo_firstDouble_joint_lower (by norm_num) (by norm_num) fwo_horizon_6_5 hgap
    (by norm_num) hJ2
  exact ⟨fwo_firstWave_square_onset_lower (by norm_num) (by norm_num) fwo_horizon_6_5
    (by norm_num) hJ1, h2, h3⟩

/-- **Finite certificate (closure door instance):** `J₁(6, 1, 1) = 15` clears the handoff threshold
for `B = 10`, giving Legendre for every `N ∈ [6, 9]` from wave liveness alone. -/
theorem fwo_legendre_6_to_9_from_firstWave :
    ∀ N, 6 ≤ N → N ≤ 9 → ∃ p, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  intro N h6 h9
  have hJ := (fwo_firstWave_eq_iff (by norm_num : 2 ≤ 6)).mp fwo_firstWave_6_1_1
  refine fwo_firstWave_handoff_legendre (B := 10) (by norm_num) (by norm_num) (by norm_num) hJ
    (by norm_num) N h6 (le_trans h9 ?_)
  exact Nat.le_sqrt.mpr (by norm_num)

end

end ExactFlickerTheorem.Research.CleanRoom.FirstWaveObstruction
