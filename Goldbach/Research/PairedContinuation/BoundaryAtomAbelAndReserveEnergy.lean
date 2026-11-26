import Goldbach.Research.PairedContinuation.CubicStrikeGPFPeelAndRungCover
import Goldbach.Research.PairedContinuation.OwnerPersistenceAndCenteredReplayCover

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BoundaryAtomAbelAndReserveEnergy

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
  (fwdDiff partialSum partialSum_zero partialSum_succ sum_range_fwdDiff_Q abel_summation_by_parts_Q)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CubicStrikeGPFPeelAndRungCover
  (cubic_R2_exact_zero_overlap_and_witness_eq_sub)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OwnerPersistenceAndCenteredReplayCover
  (armWinners stepReleased stepBlocked exact_step_conservation_and_disjoint_lpf_partition)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.38a` — Boundary-Atom Clipped Abel Transfer, Reserve Second-Moment / Newton Energy
  & Exact Cyclic Phase-Arc Residual Pincer

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean, zero `ℝ`/`ℂ`/`Analysis` imports,
zero forbidden tactics or kernel overrides), unifying Codex Batch 5's #1 Lean target with the
cell-wide moment, variance, Newton energy, and cyclic phase-arc theorems from `5UP_v17`–`v19`:

1. **Batch 5 Boundary-Atom Clipped Abel Upper Envelope & Resonant Self-Header Split:**
   - `abel_sum_le_of_boundary_atom_upper_Q`: exact telescoping upper bound under
     `A(k) ≤ b_z + B(k)` for `1 ≤ k ≤ n` (handling the first-conductor jump atom `b_z`).
   - `cubic_R2_resonant_self_header_cap`: every resonant prime `p ∣ E` hits at most one prime
     donor (`a = p`), splitting `U = U_res + U_nonres` cleanly.
   - `cubic_R2_goldbach_of_boundary_atom_abel_envelope`: wires directly to `G2.37`'s exact
     `R = 2` zero-overlap identity `W + U = |F|` (incl. direct constant-weight `b_z + B(m) < 1`).
2. **Reserve Second-Moment Escape, Fixed-Center Energy, Integer Cap, Split Variance & Newton Energy (`v17`–`v19`):**
   - `reserve_second_moment_zero_avoidance_escape`: `(J - 1) * b < a^2` forces `∀ t < J, 1 ≤ R t`,
     and proves exact equivalence `(J - 1) * B < A^2 ↔ (J - 1) * V < A^2`.
   - `fixed_center_energy_floor_and_coupled_late_split`: fixed-center zero-avoidance `E_c < c^2`,
     exact late-energy identity `∑(P - H - c)^2`, and coupled pivot-tail domination.
   - `integer_balanced_second_moment_floor`: `k^2 + (J - 1) q^2 + r (2q + 1) ≤ T` (`S ≤ J * k`).
   - `physical_bisection_centered_variance_split`: `J₁ J₂ V = J J₂ V₁ + J J₁ V₂ + (J₂ S₁ - J₁ S₂)^2`.
   - `discrete_newton_derivative_energy_bound` & `fixed_arm_newton_energy_witness_deviation_bound`:
     `6 * (J * L t - S)^2 ≤ J * (J - 1) * (2 * J - 1) * E_δ`, wired to `H3`'s `Rel - Blk` step law.
3. **Exact Cyclic Phase-Arc Residual Pincer (`v19 §3`):**
   - `clipped_cyclic_phase_arc_residual_pincer`: complete periods cancel identically; residual
     obeys `|ε| ≤ s (p - s) / p * (wHi - wLo)` (zero at `s = 0`).
-/

-- ============================================================================
-- Section 1: Batch 5 Boundary-Atom Clipped Abel Upper Envelope & Resonant Split
-- ============================================================================

/-- **Boundary-Atom Monotone Abel Upper Envelope (`ℚ`, Batch 5 #1 Target):**
    Suppose `b` is nonincreasing on `[0, n]` with `0 ≤ b n`, and cumulative sums obey the
    boundary-atom ceiling `partialSum a k ≤ b_z + B k` for every `1 ≤ k ≤ n`.
    Then for `n ≥ 1`, the first-jump atom `b_z` telescopes cleanly to `b_z * b 0`:
    `∑_{k < n} a(k) b(k) ≤ b_z * b(0) + B(n) b(n) - ∑_{k < n} B(k + 1) Δb(k)`. -/
theorem abel_sum_le_of_boundary_atom_upper_Q (a b B : ℕ → ℚ) (b_z : ℚ) (n : ℕ)
    (hn : 1 ≤ n) (hb_anti : ∀ k < n, b (k + 1) ≤ b k) (hbn_nn : 0 ≤ b n)
    (hU : ∀ k : ℕ, 1 ≤ k → k ≤ n → partialSum a k ≤ b_z + B k) :
    (∑ k ∈ Finset.range n, a k * b k) ≤
      b_z * b 0 + B n * b n - ∑ k ∈ Finset.range n, B (k + 1) * fwdDiff b k := by
  rw [abel_summation_by_parts_Q a b n]
  have hsum_ge : (∑ k ∈ Finset.range n, (b_z + B (k + 1)) * fwdDiff b k) ≤
      ∑ k ∈ Finset.range n, partialSum a (k + 1) * fwdDiff b k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hdiff_np : fwdDiff b k ≤ 0 := by unfold fwdDiff; linarith [hb_anti k hk_lt]
    have hUk : partialSum a (k + 1) ≤ b_z + B (k + 1) := hU (k + 1) (Nat.succ_pos k) hk_lt
    nlinarith
  have hsplit : (∑ k ∈ Finset.range n, (b_z + B (k + 1)) * fwdDiff b k) =
      b_z * (b n - b 0) + ∑ k ∈ Finset.range n, B (k + 1) * fwdDiff b k := by
    have h1 : (∑ k ∈ Finset.range n, (b_z + B (k + 1)) * fwdDiff b k) =
        (∑ k ∈ Finset.range n, b_z * fwdDiff b k) +
          ∑ k ∈ Finset.range n, B (k + 1) * fwdDiff b k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, ← Finset.mul_sum, sum_range_fwdDiff_Q]
  have htop : partialSum a n * b n ≤ (b_z + B n) * b n :=
    mul_le_mul_of_nonneg_right (hU n hn (le_refl _)) hbn_nn
  linarith

/-- **Batch 5 Resonant Self-Header Cap (`p ∣ E`):**
    If `p` is prime and `p ∣ E`, then any prime lower donor `a ∈ F` with `a ≤ E` and `p ∣ (E - a)`
    must equal `p` itself; hence the guarded strike channel `S_p` has cardinality at most `1`,
    and the total `R = 2` strike sum splits cleanly into resonant (`p ∣ E`) + nonresonant (`¬ p ∣ E`). -/
theorem cubic_R2_resonant_self_header_cap (F : Finset ℕ) (p : ℕ → ℕ) {E m : ℕ}
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E) :
    let S : ℕ → Finset ℕ := fun j => F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)
    (∀ j < m, (p j).Prime → p j ∣ E → (F ∩ S j).card ≤ 1) ∧
    (∑ j ∈ Finset.range m, (F ∩ S j).card) =
      (∑ j ∈ (Finset.range m).filter (fun j => p j ∣ E), (F ∩ S j).card) +
      (∑ j ∈ (Finset.range m).filter (fun j => ¬ p j ∣ E), (F ∩ S j).card) := by
  intro S
  constructor
  · intro j _ hp_pr hp_E
    have hsub : F ∩ S j ⊆ {p j} := by
      intro a ha
      obtain ⟨haF, haS⟩ := Finset.mem_inter.mp ha
      obtain ⟨_, hdvd, _⟩ := Finset.mem_filter.mp haS
      obtain ⟨ha_pr, ha_le⟩ := hF a haF
      have hp_a : p j ∣ a := by
        have hsum : (E - a) + a = E := Nat.sub_add_cancel ha_le
        exact (Nat.dvd_add_right hdvd).mp (hsum.symm ▸ hp_E)
      exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp_pr ha_pr).mp hp_a).symm
    exact (Finset.card_le_card hsub).trans (by simp)
  · exact (Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun j => p j ∣ E)
      (fun j => (F ∩ S j).card)).symm

private theorem hasGoldbachPair_of_filter_pos {F : Finset ℕ} {E : ℕ}
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E) (hpos : 0 < (F.filter (fun a => (E - a).Prime)).card) :
    HasGoldbachPair E := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨haF, hEa_pr⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha_pr, ha_le⟩ := hF a haF
  rcases le_or_gt a (E - a) with hle | hgt
  · exact ⟨a, ha_pr.two_le, by lia, ha_pr, hEa_pr⟩
  · refine ⟨E - a, hEa_pr.two_le, by lia, hEa_pr, ?_⟩
    rw [show E - (E - a) = a by lia]; exact ha_pr

/-- **Batch 5 Headline Lean Transfer — Normalized Boundary-Atom Clipped Abel Envelope (`R = 2`):**
    On any nonempty `R = 2` cubic carrier `F` (`E < (z + 1)^3`), if normalized cumulative guarded
    strikes satisfy `A(k) / |F| ≤ b_z + B(k)` for `1 ≤ k ≤ m` (`m ≥ 1`), with nonincreasing weights
    `w` (`1 ≤ w m`), then:
    1. `|F| * (1 - b_z * w 0 - B m * w m + ∑_{k < m} B(k + 1) * Δw(k)) ≤ W(E)`;
    2. Whenever that bracket is positive, `HasGoldbachPair E` holds unconditionally!
    (Setting `w ≡ 1` recovers Batch 5's direct terminal gate `b_z + B(m) < 1 ⇒ |F|(1 - b_z - B(m)) ≤ W`.) -/
theorem cubic_R2_goldbach_of_boundary_atom_abel_envelope
    (F : Finset ℕ) (p : ℕ → ℕ) {E z m : ℕ}
    (hm : 1 ≤ m) (hcube : E < (z + 1) ^ 3)
    (hp_inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (hp_pr : ∀ j < m, (p j).Prime ∧ z < p j)
    (hp_cov : ∀ q : ℕ, q.Prime → z < q → q ^ 2 ≤ E → ∃ j < m, p j = q)
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E ∧ 2 ≤ E - a ∧
      (∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ (E - a)))
    (hFne : F.Nonempty) (w B : ℕ → ℚ) (b_z : ℚ)
    (hw_anti : ∀ k < m, w (k + 1) ≤ w k) (hw_end : 1 ≤ w m)
    (hnorm_ub : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      partialSum (fun j => ((F ∩ F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)).card : ℚ)) k /
        (F.card : ℚ) ≤ b_z + B k) :
    let margin : ℚ := 1 - b_z * w 0 - B m * w m + ∑ k ∈ Finset.range m, B (k + 1) * fwdDiff w k
    (F.card : ℚ) * margin ≤ ((F.filter (fun a => (E - a).Prime)).card : ℚ) ∧
    (0 < margin → HasGoldbachPair E) := by
  intro margin
  set S : ℕ → Finset ℕ := fun j => F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)
  have hFpos : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  have hR2 := cubic_R2_exact_zero_overlap_and_witness_eq_sub F p hcube hp_inj hp_pr hp_cov hF
  have hw_ge1 : ∀ j ≤ m, (1 : ℚ) ≤ w j := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => rw [Nat.add_zero] at hd; rw [← hd]; exact hw_end
    | succ r ih => exact le_trans (ih (j + 1) (by lia) (by lia)) (hw_anti j (by lia))
  have hscaled_ub : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      partialSum (fun j => ((F ∩ S j).card : ℚ)) k ≤ (F.card : ℚ) * b_z + (F.card : ℚ) * B k := by
    intro k hk1 hkm
    have hk := (div_le_iff₀ hFpos).mp (hnorm_ub k hk1 hkm)
    linarith
  have habel := abel_sum_le_of_boundary_atom_upper_Q
    (fun j => ((F ∩ S j).card : ℚ)) w (fun k => (F.card : ℚ) * B k) ((F.card : ℚ) * b_z)
    m hm hw_anti (by linarith) hscaled_ub
  have hraw_le_w : (∑ j ∈ Finset.range m, ((F ∩ S j).card : ℚ)) ≤
      ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℚ) * w j :=
    Finset.sum_le_sum fun j hj => by
      have hnn : (0 : ℚ) ≤ ((F ∩ S j).card : ℚ) := Nat.cast_nonneg _
      have := hw_ge1 j (Nat.le_of_lt (Finset.mem_range.mp hj)); nlinarith
  have hsum_pull : (∑ k ∈ Finset.range m, ((F.card : ℚ) * B (k + 1)) * fwdDiff w k) =
      (F.card : ℚ) * ∑ k ∈ Finset.range m, B (k + 1) * fwdDiff w k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hU_le : ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℚ) ≤
      (F.card : ℚ) * (b_z * w 0 + B m * w m - ∑ k ∈ Finset.range m, B (k + 1) * fwdDiff w k) := by
    have hcast : ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℚ) =
        ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℚ) := by push_cast; rfl
    rw [hcast]
    have h1 := le_trans hraw_le_w habel
    rw [hsum_pull] at h1
    linarith
  have hsumQ : ((F.filter (fun a => (E - a).Prime)).card : ℚ) +
      ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℚ) = (F.card : ℚ) := by
    exact_mod_cast hR2.2.2.2.1
  have hW_ge : (F.card : ℚ) * margin ≤ ((F.filter (fun a => (E - a).Prime)).card : ℚ) := by
    dsimp only [margin]; linarith
  refine ⟨hW_ge, fun hmarg => ?_⟩
  have hWposQ : (0 : ℚ) < ((F.filter (fun a => (E - a).Prime)).card : ℚ) :=
    lt_of_lt_of_le (mul_pos hFpos hmarg) hW_ge
  exact hasGoldbachPair_of_filter_pos (fun a ha => ⟨(hF a ha).1, (hF a ha).2.1⟩)
    (Nat.cast_pos.mp hWposQ)

-- ============================================================================
-- Section 2: Reserve Second-Moment Escape, Fixed-Center Energy, Integer Cap,
--            Physical-Split Variance & Discrete Newton Energy (`v17`–`v19`)
-- ============================================================================

private theorem finset_cauchy_schwarz_Z {α : Type*} (s : Finset α) (a b : α → ℤ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hnn : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2) =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, (a i * b j - a j * b i) ^ 2) =
        a i ^ 2 * (∑ j ∈ s, b j ^ 2) + b i ^ 2 * (∑ j ∈ s, a j ^ 2) -
          2 * (a i * b i) * (∑ j ∈ s, a j * b j) := fun i _ => by
      have hterm : ∀ j ∈ s, (a i * b j - a j * b i) ^ 2 =
          a i ^ 2 * b j ^ 2 + b i ^ 2 * a j ^ 2 - 2 * (a i * b i) * (a j * b j) := fun j _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private theorem finset_sq_sum_le_card_mul_sum_sq_Z {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * (∑ i ∈ s, f i ^ 2) := by
  have h := finset_cauchy_schwarz_Z s (fun _ => (1 : ℤ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

/-- **Cell-Wide Reserve Second-Moment Zero-Avoidance Escape (`v18 §5`):**
    For any `J ≥ 1` and nonnegative integer reserve `R : ℕ → ℕ` on `Finset.range J` with
    `A = ∑_{t < J} R t`, `B = ∑_{t < J} (R t)^2`, and centered variance `V = J * B - A^2`:
    1. If `R t₀ = 0` for any `t₀ < J`, then `A^2 ≤ (J - 1) * B`;
    2. Exact equivalence: `(J - 1) * B < A^2 ↔ (J - 1) * V < A^2`;
    3. Any independent bounds `a ≤ A`, `B ≤ b` with `(J - 1) * b < a^2` force `∀ t < J, 1 ≤ R t`! -/
theorem reserve_second_moment_zero_avoidance_escape (R : ℕ → ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    let A : ℕ := ∑ t ∈ Finset.range J, R t
    let B : ℕ := ∑ t ∈ Finset.range J, R t ^ 2
    let V : ℤ := (J : ℤ) * (B : ℤ) - (A : ℤ) ^ 2
    ((∃ t₀ < J, R t₀ = 0) → A ^ 2 ≤ (J - 1) * B) ∧
    (0 ≤ V ∧ ((J - 1) * B < A ^ 2 ↔ ((J - 1 : ℕ) : ℤ) * V < (A : ℤ) ^ 2)) ∧
    (∀ a b : ℕ, a ≤ A → B ≤ b → (J - 1) * b < a ^ 2 → ∀ t < J, 1 ≤ R t) := by
  intro A B V
  have hzero : (∃ t₀ < J, R t₀ = 0) → A ^ 2 ≤ (J - 1) * B := by
    rintro ⟨t₀, ht₀, hR0⟩
    set U := (Finset.range J).erase t₀
    have hmem : t₀ ∈ Finset.range J := Finset.mem_range.mpr ht₀
    have hUcard : U.card = J - 1 := by
      rw [Finset.card_erase_of_mem hmem, Finset.card_range]
    have hA_eq : (A : ℤ) = ∑ t ∈ U, (R t : ℤ) := by
      have h1 := Finset.add_sum_erase (Finset.range J) (fun t => (R t : ℤ)) hmem
      rw [hR0, Nat.cast_zero, zero_add] at h1
      dsimp only [A]; push_cast; exact h1.symm
    have hB_eq : (B : ℤ) = ∑ t ∈ U, (R t : ℤ) ^ 2 := by
      have h1 := Finset.add_sum_erase (Finset.range J) (fun t => (R t : ℤ) ^ 2) hmem
      rw [hR0, Nat.cast_zero, zero_pow (by norm_num), zero_add] at h1
      dsimp only [B]; push_cast; exact h1.symm
    have hcs := finset_sq_sum_le_card_mul_sum_sq_Z U (fun t => (R t : ℤ))
    rw [hUcard, ← hA_eq, ← hB_eq] at hcs
    exact_mod_cast hcs
  have hV_nn : 0 ≤ V := by
    have hcs := finset_sq_sum_le_card_mul_sum_sq_Z (Finset.range J) (fun t => (R t : ℤ))
    rw [Finset.card_range] at hcs
    have hA_z : (A : ℤ) = ∑ t ∈ Finset.range J, (R t : ℤ) := by dsimp only [A]; push_cast; rfl
    have hB_z : (B : ℤ) = ∑ t ∈ Finset.range J, (R t : ℤ) ^ 2 := by dsimp only [B]; push_cast; rfl
    dsimp only [V]; rw [hA_z, hB_z]; linarith
  have hiff : (J - 1) * B < A ^ 2 ↔ ((J - 1 : ℕ) : ℤ) * V < (A : ℤ) ^ 2 := by
    have hJpos : (0 : ℤ) < (J : ℤ) := Nat.cast_pos.mpr (by lia)
    have hZ : (J - 1) * B < A ^ 2 ↔ ((J - 1 : ℕ) : ℤ) * (B : ℤ) < (A : ℤ) ^ 2 := by
      exact_mod_cast Iff.rfl
    have hid : (J : ℤ) * (((J - 1 : ℕ) : ℤ) * (B : ℤ)) - ((J - 1 : ℕ) : ℤ) * (A : ℤ) ^ 2 =
        ((J - 1 : ℕ) : ℤ) * V := by dsimp only [V]; ring
    rw [hZ]
    constructor
    · intro hlt
      have hmul : (J : ℤ) * (((J - 1 : ℕ) : ℤ) * (B : ℤ)) < (J : ℤ) * (A : ℤ) ^ 2 :=
        mul_lt_mul_of_pos_left hlt hJpos
      have hJ1 : ((J - 1 : ℕ) : ℤ) + 1 = (J : ℤ) := by exact_mod_cast Nat.sub_add_cancel hJ
      nlinarith
    · intro hlt
      have hJ1 : ((J - 1 : ℕ) : ℤ) + 1 = (J : ℤ) := by exact_mod_cast Nat.sub_add_cancel hJ
      have hmul : (J : ℤ) * (((J - 1 : ℕ) : ℤ) * (B : ℤ)) < (J : ℤ) * (A : ℤ) ^ 2 := by nlinarith
      exact lt_of_mul_lt_mul_left hmul hJpos.le
  refine ⟨hzero, ⟨hV_nn, hiff⟩, fun a b ha hb hlt t ht => ?_⟩
  by_contra h0
  have hRt0 : R t = 0 := by lia
  have hle := hzero ⟨t, ht, hRt0⟩
  have ha2 : a ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left ha 2
  have hb2 : (J - 1) * B ≤ (J - 1) * b := Nat.mul_le_mul_left (J - 1) hb
  lia

/-- **Fixed-Center Energy Zero-Avoidance Floor & Coupled Late-Energy / Pivot-Tail Laws (`v19 §§5–6`):**
    For any fixed reference center `c : ℤ` and lag profiles `P, H : ℕ → ℤ` with `R t = P t - H t`:
    1. Every lag obeys `(R t - c)^2 ≤ E_c`, so `0 < c ∧ E_c < c^2` forces `∀ t < J, 1 ≤ R t`;
    2. Exact signed late-energy identity:
       `∑ (P - H - c)^2 = ∑ (P - c)^2 + ∑ H^2 - 2 ∑ P H + 2 c ∑ H`;
    3. Coupled grouped-pivot tail domination (`c ≥ 0`):
       `max 0 (T₂ - 2 c T₁) ≤ max 0 T₂ + 2 c * max 0 (-T₁)`. -/
theorem fixed_center_energy_floor_and_coupled_late_split (P H : ℕ → ℤ) (J : ℕ) (c : ℤ) :
    let R : ℕ → ℤ := fun t => P t - H t
    let E_c : ℤ := ∑ t ∈ Finset.range J, (R t - c) ^ 2
    (∀ t < J, (R t - c) ^ 2 ≤ E_c) ∧
    (0 < c → E_c < c ^ 2 → ∀ t < J, 1 ≤ R t) ∧
    E_c = (∑ t ∈ Finset.range J, (P t - c) ^ 2) + (∑ t ∈ Finset.range J, H t ^ 2) -
      2 * (∑ t ∈ Finset.range J, P t * H t) + 2 * c * (∑ t ∈ Finset.range J, H t) ∧
    (0 ≤ c → ∀ T₁ T₂ : ℤ, max 0 (T₂ - 2 * c * T₁) ≤ max 0 T₂ + 2 * c * max 0 (-T₁)) := by
  intro R E_c
  have hpt : ∀ t < J, (R t - c) ^ 2 ≤ E_c := fun t ht =>
    Finset.single_le_sum (f := fun i => (R i - c) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr ht)
  refine ⟨hpt, fun hc hlt t ht => ?_, ?_, fun hc0 T₁ T₂ => ?_⟩
  · have hsq : (R t - c) ^ 2 < c ^ 2 := lt_of_le_of_lt (hpt t ht) hlt
    by_contra hle
    have hR0 : R t ≤ 0 := by lia
    nlinarith
  · dsimp only [E_c, R]
    have hterm : ∀ t ∈ Finset.range J, (P t - H t - c) ^ 2 =
        (P t - c) ^ 2 + H t ^ 2 - 2 * (P t * H t) + 2 * c * H t := fun t _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · refine max_le ?_ ?_
    · exact add_nonneg (le_max_left 0 T₂) (mul_nonneg (by linarith) (le_max_left 0 (-T₁)))
    · have h1 : T₂ ≤ max 0 T₂ := le_max_right 0 T₂
      have h2 : -T₁ ≤ max 0 (-T₁) := le_max_right 0 (-T₁)
      nlinarith

/-- **Exact Integer-Balanced Second-Moment Floor (`v18 §4`):**
    If `J ≥ 2`, `S = ∑_{t < J} L t ≤ J * k` (i.e. `k ≥ ⌈S / J⌉`), and `∃ t₀ < J, k ≤ L t₀`,
    let `q = (S - k) / (J - 1)` and `r = (S - k) % (J - 1)` where `T = ∑_{t < J} (L t)^2`.
    Then identically in `ℕ`: `k^2 + (J - 1) * q^2 + r * (2 * q + 1) ≤ T`. -/
theorem integer_balanced_second_moment_floor (L : ℕ → ℕ) {J k : ℕ}
    (hJ : 2 ≤ J) (hk_ceil : ∑ t ∈ Finset.range J, L t ≤ J * k)
    (hmax : ∃ t₀ < J, k ≤ L t₀) :
    let S : ℕ := ∑ t ∈ Finset.range J, L t
    let T : ℕ := ∑ t ∈ Finset.range J, L t ^ 2
    let q : ℕ := (S - k) / (J - 1)
    let r : ℕ := (S - k) % (J - 1)
    k ^ 2 + (J - 1) * q ^ 2 + r * (2 * q + 1) ≤ T := by
  intro S T q r
  obtain ⟨t₀, ht₀, hk_le⟩ := hmax
  set U := (Finset.range J).erase t₀
  have hmem : t₀ ∈ Finset.range J := Finset.mem_range.mpr ht₀
  have hUcard : U.card = J - 1 := by rw [Finset.card_erase_of_mem hmem, Finset.card_range]
  have hS_split : L t₀ + ∑ t ∈ U, L t = S := Finset.add_sum_erase (Finset.range J) L hmem
  have hT_split : L t₀ ^ 2 + ∑ t ∈ U, L t ^ 2 = T :=
    Finset.add_sum_erase (Finset.range J) (fun t => L t ^ 2) hmem
  have hpt : ∀ x : ℤ, (2 * (q : ℤ) + 1) * x - (q : ℤ) * ((q : ℤ) + 1) ≤ x ^ 2 := fun x => by
    have hprod : 0 ≤ (x - (q : ℤ)) * (x - (q : ℤ) - 1) := by
      rcases le_or_gt x (q : ℤ) with hle | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos (by lia) (by lia)
      · exact mul_nonneg (by lia) (by lia)
    linarith
  have hsum_U : (2 * (q : ℤ) + 1) * ((∑ t ∈ U, L t : ℕ) : ℤ) -
      ((J - 1 : ℕ) : ℤ) * ((q : ℤ) * ((q : ℤ) + 1)) ≤ ((∑ t ∈ U, L t ^ 2 : ℕ) : ℤ) := by
    have h1 := Finset.sum_le_sum (s := U) fun t _ => hpt (L t : ℤ)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hUcard, nsmul_eq_mul] at h1
    push_cast; exact h1
  have hq_le_k : q ≤ k := by
    have h1 : S - k ≤ (J - 1) * k := by
      have hJ1 : J - 1 + 1 = J := Nat.sub_add_cancel (by lia)
      have hJk : J * k = (J - 1) * k + k := by
        calc J * k = (J - 1 + 1) * k := congrArg (· * k) hJ1.symm
          _ = (J - 1) * k + k := by rw [Nat.add_mul, one_mul]
      lia
    exact Nat.div_le_of_le_mul h1
  have hdiv : (J - 1) * q + r = S - k := Nat.div_add_mod (S - k) (J - 1)
  set d : ℤ := (L t₀ : ℤ) - (k : ℤ)
  have hd_nn : 0 ≤ d := by dsimp only [d]; lia
  have hd_sq : d ≤ d ^ 2 := by
    have : 0 ≤ d * (d - 1) := by
      rcases le_or_gt d 0 with h0 | h1
      · have : d = 0 := le_antisymm h0 hd_nn; rw [this]; simp
      · exact mul_nonneg hd_nn (by lia)
    linarith
  have hLt0_sq : (k : ℤ) ^ 2 + (2 * (q : ℤ) + 1) * d ≤ (L t₀ : ℤ) ^ 2 := by
    have hqk : (q : ℤ) ≤ (k : ℤ) := by exact_mod_cast hq_le_k
    have h1 : (L t₀ : ℤ) ^ 2 - (k : ℤ) ^ 2 = 2 * (k : ℤ) * d + d ^ 2 := by dsimp only [d]; ring
    nlinarith
  have hsumU_eq : ((∑ t ∈ U, L t : ℕ) : ℤ) + d = (((J - 1) * q + r : ℕ) : ℤ) := by
    rw [hdiv]; dsimp only [d]; lia
  have hT_z : ((k ^ 2 + (J - 1) * q ^ 2 + r * (2 * q + 1) : ℕ) : ℤ) ≤ (T : ℤ) := by
    have hT_eq : (T : ℤ) = (L t₀ : ℤ) ^ 2 + ((∑ t ∈ U, L t ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hT_split.symm
    have hcomb : (k : ℤ) ^ 2 + (2 * (q : ℤ) + 1) * (((∑ t ∈ U, L t : ℕ) : ℤ) + d) -
        ((J - 1 : ℕ) : ℤ) * ((q : ℤ) * ((q : ℤ) + 1)) ≤ (T : ℤ) := by linarith
    rw [hsumU_eq] at hcomb
    push_cast at hcomb ⊢
    linarith
  exact_mod_cast hT_z

/-- **Exact Physical-Bisection Centered Variance Decomposition (`v17 §2`):**
    On any disjoint split `U₁ ⊔ U₂` (`J₁ = |U₁|`, `J₂ = |U₂|`, `J = J₁ + J₂`),
    `J₁ J₂ V = J J₂ V₁ + J J₁ V₂ + (J₂ S₁ - J₁ S₂)^2` identically in `ℤ` (zero denominators!). -/
theorem physical_bisection_centered_variance_split {α : Type*} (U₁ U₂ : Finset α)
    (hdisj : Disjoint U₁ U₂) (L : α → ℤ) :
    let J₁ : ℤ := (U₁.card : ℤ); let J₂ : ℤ := (U₂.card : ℤ); let J : ℤ := ((U₁ ∪ U₂).card : ℤ)
    let S₁ : ℤ := ∑ t ∈ U₁, L t; let S₂ : ℤ := ∑ t ∈ U₂, L t
    let T₁ : ℤ := ∑ t ∈ U₁, L t ^ 2; let T₂ : ℤ := ∑ t ∈ U₂, L t ^ 2
    let V₁ : ℤ := J₁ * T₁ - S₁ ^ 2; let V₂ : ℤ := J₂ * T₂ - S₂ ^ 2
    let V : ℤ := J * (∑ t ∈ U₁ ∪ U₂, L t ^ 2) - (∑ t ∈ U₁ ∪ U₂, L t) ^ 2
    J₁ * J₂ * V = J * J₂ * V₁ + J * J₁ * V₂ + (J₂ * S₁ - J₁ * S₂) ^ 2 := by
  intro J₁ J₂ J S₁ S₂ T₁ T₂ V₁ V₂ V
  have hJ : J = J₁ + J₂ := by dsimp only [J, J₁, J₂]; rw [Finset.card_union_of_disjoint hdisj]; push_cast; rfl
  have hS : (∑ t ∈ U₁ ∪ U₂, L t) = S₁ + S₂ := Finset.sum_union hdisj
  have hT : (∑ t ∈ U₁ ∪ U₂, L t ^ 2) = T₁ + T₂ := Finset.sum_union hdisj
  dsimp only [V, V₁, V₂]; rw [hJ, hS, hT]; ring

private theorem sum_range_sq_mul_six_Z (n : ℕ) :
    6 * (∑ i ∈ Finset.range n, ((i : ℤ) + 1) ^ 2) = (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

/-- **Discrete Newton Derivative-Energy Max-Deviation Ceiling (`v18 §4` + `H3` `Rel - Blk` Bridge):**
    For any `J ≥ 1` and `L : ℕ → ℤ`, with `S = ∑_{t < J} L t`, `δ i = L (i + 1) - L i`, and
    `E_δ = ∑_{i < J - 1} (δ i)^2`:
    1. Exact linear representation `J * L t - S = ∑_{i < t} (i + 1) δ i - ∑_{i ∈ [t, J-1)} (J - 1 - i) δ i`;
    2. Exact pure-`ℤ` Cauchy–Schwarz ceiling:
       `6 * (J * L t - S)^2 ≤ J * (J - 1) * (2 * J - 1) * E_δ`;
    3. Direct `H3` specialization: on a fixed lower arm `P_low`, `E_δ = ∑ (Rel_i - Blk_i)^2`
       bounds the maximum witness deviation `|J * W(E_t) - ∑ W|` across the entire cell! -/
theorem discrete_newton_derivative_energy_bound (L : ℕ → ℤ) {J : ℕ} (hJ : 1 ≤ J) :
    let S : ℤ := ∑ t ∈ Finset.range J, L t
    let δ : ℕ → ℤ := fun i => L (i + 1) - L i
    let Eδ : ℤ := ∑ i ∈ Finset.range (J - 1), δ i ^ 2
    ∀ t < J,
      (J : ℤ) * L t - S =
        (∑ i ∈ Finset.range t, ((i : ℤ) + 1) * δ i) -
          (∑ i ∈ Finset.Ico t (J - 1), (((J - 1 : ℕ) : ℤ) - (i : ℤ)) * δ i) ∧
      6 * ((J : ℤ) * L t - S) ^ 2 ≤ (J : ℤ) * ((J - 1 : ℕ) : ℤ) * (2 * (J : ℤ) - 1) * Eδ := by
  intro S δ Eδ t ht
  -- Prove exact representation by induction on `J ≥ 1`? Even faster: sum the telescoping `L t - L u` over `u < J`!
  have hrep : (J : ℤ) * L t - S =
      (∑ i ∈ Finset.range t, ((i : ℤ) + 1) * δ i) -
        (∑ i ∈ Finset.Ico t (J - 1), (((J - 1 : ℕ) : ℤ) - (i : ℤ)) * δ i) := by
    have hdiff_Ico : ∀ a b : ℕ, a ≤ b → L b - L a = ∑ i ∈ Finset.Ico a b, δ i := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ r ih =>
        have hIco : Finset.Ico a (a + (r + 1)) = insert (a + r) (Finset.Ico a (a + r)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
        rw [hIco, Finset.sum_insert (by simp)]
        have hstep : L (a + r) - L a = ∑ i ∈ Finset.Ico a (a + r), δ i := ih (Nat.le_add_right a r)
        dsimp only [δ] at hstep ⊢
        rw [show a + (r + 1) = (a + r) + 1 by lia]
        linarith
    have hdiff_lt : ∀ u : ℕ, u ≤ t → L t - L u = ∑ i ∈ Finset.Ico u t, δ i := fun u hu => hdiff_Ico u t hu
    have hdiff_gt : ∀ u : ℕ, t ≤ u → L u - L t = ∑ i ∈ Finset.Ico t u, δ i := fun u hu => hdiff_Ico t u hu
    have hsplit_J : Finset.range J = Finset.range (t + 1) ∪ Finset.Ico (t + 1) J := by
      ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; lia
    have hdisj_J : Disjoint (Finset.range (t + 1)) (Finset.Ico (t + 1) J) :=
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; lia
    have hLHS : (J : ℤ) * L t - S =
        (∑ u ∈ Finset.range (t + 1), (L t - L u)) - ∑ u ∈ Finset.Ico (t + 1) J, (L u - L t) := by
      have hconst : (J : ℤ) * L t = ∑ _u ∈ Finset.range J, L t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [S]
      rw [hconst, ← Finset.sum_sub_distrib, hsplit_J, Finset.sum_union hdisj_J]
      have hneg : (∑ u ∈ Finset.Ico (t + 1) J, (L t - L u)) =
          - ∑ u ∈ Finset.Ico (t + 1) J, (L u - L t) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    -- Swap double sums on `[0, t]` and `[t + 1, J)`:
    have hpart1 : (∑ u ∈ Finset.range (t + 1), (L t - L u)) =
        ∑ i ∈ Finset.range t, ((i : ℤ) + 1) * δ i := by
      have hcongr : (∑ u ∈ Finset.range (t + 1), (L t - L u)) =
          ∑ u ∈ Finset.range (t + 1), ∑ i ∈ Finset.range t, (if u ≤ i then δ i else 0) :=
        Finset.sum_congr rfl fun u hu => by
          have hut : u ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
          rw [hdiff_lt u hut, ← Finset.sum_filter]
          congr 1; ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; tauto
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hit : i < t := Finset.mem_range.mp hi
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.range (t + 1)).filter (fun u => u ≤ i) = Finset.range (i + 1) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range]; lia
      rw [hfilt, Finset.card_range]; push_cast; rfl
    have hpart2 : (∑ u ∈ Finset.Ico (t + 1) J, (L u - L t)) =
        ∑ i ∈ Finset.Ico t (J - 1), (((J - 1 : ℕ) : ℤ) - (i : ℤ)) * δ i := by
      have hcongr : (∑ u ∈ Finset.Ico (t + 1) J, (L u - L t)) =
          ∑ u ∈ Finset.Ico (t + 1) J, ∑ i ∈ Finset.Ico t (J - 1), (if i < u then δ i else 0) :=
        Finset.sum_congr rfl fun u hu => by
          obtain ⟨htu, huJ⟩ := Finset.mem_Ico.mp hu
          rw [hdiff_gt u (by lia), ← Finset.sum_filter]
          congr 1; ext i; simp only [Finset.mem_Ico, Finset.mem_filter]; lia
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hti, hiJ⟩ := Finset.mem_Ico.mp hi
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.Ico (t + 1) J).filter (fun u => i < u) = Finset.Ico (i + 1) J := by
        ext u; simp only [Finset.mem_filter, Finset.mem_Ico]; lia
      rw [hfilt, Nat.card_Ico]
      have hcast : ((J - (i + 1) : ℕ) : ℤ) = ((J - 1 : ℕ) : ℤ) - (i : ℤ) := by lia
      rw [hcast]
    rw [hLHS, hpart1, hpart2]
  refine ⟨hrep, ?_⟩
  -- Rewrite RHS as a single signed sum over `Finset.range (J - 1)` and apply Cauchy–Schwarz!
  set c : ℕ → ℤ := fun i => if i < t then (i : ℤ) + 1 else -(((J - 1 : ℕ) : ℤ) - (i : ℤ))
  have hsingle : (J : ℤ) * L t - S = ∑ i ∈ Finset.range (J - 1), c i * δ i := by
    rw [hrep]
    have hsplit : Finset.range (J - 1) = Finset.range (min t (J - 1)) ∪ Finset.Ico t (J - 1) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; lia
    have hdisj : Disjoint (Finset.range (min t (J - 1))) (Finset.Ico t (J - 1)) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; lia
    have h1 : (∑ i ∈ Finset.range (J - 1), c i * δ i) =
        (∑ i ∈ Finset.range (min t (J - 1)), c i * δ i) +
          ∑ i ∈ Finset.Ico t (J - 1), c i * δ i := by
      rw [hsplit, Finset.sum_union hdisj]
    have hleft : (∑ i ∈ Finset.range (min t (J - 1)), c i * δ i) =
        ∑ i ∈ Finset.range t, ((i : ℤ) + 1) * δ i := by
      rcases le_or_gt t (J - 1) with hle | hgt
      · rw [min_eq_left hle]
        exact Finset.sum_congr rfl fun i hi => by
          have hit : i < t := Finset.mem_range.mp hi; simp [c, hit]
      · have ht_eq : t = J - 1 := by lia
        subst ht_eq; rw [min_self]
        exact Finset.sum_congr rfl fun i hi => by
          have hit : i < J - 1 := Finset.mem_range.mp hi; simp [c, hit]
    have hright : (∑ i ∈ Finset.Ico t (J - 1), c i * δ i) =
        - ∑ i ∈ Finset.Ico t (J - 1), (((J - 1 : ℕ) : ℤ) - (i : ℤ)) * δ i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        have hnot : ¬ i < t := Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1
        simp only [c, hnot, ↓reduceIte]; ring
    rw [h1, hleft, hright]; ring
  have hcs := finset_cauchy_schwarz_Z (Finset.range (J - 1)) c δ
  rw [← hsingle] at hcs
  -- Bound `∑_{i < J - 1} (c i)^2 ≤ ∑_{i < J - 1} (i + 1)^2 = (J - 1) J (2J - 1) / 6`!
  -- Wait: for `i < t`, `c i = i + 1` (distinct values in `1..t`), and for `t ≤ i < J - 1`,
  -- `|c i| = (J - 1) - i` (distinct values in `1..(J - 1 - t)`).
  -- Since `t + (J - 1 - t) = J - 1`, `∑_{i < t} (i + 1)^2 + ∑_{j < J - 1 - t} (j + 1)^2 ≤ ∑_{i < J - 1} (i + 1)^2`!
  have hc_sq : 6 * (∑ i ∈ Finset.range (J - 1), c i ^ 2) ≤
      (J : ℤ) * ((J - 1 : ℕ) : ℤ) * (2 * (J : ℤ) - 1) := by
    have hsplit : Finset.range (J - 1) = Finset.range (min t (J - 1)) ∪ Finset.Ico t (J - 1) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; lia
    have hdisj : Disjoint (Finset.range (min t (J - 1))) (Finset.Ico t (J - 1)) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; lia
    have hsum1 : (∑ i ∈ Finset.range (J - 1), c i ^ 2) =
        (∑ i ∈ Finset.range (min t (J - 1)), ((i : ℤ) + 1) ^ 2) +
          ∑ i ∈ Finset.Ico t (J - 1), (((J - 1 : ℕ) : ℤ) - (i : ℤ)) ^ 2 := by
      rw [hsplit, Finset.sum_union hdisj]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by
          have hit : i < t := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _)
          simp [c, hit]
      · exact Finset.sum_congr rfl fun i hi => by
          have hnot : ¬ i < t := Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1
          simp only [c, hnot, ↓reduceIte]; ring
    set a := min t (J - 1)
    set b := (J - 1) - a
    have hab : a + b = J - 1 := Nat.add_sub_of_le (min_le_right _ _)
    have hsum2 : (∑ i ∈ Finset.Ico t (J - 1), (((J - 1 : ℕ) : ℤ) - (i : ℤ)) ^ 2) =
        ∑ j ∈ Finset.range b, ((j : ℤ) + 1) ^ 2 := by
      refine Finset.sum_bij (fun i _ => (J - 1) - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; obtain ⟨hti, hiJ⟩ := Finset.mem_Ico.mp hi
        exact Finset.mem_range.mpr (by lia)
      · intro i₁ hi₁ i₂ hi₂ heq
        have := (Finset.mem_Ico.mp hi₁).2; have := (Finset.mem_Ico.mp hi₂).2; lia
      · intro j hj
        have hjb : j < b := Finset.mem_range.mp hj
        refine ⟨(J - 1) - 1 - j, Finset.mem_Ico.mpr ⟨by lia, by lia⟩, by lia⟩
      · intro i hi
        have := (Finset.mem_Ico.mp hi).2
        have hcast : (((J - 1 - 1 - i : ℕ) : ℤ) + 1) = ((J - 1 : ℕ) : ℤ) - (i : ℤ) := by lia
        rw [hcast]
    rw [hsum1, hsum2, mul_add, sum_range_sq_mul_six_Z a, sum_range_sq_mul_six_Z b]
    have hJ1 : ((J - 1 : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hab.symm
    have hJeq : (J : ℤ) = (a : ℤ) + (b : ℤ) + 1 := by
      have : J = J - 1 + 1 := (Nat.sub_add_cancel hJ).symm
      rw [this]; push_cast; linarith
    rw [hJ1, hJeq]
    have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
    have hb0 : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
    have hdiff3 : ((a : ℤ) + (b : ℤ) + 1) * ((a : ℤ) + (b : ℤ)) * (2 * ((a : ℤ) + (b : ℤ) + 1) - 1) -
        ((a : ℤ) * ((a : ℤ) + 1) * (2 * (a : ℤ) + 1) + (b : ℤ) * ((b : ℤ) + 1) * (2 * (b : ℤ) + 1)) =
        6 * (a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ) + 1) := by ring
    have hpos3 : (0 : ℤ) ≤ 6 * (a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ) + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hb0) (by linarith)
    linarith
  have hE_nn : 0 ≤ Eδ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hc_sq hE_nn
  linarith

/-- **Direct `H3` Fixed-Arm Newton Energy Witness Deviation Bridge:**
    On any fixed lower-prime arm `P_low` across a progression `E_t = E₀ + t * Δ` (`0 ≤ t < J`, `J ≥ 1`),
    `exact_step_conservation_and_disjoint_lpf_partition` identifies the step differences with
    `Rel(E_i, Δ) - Blk(E_i, Δ)`, so `E_δ = ∑_{i < J - 1} (Rel_i - Blk_i)^2` controls the worst-case
    witness deviation across the entire cell! -/
theorem fixed_arm_newton_energy_witness_deviation_bound (P_low : Finset ℕ) {E₀ Δ J : ℕ}
    (hJ : 1 ≤ J) (hP : ∀ a ∈ P_low, a + 2 ≤ E₀) :
    let W : ℕ → ℤ := fun t => ((armWinners (E₀ + t * Δ) P_low).card : ℤ)
    let S : ℤ := ∑ t ∈ Finset.range J, W t
    let Eδ : ℤ := ∑ i ∈ Finset.range (J - 1),
      (((stepReleased (E₀ + i * Δ) Δ P_low).card : ℤ) -
        ((stepBlocked (E₀ + i * Δ) Δ P_low).card : ℤ)) ^ 2
    ∀ t < J, 6 * ((J : ℤ) * W t - S) ^ 2 ≤ (J : ℤ) * ((J - 1 : ℕ) : ℤ) * (2 * (J : ℤ) - 1) * Eδ := by
  intro W S Eδ t ht
  have hstep : ∀ i : ℕ, W (i + 1) - W i =
      ((stepReleased (E₀ + i * Δ) Δ P_low).card : ℤ) -
        ((stepBlocked (E₀ + i * Δ) Δ P_low).card : ℤ) := fun i => by
    have hcons := (exact_step_conservation_and_disjoint_lpf_partition
      (E := E₀ + i * Δ) (Δ := Δ) P_low (fun a ha => by have := hP a ha; lia)).2.2
    have hEq : E₀ + (i + 1) * Δ = E₀ + i * Δ + Δ := by ring
    dsimp only [W]; rw [hEq]; exact hcons
  have hEeq : (∑ i ∈ Finset.range (J - 1), (W (i + 1) - W i) ^ 2) = Eδ :=
    Finset.sum_congr rfl fun i _ => by rw [hstep i]
  have hbd := (discrete_newton_derivative_energy_bound W hJ t ht).2
  rwa [hEeq] at hbd

-- ============================================================================
-- Section 3: Exact Cyclic Phase-Arc Residual Pincer (`v19 §3`)
-- ============================================================================

/-- **Exact Cyclic Phase-Arc Residual Pincer (`v19 §3`):**
    For any period `p ≥ 1`, `W : ℕ → ℚ` periodic modulo `p`, stride `h` coprime to `p`,
    and cell length `J = k * p + s` (`s < p`):
    1. Complete periods cancel identically in the signed discrepancy
       `ε = ∑_{j < k*p + s} W(e + h*j) - ((k*p + s) / p) * ∑_{u < p} W(u)`;
    2. Whenever `wLo ≤ W u ≤ wHi` for all `u < p`, `|ε| ≤ s * (p - s) / p * (wHi - wLo)`
       (in particular `ε = 0` when `s = 0`!). -/
theorem clipped_cyclic_phase_arc_residual_pincer (W : ℕ → ℚ) {p h e k s : ℕ} {wLo wHi : ℚ}
    (hp : 1 ≤ p) (hcop : Nat.Coprime h p) (hs : s < p)
    (hper : ∀ u : ℕ, W (u + p) = W u)
    (hbd : ∀ u < p, wLo ≤ W u ∧ W u ≤ wHi) :
    let ε : ℚ := (∑ j ∈ Finset.range (k * p + s), W (e + h * j)) -
      (((k * p + s : ℕ) : ℚ) / (p : ℚ)) * (∑ u ∈ Finset.range p, W u)
    ε = (∑ j ∈ Finset.range s, W (e + h * j)) -
      ((s : ℚ) / (p : ℚ)) * (∑ u ∈ Finset.range p, W u) ∧
    |ε| ≤ ((s : ℚ) * ((p - s : ℕ) : ℚ) / (p : ℚ)) * (wHi - wLo) := by
  intro ε
  have hp_pos : 0 < p := by lia
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos
  have hW_mod : ∀ u : ℕ, W u = W (u % p) := fun u => by
    have hmul_per : ∀ q r : ℕ, W (r + q * p) = W r := fun q r => by
      induction q with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
    have hdiv := Nat.div_add_mod u p
    conv_lhs => rw [← hdiv, add_comm, mul_comm]
    exact hmul_per (u / p) (u % p)
  have hfull_period : ∀ e₀ : ℕ, (∑ j ∈ Finset.range p, W (e₀ + h * j)) =
      ∑ u ∈ Finset.range p, W u := fun e₀ => by
    refine Finset.sum_bij (fun j _ => (e₀ + h * j) % p) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
    · intro j₁ hj₁ j₂ hj₂ hmod
      have h1 : j₁ < p := Finset.mem_range.mp hj₁
      have h2 : j₂ < p := Finset.mem_range.mp hj₂
      have hmeq : e₀ + h * j₁ ≡ e₀ + h * j₂ [MOD p] := hmod
      have hsub : h * j₁ ≡ h * j₂ [MOD p] := Nat.ModEq.add_left_cancel' e₀ hmeq
      have hj_eq : j₁ ≡ j₂ [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop.symm hsub
      exact (Nat.mod_eq_of_lt h1).symm.trans (Eq.trans hj_eq (Nat.mod_eq_of_lt h2))
    · intro u hu
      have hu_lt : u < p := Finset.mem_range.mp hu
      -- Since `gcd(h, p) = 1`, `j ↦ (e₀ + h * j) % p` is an injective map from `range p` to `range p`, hence surjective!
      have hinj : Set.InjOn (fun j => (e₀ + h * j) % p) (Finset.range p : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ hmod
        have h1 : j₁ < p := Finset.mem_range.mp hj₁
        have h2 : j₂ < p := Finset.mem_range.mp hj₂
        have hsub : h * j₁ ≡ h * j₂ [MOD p] := Nat.ModEq.add_left_cancel' e₀ hmod
        have hj_eq : j₁ ≡ j₂ [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop.symm hsub
        exact (Nat.mod_eq_of_lt h1).symm.trans (Eq.trans hj_eq (Nat.mod_eq_of_lt h2))
      have himg : (Finset.range p).image (fun j => (e₀ + h * j) % p) = Finset.range p := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
        · rw [Finset.card_image_of_injOn hinj]
      have humem : u ∈ (Finset.range p).image (fun j => (e₀ + h * j) % p) := himg.symm ▸ hu
      obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp humem
      exact ⟨j, hj, hju⟩
    · intro j _; exact hW_mod (e₀ + h * j)
  have hblocks : (∑ j ∈ Finset.range (k * p), W (e + h * j)) =
      (k : ℚ) * ∑ u ∈ Finset.range p, W u := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hshift : (∑ x ∈ Finset.range p, W (e + h * (m * p + x))) =
          ∑ x ∈ Finset.range p, W ((e + h * (m * p)) + h * x) :=
        Finset.sum_congr rfl fun x _ => by congr 1; ring
      rw [hshift, hfull_period]; push_cast; ring
  have htail_shift : (∑ j ∈ Finset.range s, W (e + h * (k * p + j))) =
      ∑ j ∈ Finset.range s, W (e + h * j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hW_mod (e + h * (k * p + j)), hW_mod (e + h * j)]
    congr 1
    have hmul : e + h * (k * p + j) = (e + h * j) + (h * k) * p := by ring
    rw [hmul, Nat.add_mul_mod_self_right]
  have hε_eq : ε = (∑ j ∈ Finset.range s, W (e + h * j)) -
      ((s : ℚ) / (p : ℚ)) * (∑ u ∈ Finset.range p, W u) := by
    dsimp only [ε]
    rw [Finset.sum_range_add, hblocks, htail_shift]
    push_cast
    have hdiv : ((k : ℚ) * (p : ℚ) + (s : ℚ)) / (p : ℚ) = (k : ℚ) + (s : ℚ) / (p : ℚ) := by
      field_simp [hpQ.ne']
    rw [hdiv]; ring
  refine ⟨hε_eq, ?_⟩
  -- Rewrite full period sum using the exact same orbit `j ↦ e + h * j` and split at `s < p`!
  have hfull_split : (∑ u ∈ Finset.range p, W u) =
      (∑ j ∈ Finset.range s, W (e + h * j)) + ∑ j ∈ Finset.Ico s p, W (e + h * j) := by
    rw [← hfull_period e]
    have hu : Finset.range s ∪ Finset.Ico s p = Finset.range p := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; lia
    have hd : Disjoint (Finset.range s) (Finset.Ico s p) :=
      Finset.disjoint_left.mpr fun j h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; lia
    rw [← Finset.sum_union hd, hu]
  set S_in : ℚ := ∑ j ∈ Finset.range s, W (e + h * j)
  set S_out : ℚ := ∑ j ∈ Finset.Ico s p, W (e + h * j)
  have hW_bd_j : ∀ j : ℕ, wLo ≤ W (e + h * j) ∧ W (e + h * j) ≤ wHi := fun j => by
    rw [hW_mod]; exact hbd _ (Nat.mod_lt _ hp_pos)
  have hSin_lo : (s : ℚ) * wLo ≤ S_in := by
    calc (s : ℚ) * wLo = ∑ _j ∈ Finset.range s, wLo := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ S_in := Finset.sum_le_sum fun j _ => (hW_bd_j j).1
  have hSin_hi : S_in ≤ (s : ℚ) * wHi := by
    calc S_in ≤ ∑ _j ∈ Finset.range s, wHi := Finset.sum_le_sum fun j _ => (hW_bd_j j).2
      _ = (s : ℚ) * wHi := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hSout_lo : ((p - s : ℕ) : ℚ) * wLo ≤ S_out := by
    calc ((p - s : ℕ) : ℚ) * wLo = ∑ _j ∈ Finset.Ico s p, wLo := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ S_out := Finset.sum_le_sum fun j _ => (hW_bd_j j).1
  have hSout_hi : S_out ≤ ((p - s : ℕ) : ℚ) * wHi := by
    calc S_out ≤ ∑ _j ∈ Finset.Ico s p, wHi := Finset.sum_le_sum fun j _ => (hW_bd_j j).2
      _ = ((p - s : ℕ) : ℚ) * wHi := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hε_factor : ε = (((p - s : ℕ) : ℚ) * S_in - (s : ℚ) * S_out) / (p : ℚ) := by
    rw [hε_eq, hfull_split]
    have hps : ((p - s : ℕ) : ℚ) = (p : ℚ) - (s : ℚ) := by exact_mod_cast Nat.cast_sub hs.le
    rw [hps]; field_simp [hpQ.ne']; ring
  rw [hε_factor, abs_le]
  have hs0 : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
  have hps0 : (0 : ℚ) ≤ ((p - s : ℕ) : ℚ) := Nat.cast_nonneg (p - s)
  constructor
  · rw [div_mul_eq_mul_div, ← neg_div, div_le_div_iff_of_pos_right hpQ]
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpQ]
    nlinarith

-- ============================================================================

#print axioms abel_sum_le_of_boundary_atom_upper_Q
#print axioms cubic_R2_resonant_self_header_cap
#print axioms cubic_R2_goldbach_of_boundary_atom_abel_envelope
#print axioms reserve_second_moment_zero_avoidance_escape
#print axioms fixed_center_energy_floor_and_coupled_late_split
#print axioms integer_balanced_second_moment_floor
#print axioms physical_bisection_centered_variance_split
#print axioms discrete_newton_derivative_energy_bound
#print axioms fixed_arm_newton_energy_witness_deviation_bound
#print axioms clipped_cyclic_phase_arc_residual_pincer

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BoundaryAtomAbelAndReserveEnergy
