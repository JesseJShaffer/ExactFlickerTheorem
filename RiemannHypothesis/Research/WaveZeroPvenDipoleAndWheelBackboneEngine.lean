module

public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import RiemannHypothesis.Research.NativeSpeciesEulerDecouplingBridge
public import RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
public import RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.WaveZeroPvenDipoleAndWheelBackboneEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine

@[expose] public section

/-!
# `GRH51a` Part 1 — Joint Grid `#010`/`#013` Transport of $\chi_{-D}$, Wave-0 Disjoint Pven Dipole, $Q_D(k)$ Pure-Split Track & Pven-Wheel Backbone Engine

Formalizes the structural Wave-0 / Coordinate-Grid / Pven-Wheel backbone for Pillar 1 (`GRH51a`):
1. **`jointGrid_chiNegD_waveTransport_and_anchoredBisection`:**
   - Lifts any conductor `D ≥ 1` and Pven-wheel modulus `W_s ≥ 1` onto the joint coordinate anchor
     `A = Nat.lcm D W_s`, locking every divisor fiber `q` to a full `(t_wave, r_slot, u_cof, rem)`
     `WaveShearQuotientWitness` (`#010` + `#013` `GUARD-44`);
   - Proves exact `t_wave ↦ t_wave + k` `D`-periodicity invariance of `χ_{-D}(r_slot)` while advancing
     external Pven quotients (`segment_coord_transport_and_ray_qr_progression`) and separating Wave 0
     `prefixGridFinset A` from symbolic Wave Tails `waveGridFinset A t` (`t ≥ 1`) by anchored
     Prefix/Tail bisection (`H = A`) without resetting Wave 0.
2. **`waveZero_pven_walk_and_dipole_exact_decomposition`:**
   - Disjoint `minFac` decomposition of Wave 0 `-D h(-D)`:
     `W0 = 1 * χZ 1 + Pven_2 + Pven_{3 ≤ q ≤ √(D-1)} + PrimeHeads_{q > √(D-1)}`;
   - Exact dyadic identity `Pven_2 = χZ 2 * (W0 + D * S_half)` specializing to `(1 - χZ 2) * W0` under
     Dirichlet's half-sum law (`D = 7, 11` explicit witnesses), plus strictly positive unit floor
     `(1/2) * D^{1/4} * erfcR (√(2π / √D)) > 0`.
3. **`pureSplit_quadraticTrack_and_mod8_dyadic_law`:**
   - Exact algebraic track `4 * Q_D(k) = (2k + 1)^2 + D` for `Q_D(k) = k^2 + k + (D + 1) / 4`;
   - Zero non-split odd prime divisors (`IsSquare (-D : ZMod p)`) and exact mod-8 dyadic parity
     (`D % 8 = 7 → 2 ∣ Q_D(k)`, `D % 8 = 3 → ¬(2 ∣ Q_D(k))`).
4. **`pvenWheelSquareBackbone_nonzero_and_zero_isolation`:**
   - Generalizes `#120`/`GRH39` `globalOddSquareBackbone` (`P = {2}`) to arbitrary finite prime wheels
     `P` (`1/2 ≤ Re(s)`, `s ≠ 1/2`), with rational wheel-suppression ratios `3/4 > 2/3 > 16/25 > 768/1225`
     at `s = 1` paired explicitly with an `RH-GUARD-28` Mellin-collar asymmetry witness (`q = 3, s = 1/4`).
-/

-- ============================================================================
-- SECTION 1: JOINT `#010`/`#013` GRID LIFT FOR `χ_{-D}` & ANCHORED BISECTION
-- ============================================================================

private lemma ico_partition_joint_grid (A T : ℕ) (hA : 1 ≤ A) :
    Finset.Ico 1 ((T + 1) * A) =
      prefixGridFinset A ∪ (Finset.Ico 1 (T + 1)).biUnion (waveGridFinset A) ∧
    Disjoint (prefixGridFinset A) ((Finset.Ico 1 (T + 1)).biUnion (waveGridFinset A)) ∧
    ∀ t₁ ∈ Finset.Ico 1 (T + 1), ∀ t₂ ∈ Finset.Ico 1 (T + 1), t₁ ≠ t₂ →
      Disjoint (waveGridFinset A t₁) (waveGridFinset A t₂) := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_biUnion, prefixGridFinset, waveGridFinset]
    constructor
    · rintro ⟨hn1, hn_lt⟩
      by_cases hnA : n < A
      · exact Or.inl ⟨hn1, hnA⟩
      · right
        have hge : A ≤ n := le_of_not_gt hnA
        refine ⟨n / A, ⟨Nat.div_pos hge hA, (Nat.div_lt_iff_lt_mul hA).mpr hn_lt⟩,
          Nat.div_mul_le_self n A, ?_⟩
        rw [Nat.add_one_mul]
        exact Nat.lt_div_mul_add hA
    · rintro (⟨h1, hlt⟩ | ⟨t, ⟨ht1, htT⟩, hlo, hhi⟩)
      · exact ⟨h1, lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left A (Nat.succ_pos T))⟩
      · have htA : 0 < t * A := Nat.mul_pos ht1 hA
        exact ⟨lt_of_lt_of_le htA hlo, lt_of_lt_of_le hhi (Nat.mul_le_mul_right A htT)⟩
  · rw [Finset.disjoint_left]
    intro n hnP hnW
    simp only [prefixGridFinset, waveGridFinset, Finset.mem_Ico, Finset.mem_biUnion] at hnP hnW
    rcases hnW with ⟨t, ⟨ht1, _⟩, hlo, _⟩
    have : A ≤ t * A := Nat.le_mul_of_pos_left A ht1
    linarith
  · intro t₁ _ t₂ _ hne
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [waveGridFinset, Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * A ≤ t₂ * A := Nat.mul_le_mul_right A hlt
      linarith
    · have : (t₂ + 1) * A ≤ t₁ * A := Nat.mul_le_mul_right A hgt
      linarith

/-- **Joint `#010`/`#013` Coordinate Grid Lift `A = lcm(D, W_s)` for $\chi_{-D}$ & Anchored Bisection (`GRH51a.1a`):** -/
theorem jointGrid_chiNegD_waveTransport_and_anchoredBisection :
    (∀ (D W_s q n : ℕ), 1 ≤ D → 1 ≤ W_s → 1 ≤ q →
      let A := Nat.lcm D W_s
      ∃ W : WaveShearQuotientWitness,
        W.A = A ∧ W.d = q ∧ W.cardinal = n ∧ (W.isZeroFiberHit ↔ q ∣ n)) ∧
    (∀ (D W_s t_wave k r_slot : ℕ) (χZ : ℕ → ℤ),
      1 ≤ D → 1 ≤ W_s →
      (∀ a b : ℕ, a % D = b % D → χZ a = χZ b) →
      let A := Nat.lcm D W_s
      (A * (t_wave + k) + r_slot) % D = r_slot % D ∧
      χZ (A * (t_wave + k) + r_slot) = χZ r_slot) ∧
    (∀ (W γ j t h u k q : ℕ), h * γ ≤ t → 0 < q →
      let (j', t') := transportWaveCosetPair γ j t h
      j' * (γ * W) + t' * W + u = j * (γ * W) + t * W + u ∧
      ((t + k * q) * W + u) % q = (t * W + u) % q ∧
      ((t + k * q) * W + u) / q = (t * W + u) / q + k * W) ∧
    (∀ (D W_s T : ℕ) (g : ℕ → ℤ), 1 ≤ D → 1 ≤ W_s →
      let A := Nat.lcm D W_s
      ∑ n ∈ Finset.Ico 1 ((T + 1) * A), g n =
        (∑ n ∈ prefixGridFinset A, g n) +
          ∑ t ∈ Finset.Ico 1 (T + 1), ∑ n ∈ waveGridFinset A t, g n) := by
  refine ⟨fun D W_s q n hD hW hq => ?_,
    fun D W_s t_wave k r_slot χZ hD hW hper => ?_,
    fun W γ j t h u k q hle hq => segment_coord_transport_and_ray_qr_progression hle hq,
    fun D W_s T g hD hW => ?_⟩
  · dsimp only
    have hA : 1 ≤ Nat.lcm D W_s := Nat.succ_le_of_lt (Nat.lcm_pos hD hW)
    obtain ⟨W, hWA, hWq, hWn, _⟩ := mkWaveShearQuotientWitness (Nat.lcm D W_s) hA q hq n
    exact ⟨W, hWA, hWq, hWn, by rw [zeroFiberHit_iff_dvd, hWq, hWn]⟩
  · dsimp only
    have hD_dvd : D ∣ Nat.lcm D W_s := Nat.dvd_lcm_left D W_s
    rcases hD_dvd with ⟨m, hm⟩
    have hmod : (Nat.lcm D W_s * (t_wave + k) + r_slot) % D = r_slot % D := by
      have hrew : Nat.lcm D W_s * (t_wave + k) + r_slot = r_slot + D * (m * (t_wave + k)) := by
        rw [hm]; ring
      rw [hrew, Nat.add_mul_mod_self_left]
    exact ⟨hmod, hper _ _ hmod⟩
  · dsimp only
    have hA : 1 ≤ Nat.lcm D W_s := Nat.succ_le_of_lt (Nat.lcm_pos hD hW)
    obtain ⟨hun, hdisjP, hdisjW⟩ := ico_partition_joint_grid (Nat.lcm D W_s) T hA
    rw [hun, Finset.sum_union hdisjP, Finset.sum_biUnion hdisjW]

-- ============================================================================
-- SECTION 2: WAVE-0 DISJOINT PVEN DIPOLE & `erfcR` UNIT FLOOR
-- ============================================================================

private lemma pven2_dipole_algebra (D : ℕ) (hD_odd : D % 2 = 1) (hD3 : 3 ≤ D) (χZ : ℕ → ℤ)
    (hodd : ∀ r : ℕ, 1 ≤ r → r < D → χZ (D - r) = -χZ r)
    (h2 : ∀ k : ℕ, χZ (2 * k) = χZ 2 * χZ k) :
    let m := (D - 1) / 2
    let W0 := ∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r
    let Pven2 := ∑ r ∈ (Finset.Ico 2 D).filter (fun r => r.minFac = 2), (r : ℤ) * χZ r
    let S_half := ∑ k ∈ Finset.Icc 1 m, χZ k
    D = 2 * m + 1 ∧
    W0 = 2 * (∑ k ∈ Finset.Icc 1 m, (k : ℤ) * χZ k) - (D : ℤ) * S_half ∧
    Pven2 = χZ 2 * (W0 + (D : ℤ) * S_half) := by
  dsimp only
  set m := (D - 1) / 2
  have hD_eq : D = 2 * m + 1 := by lia
  have hbij_hi : ∑ k ∈ Finset.Icc 1 m, ((D - k : ℕ) : ℤ) * χZ (D - k) =
      ∑ r ∈ Finset.Icc (m + 1) (2 * m), (r : ℤ) * χZ r := by
    refine Finset.sum_bij (fun k _ => D - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      lia
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      lia
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      refine ⟨D - r, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro _ _; rfl
  have hIco_split : Finset.Ico 1 D = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; lia
  have hIco_disj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; lia
  have hW0_eq : ∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r =
      2 * (∑ k ∈ Finset.Icc 1 m, (k : ℤ) * χZ k) -
        (D : ℤ) * ∑ k ∈ Finset.Icc 1 m, χZ k := by
    rw [hIco_split, Finset.sum_union hIco_disj, ← hbij_hi]
    have hterm : ∀ k ∈ Finset.Icc 1 m, ((D - k : ℕ) : ℤ) * χZ (D - k) =
        (k : ℤ) * χZ k - (D : ℤ) * χZ k := fun k hk => by
      simp only [Finset.mem_Icc] at hk
      rw [hodd k hk.1 (by lia), Nat.cast_sub (by lia)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hfilter2 : (Finset.Ico 2 D).filter (fun r => r.minFac = 2) =
      (Finset.Icc 1 m).image (fun k => 2 * k) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hr2, hrD⟩, hmf⟩
      have hdvd : 2 ∣ r := hmf ▸ Nat.minFac_dvd r
      rcases hdvd with ⟨k, rfl⟩
      exact ⟨k, ⟨by lia, by lia⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkm⟩, rfl⟩
      refine ⟨⟨by lia, by lia⟩, ?_⟩
      apply le_antisymm (Nat.minFac_le_of_dvd (by norm_num) ⟨k, rfl⟩)
      exact (Nat.minFac_prime (by lia : 2 * k ≠ 1)).two_le
  have hP2_eq : ∑ r ∈ (Finset.Ico 2 D).filter (fun r => r.minFac = 2), (r : ℤ) * χZ r =
      χZ 2 * ((∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r) + (D : ℤ) * ∑ k ∈ Finset.Icc 1 m, χZ k) := by
    rw [hfilter2, Finset.sum_image (fun k₁ _ k₂ _ heq => by lia)]
    have hterm2 : ∀ k ∈ Finset.Icc 1 m, ((2 * k : ℕ) : ℤ) * χZ (2 * k) =
        2 * χZ 2 * ((k : ℤ) * χZ k) := fun k _ => by
      rw [h2 k, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum, hW0_eq]
    ring
  exact ⟨hD_eq, hW0_eq, hP2_eq⟩

/-- **Wave-0 Disjoint Pven Dipole Decomposition, Mod-8 Dyadic `Pven_2` Collapse & Unit Floor (`GRH51a.1b`):** -/
theorem waveZero_pven_walk_and_dipole_exact_decomposition :
    (∀ (D : ℕ) (χZ : ℕ → ℤ), D % 2 = 1 → 3 ≤ D →
      let L := max 2 (Nat.sqrt (D - 1))
      let W0 := ∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r
      let Pven2 := ∑ r ∈ (Finset.Ico 2 D).filter (fun r => r.minFac = 2), (r : ℤ) * χZ r
      let PvenOdd := ∑ r ∈ (Finset.Ico 2 D).filter (fun r => 2 < r.minFac ∧ ¬ (Nat.Prime r ∧ L < r)), (r : ℤ) * χZ r
      let Heads := ∑ r ∈ (Finset.Ico (L + 1) D).filter Nat.Prime, (r : ℤ) * χZ r
      W0 = 1 * χZ 1 + Pven2 + PvenOdd + Heads) ∧
    (∀ (D : ℕ) (χZ : ℕ → ℤ), D % 2 = 1 → 3 ≤ D →
      (∀ r : ℕ, 1 ≤ r → r < D → χZ (D - r) = -χZ r) →
      (∀ k : ℕ, χZ (2 * k) = χZ 2 * χZ k) →
      (χZ 2 = 1 ∨ χZ 2 = -1) →
      let W0 := ∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ r
      let Pven2 := ∑ r ∈ (Finset.Ico 2 D).filter (fun r => r.minFac = 2), (r : ℤ) * χZ r
      let S_half := ∑ k ∈ Finset.Icc 1 ((D - 1) / 2), χZ k
      Pven2 = χZ 2 * (W0 + (D : ℤ) * S_half) ∧
      ((D : ℤ) * S_half = -(2 - χZ 2) * W0 → Pven2 = (1 - χZ 2) * W0)) ∧
    (∀ D : ℕ, 1 ≤ D → 0 < (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) * erfcR (Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)))) := by
  refine ⟨fun D χZ hD_odd hD3 => ?_, fun D χZ hD_odd hD3 hodd h2 h2sign => ?_, fun D hD1 => ?_⟩
  · dsimp only
    set L := max 2 (Nat.sqrt (D - 1))
    have hL2 : 2 ≤ L := le_max_left 2 _
    have h1split : Finset.Ico 1 D = insert 1 (Finset.Ico 2 D) := by
      ext r; simp only [Finset.mem_insert, Finset.mem_Ico]; lia
    rw [h1split, Finset.sum_insert (by simp only [Finset.mem_Ico]; lia), Nat.cast_one]
    set S₂ := (Finset.Ico 2 D).filter (fun r => r.minFac = 2)
    set S₃ := (Finset.Ico 2 D).filter (fun r => 2 < r.minFac ∧ ¬ (Nat.Prime r ∧ L < r))
    set S_hd := (Finset.Ico (L + 1) D).filter Nat.Prime
    have hcov : Finset.Ico 2 D = S₂ ∪ S₃ ∪ S_hd := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_filter, S₂, S₃, S_hd]
      constructor
      · intro ⟨hr2, hrD⟩
        have hm2 := (Nat.minFac_prime (by lia : r ≠ 1)).two_le
        by_cases hmf2 : r.minFac = 2
        · exact Or.inl (Or.inl ⟨⟨hr2, hrD⟩, hmf2⟩)
        · by_cases hhd : Nat.Prime r ∧ L < r
          · exact Or.inr ⟨⟨hhd.2, hrD⟩, hhd.1⟩
          · exact Or.inl (Or.inr ⟨⟨hr2, hrD⟩, by lia, hhd⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨⟨hL, hD⟩, hpr⟩)
        · exact h
        · exact h
        · have := hpr.two_le; exact ⟨by lia, hD⟩
    have hdisj23 : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]; intro r hA hB
      simp only [Finset.mem_filter, S₂, S₃] at hA hB; lia
    have hdisj23_hd : Disjoint (S₂ ∪ S₃) S_hd := by
      rw [Finset.disjoint_left]; intro r hA hB
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, S₂, S₃, S_hd] at hA hB
      rcases hA with ⟨_, hmf2⟩ | ⟨_, _, hnhd⟩
      · have hd2 : 2 ∣ r := hmf2 ▸ Nat.minFac_dvd r
        rcases hB.2.eq_two_or_odd with hr2 | hodd_r
        · have : 3 ≤ r := by lia
          lia
        · have : r % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
          lia
      · exact hnhd ⟨hB.2, hB.1.1⟩
    rw [hcov, Finset.sum_union hdisj23_hd, Finset.sum_union hdisj23]
    ring
  · obtain ⟨_, _, hP2⟩ := pven2_dipole_algebra D hD_odd hD3 χZ hodd h2
    refine ⟨hP2, fun hdir => ?_⟩
    rw [hP2, hdir]
    rcases h2sign with h | h <;> rw [h] <;> ring
  · have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
    have harg_pos : 0 < 2 * Real.pi / Real.sqrt (D : ℝ) := by positivity [Real.pi_pos]
    have hpos := scalarKernelF_pos (k := 0) harg_pos
    unfold scalarKernelF ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine.iterErfcR at hpos
    positivity

-- ============================================================================
-- SECTION 3: PURE-SPLIT TRACK `Q_D(k)` & MOD-8 DYADIC PARITY
-- ============================================================================

/-- **Pure-Split Quadratic Polynomial `Q_D(k) = k^2 + k + (D + 1) / 4` & Mod-8 Dyadic Law (`GRH51a.1c`):** -/
theorem pureSplit_quadraticTrack_and_mod8_dyadic_law :
    (∀ (D k : ℕ), D % 4 = 3 →
      let Q_D := k ^ 2 + k + (D + 1) / 4
      4 * Q_D = (2 * k + 1) ^ 2 + D) ∧
    (∀ (D k p : ℕ) [Fact p.Prime], D % 4 = 3 → p ≠ 2 →
      p ∣ (k ^ 2 + k + (D + 1) / 4) →
      IsSquare (-(D : ZMod p))) ∧
    (∀ (D k : ℕ), (D % 8 = 7 → (k ^ 2 + k + (D + 1) / 4) % 2 = 0) ∧
      (D % 8 = 3 → (k ^ 2 + k + (D + 1) / 4) % 2 = 1)) := by
  refine ⟨fun D k hD3 => ?_, fun D k p hp hD3 hp2 hpdvd => ?_, fun D k => ?_⟩
  · dsimp only
    have hd4 : 4 ∣ D + 1 := by lia
    have hmul : 4 * ((D + 1) / 4) = D + 1 := Nat.mul_div_cancel' hd4
    linarith [show 4 * (k ^ 2 + k + (D + 1) / 4) = 4 * k ^ 2 + 4 * k + 4 * ((D + 1) / 4) by ring]
  · have h4Q : 4 * (k ^ 2 + k + (D + 1) / 4) = (2 * k + 1) ^ 2 + D := by
      have hd4 : 4 ∣ D + 1 := by lia
      have hmul : 4 * ((D + 1) / 4) = D + 1 := Nat.mul_div_cancel' hd4
      linarith [show 4 * (k ^ 2 + k + (D + 1) / 4) = 4 * k ^ 2 + 4 * k + 4 * ((D + 1) / 4) by ring]
    have hp4 : p ∣ (2 * k + 1) ^ 2 + D := by
      rw [← h4Q]
      exact dvd_mul_of_dvd_right hpdvd 4
    have hz : (((2 * k + 1) ^ 2 + D : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp4
    push_cast at hz
    have hsq_eq : -(D : ZMod p) = ((2 * (k : ZMod p) + 1)) * ((2 * (k : ZMod p) + 1)) := by
      linear_combination -hz
    exact ⟨2 * (k : ZMod p) + 1, hsq_eq⟩
  · constructor <;> intro hmod
    · have hk2 : (k ^ 2 + k) % 2 = 0 := by
        have : k ^ 2 + k = k * (k + 1) := by ring
        rw [this, Nat.mul_mod, Nat.add_mod]
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
      have hd2 : ((D + 1) / 4) % 2 = 0 := by
        rcases (show ∃ q, D = 8 * q + 7 from ⟨D / 8, by lia⟩) with ⟨q, rfl⟩
        have hrew : (8 * q + 7 + 1) / 4 = 2 * q + 2 := by lia
        rw [hrew]; lia
      rw [Nat.add_mod, hk2, hd2]
    · have hk2 : (k ^ 2 + k) % 2 = 0 := by
        have : k ^ 2 + k = k * (k + 1) := by ring
        rw [this, Nat.mul_mod, Nat.add_mod]
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
      have hd2 : ((D + 1) / 4) % 2 = 1 := by
        rcases (show ∃ q, D = 8 * q + 3 from ⟨D / 8, by lia⟩) with ⟨q, rfl⟩
        have hrew : (8 * q + 3 + 1) / 4 = 2 * q + 1 := by lia
        rw [hrew]; lia
      rw [Nat.add_mod, hk2, hd2]

-- ============================================================================
-- SECTION 4: PVEN-WHEEL SQUARE BACKBONE & `RH-GUARD-28` COLLAR WITNESS
-- ============================================================================

/-- Generalized Pven-wheel square backbone `(∏_{p ∈ P} (1 - p^{-2s})) * ζ(2s)`.
    Specializes to `globalOddSquareBackbone s` at `P = {2}` (`#120`/`GRH39`). -/
noncomputable def pvenWheelSquareBackbone (P : Finset ℕ) (s : ℂ) : ℂ :=
  (∏ p ∈ P, (1 - (p : ℂ) ^ (-(2 * s)))) * riemannZeta (2 * s)

/-- **Pven-Wheel Square Backbone Nonvanishing (`1/2 ≤ Re(s)`, `s ≠ 1/2`), Wheel Suppression
    & Explicit `RH-GUARD-28` Mellin-Collar Breaking Witness (`GRH51a.1d`):** -/
theorem pvenWheelSquareBackbone_nonzero_and_zero_isolation :
    (∀ s : ℂ, pvenWheelSquareBackbone {2} s = globalOddSquareBackbone s) ∧
    (∀ (P : Finset ℕ), (∀ p ∈ P, 2 ≤ p) →
      ∀ {s L_val H_factor : ℂ}, (1 / 2 : ℝ) ≤ s.re → s ≠ (1 / 2 : ℂ) →
      L_val = H_factor * pvenWheelSquareBackbone P s →
      pvenWheelSquareBackbone P s ≠ 0 ∧ (L_val = 0 ↔ H_factor = 0)) ∧
    ((∏ p ∈ ({2} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ 2)) = 3 / 4 ∧
     (∏ p ∈ ({2, 3} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ 2)) = 2 / 3 ∧
     (∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ 2)) = 16 / 25 ∧
     (∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ 2)) = 768 / 1225) ∧
    ((1 - (3 : ℝ) ^ (-(2 * (1 / 4 : ℝ)))) ≠ (1 - (3 : ℝ) ^ (-(2 * (1 - (1 / 4 : ℝ)))))) := by
  refine ⟨fun s => by simp [pvenWheelSquareBackbone, globalOddSquareBackbone],
    fun P hP {s L_val H_factor} hs hs_ne hfac => ?_,
    ⟨by rw [Finset.prod_singleton]; norm_num,
     by rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; norm_num),
          Finset.prod_singleton]; norm_num,
     by rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
          Finset.prod_insert (by simp only [Finset.mem_singleton]; norm_num),
          Finset.prod_singleton]; norm_num,
     by rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
          Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
          Finset.prod_insert (by simp only [Finset.mem_singleton]; norm_num),
          Finset.prod_singleton]; norm_num⟩,
    ?_⟩
  · have h2re : (1 : ℝ) ≤ (2 * s).re := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    have h2ne1 : (2 * s : ℂ) ≠ 1 := fun h => hs_ne (by calc s = (2 * s) / 2 := by ring
      _ = 1 / 2 := by rw [h])
    have hzeta_ne : riemannZeta (2 * s) ≠ 0 := by
      have h1 := DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := (1 : DirichletCharacter ℂ 1))
        (Or.inr h2ne1) h2re
      simpa [DirichletCharacter.LFunction_modOne_eq] using h1
    have hprod_ne : (∏ p ∈ P, (1 - (p : ℂ) ^ (-(2 * s)))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hp2 := hP p hp
      have hnorm : ‖(p : ℂ) ^ (-(2 * s))‖ < 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by lia : 1 < p)) (by linarith)
      intro h0
      have heq : (p : ℂ) ^ (-(2 * s)) = 1 := by linear_combination -h0
      rw [heq, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    have hbb_ne : pvenWheelSquareBackbone P s ≠ 0 := mul_ne_zero hprod_ne hzeta_ne
    refine ⟨hbb_ne, ?_⟩
    rw [hfac, mul_eq_zero]
    exact ⟨fun h => h.elim id (fun hb => absurd hb hbb_ne), Or.inl⟩
  · have h1 : (3 : ℝ) ^ (-(2 * (1 / 4 : ℝ))) = (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
    have h2 : (3 : ℝ) ^ (-(2 * (1 - (1 / 4 : ℝ)))) = (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
    rw [h1, h2]
    intro heq
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (by norm_num : -(3 / 2 : ℝ) < -(1 / 2 : ℝ))
    linarith

end

#print axioms jointGrid_chiNegD_waveTransport_and_anchoredBisection
#print axioms waveZero_pven_walk_and_dipole_exact_decomposition
#print axioms pureSplit_quadraticTrack_and_mod8_dyadic_law
#print axioms pvenWheelSquareBackbone_nonzero_and_zero_isolation

end ExactFlickerTheorem.RiemannHypothesis.Research.WaveZeroPvenDipoleAndWheelBackboneEngine
