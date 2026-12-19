import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.AdaptiveEvenGeodeRelayCapstone
import Goldbach.Research.OptionCThreeBurners.Burner1_QuadraticFlickerFourthRootExactSpeciesAndShortWaveBridge
import Goldbach.Research.LegendreFirstOwner.LegendreTightSubadditivityResidualSpeciesAndShafferOuroborosBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode.KuramaMaximalHeadReleaseAndFourthRootSpillBridge

open scoped BigOperators
open Finset
open ExactFlickerTheorem.Research.FirstWave
open ExactFlickerTheorem.Research.LegendreM7
open ExactFlickerTheorem.Research.LegendreCubeLPFGeode
open ExactFlickerTheorem.Research.Park01Legendre942
open ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_QuadraticFlickerFourthRootExactSpeciesAndShortWaveBridge
  (shafferQ sqOnsetCount strictRepeatedPulse fourthRootFP1_3x fourthRootFP1_3x_eq_three_mul_prime)
open ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreTightSubadditivityResidualSpeciesAndShafferOuroborosBridge
  (shafferF4)

section

/-!
# Burner 5A (`v3.90.0` Neon Path 19, `0 ℝ/ℂ`) — Kurama Ninth Tail: Maximal Admissible Head Release (`Tail 9.3`) & Fixed-Degree Fourth-Root Spill Identity (`Tail 9.4`)

Pure-discrete `ℕ / ℤ / ℚ` additive companion to `AdaptiveEvenGeodeRelayCapstone.lean` (`0 ℝ/ℂ`,
`0` forbidden tokens, `0 Classical.choose`, `LAW-1`–`LAW-5` clean), formalizing `W5` of
`NeonPath19SymbolicFrontierLab_v390`:

1. **Maximal Admissible Head Release (`Tail 9.3`):**
   - Defines `maxAdmissibleHead n h := min (3 * (genPrimorial n).sqrt) (scanCut n h)`.
   - Proves admissibility (`≤ 3 * W.sqrt ∧ ≤ scanCut n h`) and monotonicity against ANY admissible
     head `y ≤ maxAdmissibleHead n h` via `step_release` and `shield_spill_exact`, saving exact
     `releaseCount` units of spill (`Stage 3: 37 → 42`, `Stage 4: 117 → 144`, `Stage 5: 412 → 519`).
   - Certifies `shieldPass_and_troughPass_of_maxAdmissibleHead`: clearing troughs at `Y_*` immediately
     discharges BOTH `ShieldPass n h` and `TroughPass n h`!
2. **Universal Screened Fourth-Root Prime Selector (`fourthRootScreenedPhi v c`):**
   - Defines `fourthRootScreenedPhi v c := if headClearPred v c then fourthRootFP1_3x c else 0`.
   - Constructively proves (`0 Classical.choose`, via `Nat.exists_infinite_primes` + `Finset.min'`)
     that for EVERY `v, c : ℕ` with `2 ≤ c`, `v < c`, and `c < (v + 1)^4`,
     `fourthRootScreenedPhi v c = if c.Prime then 3 else 0`!
3. **Fixed-Degree Fourth-Root Cofactor Spill Identity (`Tail 9.4`):**
   - Pulls `fourthRootScreenedPhi` directly through `cap_bounds` (`y < b < (y + 1)^2 ≤ (y.sqrt + 1)^4`)
     and `spill_indicator_sum` to prove unconditionally for ALL stages `n ≥ 2`:
     `3 * (shieldSpill W t h q z y : ℤ) = ∑ v ∈ Cap2Set W t h q z y, fourthRootScreenedPhi y.sqrt v.2.2`,
     and specializes directly to `3 * (spill4 n 2 t : ℤ)` — eliminating unbounded `depthSchedule n` growth!
4. **Stage 7 `b = 31,367,009 = 23·29·31·37·41` Regression Witness:**
   - Proves `shafferF4 5 = 1` (showing why raw unscreened degree-4 `F_4` leaks rank-5 `31,367,009`),
     while fourth-root `v = Nat.sqrt 6147 = 78` catches `23 ≤ 78` immediately (`fourthRootScreenedPhi 78 31367009 = 0`)!
-/

/-! ## Section 1: Maximal Admissible Head Release (`Tail 9.3`) -/

/-- Maximal admissible stage head `Y_* = min(3 * ⌊√W⌋, scanCut n h)` inside `TroughPass / ShieldPass`. -/
def maxAdmissibleHead (n h : ℕ) : ℕ :=
  min (3 * (genPrimorial n).sqrt) (scanCut n h)

theorem maxAdmissibleHead_admissible (n h : ℕ) :
    maxAdmissibleHead n h ≤ 3 * (genPrimorial n).sqrt ∧
    maxAdmissibleHead n h ≤ scanCut n h :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- **HEADLINE 1A — Exact Release Balance at Maximal Admissible Head `Y_*` (`step_release`):**
    Upgrading from any admissible head `y ≤ Y_*` to `Y_* = maxAdmissibleHead n h` lowers
    BOTH `wideSpill` and `shieldSpill` by exact `releaseCount` units! -/
theorem wideSpill_maxAdmissibleHead_add_release (n t h : ℕ) {y : ℕ}
    (hy : y ≤ maxAdmissibleHead n h) :
    let W := genPrimorial n
    let q := genPrimeAt (n + 1)
    let z := scanCut n h
    let Y := maxAdmissibleHead n h
    wideSpill W t h q z Y + releaseCount W t h q z y Y = wideSpill W t h q z y ∧
    shieldSpill W t h q z Y + releaseCount W t h q z y Y = shieldSpill W t h q z y := by
  dsimp only
  have hrel := step_release (genPrimorial n) t h (genPrimeAt (n + 1)) (scanCut n h) hy
  refine ⟨hrel, ?_⟩
  rw [shield_spill_exact, shield_spill_exact]
  exact hrel

/-- Monotone spill domination: `maxAdmissibleHead n h` achieves the minimal possible `shieldSpill`
    across ALL admissible heads `y ≤ 3 * W.sqrt ∧ y ≤ scanCut n h`! -/
theorem shieldSpill_maxAdmissibleHead_le (n t h : ℕ) {y : ℕ}
    (hy1 : y ≤ 3 * (genPrimorial n).sqrt) (hy2 : y ≤ scanCut n h) :
    shieldSpill (genPrimorial n) t h (genPrimeAt (n + 1)) (scanCut n h) (maxAdmissibleHead n h) ≤
      shieldSpill (genPrimorial n) t h (genPrimeAt (n + 1)) (scanCut n h) y := by
  have hy : y ≤ maxAdmissibleHead n h := le_min hy1 hy2
  have hbal := (wideSpill_maxAdmissibleHead_add_release n t h hy).2
  linarith

/-- **HEADLINE 1B — `ShieldPass` & `TroughPass` Discharge via Maximal Admissible Head `Y_*`:** -/
theorem shieldPass_and_troughPass_of_maxAdmissibleHead (n h : ℕ)
    (htrough :
      let W := genPrimorial n
      let q := genPrimeAt (n + 1)
      let z := scanCut n h
      let Y := maxAdmissibleHead n h
      ∀ t ∈ freshGaps n h,
        marginTrough (freshGaps n h) (fun i => blockPure W i h) (fun i => shieldSpill W i h q z Y) t →
        shieldSpill W t h q z Y < blockPure W t h) :
    ShieldPass n h ∧ TroughPass n h := by
  have hsp : ShieldPass n h :=
    ⟨maxAdmissibleHead n h, (maxAdmissibleHead_admissible n h).1,
      (maxAdmissibleHead_admissible n h).2, htrough⟩
  exact ⟨hsp, (shield_pass_iff n h).mp hsp⟩

/-- Concrete Stage 3–5 maximal admissible head certifications strictly exceeding `scanY`
    (`Stage 3: 37 < 42`, `Stage 4: 117 < 144`, `Stage 5: 412 < 519`). -/
theorem maxAdmissibleHead_stages_3_to_5 :
    maxAdmissibleHead 3 2 = 42 ∧ scanY 3 2 < maxAdmissibleHead 3 2 ∧
    maxAdmissibleHead 4 2 = 144 ∧ scanY 4 2 < maxAdmissibleHead 4 2 ∧
    maxAdmissibleHead 5 2 = 519 ∧ scanY 5 2 < maxAdmissibleHead 5 2 := by
  have hs3 : (genPrimorial 3).sqrt = 14 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (Nat.le_of_ble_eq_true rfl)))
      (Nat.le_sqrt.mpr (Nat.le_of_ble_eq_true rfl))
  have hs4 : (genPrimorial 4).sqrt = 48 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (Nat.le_of_ble_eq_true rfl)))
      (Nat.le_sqrt.mpr (Nat.le_of_ble_eq_true rfl))
  have hs5 : (genPrimorial 5).sqrt = 173 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (Nat.le_of_ble_eq_true rfl)))
      (Nat.le_sqrt.mpr (Nat.le_of_ble_eq_true rfl))
  have hm3 : maxAdmissibleHead 3 2 = 42 := by
    unfold maxAdmissibleHead; rw [hs3, head_stage_3.1]; norm_num
  have hm4 : maxAdmissibleHead 4 2 = 144 := by
    unfold maxAdmissibleHead; rw [hs4, head_stage_4.1]; norm_num
  have hm5 : maxAdmissibleHead 5 2 = 519 := by
    unfold maxAdmissibleHead; rw [hs5, head_stage_5.1]; norm_num
  refine ⟨hm3, ?_, hm4, ?_, hm5, ?_⟩
  · rw [head_stage_3.2, hm3]; norm_num
  · rw [head_stage_4.2, hm4]; norm_num
  · rw [head_stage_5.2, hm5]; norm_num

/-! ## Section 2: Universal Screened Fourth-Root Prime Selector (`fourthRootScreenedPhi`) -/

/-- Head-screened fixed-degree fourth-root prime selector
    `Φ_v(c) = 1_{headClear v c} * ((m(c) - 1)(m(c) - 3) + R(c))`. -/
def fourthRootScreenedPhi (v c : ℕ) : ℤ :=
  if headClearPred v c then fourthRootFP1_3x c else 0

/-- Constructive existence of the least prime strictly above any threshold `z` (`0 Classical.choose`). -/
theorem exists_least_prime_above (z : ℕ) :
    ∃ u : ℕ, z < u ∧ u.Prime ∧ (∀ p : ℕ, p.Prime → z < p → p < u → False) := by
  obtain ⟨P, hPz, hPpr⟩ := Nat.exists_infinite_primes (z + 1)
  let S := (Finset.Icc (z + 1) P).filter Nat.Prime
  have hSne : S.Nonempty := ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hPz, le_rfl⟩, hPpr⟩⟩
  let u := S.min' hSne
  have hu_mem : u ∈ S := Finset.min'_mem S hSne
  obtain ⟨hu_icc, hu_pr⟩ := Finset.mem_filter.mp hu_mem
  obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Icc.mp hu_icc
  refine ⟨u, by linarith, hu_pr, fun p hp hzp hpu => ?_⟩
  have hp_in : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, hp⟩
  have hle : u ≤ p := Finset.min'_le S p hp_in
  linarith

/-- **HEADLINE 2 — Universal Screened Fourth-Root Prime Indicator Identity (`∀ v, c`):**
    For EVERY integer `c ≥ 2` with `v < c < (v + 1)^4`, `fourthRootScreenedPhi v c = 3` iff
    `c` is prime, and `0` on ALL composite species (`0` degree drift, `0` overcount)! -/
theorem fourthRootScreenedPhi_eq_three_mul_prime {v c : ℕ}
    (hc2 : 2 ≤ c) (hvc : v < c) (h4 : c < (v + 1) ^ 4) :
    fourthRootScreenedPhi v c = if c.Prime then 3 else 0 := by
  unfold fourthRootScreenedPhi
  by_cases hclr : headClearPred v c
  · obtain ⟨u, hvu, _, hnext⟩ := exists_least_prime_above v
    have hvu4 : (v + 1) ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hvu) 4
    have hwin : c < u ^ 4 := lt_of_lt_of_le h4 hvu4
    rw [ite_eq_left hclr]
    exact fourthRootFP1_3x_eq_three_mul_prime hc2 le_rfl hvu hnext hclr hwin
  · rw [ite_eq_right hclr]
    have hnot_pr : ¬ c.Prime := by
      intro hcp
      apply hclr
      intro p hp hle hdvd
      have heq : p = c := (Nat.prime_dvd_prime_iff_eq hp hcp).mp hdvd
      linarith
    rw [ite_eq_right hnot_pr]

/-! ## Section 3: Tail 9.4 Fixed-Degree Fourth-Root Cofactor Spill Identity (`KuramaFourthRootSpill`) -/

/-- **HEADLINE 3A — Automatic Fourth-Root Horizon Inclusion for `Cap2Set` (`cap_bounds → (√y + 1)^4`):**
    Every triple `(a, p, b) ∈ Cap2Set W t h q z y` satisfies `2 ≤ b`, `y.sqrt < b`, and
    `b < (y.sqrt + 1)^4` unconditionally! -/
theorem cap_bounds_fourthRoot_horizon {W t h q z y a p b : ℕ}
    (hc : (t + h) * W - 1 < (z + 1) * (y + 1) ^ 3)
    (hx : (⟨a, ⟨p, b⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ Cap2Set W t h q z y) :
    2 ≤ b ∧ y.sqrt < b ∧ b < (y.sqrt + 1) ^ 4 := by
  obtain ⟨hb2, hyb, _, hby2⟩ := cap_bounds hc hx
  have hsqrt_le : y.sqrt ≤ y := Nat.sqrt_le_self y
  have hlt_sq : y < (y.sqrt + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt y
  have hle_sq : y + 1 ≤ (y.sqrt + 1) ^ 2 := Nat.succ_le_of_lt hlt_sq
  have hsq_le_4 : (y + 1) ^ 2 ≤ (y.sqrt + 1) ^ 4 := by
    calc (y + 1) ^ 2 ≤ ((y.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hle_sq 2
      _ = (y.sqrt + 1) ^ 4 := by ring
  exact ⟨hb2, lt_of_le_of_lt hsqrt_le hyb, lt_of_lt_of_le hby2 hsq_le_4⟩

/-- **HEADLINE 3B — Fixed-Degree Fourth-Root Cofactor Spill Identity (`Tail 9.4`):**
    Certifies unconditionally (at FIXED quadratic degree, zero stage-dependent `m(n)`) that
    `3 * shieldSpill = ∑_{v ∈ Cap2Set} Φ_{⌊√y⌋}(v.2.2)`! -/
theorem three_mul_shieldSpill_eq_sum_cap2Set_fourthRootPhi {W t h q z y : ℕ}
    (hw : 0 < W) (ht : 1 ≤ t)
    (base : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ y)
    (hc : (t + h) * W - 1 < (z + 1) * (y + 1) ^ 3) :
    3 * (shieldSpill W t h q z y : ℤ) =
      ∑ v ∈ Cap2Set W t h q z y, fourthRootScreenedPhi y.sqrt v.2.2 := by
  rw [spill_indicator_sum hw ht base hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rcases v with ⟨a, ⟨p, b⟩⟩
  obtain ⟨hb2, hvb, hb4⟩ := cap_bounds_fourthRoot_horizon hc hv
  rw [fourthRootScreenedPhi_eq_three_mul_prime hb2 hvb hb4]
  by_cases hp : b.Prime <;> simp [hp]

/-- **HEADLINE 3C — Production Kurama Stage `n ≥ 2` Specialization (`3 * spill4 n 2 t`):**
    Specializes `three_mul_shieldSpill_eq_sum_cap2Set_fourthRootPhi` directly onto Kurama's
    production `spill4 n 2 t` for EVERY stage `n ≥ 2` and EVERY fresh start `t ∈ freshGaps n 2`! -/
theorem three_mul_spill4_eq_sum_cap2Set_fourthRootPhi {n t : ℕ} (hn : 2 ≤ n)
    (ht : t ∈ freshGaps n 2) :
    3 * (spill4 n 2 t : ℤ) =
      ∑ v ∈ Cap2Set (genPrimorial n) t 2 (genPrimeAt (n + 1)) (scanCut n 2) (scanY n 2),
        fourthRootScreenedPhi (scanY n 2).sqrt v.2.2 := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
  have hw : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le n)
  have hb := scan_covers_base hn (by norm_num : 1 ≤ (2 : ℕ))
  have hbase : ∀ d : ℕ, d.Prime → d ∣ genPrimorial n → d ≤ scanY n 2 := fun d hp hd =>
    ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 d hp).mp hd |>.trans hb
  have hc := (scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t hu
  exact three_mul_shieldSpill_eq_sum_cap2Set_fourthRootPhi hw hl hbase hc

/-! ## Section 4: Stage 7 `31,367,009 = 23·29·31·37·41` Regression Witness -/

/-- **HEADLINE 4 — Stage 7 Counterexample `31,367,009` Caught Immediately by `Φ_{⌊√6147⌋}`:**
    Proves that while raw degree-4 `shafferF4 5 = 1` leaks `31,367,009 = 23·29·31·37·41`,
    the fourth-root head screen `v = Nat.sqrt 6147 = 78` catches `23 ≤ 78` (`23 ∣ 31367009`),
    giving `¬ headClearPred 78 31367009` and `fourthRootScreenedPhi 78 31367009 = 0`! -/
theorem stage7_counterexample_31367009_fourthRoot_caught :
    31367009 = 23 * 29 * 31 * 37 * 41 ∧
    shafferF4 5 = 1 ∧
    Nat.sqrt 6147 = 78 ∧
    ¬ headClearPred 78 31367009 ∧
    fourthRootScreenedPhi 78 31367009 = 0 := by
  have hsqrt : Nat.sqrt 6147 = 78 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have hnot_clr : ¬ headClearPred 78 31367009 := by
    intro hclr
    exact hclr 23 (by norm_num) (by norm_num) ⟨29 * 31 * 37 * 41, by norm_num⟩
  have hphi0 : fourthRootScreenedPhi 78 31367009 = 0 := by
    unfold fourthRootScreenedPhi
    rw [ite_eq_right hnot_clr]
  have hf4 : shafferF4 5 = 1 := by
    unfold shafferF4 shafferQ
    norm_num [Nat.choose]
  exact ⟨by norm_num, hf4, hsqrt, hnot_clr, hphi0⟩

end

end ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode.KuramaMaximalHeadReleaseAndFourthRootSpillBridge
