import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.KuramaMaximalHeadReleaseAndFourthRootSpillBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode.KuramaFourthRootBoardAndSignedQuadraticRelayBridge

open scoped BigOperators
open Finset
open ExactFlickerTheorem.Research.FirstWave
open ExactFlickerTheorem.Research.LegendreM7
open ExactFlickerTheorem.Research.LegendreCubeLPFGeode
open ExactFlickerTheorem.Research.Park01Legendre942
open ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode
open ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode.KuramaMaximalHeadReleaseAndFourthRootSpillBridge
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.Research.FLogPLogGLogCurves
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
  (plog)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_QuadraticFlickerFourthRootExactSpeciesAndShortWaveBridge
  (sqOnsetCount strictRepeatedPulse fourthRootFP1_3x)

section

/-!
# Burner 5B (`v3.90.0` Neon Path 19, `0 ℝ/ℂ`) — Kurama Ninth Tail: Wave-Board Fourth-Root Identity (`3P = 3M - 3H + 2J + R`), Signed Quadratic Relay (`Tail 9.9`) & Direct `blockPure > 0` Companion Shortcut

Pure-discrete `ℕ / ℤ / ℚ` additive companion to `AdaptiveEvenGeodeRelayCapstone.lean` and
`JhM6Relay.lean` (`0 ℝ/ℂ`, `0` forbidden tokens, `0 Classical.choose`, `LAW-1`–`LAW-5` clean),
formalizing `W5` of `NeonPath19SymbolicFrontierLab_v390`:

1. **Exact 4-Moment Fourth-Root Inventory (`3P = 3M - 3H + 2J + R`):**
   - Proves `fourthRootFP1_3x c = 3 - 3 * m + 2 * C(m, 2) + R` unconditionally for every `c : ℕ`.
   - Aggregates over ANY indexed finset `S` with extraction map `f : ι → ℕ` and head screen `v : ℕ`
     into the four pure-integer inventories `(fourthRootM, fourthRootH, fourthRootJ, fourthRootR)`.
2. **Wave-Board Fourth-Root Identity (`KuramaFourthRootBoard`):**
   - Defines `boardFourthRootCut W t h := ((t + h) * W).sqrt.sqrt`, proves
     `(t + h) * W < (boardFourthRootCut W t h + 1)^4` and `boardFourthRootCut W t h < t * W`
     for all `2 ≤ W, 1 ≤ t, h ≤ 2`.
   - Proves `3 * (blockPure W t h : ℤ) = 3 * M_B - 3 * H_B + 2 * J_B + R_B` directly via
     `prime_fiber_count` and `fourthRootScreenedPhi_eq_three_mul_prime`!
3. **Coupled Signed Quadratic Ninth-Tail Legendre Receiver (`kurama_signed_quadratic_ninth_tail_relay`):**
   - Combines `KuramaFourthRootBoard` + `KuramaFourthRootSpill` (`Burner 5A`) + `depthSchedule_cap_iff`
     + `legendre_v343b_headcap_free_relay_capstone` to prove unconditionally that clearing the
     coupled signed 4-moment inequality `3(H_B - H_C) < 3(M_B - M_C) + 2(J_B - J_C) + (R_B - R_C)`
     on all fresh troughs `n ≥ 3` closes Legendre (`∀ N ≥ 1, ShellPrime N`)!
4. **Direct `blockPure > 0` Companion Relay (`fresh_live` Shortcut) & Stage 4 Margin Bridge:**
   - Proves `kurama_legendre_of_fresh_blockPure_pos` directly from `fresh_live`'s core step and
     `JhM6Relay`'s prefix induction (`∀ n ≥ 3, ∀ t ∈ freshGaps n 2, 0 < blockPure (genPrimorial n) t 2 ⇒ ∀ N ≥ 1, ShellPrime N`),
     plus its fourth-root board form `kurama_legendre_of_fresh_fourthRootBoard_pos` and the
     Stage 4 clean margin bridge `4 * P ≥ 5 * C + 127 → C < P`!
-/

/-! ## Section 1: Exact 4-Moment Fourth-Root Inventory (`3P = 3M - 3H + 2J + R`) -/

/-- The `v`-head-cleared sub-finset of an indexed carrier `S` under value map `f : ι → ℕ`. -/
def screenedFinset {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (v : ℕ) : Finset ι :=
  S.filter (fun i => headClearPred v (f i))

/-- Count `M` of `v`-head-cleared entries in `S`. -/
def fourthRootM {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (v : ℕ) : ℤ :=
  ((screenedFinset S f v).card : ℤ)

/-- Linear strike sum `H = ∑ m(f i)` over `v`-head-cleared entries in `S`. -/
def fourthRootH {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (v : ℕ) : ℤ :=
  ∑ i ∈ screenedFinset S f v, (sqOnsetCount (f i) : ℤ)

/-- Pairwise strike sum `J = ∑ C(m(f i), 2)` over `v`-head-cleared entries in `S`. -/
def fourthRootJ {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (v : ℕ) : ℤ :=
  ∑ i ∈ screenedFinset S f v, (Nat.choose (sqOnsetCount (f i)) 2 : ℤ)

/-- Strict repeated-factor pulse sum `R = ∑ R(f i)` over `v`-head-cleared entries in `S`. -/
def fourthRootR {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (v : ℕ) : ℤ :=
  ∑ i ∈ screenedFinset S f v, (strictRepeatedPulse (f i) : ℤ)

/-- Pointwise exact expansion:
    `fourthRootFP1_3x c = 3 - 3 * m(c) + 2 * C(m(c), 2) + R(c)` identically for all `c : ℕ`. -/
theorem fourthRootFP1_3x_eq_choose2 (c : ℕ) :
    fourthRootFP1_3x c =
      3 - 3 * (sqOnsetCount c : ℤ) + 2 * (Nat.choose (sqOnsetCount c) 2 : ℤ) +
        (strictRepeatedPulse c : ℤ) := by
  unfold fourthRootFP1_3x
  set m := sqOnsetCount c
  have hch : 2 * (Nat.choose m 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    have hnat : 2 * Nat.choose m 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨k * (m - 1), ?_⟩; rw [hk]; ring
        · refine ⟨m * k, ?_⟩
          have hsub : m - 1 = 2 * k := by rw [hk]; exact Nat.add_sub_cancel (2 * k) 1
          rw [hsub]; ring
      exact Nat.mul_div_cancel' hdvd
    have hZ : ((2 * Nat.choose m 2 : ℕ) : ℤ) = ((m * (m - 1) : ℕ) : ℤ) := congrArg Nat.cast hnat
    have hsubZ : (m : ℤ) * ((m - 1 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
      cases m with
      | zero => simp
      | succ k => push_cast; ring
    push_cast at hZ
    rw [hsubZ] at hZ
    exact hZ
  linarith

/-- **HEADLINE 1 — Exact 4-Moment Inventory Sum Identity (`∑ Φ_v = 3M - 3H + 2J + R`):**
    Holds unconditionally for ANY indexed finset `S`, value map `f`, and screening cutoff `v`! -/
theorem sum_fourthRootScreenedPhi_eq_inventory {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (v : ℕ) :
    (∑ i ∈ S, fourthRootScreenedPhi v (f i)) =
      3 * fourthRootM S f v - 3 * fourthRootH S f v + 2 * fourthRootJ S f v + fourthRootR S f v := by
  have hfilt : (∑ i ∈ S, fourthRootScreenedPhi v (f i)) =
      ∑ i ∈ screenedFinset S f v, fourthRootFP1_3x (f i) := by
    unfold fourthRootScreenedPhi screenedFinset
    rw [Finset.sum_filter]
  rw [hfilt]
  have hpt : ∀ i ∈ screenedFinset S f v,
      fourthRootFP1_3x (f i) =
        3 - 3 * (sqOnsetCount (f i) : ℤ) + 2 * (Nat.choose (sqOnsetCount (f i)) 2 : ℤ) +
          (strictRepeatedPulse (f i) : ℤ) := fun i _ => fourthRootFP1_3x_eq_choose2 (f i)
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  unfold fourthRootM fourthRootH fourthRootJ fourthRootR
  ring

/-! ## Section 2: Wave-Board Fourth-Root Identity (`KuramaFourthRootBoard`) -/

/-- Exact integer fourth-root cutoff `v_B = ⌊((t + h) * W)^{1/4}⌋` for `board W t h`. -/
def boardFourthRootCut (W t h : ℕ) : ℕ :=
  ((t + h) * W).sqrt.sqrt

theorem boardFourthRootCut_horizon (W t h : ℕ) :
    (t + h) * W < (boardFourthRootCut W t h + 1) ^ 4 := by
  unfold boardFourthRootCut
  set s := ((t + h) * W).sqrt
  have h1 : (t + h) * W < (s + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt ((t + h) * W)
  have h2 : s < (s.sqrt + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt s
  have h3 : s + 1 ≤ (s.sqrt + 1) ^ 2 := Nat.succ_le_of_lt h2
  have h4 : (s + 1) ^ 2 ≤ (s.sqrt + 1) ^ 4 := by
    calc (s + 1) ^ 2 ≤ ((s.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (s.sqrt + 1) ^ 4 := by ring
  exact lt_of_lt_of_le h1 h4

theorem boardFourthRootCut_lt_start {W t h : ℕ} (hW : 2 ≤ W) (ht : 1 ≤ t) (hh : h ≤ 2) :
    boardFourthRootCut W t h < t * W := by
  unfold boardFourthRootCut
  by_contra hge
  have hle : t * W ≤ ((t + h) * W).sqrt.sqrt := Nat.le_of_not_lt hge
  have hsq1 : (t * W) * (t * W) ≤ ((t + h) * W).sqrt := Nat.le_sqrt.mp hle
  have hsq2 : ((t * W) * (t * W)) * ((t * W) * (t * W)) ≤ (t + h) * W := Nat.le_sqrt.mp hsq1
  have htW : 2 ≤ t * W := by nlinarith
  have hcube : 8 ≤ (t * W) * (t * W) * (t * W) := by nlinarith
  have h8 : 8 * (t * W) ≤ ((t * W) * (t * W)) * ((t * W) * (t * W)) := by nlinarith
  have h3 : (t + h) * W ≤ 3 * (t * W) := by nlinarith
  linarith

/-- **HEADLINE 2A — General Wave-Board Fourth-Root Prime Identity (`3 * blockPure = 3M_B - 3H_B + 2J_B + R_B`):**
    For ANY cutoff `vB` satisfying `vB < t * W` and `(t + h) * W ≤ (vB + 1)^4`, recovers
    `3 * (blockPure W t h : ℤ)` identically from the 4-moment inventory on `board W t h`! -/
theorem three_mul_blockPure_eq_fourthRootBoard {W t h vB : ℕ}
    (hW : 2 ≤ W) (ht : 1 ≤ t) (hlo : vB < t * W) (hhi : (t + h) * W ≤ (vB + 1) ^ 4) :
    3 * (blockPure W t h : ℤ) =
      3 * fourthRootM (board W t h) id vB - 3 * fourthRootH (board W t h) id vB +
      2 * fourthRootJ (board W t h) id vB + fourthRootR (board W t h) id vB := by
  rw [← sum_fourthRootScreenedPhi_eq_inventory (board W t h) id vB]
  have hW_pos : 0 < W := by linarith
  have hlanes : primeLanes (board W t h) = (board W t h).filter Nat.Prime := by
    ext x
    by_cases hx : x ∈ board W t h
    · rw [prime_lane_mem (board_lower hW ht hx).2, Finset.mem_filter]
    · simp [primeLanes, hx]
  have hbp : (blockPure W t h : ℤ) = ∑ x ∈ board W t h, if x.Prime then (1 : ℤ) else 0 := by
    rw [← prime_fiber_count hW_pos, hlanes, Finset.sum_boole]
  rw [hbp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx2 : 2 ≤ x := (board_lower hW ht hx).2
  obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
  have hvx : vB < x := lt_of_lt_of_le hlo hxlo
  have hx4 : x < (vB + 1) ^ 4 := lt_of_lt_of_le hxhi hhi
  change 3 * (if x.Prime then (1 : ℤ) else 0) = fourthRootScreenedPhi vB x
  rw [fourthRootScreenedPhi_eq_three_mul_prime hx2 hvx hx4]
  by_cases hp : x.Prime <;> simp [hp]

/-- **HEADLINE 2B — Automatic `boardFourthRootCut` Specialization (`h ≤ 2`):** -/
theorem three_mul_blockPure_eq_fourthRootBoard_auto {W t h : ℕ}
    (hW : 2 ≤ W) (ht : 1 ≤ t) (hh : h ≤ 2) :
    let vB := boardFourthRootCut W t h
    3 * (blockPure W t h : ℤ) =
      3 * fourthRootM (board W t h) id vB - 3 * fourthRootH (board W t h) id vB +
      2 * fourthRootJ (board W t h) id vB + fourthRootR (board W t h) id vB :=
  three_mul_blockPure_eq_fourthRootBoard hW ht
    (boardFourthRootCut_lt_start hW ht hh) (boardFourthRootCut_horizon W t h).le

/-! ## Section 3: Coupled Signed Quadratic Ninth-Tail Legendre Receiver (`Tail 9.9`) -/

/-- Exact coupled signed Ninth-Tail identity on every fresh stage `n ≥ 2` and `t ∈ freshGaps n 2`:
    `3 * (blockPure - spill4) = 3(M_B - M_C) - 3(H_B - H_C) + 2(J_B - J_C) + (R_B - R_C)`! -/
theorem kurama_coupled_signed_margin_identity {n t : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    let W := genPrimorial n
    let B := board W t 2
    let vB := boardFourthRootCut W t 2
    let C := Cap2Set W t 2 (genPrimeAt (n + 1)) (scanCut n 2) (scanY n 2)
    let vC := (scanY n 2).sqrt
    3 * ((blockPure W t 2 : ℤ) - (spill4 n 2 t : ℤ)) =
      3 * (fourthRootM B id vB - fourthRootM C (fun v => v.2.2) vC) -
      3 * (fourthRootH B id vB - fourthRootH C (fun v => v.2.2) vC) +
      2 * (fourthRootJ B id vB - fourthRootJ C (fun v => v.2.2) vC) +
      (fourthRootR B id vB - fourthRootR C (fun v => v.2.2) vC) := by
  dsimp only
  have hW : 2 ≤ genPrimorial n := genPrimorial_two_le n
  have htl : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
  have hB := three_mul_blockPure_eq_fourthRootBoard_auto hW htl (le_refl 2)
  dsimp only at hB
  have hC := three_mul_spill4_eq_sum_cap2Set_fourthRootPhi hn ht
  rw [sum_fourthRootScreenedPhi_eq_inventory
    (Cap2Set (genPrimorial n) t 2 (genPrimeAt (n + 1)) (scanCut n 2) (scanY n 2))
    (fun v => v.2.2) (scanY n 2).sqrt] at hC
  linarith

/-- **HEADLINE 3 — Unconditional Coupled Signed Quadratic Ninth-Tail Legendre Receiver (`Tail 9.9`):**
    Plugs `kurama_coupled_signed_margin_identity` directly into `depthSchedule_cap_iff` and
    `legendre_v343b_headcap_free_relay_capstone` — closing Legendre unconditionally from the
    fixed-degree signed 4-moment inequality on fresh margin troughs (zero unbounded `m(n)`!)! -/
theorem kurama_signed_quadratic_ninth_tail_relay
    (hquad : ∀ n : ℕ, 3 ≤ n → ∀ t ∈ freshGaps n 2,
      marginTrough (freshGaps n 2) (fun i => blockPure (genPrimorial n) i 2) (spill4 n 2) t →
      let W := genPrimorial n
      let B := board W t 2
      let vB := boardFourthRootCut W t 2
      let C := Cap2Set W t 2 (genPrimeAt (n + 1)) (scanCut n 2) (scanY n 2)
      let vC := (scanY n 2).sqrt
      3 * (fourthRootH B id vB - fourthRootH C (fun v => v.2.2) vC) <
        3 * (fourthRootM B id vB - fourthRootM C (fun v => v.2.2) vC) +
        2 * (fourthRootJ B id vB - fourthRootJ C (fun v => v.2.2) vC) +
        (fourthRootR B id vB - fourthRootR C (fun v => v.2.2) vC)) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  refine legendre_v343b_headcap_free_relay_capstone depthSchedule fun n hn => ?_
  have hn2 : 2 ≤ n := by linarith
  rw [depthSchedule_cap_iff n hn2]
  intro t ht hm
  have hdiff := kurama_coupled_signed_margin_identity hn2 ht
  have hq := hquad n hn t ht hm
  dsimp only at hdiff hq
  have hposZ : (0 : ℤ) < (blockPure (genPrimorial n) t 2 : ℤ) - (spill4 n 2 t : ℤ) := by linarith
  exact Int.ofNat_lt.mp (by linarith)

/-! ## Section 4: Direct `blockPure > 0` Companion Relay (`fresh_live` Shortcut) & Stage 4 Margin Bridge -/

/-- Direct core of `fresh_live`: any positive `blockPure W t h` immediately rules out `Blocked W t h`! -/
theorem not_blocked_of_blockPure_pos {W t h : ℕ} (hW : 2 ≤ W) (ht : 1 ≤ t)
    (hpos : 0 < blockPure W t h) : ¬ Blocked W t h := by
  rw [← prime_fiber_count (by linarith : 0 < W)] at hpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hb := (Finset.mem_filter.mp hx).1
  exact fun hd => hd x (Finset.mem_filter.mp hb).1
    ((prime_lane_mem (board_lower hW ht hb).2).mp hx).2

/-- Prefix extension step driven directly by `∀ t ∈ freshGaps (n+1) h, 0 < blockPure ...`! -/
theorem extend_gap_prefix_of_fresh_blockPure_pos {n h : ℕ} (hh : 1 ≤ h)
    (old : scanEnd n h < JhSq (genPrimorial n) h)
    (hpos : ∀ t ∈ freshGaps (n + 1) h, 0 < blockPure (genPrimorial (n + 1)) t h) :
    scanEnd (n + 1) h < JhSq (genPrimorial (n + 1)) h := by
  let j := JhSq (genPrimorial (n + 1)) h
  obtain ⟨ht, hb, hg, _⟩ := first_gap_obstruction (genPrimorial_two_le (n + 1)) hh
  by_contra! hj
  rcases le_or_gt (j * genPrimeAt (n + 1)) (inheritedEnd n h) with hl | hl
  · have hq := (genPrimeAt_prime (n + 1)).two_le
    have he := JhSq_height_mono (genPrimorial_two_le n) hh
      (Nat.le_mul_of_pos_right h (by linarith : 0 < genPrimeAt (n + 1)))
    have ha := promoted_gap_floor (genPrimorial_two_le n) hq hh
      (hl.trans_lt ((inherited_prefix old).trans_le he))
    rw [← genPrimorial_succ] at ha
    exact (lt_irrefl j) ha
  · have hj_fresh : j ∈ freshGaps (n + 1) h :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht, hj⟩,
        by simpa only [Nat.add_sub_cancel] using hl, hg⟩
    exact not_blocked_of_blockPure_pos (genPrimorial_two_le (n + 1)) ht (hpos j hj_fresh) hb

/-- **HEADLINE 4A — Direct `blockPure > 0` Companion Legendre Relay (`fresh_live` Shortcut):**
    Unconditionally closes Legendre from `∀ n ≥ 3, ∀ t ∈ freshGaps n 2, 0 < blockPure (genPrimorial n) t 2`
    directly — bypassing `splitBill < headSupply` whenever an independent supply lower bound exists! -/
theorem kurama_legendre_of_fresh_blockPure_pos
    (hpos : ∀ n : ℕ, 3 ≤ n → ∀ t ∈ freshGaps n 2, 0 < blockPure (genPrimorial n) t 2) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  have hprefix : ∀ n : ℕ, 2 ≤ n → scanEnd n 2 < JhSq (genPrimorial n) 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact thirty_dual_seed
    | succ i hi ih =>
      exact extend_gap_prefix_of_fresh_blockPure_pos (by norm_num) ih
        (hpos (i + 1) (by linarith))
  have hpa : PrefixAnchors := by
    have ht := hprefix 3 (by norm_num)
    unfold scanEnd at ht
    rw [genPrimeAt_small_values.2.2.2.2.2, show genPrimeAt (3 + 1) = 11 by rfl] at ht
    apply m6_prefix
    rw [genPrimeAt_small_values.2.2.2.2.2]
    exact ht
  intro N hn
  rcases lt_or_ge (2 * N) (3 * genPrimorial 4) with hs | hs
  · rw [ruler_2310] at hs
    exact three_ruler_prefix hpa hn (by linarith)
  · obtain ⟨hn', ha, _⟩ := m6_stage_at (by norm_num : 0 < 3) hs
    let n := plog (2 * N / 3) - 1
    have hp := prefix_stage_pass (by norm_num : 1 ≤ 2) (hprefix n (by linarith))
    have hm := (m6_stage_pass (n := n) (by norm_num : 0 < 3)).mp hp N ha
    have hl := ((relay_stage_iff (by norm_num : 0 < 3) n N).mp ha).1
    have hw := genPrimorial_two_le n
    have hf : 2 ≤ markHeight (genPrimorial n) N := half_width_fit (by linarith) hl
    exact marked_shell_prime hw (by linarith) le_rfl hm

/-- **HEADLINE 4B — Direct Fourth-Root Wave-Board Supply Legendre Receiver:**
    If the wave board's own fourth-root 4-moment supply satisfies `3 * H_B < 3 * M_B + 2 * J_B + R_B`
    on every fresh start `t ∈ freshGaps n 2` (`n ≥ 3`), unconditionally closes Legendre! -/
theorem kurama_legendre_of_fresh_fourthRootBoard_pos
    (hboard : ∀ n : ℕ, 3 ≤ n → ∀ t ∈ freshGaps n 2,
      let W := genPrimorial n
      let B := board W t 2
      let vB := boardFourthRootCut W t 2
      3 * fourthRootH B id vB <
        3 * fourthRootM B id vB + 2 * fourthRootJ B id vB + fourthRootR B id vB) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  refine kurama_legendre_of_fresh_blockPure_pos fun n hn t ht => ?_
  have hW : 2 ≤ genPrimorial n := genPrimorial_two_le n
  have htl : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
  have hB := three_mul_blockPure_eq_fourthRootBoard_auto hW htl (le_refl 2)
  have hq := hboard n hn t ht
  dsimp only at hB hq
  have hposZ : (0 : ℤ) < (blockPure (genPrimorial n) t 2 : ℤ) := by linarith
  exact Int.ofNat_lt.mp hposZ

/-- **HEADLINE 4C — Stage 4 Clean Margin Bridge (`4 * P ≥ 5 * C + 127 → C < P`):**
    Elementary arithmetic closure linking Stage 4's separated extrema (`min P_t = 164, max C_t = 141`,
    `4 * P_t ≥ 5 * C_t + 127`) to strict `C < P`! -/
theorem stage4_fourP_fiveC_ge_127_implies_C_lt_P {P C : ℕ}
    (h : 5 * C + 127 ≤ 4 * P) : C < P := by
  linarith

end

end ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode.KuramaFourthRootBoardAndSignedQuadraticRelayBridge
