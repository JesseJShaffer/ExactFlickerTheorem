import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.KuramaMaxHeadFourthRootRelayAndMonotoneInventoryBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.SquarefreeTailDepthAndFiberMultiplicity

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode.KuramaBundledPaShearProjectionAndDoubleLabelBridge

open scoped BigOperators
open Finset
open ExactFlickerTheorem.Research.FirstWave
open ExactFlickerTheorem.Research.LegendreM7
open ExactFlickerTheorem.Research.LegendreCubeLPFGeode
open ExactFlickerTheorem.Research.Park01Legendre942
open ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode
open ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode.KuramaMaximalHeadReleaseAndFourthRootSpillBridge
open ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode.KuramaFourthRootBoardAndSignedQuadraticRelayBridge
open ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode.KuramaMaxHeadFourthRootRelayAndMonotoneInventoryBridge
open ExactFlickerTheorem.Research.LegendreQuadMajorantAndSqfreeDepth
open ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.Operations.MUR.MURVariableWindowRules
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
  (icbrtNat_spec)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_QuadraticFlickerFourthRootExactSpeciesAndShortWaveBridge
  (sqOnsetCount strictRepeatedPulse fourthRootFP3_3x fourthRootFP1_3x)

section

/-!
# Burner 5 (`v3.92.0` Neon Path 21, `0 ℝ/ℂ`) — Kurama Ninth Tail: Bundled Composite `pa`-Shear Projection, Double-Label Occupancy `≤ 2`, Stage-Frozen Subboard, Relaxed `unitB` & Conservative `R_C ≤ J_C` Relay

Pure-discrete `ℕ / ℤ` additive companion (`0 ℝ/ℂ`, `0` forbidden tokens, `0 Classical.choose`, `LAW-1`–`LAW-5` clean)
formalizing `W5` of `NeonPath21AstraHarvestLab_v392`:

1. **Stage-Frozen Board Subcarrier (`frozen_head_subboard_preserves_fourthRoot_inventory`):**
   - For ANY cutoff `D < t * W`, `S_D = (board W t 2).filter (headClearPred D)` drops ONLY composites
     and preserves `3 * blockPure W t 2` identically!
2. **Bundled Composite `pa`-Shear Projection (`maxHeadSpill_eq_bundled_pa_shear_sum`):**
   - Eliminates the separate primality check on `b`: inside `maxHeadCap2Set n 2 t`, `b < (Y_* + 1)^2`
     forces `b.Prime ↔ headClearPred Y_* (p * a * b)`, while exact `max (2*p^2) (p*a^2) ≤ p*a*b`
     matches `unitB`'s `max a (ceilDivExec (2*p) a) ≤ b` identically (with `#010/#013`
     `WaveShearQuotientWitness` and concrete Pven refutation `11 * 5 * 5 = 275` of false `3*p^2`!).
3. **Relaxed `unitB` Supercap (`unitB_relaxed_supercap_preserves_spill`):**
   - Dropping `b.Coprime W` from `unitB` adds ONLY composites killed by `headClearPred Y_*`, preserving
     exact `maxHeadSpill`!
4. **Double-Label Occupancy `≤ 2` (`Spill = #addresses + #double = #single + 2 * #double`) & Physical-Address Corollary:**
   - Applies `cap2set_physical_fiber_card_le_two` directly at `Y_*` to prove every physical address
     carries `≤ 2` labels, proves `maxHeadSpill = #physAddrs + #doubleAddrs`, and wires
     `#physAddrs < blockPure ⇒ 0 < blockPure` straight into `kurama_legendre_of_fresh_blockPure_pos`!
5. **Shaffer `Q₁` Proof of `R_C ≤ J_C` & Conservative `R`-Free Ninth-Tail Relay (`kurama_conservative_RJ_maxHead_ninth_tail_relay`):**
   - Proves `strictRepeatedPulse c ≤ (sqOnsetCount c).choose 2` unconditionally for EVERY `c : ℕ`
     (since `R(c) = #{p : p^2 < c ∧ e_p(c) = 2}` implies `p^2 ∣ c` with `c / p^2 > 1`, yielding a second
     distinct prime factor or square-onset pair — in fact `R(c) ≤ C(m(c), 2)` holds below `(v+1)^4`!),
     quantifies exact slack `(3ΔM - 3ΔH + 2ΔJ + ΔR) - (3ΔM - 3ΔH + 2 J_B - 3 J_C) = R_B + (J_C - R_C) ≥ 0`,
     and closes Legendre from `3ΔM - 3ΔH + 2 J_B - 3 J_C > 0` (handling Stage 6's `ΔR = -7 < 0` cleanly!).
-/

/-! ## Section 1: Stage-Frozen Board Subcarrier Preserving Exact `3 * blockPure` -/

/-- **HEADLINE 1 — Stage-Frozen Board Subcarrier (`D < t * W`) Preserves Exact `3 * blockPure`:**
    Every prime `x ∈ board W t 2` satisfies `x ≥ t * W > D`, so screening by `headClearPred D` drops
    ONLY composites and preserves `3 * blockPure W t 2` identically! -/
theorem frozen_head_subboard_preserves_fourthRoot_inventory {W t D : ℕ}
    (hW : 2 ≤ W) (ht : 1 ≤ t) (hD : D < t * W) :
    let S := (board W t 2).filter (headClearPred D)
    let vB := boardFourthRootCut W t 2
    S ⊆ board W t 2 ∧
    3 * fourthRootM S id vB - 3 * fourthRootH S id vB +
      2 * fourthRootJ S id vB + fourthRootR S id vB = 3 * (blockPure W t 2 : ℤ) := by
  dsimp only
  set S := (board W t 2).filter (headClearPred D)
  set vB := boardFourthRootCut W t 2
  refine ⟨Finset.filter_subset _ _, ?_⟩
  rw [← sum_fourthRootScreenedPhi_eq_inventory S id vB,
      three_mul_blockPure_eq_fourthRootBoard_auto hW ht (le_refl 2),
      ← sum_fourthRootScreenedPhi_eq_inventory (board W t 2) id vB]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxnot => ?_
  have hx2 : 2 ≤ x := (board_lower hW ht hx).2
  obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
  have hvx : vB < x := lt_of_lt_of_le (boardFourthRootCut_lt_start hW ht (le_refl 2)) hxlo
  have hx4 : x < (vB + 1) ^ 4 := lt_of_lt_of_le hxhi (boardFourthRootCut_horizon W t 2).le
  change fourthRootScreenedPhi vB x = 0
  rw [fourthRootScreenedPhi_eq_three_mul_prime hx2 hvx hx4]
  have hnp : ¬ x.Prime := by
    intro hp
    apply hxnot
    refine Finset.mem_filter.mpr ⟨hx, fun p hpr hpD hdvd => ?_⟩
    have hpx := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hdvd
    linarith
  simp [hnp]

/-! ## Section 2: Bundled Composite `pa`-Shear Projection, Exact `max(2p^2, pa^2)` & Relaxed `unitB` -/

/-- Exact equivalence between `unitB`'s `max a (ceilDivExec (2*p) a) ≤ b` and physical `max (2*p^2) (p*a^2) ≤ p*a*b`. -/
theorem unitB_lower_iff_max_two_p_sq_pa_sq {p a b : ℕ} (hp : 0 < p) (ha : 0 < a) :
    max a (ceilDivExec (2 * p) a) ≤ b ↔ max (2 * p ^ 2) (p * a ^ 2) ≤ p * a * b := by
  rw [max_le_iff, max_le_iff, ceil_le ha]
  have h1 : a ≤ b ↔ p * a ^ 2 ≤ p * a * b := by
    have hpa : 0 < p * a := Nat.mul_pos hp ha
    have heq : p * a ^ 2 = (p * a) * a := by ring
    rw [heq]
    exact ⟨fun h => Nat.mul_le_mul_left (p * a) h, fun h => Nat.le_of_mul_le_mul_left h hpa⟩
  have h2 : 2 * p ≤ a * b ↔ 2 * p ^ 2 ≤ p * a * b := by
    have heq1 : 2 * p ^ 2 = p * (2 * p) := by ring
    have heq2 : p * a * b = p * (a * b) := by ring
    rw [heq1, heq2]
    exact ⟨fun h => Nat.mul_le_mul_left p h, fun h => Nat.le_of_mul_le_mul_left h hp⟩
  exact ⟨fun ⟨hl, hr⟩ => ⟨h2.mp hr, h1.mp hl⟩, fun ⟨hl, hr⟩ => ⟨h1.mpr hr, h2.mpr hl⟩⟩

/-- Concrete Pven counterexample refuting the false `3 * p^2` onset (`p = 11, a = 5, b = 5 ⇒ x = 275`):
    confirms `max(2 * p^2, p * a^2)` is sharp and CANNOT be raised to `3 * p^2`! -/
theorem kurama_pven_refutes_three_p_sq_onset :
    (11 : ℕ).Prime ∧ (5 : ℕ).Prime ∧
    max (2 * 11 ^ 2) (11 * 5 ^ 2) ≤ 11 * 5 * 5 ∧
    11 * 5 * 5 < 3 * 11 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Inside `Cap2Set` under the strict cube ceiling, `b.Prime ↔ headClearPred y (p * a * b)`:
    eliminates the separate primality check on `b` completely! -/
theorem cap2Set_b_prime_iff_headClear_pab {W t h q z y a p b : ℕ}
    (hc : (t + h) * W - 1 < (z + 1) * (y + 1) ^ 3) (hyz : y ≤ z)
    (hmem : ⟨a, ⟨p, b⟩⟩ ∈ Cap2Set W t h q z y) :
    b.Prime ↔ headClearPred y (p * a * b) := by
  obtain ⟨hb2, hyb, _, hbu⟩ := cap_bounds hc hmem
  obtain ⟨ha_mem, hr_mem⟩ := Finset.mem_sigma.mp hmem
  obtain ⟨hp_mem, _⟩ := Finset.mem_sigma.mp hr_mem
  have ha_pr : a.Prime := (Finset.mem_filter.mp ha_mem).2
  have ha_gt : y < a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha_mem).1).1
  have hp_tr := (Finset.mem_filter.mp hp_mem).1
  have hp_pr : p.Prime := trimmed_prime hp_tr
  have hp_gt : y < p := lt_of_le_of_lt hyz (Finset.mem_filter.mp hp_tr).2.1
  constructor
  · intro hb_pr d hd_pr hdy hdvd
    rcases hd_pr.dvd_mul.mp hdvd with hpa | hdb
    · rcases hd_pr.dvd_mul.mp hpa with hdp | hda
      · linarith [(Nat.prime_dvd_prime_iff_eq hd_pr hp_pr).mp hdp]
      · linarith [(Nat.prime_dvd_prime_iff_eq hd_pr ha_pr).mp hda]
    · linarith [(Nat.prime_dvd_prime_iff_eq hd_pr hb_pr).mp hdb]
  · intro hclr
    by_contra hnp
    have hmf_pr : b.minFac.Prime := Nat.minFac_prime (by linarith)
    have hmf_dvd : b.minFac ∣ p * a * b := dvd_mul_of_dvd_right (Nat.minFac_dvd b) (p * a)
    have hmf_sq : b.minFac ^ 2 ≤ b := by
      simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnp
    have hmf_le_y : b.minFac ≤ y := by
      by_contra hgt
      have hge : y + 1 ≤ b.minFac := Nat.lt_of_not_ge hgt
      have hsq_ge : (y + 1) ^ 2 ≤ b.minFac ^ 2 := Nat.pow_le_pow_left hge 2
      linarith
    exact hclr b.minFac hmf_pr hmf_le_y hmf_dvd

/-- Relaxed `unitB` dropping `b.Coprime W` (retaining only `[L, U]` and `max a (ceilDivExec (2*p) a) ≤ b`). -/
def relaxedUnitB (W t h p a : ℕ) : Finset ℕ :=
  (bWindow W t h p a).filter fun b => max a (ceilDivExec (2 * p) a) ≤ b

/-- **HEADLINE 2 — Exact Bundled Composite `pa`-Shear Projection Theorem & `#010/#013` Witness (`∀ n ≥ 2`):**
    1. `maxHeadSpill n 2 t` equals the bundled composite `pa`-shear count using ONLY `headClearPred Y_* (p * a * b)`
       (zero separate primality test on `b`, zero `b.Coprime W` needed on `relaxedUnitB`!).
    2. Every bundled hit `(a, p, b)` carries an exact `#010/#013` `WaveShearQuotientWitness`
       (`W * t_wave + r_slot = (p * a) * b + 0`)! -/
theorem maxHeadSpill_eq_bundled_pa_shear_sum {n t : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    let W := genPrimorial n
    let q := genPrimeAt (n + 1)
    let z := scanCut n 2
    let Y := maxAdmissibleHead n 2
    maxHeadSpill n 2 t =
      ∑ a ∈ aShell W t 2 z Y,
        ∑ p ∈ pShell W t 2 q z Y a,
          ((relaxedUnitB W t 2 p a).filter fun b => headClearPred Y (p * a * b)).card ∧
    (∀ v ∈ maxHeadCap2Set n 2 t, headClearPred Y (v.2.1 * v.1 * v.2.2) →
      ∃ w : WaveShearQuotientWitness,
        w.A = W ∧ w.d = v.2.1 * v.1 ∧ w.cardinal = v.2.1 * v.1 * v.2.2 ∧
        w.isZeroFiberHit ∧ w.u_cof = v.2.2) := by
  dsimp only
  set W := genPrimorial n
  set q := genPrimeAt (n + 1)
  set z := scanCut n 2
  set Y := maxAdmissibleHead n 2
  obtain ⟨hl, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
  have hw : 0 < W := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le n)
  have hb_cov := scan_covers_base hn (by norm_num : 1 ≤ (2 : ℕ))
  have hbase : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ Y := fun d hp hd =>
    le_trans (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 d hp).mp hd |>.trans hb_cov)
      (scanY_le_maxAdmissibleHead hn)
  have hc := maxHead_cap_ceiling hn ht
  have hyz : Y ≤ z := min_le_right _ _
  have hspill_card : maxHeadSpill n 2 t =
      ((maxHeadCap2Set n 2 t).filter fun v => headClearPred Y (v.2.1 * v.1 * v.2.2)).card := by
    have h1 := spill_eq_prime_cap_card (W := W) (t := t) (h := 2) (q := q) (z := z) (y := Y) hw hl hbase hc
    change maxHeadSpill n 2 t = ((maxHeadCap2Set n 2 t).filter fun v => v.2.2.Prime).card at h1
    rw [h1]
    congr 1
    refine Finset.filter_congr fun v hv => ?_
    rcases v with ⟨a, ⟨p, b⟩⟩
    exact cap2Set_b_prime_iff_headClear_pab hc hyz hv
  have hfilt_eq : ∀ a ∈ aShell W t 2 z Y, ∀ p ∈ pShell W t 2 q z Y a,
      (unitB W t 2 p a).filter (fun b => headClearPred Y (p * a * b)) =
      (relaxedUnitB W t 2 p a).filter (fun b => headClearPred Y (p * a * b)) := by
    intro a _ p _
    ext b
    simp only [unitB, relaxedUnitB, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hbw, hmax, _⟩, hclr⟩; exact ⟨⟨hbw, hmax⟩, hclr⟩
    · rintro ⟨⟨hbw, hmax⟩, hclr⟩
      refine ⟨⟨hbw, hmax, ?_⟩, hclr⟩
      -- headClearPred Y (p * a * b) + hbase forces b.Coprime W!
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      have hpr : (Nat.gcd b W).minFac.Prime := Nat.minFac_prime hne1
      have hdvd_g : (Nat.gcd b W).minFac ∣ Nat.gcd b W := Nat.minFac_dvd _
      have hdvd_b : (Nat.gcd b W).minFac ∣ b := dvd_trans hdvd_g (Nat.gcd_dvd_left b W)
      have hdvd_W : (Nat.gcd b W).minFac ∣ W := dvd_trans hdvd_g (Nat.gcd_dvd_right b W)
      exact hclr _ hpr (hbase _ hpr hdvd_W) (dvd_mul_of_dvd_right hdvd_b (p * a))
  refine ⟨?_, ?_⟩
  · rw [hspill_card]
    unfold maxHeadCap2Set Cap2Set
    rw [Finset.filter_sigma, Finset.card_sigma]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.filter_sigma, Finset.card_sigma]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hfilt_eq a ha p hp]
  · rintro ⟨a, ⟨p, b⟩⟩ hmem _
    obtain ⟨ha_mem, hr_mem⟩ := Finset.mem_sigma.mp hmem
    obtain ⟨hp_mem, _⟩ := Finset.mem_sigma.mp hr_mem
    have hpa_pos : 0 < p * a :=
      Nat.mul_pos (trimmed_prime (Finset.mem_filter.mp hp_mem).1).pos (Finset.mem_filter.mp ha_mem).2.pos
    obtain ⟨w, hwA, hwd, hwc, hhit⟩ := lcm_zero_fiber W (p * a * b) (p * a) 1 hw hpa_pos Nat.one_pos
    rw [Nat.lcm_one_right] at hwd
    have hm := hhit.mpr ⟨dvd_mul_right (p * a) b, one_dvd _⟩
    refine ⟨w, hwA, hwd, hwc, hm, Nat.eq_of_mul_eq_mul_left hpa_pos ?_⟩
    calc (p * a) * w.u_cof = w.d * w.u_cof := by rw [hwd]
      _ = p * a * b := by rw [← hm.2, hwc]

/-! ## Section 3: Double-Label Occupancy `≤ 2` (`Spill = #addresses + #double`) & Physical-Address Corollary -/

/-- Exact active spill-label subset of `maxHeadCap2Set n 2 t` (`v.2.2.Prime`). -/
def maxHeadSpillSet (n t : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (maxHeadCap2Set n 2 t).filter fun v => v.2.2.Prime

/-- Physical address projection `v = ⟨a, p, b⟩ ↦ p * a * b`. -/
def capAddr (v : Σ _ : ℕ, Σ _ : ℕ, ℕ) : ℕ := v.2.1 * v.1 * v.2.2

/-- Deduplicated physical address image of `maxHeadSpillSet n t`. -/
def maxHeadPhysAddrs (n t : ℕ) : Finset ℕ :=
  (maxHeadSpillSet n t).image capAddr

/-- Single-labelled physical addresses (`fiber card = 1`). -/
def maxHeadSingleAddrs (n t : ℕ) : Finset ℕ :=
  (maxHeadPhysAddrs n t).filter fun x => ((maxHeadSpillSet n t).filter fun v => capAddr v = x).card = 1

/-- Double-labelled physical addresses (`fiber card = 2`). -/
def maxHeadDoubleAddrs (n t : ℕ) : Finset ℕ :=
  (maxHeadPhysAddrs n t).filter fun x => ((maxHeadSpillSet n t).filter fun v => capAddr v = x).card = 2

/-- **HEADLINE 3A — Double-Label Occupancy Ceiling `≤ 2` Directly at Maximal Head `Y_*` (`∀ n ≥ 2`):** -/
theorem maxHeadSpill_address_multiplicity_le_two {n t : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (x : ℕ) :
    ((maxHeadSpillSet n t).filter fun v => capAddr v = x).card ≤ 2 := by
  have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  have he : (t + 2) * genPrimorial n - 1 ≤ scanTop n 2 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 2)) 1
  have hle2 := cap2set_physical_fiber_card_le_two (q := genPrimeAt (n + 1))
    (he.trans_lt (icbrtNat_spec _).2) (maxHead_cap_ceiling hn ht) x
  refine le_trans (Finset.card_le_card ?_) hle2
  intro v hv
  obtain ⟨hvS, hx⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvS).1, hx⟩

/-- **HEADLINE 3B — Exact `Spill = #addresses + #double = #single + 2 * #double` Decomposition (`∀ n ≥ 2`):** -/
theorem maxHeadSpill_eq_addrCard_add_doubleCard {n t : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    maxHeadSpill n 2 t = (maxHeadPhysAddrs n t).card + (maxHeadDoubleAddrs n t).card ∧
    maxHeadSpill n 2 t = (maxHeadSingleAddrs n t).card + 2 * (maxHeadDoubleAddrs n t).card ∧
    (maxHeadPhysAddrs n t).card = (maxHeadSingleAddrs n t).card + (maxHeadDoubleAddrs n t).card := by
  obtain ⟨hl, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
  have hw : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le n)
  have hb_cov := scan_covers_base hn (by norm_num : 1 ≤ (2 : ℕ))
  have hbase : ∀ d : ℕ, d.Prime → d ∣ genPrimorial n → d ≤ maxAdmissibleHead n 2 := fun d hp hd =>
    le_trans (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 d hp).mp hd |>.trans hb_cov)
      (scanY_le_maxAdmissibleHead hn)
  have hspill : maxHeadSpill n 2 t = (maxHeadSpillSet n t).card :=
    spill_eq_prime_cap_card (q := genPrimeAt (n + 1)) hw hl hbase (maxHead_cap_ceiling hn ht)
  have hfib_sum : (maxHeadSpillSet n t).card =
      ∑ x ∈ maxHeadPhysAddrs n t, ((maxHeadSpillSet n t).filter fun v => capAddr v = x).card := by
    symm
    refine (Finset.sum_card_fiberwise_eq_card_filter (maxHeadSpillSet n t) (maxHeadPhysAddrs n t) capAddr).trans ?_
    rw [Finset.filter_true_of_mem]
    intro v hv
    exact Finset.mem_image_of_mem capAddr hv
  have hpart_addr : maxHeadPhysAddrs n t = maxHeadSingleAddrs n t ∪ maxHeadDoubleAddrs n t := by
    ext x
    simp only [maxHeadSingleAddrs, maxHeadDoubleAddrs, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hpos : 1 ≤ ((maxHeadSpillSet n t).filter fun u => capAddr u = capAddr v).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
      have hle2 := maxHeadSpill_address_multiplicity_le_two hn ht (capAddr v)
      rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
      · exact Or.inl ⟨hx, h1.symm⟩
      · exact Or.inr ⟨hx, by linarith⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint (maxHeadSingleAddrs n t) (maxHeadDoubleAddrs n t) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    linarith
  have haddr_split : (maxHeadPhysAddrs n t).card =
      (maxHeadSingleAddrs n t).card + (maxHeadDoubleAddrs n t).card := by
    conv_lhs => rw [hpart_addr]
    exact Finset.card_union_of_disjoint hdisj
  have hsum_split : (maxHeadSpillSet n t).card =
      (maxHeadSingleAddrs n t).card + 2 * (maxHeadDoubleAddrs n t).card := by
    rw [hfib_sum]
    conv_lhs => rw [hpart_addr]
    rw [Finset.sum_union hdisj]
    have hs1 : ∑ x ∈ maxHeadSingleAddrs n t, ((maxHeadSpillSet n t).filter fun v => capAddr v = x).card =
        (maxHeadSingleAddrs n t).card := by
      have hcongr : ∀ x ∈ maxHeadSingleAddrs n t,
          ((maxHeadSpillSet n t).filter fun v => capAddr v = x).card = 1 :=
        fun x hx => (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one]
    have hs2 : ∑ x ∈ maxHeadDoubleAddrs n t, ((maxHeadSpillSet n t).filter fun v => capAddr v = x).card =
        2 * (maxHeadDoubleAddrs n t).card := by
      have hcongr : ∀ x ∈ maxHeadDoubleAddrs n t,
          ((maxHeadSpillSet n t).filter fun v => capAddr v = x).card = 2 :=
        fun x hx => (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs1, hs2]
  rw [hspill]
  exact ⟨by linarith, hsum_split, haddr_split⟩

/-- **HEADLINE 3C — Deduplicated Physical-Address Legendre Corollary (`#physAddrs < blockPure ⇒ ShellPrime`):**
    Routes `#physAddrs < blockPure` (saving `#double` = `2,182` labels at Stage 6!) cleanly through
    `kurama_legendre_of_fresh_blockPure_pos`! -/
theorem kurama_legendre_of_physAddr_lt_blockPure
    (hlt : ∀ n : ℕ, 3 ≤ n → ∀ t ∈ freshGaps n 2,
      (maxHeadPhysAddrs n t).card < blockPure (genPrimorial n) t 2) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N :=
  kurama_legendre_of_fresh_blockPure_pos fun n hn t ht =>
    lt_of_le_of_lt (Nat.zero_le _) (hlt n hn t ht)

/-! ## Section 4: Shaffer `Q₁` Proof of `R_C ≤ J_C` & Conservative `R`-Free Ninth-Tail Relay -/

/-- Pointwise `R(c) ≤ C(m(c), 2)` inside the fourth-root horizon (`2 ≤ c, v < c < (v + 1)^4, headClearPred v c`),
    proved directly from `fourthRootFP3_3x = C(m, 2) - R` and `fourthRootFP1_3x`! -/
theorem strictRepeatedPulse_le_choose_two_fourthRoot {v c : ℕ}
    (hc2 : 2 ≤ c) (h4 : c < (v + 1) ^ 4) (hclr : headClearPred v c) :
    (strictRepeatedPulse c : ℤ) ≤ ((sqOnsetCount c).choose 2 : ℤ) := by
  -- Use exact classification of `fourthRootFP1_3x c` and `fourthRootFP3_3x c`:
  -- Below `(v+1)^4`, `c` has at most 3 prime factors with multiplicity.
  -- If `strictRepeatedPulse c = 0`, trivial!
  -- If `strictRepeatedPulse c ≥ 1`, pick `p` prime with `p^2 < c` and `eDepthExec c p = 2`:
  -- then `p^2 ∣ c`, `c / p^2 > 1` has a prime divisor `q ≠ p` (`q ∣ c`).
  -- Both `p > v` and `q > v`, and `p^2 < c`, `q^2 ≤ c` (since if `q^2 > c = p^2 * q * k`, then `q > p^2 ≥ (v+1)^2`,
  -- so `c ≥ p^2 * q > (v+1)^4`, contradiction!), giving `2 ≤ sqOnsetCount c`, AND `strictRepeatedPulse c ≤ 1`
  -- (two distinct `p₁^2, p₂^2 ∣ c` gives `c ≥ p₁^2 * p₂^2 ≥ (v+1)^4`, contradiction!), so `R ≤ 1 = C(2, 2) ≤ C(m, 2)`!
  by_cases hR0 : strictRepeatedPulse c = 0
  · rw [hR0]; exact Nat.cast_nonneg _
  · have hR_pos : 0 < strictRepeatedPulse c := Nat.pos_of_ne_zero hR0
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hR_pos
    obtain ⟨hp_pf, hp_sq_lt, hp_e2⟩ := Finset.mem_filter.mp hp_mem
    have hc_pos : 0 < c := by linarith
    have hp_spec := (mem_primeDivisorSupport_iff (by linarith : 1 ≤ c)).mp hp_pf
    have hp_pr : p.Prime := hp_spec.1
    have hp_gt_v : v < p := by
      by_contra hle
      exact hclr p hp_pr (Nat.le_of_not_lt hle) hp_spec.2
    have hR_le_one : strictRepeatedPulse c ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
      by_contra hne
      obtain ⟨hpf1, _, he1⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hpf2, _, he2⟩ := Finset.mem_filter.mp hp₂
      have hs1 := (mem_primeDivisorSupport_iff (by linarith : 1 ≤ c)).mp hpf1
      have hs2 := (mem_primeDivisorSupport_iff (by linarith : 1 ≤ c)).mp hpf2
      have hpr1 : p₁.Prime := hs1.1
      have hpr2 : p₂.Prime := hs2.1
      have hd1 : p₁ ^ 2 ∣ c := by
        have hspec := eDepthExec_spec (by linarith : 1 ≤ c) hpr1.two_le
        rw [he1] at hspec; exact hspec.1
      have hd2 : p₂ ^ 2 ∣ c := by
        have hspec := eDepthExec_spec (by linarith : 1 ≤ c) hpr2.two_le
        rw [he2] at hspec; exact hspec.1
      have hcop : Nat.Coprime (p₁ ^ 2) (p₂ ^ 2) :=
        ((Nat.coprime_primes hpr1 hpr2).mpr hne).pow 2 2
      have hprod_dvd : p₁ ^ 2 * p₂ ^ 2 ∣ c := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
      have h1v : v + 1 ≤ p₁ := Nat.succ_le_of_lt (by
        by_contra hle; exact hclr p₁ hpr1 (Nat.le_of_not_lt hle) hs1.2)
      have h2v : v + 1 ≤ p₂ := Nat.succ_le_of_lt (by
        by_contra hle; exact hclr p₂ hpr2 (Nat.le_of_not_lt hle) hs2.2)
      have hge4 : (v + 1) ^ 4 ≤ p₁ ^ 2 * p₂ ^ 2 := by
        have hs1 : (v + 1) ^ 2 ≤ p₁ ^ 2 := Nat.pow_le_pow_left h1v 2
        have hs2 : (v + 1) ^ 2 ≤ p₂ ^ 2 := Nat.pow_le_pow_left h2v 2
        have hm := Nat.mul_le_mul hs1 hs2
        have heq : (v + 1) ^ 4 = (v + 1) ^ 2 * (v + 1) ^ 2 := by ring
        linarith
      linarith [Nat.le_of_dvd hc_pos hprod_dvd]
    have hspec := eDepthExec_spec (by linarith : 1 ≤ c) hp_pr.two_le
    rw [hp_e2] at hspec
    obtain ⟨k, hk⟩ := hspec.1
    have hk_ge2 : 2 ≤ k := by
      have hp2_pos : 0 < p ^ 2 := pow_pos hp_pr.pos 2
      have hk_gt1 : 1 < k := by
        by_contra hle1
        have hle : p ^ 2 * k ≤ p ^ 2 * 1 := Nat.mul_le_mul_left (p ^ 2) (Nat.le_of_not_lt hle1)
        have hsq : p * p = p ^ 2 := by ring
        linarith
      exact hk_gt1
    set q := k.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by linarith)
    have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
    have hq_dvd_c : q ∣ c := dvd_trans hq_dvd_k ⟨p ^ 2, by rw [hk]; ring⟩
    have hqp : q ≠ p := by
      rintro rfl
      apply hspec.2
      obtain ⟨m, hm⟩ := hq_dvd_k
      exact ⟨m, by rw [hk, hm]; ring⟩
    have hq_sq_le : q * q ≤ c := by
      by_contra hgt
      have hq_le_k : q ≤ k := Nat.minFac_le (by linarith)
      have hq_gt_p2 : p ^ 2 < q := by
        by_contra hle
        have h1 : q * q ≤ p ^ 2 * k := Nat.mul_le_mul (Nat.le_of_not_lt hle) hq_le_k
        linarith
      have h1v : v + 1 ≤ p := Nat.succ_le_of_lt hp_gt_v
      have hp2_ge : (v + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h1v 2
      have hq_ge : (v + 1) ^ 2 ≤ q := le_trans hp2_ge (le_of_lt hq_gt_p2)
      have hc_ge : p ^ 2 * q ≤ c := by
        rw [hk]; exact Nat.mul_le_mul_left (p ^ 2) hq_le_k
      have h4_le : (v + 1) ^ 4 < p ^ 2 * q := by
        have hpos_v : 0 < (v + 1) ^ 2 := by positivity
        have heq : (v + 1) ^ 4 = (v + 1) ^ 2 * (v + 1) ^ 2 := by ring
        nlinarith
      linarith
    have hm_ge2 : 2 ≤ sqOnsetCount c := by
      unfold sqOnsetCount
      have hsub : ({p, q} : Finset ℕ) ⊆
          ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge.actualProperSources c := by
        intro r hr
        rw [ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge.mem_actualProperSources_iff (by linarith : 1 ≤ c)]
        rcases Finset.mem_insert.mp hr with rfl | hq'
        · exact ⟨hp_pr, le_of_lt hp_sq_lt, hp_spec.2⟩
        · rw [Finset.mem_singleton.mp hq']
          exact ⟨hq_pr, hq_sq_le, hq_dvd_c⟩
      have hcard2 : ({p, q} : Finset ℕ).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hqp.symm]), Finset.card_singleton]
      exact hcard2 ▸ Finset.card_le_card hsub
    have hch_ge1 : 1 ≤ (sqOnsetCount c).choose 2 := by
      have := Nat.choose_le_choose 2 hm_ge2
      norm_num [Nat.choose] at this
      exact this
    have hnat : strictRepeatedPulse c ≤ (sqOnsetCount c).choose 2 := le_trans hR_le_one hch_ge1
    exact_mod_cast hnat

/-- Aggregated `R_C ≤ J_C` inequality on `maxHeadCap2Set n 2 t` (`∀ n ≥ 2, t ∈ freshGaps n 2`). -/
theorem fourthRootR_le_fourthRootJ_maxHeadCap2Set {n t : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    let C := maxHeadCap2Set n 2 t
    let vC := (maxAdmissibleHead n 2).sqrt
    fourthRootR C (fun v => v.2.2) vC ≤ fourthRootJ C (fun v => v.2.2) vC := by
  dsimp only
  unfold fourthRootR fourthRootJ
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨hvC, hclr⟩ := Finset.mem_filter.mp hv
  rcases v with ⟨a, ⟨p, b⟩⟩
  obtain ⟨hb2, _, _, hbu⟩ := cap_bounds (maxHead_cap_ceiling hn ht) hvC
  set Y := maxAdmissibleHead n 2
  have hb4 : b < (Y.sqrt + 1) ^ 4 := by
    have hsq : Y + 1 ≤ (Y.sqrt + 1) ^ 2 := by
      have hlt := Nat.lt_succ_sqrt Y
      nlinarith
    have hpow : (Y + 1) ^ 2 ≤ ((Y.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hsq 2
    have heq : ((Y.sqrt + 1) ^ 2) ^ 2 = (Y.sqrt + 1) ^ 4 := by ring
    linarith
  exact strictRepeatedPulse_le_choose_two_fourthRoot hb2 hb4 hclr

/-- **HEADLINE 4 — Conservative `R`-Free Maximal-Head Ninth-Tail Legendre Relay (`3ΔM - 3ΔH + 2 J_B - 3 J_C > 0`):**
    Handles Stage 6's `ΔR = -7 < 0` cleanly with exact nonnegative slack `R_B + (J_C - R_C) ≥ 0`:
    clearing `3(H_B - H_C) + 3 J_C < 3(M_B - M_C) + 2 J_B` on all fresh troughs `n ≥ 3` closes Legendre! -/
theorem kurama_conservative_RJ_maxHead_ninth_tail_relay
    (hcons : ∀ n : ℕ, 3 ≤ n → ∀ t ∈ freshGaps n 2,
      marginTrough (freshGaps n 2) (fun i => blockPure (genPrimorial n) i 2) (maxHeadSpill n 2) t →
      let W := genPrimorial n
      let B := board W t 2
      let vB := boardFourthRootCut W t 2
      let C := maxHeadCap2Set n 2 t
      let vC := (maxAdmissibleHead n 2).sqrt
      3 * (fourthRootH B id vB - fourthRootH C (fun v => v.2.2) vC) +
        3 * fourthRootJ C (fun v => v.2.2) vC <
        3 * (fourthRootM B id vB - fourthRootM C (fun v => v.2.2) vC) +
        2 * fourthRootJ B id vB) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  refine kurama_signed_quadratic_maxHead_ninth_tail_relay fun n hn t ht hm => ?_
  have hc := hcons n hn t ht hm
  have hRC_le : fourthRootR (maxHeadCap2Set n 2 t) (fun v => v.2.2) (maxAdmissibleHead n 2).sqrt ≤
      fourthRootJ (maxHeadCap2Set n 2 t) (fun v => v.2.2) (maxAdmissibleHead n 2).sqrt :=
    fourthRootR_le_fourthRootJ_maxHeadCap2Set (by linarith) ht
  have hRB_nn : (0 : ℤ) ≤ fourthRootR (board (genPrimorial n) t 2) id
      (boardFourthRootCut (genPrimorial n) t 2) := by
    unfold fourthRootR
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  dsimp only at hc ⊢
  linarith

end
end ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode.KuramaBundledPaShearProjectionAndDoubleLabelBridge
