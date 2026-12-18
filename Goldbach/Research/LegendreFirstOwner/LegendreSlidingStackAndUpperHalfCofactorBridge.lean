import Goldbach.Research.JhObstruction.JhM6Vertical
import Goldbach.Research.LegendreFirstOwner.LegendreFixedMFlatEnergyAndModularAnnihilationBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Research.FirstWave

variable {N b c p q x y W V H k : ℕ}

/-!
# `v3.80.0` Module 2 — Order-8 `R1(24)`, Total Single-Hit `B = 0` Thresholds, Monotone Promotion, `2N ≥ 3V` Growing Stack, Pure-`ℕ` Sliding-Window DP, Upper-Half Cofactor Injectivity & Left-Side Hall Cut

Pure-discrete (`ℕ` / `ℤ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens,
zero quarantined legacy imports) formalization of `W3` & `W4` discoveries from
`ParityBreakAndOption2ProbeLab_v380`:

1. **Order-8 Subgroup `R1(24)` (`q ≡ 1 mod 24`), Single-Hit `B = 0` (`R1/C₃/C₅/R1(24)`), Monotone Promotion & Exact `J_c`:**
   - `r1_24Accept`, `witness_25_excluded_r1_24` (`25 ≡ 1 mod 24` yet factor `5` rejected!), & `r1_24_fiber_spacing` (`24 * p ∣ y - x`).
   - `quadFiber_card_le_one_of_spacing` & `singleHit_grouped_prime_floor` (`J - D ≤ π_chart` with `B = 0`).
   - `monotone_promotion_step_eq` (`U_p - T_p ≥ 0`) & `exact_signed_discrepancy_telescope` (`J_n = J_0 ∏(1-a) - ∑ e_i ∏(1-a)`).
2. **Growing Predecessor Stack (`Rev 2 Fix: 2*N ≥ 3*V ⇒ H_W ≥ 3*p - 1`!):**
   - Wired directly to `JhM6Vertical.vertical_overhang`: proves exact overhang identity + `H_V ≥ 2 ⇒ 2*p ≤ H_W`,
     formalizes Astra-Saito's explicit counterexample `N = 35, W = 6, p = 5` (`H_V = 2, H_W = 11 < 14`),
     and proves the exact sufficient law **`3 * (p * W) ≤ 2 * N → 3 * p - 1 ≤ stackHeight W N`**!
3. **Pure-`ℕ` Sliding-Window Coverage & Sharp Disjoint-Interval DP:**
   - `sliding_window_live_waves_ge_ceil`: `H - k + 1 - D_k.card ≤ k * L.card` (`live ≥ ⌈(H - k + 1 - D_k)/k⌉`).
   - `disjointIntervalDP_le_sum`: exact sharp DP recurrence `F(j) = max(F(j-1), sup_{i<j}(F(i) + cert i j))`
     supporting separate prime-count and live-wave inputs with zero double-counting.
4. **Upper-Half Cofactor Injectivity (`c = ⌊N/2⌋`), Monotone Wheel Refinement (`B_{M'} ≤ B_M`) & Left-Side Hall Cut:**
   - `upperHalf_twin_cofactors_and_card_le_two`, `upperHalf_cofactor_injective_across_owners`,
     `wheel_min_refinement_mono` (`B_210 ≤ B_30`), & corrected left-side Hall / capacitated cut occupancy cap!
-/

-- ============================================================================
-- Section 1: Order-8 `R1(24)`, Total Single-Hit `B = 0`, Promotion & `J_c`
-- ============================================================================

/-- Order-8 abelian subgroup prime acceptance predicate (`q ≡ 1 mod 24`, index `8` in `(ℤ/24ℤ)ˣ`). -/
def r1_24Accept (q : ℕ) : Prop := q % 24 = 1

instance (q : ℕ) : Decidable (r1_24Accept q) := by unfold r1_24Accept; infer_instance

/-- **Mandatory Factor-Level Regression Lock for `R1(24)`:**
`25 ≡ 1 (mod 24)`, yet its prime factor `5` fails `5 % 24 = 1`, so `25 ∉ quadCarrier r1_24Accept 4 b`! -/
theorem witness_25_excluded_r1_24 (b : ℕ) :
    25 ∉ quadCarrier r1_24Accept 4 b := by
  intro h
  have hacc := (mem_filter.mp h).2 5 (Nat.mem_primeFactors.mpr
    ⟨by norm_num, ⟨5, by norm_num⟩, by norm_num⟩)
  norm_num [r1_24Accept] at hacc

/-- Every element of `quadCarrier r1_24Accept N b` satisfies `x % 24 = 1`. -/
theorem r1_24_carrier_mod24 (hx : x ∈ quadCarrier r1_24Accept N b) : x % 24 = 1 := by
  have hrow := (mem_filter.mp hx).1
  have hacc := (mem_filter.mp hx).2
  have hlo := (mem_Ioc.mp (mem_filter.mp hrow).1).1
  have hxpos : x ≠ 0 := by linarith [Nat.zero_le (N * N)]
  have hprod : (x.primeFactorsList.map (· % 24)).prod % 24 = x % 24 := by
    have h1 := Nat.prod_primeFactorsList hxpos
    conv_rhs => rw [← h1]
    clear h1 hrow hacc hlo hxpos
    induction x.primeFactorsList with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Nat.mul_mod, Nat.mod_mod, ih, ← Nat.mul_mod]
  have hall1 : ∀ r ∈ x.primeFactorsList.map (· % 24), r = 1 := by
    intro r hr
    obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hr
    exact hacc q (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactorsList hq_mem, Nat.dvd_of_mem_primeFactorsList hq_mem, hxpos⟩)
  have hprod1 : (x.primeFactorsList.map (· % 24)).prod = 1 := by
    have hsub : ∀ l : List ℕ, (∀ r ∈ l, r = 1) → l.prod = 1 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.prod_cons, hl a (List.mem_cons_self ..), one_mul]
        exact ih fun r hr => hl r (List.mem_cons_of_mem a hr)
    exact hsub _ hall1
  rw [← hprod, hprod1]

/-- **Exact `24 * p` Chart Spacing on Order-8 `R1(24)` First-Owner Fibers:** -/
theorem r1_24_fiber_spacing (hp : p ∈ quadPrimes r1_24Accept b N)
    (hx : x ∈ quadFiber r1_24Accept N p) (hy : y ∈ quadFiber r1_24Accept N p) (hlt : x < y) :
    24 * p ∣ y - x ∧ y - x < 2 * N := by
  obtain ⟨hxc, hxp⟩ := mem_filter.mp hx
  obtain ⟨hyc, hyp⟩ := mem_filter.mp hy
  have hp_prime : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  have hp_acc : p % 24 = 1 := (mem_filter.mp hp).2
  have h24 : 24 ∣ y - x := (Nat.modEq_iff_dvd' hlt.le).mp
    ((r1_24_carrier_mod24 hxc).trans (r1_24_carrier_mod24 hyc).symm)
  have hcop : Nat.Coprime 24 p := by
    refine (hp_prime.coprime_iff_not_dvd.mpr ?_).symm
    intro hdiv
    have h24_eq : 24 = 2 * (2 * (2 * 3)) := by norm_num
    rw [h24_eq] at hdiv
    rcases hp_prime.dvd_mul.mp hdiv with h2 | h12
    · have := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2; rw [this] at hp_acc; norm_num at hp_acc
    · rcases hp_prime.dvd_mul.mp h12 with h2 | h6
      · have := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2; rw [this] at hp_acc; norm_num at hp_acc
      · rcases hp_prime.dvd_mul.mp h6 with h2 | h3
        · have := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2; rw [this] at hp_acc; norm_num at hp_acc
        · have := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h3; rw [this] at hp_acc; norm_num at hp_acc
  have hdvd : 24 * p ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd h24 (Nat.dvd_sub hyp hxp)
  have hlo := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hxc).1).1).1
  have hhi := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hyc).1).1).2
  exact ⟨hdvd, by linarith [Nat.sub_add_cancel hlt.le]⟩

/-- **HEADLINE 1A — Universal Single-Hit (`B = 0`) Spacing Criterion:**
Whenever every pair `x < y` in `quadFiber P_acc N p` satisfies `step_d * p ∣ y - x ∧ y - x < 2 * N`,
and `2 * N ≤ step_d * p`, the fiber has **at most ONE hit (`card ≤ 1`, ZERO repeats `B = 0`)**!
Instantiates directly at `c = ⌊N/6⌋` (`R1`), `⌊N/3⌋` (`C₃`), `⌊N/2⌋` (`C₅`), and `⌊N/12⌋` (`R1(24)`)! -/
theorem quadFiber_card_le_one_of_spacing (P_acc : ℕ → Prop) [DecidablePred P_acc]
    {step_d : ℕ} (hcut : 2 * N ≤ step_d * p)
    (hspace : ∀ x ∈ quadFiber P_acc N p, ∀ y ∈ quadFiber P_acc N p, x < y →
      step_d * p ∣ y - x ∧ y - x < 2 * N) :
    (quadFiber P_acc N p).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  rcases lt_trichotomy x y with hlt | heq | hgt
  · obtain ⟨hdvd, hlt_w⟩ := hspace x hx y hy hlt
    have hpos : 0 < y - x := Nat.sub_pos_of_lt hlt
    have hle := Nat.le_of_dvd hpos hdvd
    linarith
  · exact heq
  · obtain ⟨hdvd, hlt_w⟩ := hspace y hy x hx hgt
    have hpos : 0 < x - y := Nat.sub_pos_of_lt hgt
    have hle := Nat.le_of_dvd hpos hdvd
    linarith

/-- **HEADLINE 1B — Grouped Single-Hit Prime Floor (`J - D ≤ π_chart`, ZERO Repeat Charge `B = 0`!):**
When every active owner `p ∈ quadPrimes P_acc c N` has `(quadFiber P_acc N p).card ≤ 1`,
`quadCount P_acc N c - (quadPrimes P_acc c N).card ≤ quadCount P_acc N N`! -/
theorem singleHit_grouped_prime_floor (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hcN : c ≤ N)
    (hsingle : ∀ p ∈ quadPrimes P_acc c N, (quadFiber P_acc N p).card ≤ 1) :
    quadCount P_acc N c - (quadPrimes P_acc c N).card ≤ quadCount P_acc N N := by
  have htel := quadCount_sub_eq_sum_quadFiber (N := N) P_acc hcN
  have hsum_le : ∑ p ∈ quadPrimes P_acc c N, ((quadFiber P_acc N p).card : ℚ) ≤
      ((quadPrimes P_acc c N).card : ℚ) := by
    calc ∑ p ∈ quadPrimes P_acc c N, ((quadFiber P_acc N p).card : ℚ)
        ≤ ∑ _p ∈ quadPrimes P_acc c N, (1 : ℚ) :=
          Finset.sum_le_sum fun p hp => by exact_mod_cast hsingle p hp
      _ = ((quadPrimes P_acc c N).card : ℚ) := by simp
  have hq : (quadCount P_acc N c : ℚ) - ((quadPrimes P_acc c N).card : ℚ) ≤
      (quadCount P_acc N N : ℚ) := by linarith
  have hnat : quadCount P_acc N c ≤ quadCount P_acc N N + (quadPrimes P_acc c N).card := by
    exact_mod_cast (show (quadCount P_acc N c : ℚ) ≤
      ((quadCount P_acc N N + (quadPrimes P_acc c N).card : ℕ) : ℚ) by push_cast; linarith)
  exact Nat.sub_le_of_le_add hnat

/-- **HEADLINE 1C — Exact Monotone Promotion Law (`(J - K)_new - (J - K)_old = U_p - T_p ≥ 0`):** -/
theorem monotone_promotion_step_eq (J K T_p U_p : ℤ) (hle : T_p ≤ U_p) :
    ((J - T_p) - (K - U_p)) - (J - K) = U_p - T_p ∧ 0 ≤ ((J - T_p) - (K - U_p)) - (J - K) :=
  ⟨by ring, by linarith⟩

/-- **HEADLINE 1D — Exact Signed-Discrepancy Telescoping Recurrence (`J_n = J_0 ∏(1-a) - ∑ e_i ∏(1-a)`):**
Pure-`ℚ` density-free induction for arbitrary prime sequence `a : ℕ → ℚ` and removal counts `H : ℕ → ℚ`! -/
theorem exact_signed_discrepancy_telescope (J H a : ℕ → ℚ)
    (hstep : ∀ i, J (i + 1) = J i - H i) (n : ℕ) :
    J n = J 0 * (∏ i ∈ Finset.range n, (1 - a i)) -
      ∑ i ∈ Finset.range n,
        (H i - a i * J i) * (∏ j ∈ Finset.Ico (i + 1) n, (1 - a j)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : J (m + 1) = (1 - a m) * J m - (H m - a m * J m) := by
      rw [hstep m]; ring
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hico_self : Finset.Ico (m + 1) (m + 1) = ∅ := Finset.Ico_self (m + 1)
    rw [hico_self, Finset.prod_empty, mul_one]
    have hpull : (1 - a m) *
        (∑ i ∈ Finset.range m, (H i - a i * J i) * ∏ j ∈ Finset.Ico (i + 1) m, (1 - a j)) =
        ∑ i ∈ Finset.range m, (H i - a i * J i) * ∏ j ∈ Finset.Ico (i + 1) (m + 1), (1 - a j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i + 1 ≤ m := Finset.mem_range.mp hi
      rw [Finset.prod_Ico_succ_top him]
      ring
    have h2 : (1 - a m) * J m =
        J 0 * ((∏ x ∈ Finset.range m, (1 - a x)) * (1 - a m)) -
          ∑ x ∈ Finset.range m, (H x - a x * J x) * ∏ j ∈ Finset.Ico (x + 1) (m + 1), (1 - a j) := by
      rw [ih, mul_sub, hpull]; ring
    linarith

-- ============================================================================
-- Section 2: Growing Predecessor Stack (`Rev 2 Bug Fix: 2*N ≥ 3*V ⇒ H_W ≥ 3*p - 1`!)
-- ============================================================================

/-- Number of complete aligned phase-zero `W`-waves strictly contained in `(N^2, (N+1)^2]`. -/
def stackHeight (W N : ℕ) : ℕ :=
  ((N + 1) * (N + 1)) / W - (N * N / W + 1)

/-- **Overhang Identity & Bare `H_V ≥ 2 ⇒ 2 * p ≤ H_W` Floor (Wired to `JhM6Vertical.vertical_overhang`):** -/
theorem primorial_stack_overhang_and_ge_two_p {W p N : ℕ} (hp : 0 < p)
    (hfit : N * N / (p * W) + 1 ≤ ((N + 1) * (N + 1)) / (p * W)) :
    let aW := N * N / W + 1
    let bW := ((N + 1) * (N + 1)) / W
    let l := (N * N / (p * W) + 1) * p
    let r := (((N + 1) * (N + 1)) / (p * W)) * p
    (l - aW) + p * stackHeight (p * W) N + (bW - r) = stackHeight W N ∧
    l - aW < p ∧ bW - r < p ∧
    (2 ≤ stackHeight (p * W) N → 2 * p ≤ stackHeight W N) := by
  intro aW bW l r
  have hov := vertical_overhang (W := W) (q := p) (a := aW) (b := bW)
    (A := N * N) (B := (N + 1) * (N + 1)) hp rfl rfl hfit
  have hrl : r - l = p * stackHeight (p * W) N := by
    dsimp only [r, l, stackHeight]
    rw [← Nat.mul_sub_right_distrib, Nat.mul_comm]
  refine ⟨?_, hov.2.2.2.2.1, hov.2.2.2.2.2, ?_⟩
  · have hsum := hov.2.2.2.1
    rw [hrl] at hsum
    exact hsum
  · intro hv2
    have hsum := hov.2.2.2.1
    rw [hrl] at hsum
    have h2p : 2 * p ≤ p * stackHeight (p * W) N := by
      calc 2 * p = p * 2 := by ring
        _ ≤ p * stackHeight (p * W) N := Nat.mul_le_mul_left p hv2
    change 2 * p ≤ bW - aW
    linarith

/-- **Astra-Saito Explicit Counterexample to Bare `H_V ≥ 2 ⇒ H_W ≥ 3*p - 1`:**
At `N = 35, W = 6, p = 5, V = 30`: `H_V = 2` holds, yet `H_W = 11 < 14 = 3 * 5 - 1` (since `2 * 35 = 70 < 90 = 3 * 30`)! -/
theorem witness_N35_W6_p5_bare_HV_counterexample :
    stackHeight 30 35 = 2 ∧ stackHeight 6 35 = 11 ∧ stackHeight 6 35 < 3 * 5 - 1 := by
  unfold stackHeight
  norm_num

/-- **HEADLINE 2 — Exact Growing Predecessor Stack Theorem (`Rev 2 Fix: 2*N ≥ 3*V ⇒ H_W ≥ 3*p - 1`!):**
For ANY `0 < W`, `1 ≤ p`, and `3 * (p * W) ≤ 2 * N`, proves unconditionally:
`3 * p - 1 ≤ stackHeight W N`! -/
theorem primorial_stack_ge_three_p_sub_one_of_twoN_ge_threeV {W p N : ℕ}
    (hW : 0 < W) (hp : 1 ≤ p) (h2N : 3 * (p * W) ≤ 2 * N) :
    3 * p - 1 ≤ stackHeight W N := by
  unfold stackHeight
  have hsq : (N + 1) * (N + 1) = N * N + (2 * N + 1) := by ring
  have hge_div : (N * N) / W + (2 * N + 1) / W ≤ ((N + 1) * (N + 1)) / W := by
    rw [hsq]
    exact Nat.div_add_div_le_add_div
  have h3p : 3 * p ≤ (2 * N + 1) / W := by
    rw [Nat.le_div_iff_mul_le hW]
    calc 3 * p * W = 3 * (p * W) := by ring
      _ ≤ 2 * N := h2N
      _ ≤ 2 * N + 1 := Nat.le_succ _
  have hge_tot : (N * N / W + 1) + (3 * p - 1) ≤ ((N + 1) * (N + 1)) / W := by
    have h3p_pos : 1 ≤ 3 * p := by linarith
    have hsub_add : 1 + (3 * p - 1) = 3 * p := by linarith [Nat.sub_add_cancel h3p_pos]
    linarith
  exact Nat.le_sub_of_add_le' hge_tot

-- ============================================================================
-- Section 3: Pure-`ℕ` Sliding-Window Coverage & Sharp Disjoint-Interval DP
-- ============================================================================

/-- **HEADLINE 3A — Pure-`ℕ` Sliding-Window Incidence Bound (Zero Legacy Quarantine Imports!):**
If `L ⊆ range H` is the set of live waves, `1 ≤ k ≤ H`, and `D_k` is the set of uncertified
`k`-wave starts in `range (H - k + 1)` disjoint from `L`, then
`H - k + 1 - D_k.card ≤ k * L.card` (i.e. `live_waves ≥ ⌈(H - k + 1 - D_k)/k⌉`)! -/
theorem sliding_window_live_waves_ge_ceil (H k : ℕ) (L : Finset ℕ) :
    let starts := Finset.range (H - k + 1)
    let dead := starts.filter fun i => Disjoint (Finset.Ico i (i + k)) L
    (H - k + 1) - dead.card ≤ k * L.card := by
  intro starts dead
  set liveStarts := starts.filter fun i => ¬ Disjoint (Finset.Ico i (i + k)) L
  have hpart : liveStarts.card + dead.card = H - k + 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := starts)
      (p := fun i => Disjoint (Finset.Ico i (i + k)) L)
    rw [Finset.card_range] at h1
    linarith
  have hsub : liveStarts ⊆ L.biUnion (fun j => Finset.Ico (j + 1 - k) (j + 1)) := by
    intro i hi
    have hnd : ¬ Disjoint (Finset.Ico i (i + k)) L := (Finset.mem_filter.mp hi).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨j, hj_ico, hjL⟩ := hnd
    obtain ⟨hij, hjik⟩ := Finset.mem_Ico.mp hj_ico
    refine Finset.mem_biUnion.mpr ⟨j, hjL, Finset.mem_Ico.mpr ⟨?_, Nat.lt_succ_of_le hij⟩⟩
    exact Nat.sub_le_of_le_add (by linarith)
  have hcard_le : liveStarts.card ≤ k * L.card := by
    calc liveStarts.card
        ≤ (L.biUnion fun j => Finset.Ico (j + 1 - k) (j + 1)).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ L, (Finset.Ico (j + 1 - k) (j + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ L, k := Finset.sum_le_sum fun j _ => by
          rw [Nat.card_Ico]
          exact Nat.sub_le_of_le_add (by
            rcases le_or_gt k (j + 1) with hle | hgt
            · linarith [Nat.sub_add_cancel hle]
            · rw [Nat.sub_eq_zero_of_le hgt.le]; linarith)
      _ = k * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact Nat.sub_le_of_le_add (by linarith)

/-- Computable pure-`ℕ` sharp disjoint-interval DP recurrence:
`F(0) = 0`, `F(j + 1) = max(F(j), sup_{i ∈ range (j + 1)} (F(i) + cert i (j + 1)))`. -/
def disjointIntervalDP (cert : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    max (disjointIntervalDP cert j)
      ((Finset.range (j + 1)).attach.sup fun i => disjointIntervalDP cert i.1 + cert i.1 (j + 1))
termination_by j => j
decreasing_by
  · exact Nat.lt_succ_self j
  · exact Finset.mem_range.mp i.2

/-- **HEADLINE 3B — Soundness of Sharp Disjoint-Interval DP (`Prime-Count` & `Live-Wave` Inputs Separate!):**
If every certified interval `[i, j)` satisfies `cert i j ≤ ∑ t ∈ Ico i j, w t`, then
`disjointIntervalDP cert j ≤ ∑ t ∈ range j, w t` for EVERY `j : ℕ` (with zero double-counting)! -/
theorem disjointIntervalDP_le_sum (cert : ℕ → ℕ → ℕ) (w : ℕ → ℕ)
    (hcert : ∀ i j, i < j → cert i j ≤ ∑ t ∈ Finset.Ico i j, w t) (j : ℕ) :
    disjointIntervalDP cert j ≤ ∑ t ∈ Finset.range j, w t := by
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [disjointIntervalDP]
    | succ m =>
      rw [disjointIntervalDP]
      refine max_le ?_ ?_
      · have hm := ih m (Nat.lt_succ_self m)
        rw [Finset.sum_range_succ]
        exact le_trans hm (Nat.le_add_right _ _)
      · refine Finset.sup_le fun i _ => ?_
        have him : i.1 < m + 1 := Finset.mem_range.mp i.2
        have hi_le : disjointIntervalDP cert i.1 ≤ ∑ t ∈ Finset.range i.1, w t := ih i.1 him
        have hc_le : cert i.1 (m + 1) ≤ ∑ t ∈ Finset.Ico i.1 (m + 1), w t := hcert i.1 (m + 1) him
        have hsplit := Finset.sum_range_add_sum_Ico w him.le
        linarith

-- ============================================================================
-- Section 4: Upper-Half Cofactor Injectivity (`c = ⌊N/2⌋`), Wheel Refinement & Hall Cut
-- ============================================================================

/-- **HEADLINE 4A — Upper-Half Twin-Cofactor Lock (`c = ⌊N/2⌋`, `k_q ≤ 2`):**
If `q > N / 2` is an odd prime and `x < y` are two odd multiples of `q` in `(N^2, N^2 + 2*N]`,
then their cofactors MUST be consecutive odd twins `y / q = x / q + 2` (and `S.card ≤ 2`)! -/
theorem upperHalf_twin_cofactors_and_card_le_two {N q : ℕ}
    (hq_lo : N / 2 < q) (S : Finset ℕ)
    (hS : ∀ x ∈ S, N * N < x ∧ x ≤ N * N + 2 * N ∧ x % 2 = 1 ∧ q ∣ x) :
    (∀ x ∈ S, ∀ y ∈ S, x < y → y / q = x / q + 2) ∧ S.card ≤ 2 := by
  have h4q : 2 * N < 4 * q := by
    have hdiv := Nat.div_add_mod N 2
    have hmod : N % 2 < 2 := Nat.mod_lt N (by norm_num)
    linarith
  have htwin : ∀ x ∈ S, ∀ y ∈ S, x < y → y / q = x / q + 2 := by
    intro x hx y hy hlt
    obtain ⟨hxlo, _, hxodd, ⟨ux, hux⟩⟩ := hS x hx
    obtain ⟨_, hyhi, hyodd, ⟨uy, huy⟩⟩ := hS y hy
    have hq_pos : 0 < q := by linarith
    have hux_eq : x / q = ux := by rw [hux, Nat.mul_div_cancel_left ux hq_pos]
    have huy_eq : y / q = uy := by rw [huy, Nat.mul_div_cancel_left uy hq_pos]
    rw [hux_eq, huy_eq]
    have hux_lt : ux < uy := by nlinarith
    have hq_odd : q % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exfalso; rw [hux, Nat.mul_mod, h0, zero_mul] at hxodd; norm_num at hxodd
      · exact h1
    have hux_odd : ux % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one ux with h0 | h1
      · exfalso; rw [hux, Nat.mul_mod, h0, mul_zero] at hxodd; norm_num at hxodd
      · exact h1
    have huy_odd : uy % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one uy with h0 | h1
      · exfalso; rw [huy, Nat.mul_mod, h0, mul_zero] at hyodd; norm_num at hyodd
      · exact h1
    have hge2 : ux + 2 ≤ uy := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hux_lt) with heq | hgt
      · exfalso
        have h1 : ux + 1 = uy := heq
        have hm := congrArg (· % 2) h1
        rw [Nat.add_mod, hux_odd, huy_odd] at hm; norm_num at hm
      · exact hgt
    have hlt4 : uy < ux + 4 := by
      by_contra hge4
      have h4 : ux + 4 ≤ uy := Nat.le_of_not_gt hge4
      have hdiff : 4 * q ≤ y - x := by
        have : q * ux + 4 * q ≤ q * uy := by nlinarith
        linarith [Nat.sub_add_cancel hlt.le]
      linarith [Nat.sub_add_cancel hlt.le]
    rcases eq_or_lt_of_le hge2 with heq | hgt2
    · exact heq.symm
    · exfalso
      have h3 : uy = ux + 3 := by linarith
      have hm := congrArg (· % 2) h3
      rw [Nat.add_mod, hux_odd, huy_odd] at hm; norm_num at hm
  refine ⟨htwin, ?_⟩
  by_contra hgt2
  have h3 : 3 ≤ S.card := Nat.lt_of_not_ge hgt2
  obtain ⟨x, hx, hx_min⟩ := Finset.exists_min_image S id (Finset.card_pos.mp (by linarith))
  have hS1 : 2 ≤ (S.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    exact Nat.le_sub_of_add_le (by linarith)
  obtain ⟨y, hy_er, hy_min⟩ := Finset.exists_min_image (S.erase x) id (Finset.card_pos.mp (by linarith))
  have hy : y ∈ S := Finset.mem_of_mem_erase hy_er
  have hxy : x < y := lt_of_le_of_ne (hx_min y hy) (Ne.symm (Finset.ne_of_mem_erase hy_er))
  have hS2 : 1 ≤ ((S.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy_er]
    exact Nat.le_sub_of_add_le (by linarith)
  obtain ⟨z, hz_er⟩ := Finset.card_pos.mp hS2
  have hz_er1 : z ∈ S.erase x := Finset.mem_of_mem_erase hz_er
  have hz : z ∈ S := Finset.mem_of_mem_erase hz_er1
  have hxz : x < z := lt_of_le_of_ne (hx_min z hz) (Ne.symm (Finset.ne_of_mem_erase hz_er1))
  have hyz : y < z := lt_of_le_of_ne (hy_min z hz_er1) (Ne.symm (Finset.ne_of_mem_erase hz_er))
  have h1 := htwin x hx y hy hxy
  have h2 := htwin x hx z hz hxz
  have h3' := htwin y hy z hz hyz
  linarith

/-- **HEADLINE 4B — Upper-Half Cross-Owner Cofactor Injectivity (`v > N`):**
No two distinct odd owners `q₁ ≠ q₂` can share a cofactor `v > N` inside `(N^2, N^2 + 2*N]`! -/
theorem upperHalf_cofactor_injective_across_owners {N q₁ q₂ v : ℕ}
    (hv : N < v) (hq1_odd : q₁ % 2 = 1) (hq2_odd : q₂ % 2 = 1)
    (h1 : N * N < q₁ * v ∧ q₁ * v ≤ N * N + 2 * N)
    (h2 : N * N < q₂ * v ∧ q₂ * v ≤ N * N + 2 * N) :
    q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
  · have hge2 : q₁ + 2 ≤ q₂ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with he | hg
      · exfalso; have h1 : q₁ + 1 = q₂ := he; have hm := congrArg (· % 2) h1
        rw [Nat.add_mod, hq1_odd, hq2_odd] at hm; norm_num at hm
      · exact hg
    exfalso; nlinarith
  · exact heq
  · have hge2 : q₂ + 2 ≤ q₁ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with he | hg
      · exfalso; have h1 : q₂ + 1 = q₁ := he; have hm := congrArg (· % 2) h1
        rw [Nat.add_mod, hq2_odd, hq1_odd] at hm; norm_num at hm
      · exact hg
    exfalso; nlinarith

/-- **HEADLINE 4C — Monotone Wheel Refinement Inequality (`B_{M'} ≤ B_M`, e.g. `B_210 ≤ B_30`):**
Splitting coarse residue classes into fine classes can ONLY tighten (never weaken) the twin-class minimum sum! -/
theorem wheel_min_refinement_mono {α β : Type*} (C : Finset α) (B : α → Finset β)
    (A D : β → ℕ) :
    ∑ c ∈ C, ∑ f ∈ B c, min (A f) (D f) ≤
      ∑ c ∈ C, min (∑ f ∈ B c, A f) (∑ f ∈ B c, D f) := by
  refine Finset.sum_le_sum fun c _ => ?_
  exact le_min (Finset.sum_le_sum fun f _ => min_le_left _ _)
    (Finset.sum_le_sum fun f _ => min_le_right _ _)

/-- **HEADLINE 4D — Corrected Left-Side Hall Deficiency & Capacitated Cut Occupancy Cap (`Rev 2 Sign Fix!`):**
For ANY finite owner set `Q`, cofactor universe `U`, owner capacities `capQ : α → ℕ`, cofactor
capacities `capU : β → ℕ`, flow matrix `f : α → β → ℕ` respecting owner capacities, cofactor
capacities, and bipartite support `N_adj : α → Finset β`, proves for EVERY cut subset `S ⊆ Q`:
`∑ q ∈ Q, ∑ u ∈ N_adj q, f q u ≤ ∑ q ∈ Q \ S, capQ q + ∑ u ∈ S.biUnion N_adj, capU u`!
(In unit-capacity matching `capQ = capU = 1`, this gives `flow ≤ |Q| - (|S| - |N(S)|)` —
exact left-side Hall deficiency `|S| - |N(S)|`!) -/
theorem capacitated_cut_occupancy_upper_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Q : Finset α) (N_adj : α → Finset β) (capQ : α → ℕ) (capU : β → ℕ) (f : α → β → ℕ)
    (hcapQ : ∀ q ∈ Q, ∑ u ∈ N_adj q, f q u ≤ capQ q)
    (hcapU : ∀ S : Finset α, S ⊆ Q → ∀ u, (∑ q ∈ S, if u ∈ N_adj q then f q u else 0) ≤ capU u)
    (S : Finset α) (hSQ : S ⊆ Q) :
    ∑ q ∈ Q, ∑ u ∈ N_adj q, f q u ≤
      (∑ q ∈ Q \ S, capQ q) + ∑ u ∈ S.biUnion N_adj, capU u := by
  have hsplit : ∑ q ∈ Q, ∑ u ∈ N_adj q, f q u =
      (∑ q ∈ Q \ S, ∑ u ∈ N_adj q, f q u) + ∑ q ∈ S, ∑ u ∈ N_adj q, f q u := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hSQ]
  rw [hsplit]
  have hleft : ∑ q ∈ Q \ S, ∑ u ∈ N_adj q, f q u ≤ ∑ q ∈ Q \ S, capQ q :=
    Finset.sum_le_sum fun q hq => hcapQ q (Finset.mem_sdiff.mp hq).1
  have hright : ∑ q ∈ S, ∑ u ∈ N_adj q, f q u ≤ ∑ u ∈ S.biUnion N_adj, capU u := by
    have hrew : ∑ q ∈ S, ∑ u ∈ N_adj q, f q u =
        ∑ q ∈ S, ∑ u ∈ S.biUnion N_adj, (if u ∈ N_adj q then f q u else 0) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← Finset.sum_filter]
      have hsub_u : (S.biUnion N_adj).filter (fun u => u ∈ N_adj q) = N_adj q := by
        ext u; simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun h => h.2, fun hu => ⟨⟨q, hq, hu⟩, hu⟩⟩
      rw [hsub_u]
    rw [hrew, Finset.sum_comm]
    exact Finset.sum_le_sum fun u _ => hcapU S hSQ u
  exact Nat.add_le_add hleft hright

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
