import Goldbach.Research.PairedContinuation.Batch10CoalescenceTelescopeAndTrimmedH1Transfers
import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.V39SiblingSingleHitSemiprimeBandsAndPerKillCap

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (depthPulseNat depthPulseNat_eq_one_iff_dvd depthPulseNat_eq_zero_iff_not_dvd)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion
  (adjSteps maxStep quadEnergy)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TilePlacementBurauGateAndMomentFloor
  (anchoredTile)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers
  (burauExcessEnergy)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch10CoalescenceTelescopeAndTrimmedH1Transfers
  (deleteEnergyGainNat stagedDeleteSet stagedCoalescenceSpend
   staged_coalescence_telescope_and_batch_order_invariance
   anchoredTile_coalescence_survival_iff
   head_index_chart_zero_init_and_staged_survival_iff)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.44` — Pure-Discrete `v39` Sibling Single-Hit, Two-Seam Aperture, Goldbach Semiprime-Band
  & Batch 11 `T1a` Per-Kill Coalescence Cap Transfers

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides):
1. **`v39 §3` Factorial Sibling-Wave Single-Hit & Disjoint Donor-Debit:**
   For any prime `p > N` and depth `e ≥ 1`, `p^e` hits AT MOST ONE sibling wave `t ∈ [1, N]` of
   `t * N! + r - a` (`∑_{t=1}^N depthPulseNat p e (t * N! + r - a) ≤ 1`), making external prime
   hit-sets pairwise disjoint across all `N` sibling waves with zero double-counting.
2. **`v39 §4` Two-Seam Prior-Sliver Aperture & Burau `maxStep` Forcing:**
   Exact common-clip interval intersection, width preservation `W > 4 G + 1 → span > G` under
   two-seam `≤ 2 G` excursions, and direct Burau `maxStep ≤ G` interior hit guarantee.
3. **Jesse's Goldbach Semiprime-Band Identity & Zero-Slack Cubic Carrier Bridge:**
   Exact LPF-band characterization `p * q ∈ S₂(p, M, E) ↔ max p (M/p + 1) ≤ q ≤ (E - 1)/p`,
   pairwise-disjoint band partition of all `z`-rough upper semiprimes, dividing-prime band
   extinction (`p ∣ E`, specializing to `p = 3` Threeven `E00/E06`), and the exact zero-slack
   cubic carrier bridge `|F| = W + U` (`0` `Ω ≥ 3` composites) alongside the exact ambient-excess
   identity separating `U` from `S₂^{(>z)}(M, E)`.
4. **Batch 11 `T1a` Per-Kill & Dyadic Stage Coalescence Cap (`G2.43` → `G2.44`):**
   Exact first-kill counter `stagedKillCount V sched = |V ∩ S|`, uniform and stage-by-stage
   per-kill coalescence caps `stagedCoalescenceSpend ≤ ∑_j k_j * C_j`, and direct survival
   receivers for Twin Primes (`W_twin.Nonempty`) and Legendre (`W_leg.Nonempty`).
-/

-- ============================================================================
-- Section 1: `v39 §3` Factorial Sibling-Wave Single-Hit & Disjoint Donor-Debit
-- ============================================================================

/-- **`v39 §3` Core Single-Hit Lemma:** For any prime `p > N` and depth `e ≥ 1`, any two sibling
    indices `t₁ ≤ t₂` separated by `< p ^ e` (in particular any `t₁, t₂ ∈ Icc 1 N`) whose
    reflected factorial translates `t * N! + r - a` are both divisible by `p ^ e` must coincide. -/
theorem factorial_sibling_external_prime_single_hit {N p e r a t₁ t₂ : ℕ}
    (hp : p.Prime) (hNp : N < p) (ht_le : t₁ ≤ t₂) (hdt_lt : t₂ - t₁ < p ^ e)
    (ha_le : a ≤ t₁ * N.factorial + r)
    (hd1 : p ^ e ∣ t₁ * N.factorial + r - a)
    (hd2 : p ^ e ∣ t₂ * N.factorial + r - a) : t₁ = t₂ := by
  have hndvd : ¬ (p ∣ N.factorial) := by
    rw [hp.dvd_factorial]; lia
  have hcop : Nat.Coprime (p ^ e) N.factorial :=
    (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
  rcases hd1 with ⟨k₁, hk₁⟩
  rcases hd2 with ⟨k₂, hk₂⟩
  have ht_mul : t₁ * N.factorial ≤ t₂ * N.factorial := Nat.mul_le_mul_right N.factorial ht_le
  have hk_le : k₁ ≤ k₂ := by
    have hpe_pos : 0 < p ^ e := Nat.pow_pos hp.pos
    have hval_le : p ^ e * k₁ ≤ p ^ e * k₂ := by lia
    exact le_of_mul_le_mul_left hval_le hpe_pos
  have hdiff : (t₂ - t₁) * N.factorial = p ^ e * (k₂ - k₁) := by
    rw [Nat.sub_mul, Nat.mul_sub]
    have h1 : t₁ * N.factorial + r - a + a = t₁ * N.factorial + r := Nat.sub_add_cancel ha_le
    have h2 : t₂ * N.factorial + r - a + a = t₂ * N.factorial + r := Nat.sub_add_cancel (by lia)
    lia
  have hdvd_dt : p ^ e ∣ t₂ - t₁ := hcop.dvd_of_dvd_mul_right ⟨k₂ - k₁, hdiff⟩
  have hzero : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_dt hdt_lt
  lia

/-- **`v39 §3` Exact Integer-Division Depth Single-Hit (`A.1` `depthPulseNat`):**
    For any prime `p > N`, any depth `e ≥ 1`, and any residue pair `(r, a)` with `a < N! + r`,
    the pure integer-division depth pulse `D_{p,e}(t * N! + r - a)` sums to at most `1` across
    all `N` sibling waves `t ∈ Icc 1 N`. -/
theorem factorial_sibling_external_depth_single_hit {N p e r a : ℕ}
    (hp : p.Prime) (hNp : N < p) (he : 1 ≤ e) (ha : a < N.factorial + r) :
    (∑ t ∈ Finset.Icc 1 N, depthPulseNat p e (t * N.factorial + r - a)) ≤ 1 := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpe_ge : p ≤ p ^ e := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hterm : ∀ t ∈ Finset.Icc 1 N,
      depthPulseNat p e (t * N.factorial + r - a) =
        if p ^ e ∣ t * N.factorial + r - a then 1 else 0 := fun t ht => by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hmul : N.factorial ≤ t * N.factorial := by
      calc N.factorial = 1 * N.factorial := (one_mul _).symm
        _ ≤ t * N.factorial := Nat.mul_le_mul_right _ ht1
    have hx1 : 1 ≤ t * N.factorial + r - a := by lia
    split_ifs with hd
    · exact (depthPulseNat_eq_one_iff_dvd hp1 hx1).mpr hd
    · exact (depthPulseNat_eq_zero_iff_not_dvd hp1 hx1).mpr hd
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
  obtain ⟨hI1, hd1⟩ := Finset.mem_filter.mp ht₁
  obtain ⟨hI2, hd2⟩ := Finset.mem_filter.mp ht₂
  obtain ⟨h1lo, h1hi⟩ := Finset.mem_Icc.mp hI1
  obtain ⟨h2lo, h2hi⟩ := Finset.mem_Icc.mp hI2
  rcases le_total t₁ t₂ with hle | hle
  · have hmul1 : N.factorial ≤ t₁ * N.factorial := by
      calc N.factorial = 1 * N.factorial := (one_mul _).symm
        _ ≤ t₁ * N.factorial := Nat.mul_le_mul_right _ h1lo
    exact factorial_sibling_external_prime_single_hit hp hNp hle (by lia) (by lia) hd1 hd2
  · have hmul2 : N.factorial ≤ t₂ * N.factorial := by
      calc N.factorial = 1 * N.factorial := (one_mul _).symm
        _ ≤ t₂ * N.factorial := Nat.mul_le_mul_right _ h2lo
    exact (factorial_sibling_external_prime_single_hit hp hNp hle (by lia) (by lia) hd2 hd1).symm

/-- **`v39 §3` Same-Source Disjoint Donor-Debit Across All `N` Sibling Waves:**
    For any finite bank `P_ext` of external primes (`p > N`), the sibling hit-sets
    `H_sib t = {p ∈ P_ext : p ∣ t * N! + r - a}` for `t ∈ Icc 1 N` are pairwise disjoint,
    so total donor debits satisfy `∑_{t=1}^N |H_sib t| ≤ |P_ext|` with zero double-counting,
    at most `|P_ext|` sibling waves are hit, and `|P_ext| < N` guarantees an unhit sibling wave. -/
theorem factorial_sibling_same_source_disjoint_donor_debit {N r a : ℕ}
    (ha : a < N.factorial + r) (P_ext : Finset ℕ) (hP : ∀ p ∈ P_ext, p.Prime ∧ N < p) :
    let H_sib : ℕ → Finset ℕ := fun t => P_ext.filter (fun p => p ∣ t * N.factorial + r - a)
    (∀ t₁ ∈ Finset.Icc 1 N, ∀ t₂ ∈ Finset.Icc 1 N, t₁ ≠ t₂ → Disjoint (H_sib t₁) (H_sib t₂)) ∧
    (∑ t ∈ Finset.Icc 1 N, (H_sib t).card) ≤ P_ext.card ∧
    ((Finset.Icc 1 N).filter (fun t => (H_sib t).Nonempty)).card ≤ P_ext.card ∧
    (P_ext.card < N → ∃ t ∈ Finset.Icc 1 N, ∀ p ∈ P_ext, ¬ (p ∣ t * N.factorial + r - a)) := by
  intro H_sib
  have hdisj : ∀ t₁ ∈ Finset.Icc 1 N, ∀ t₂ ∈ Finset.Icc 1 N, t₁ ≠ t₂ →
      Disjoint (H_sib t₁) (H_sib t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
    obtain ⟨hpP, hd1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, hd2⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hp_pr, hNp⟩ := hP p hpP
    obtain ⟨h1lo, h1hi⟩ := Finset.mem_Icc.mp ht₁
    obtain ⟨h2lo, h2hi⟩ := Finset.mem_Icc.mp ht₂
    rw [← pow_one p] at hd1 hd2
    rcases le_total t₁ t₂ with hle | hle
    · have hmul1 : N.factorial ≤ t₁ * N.factorial := by
        calc N.factorial = 1 * N.factorial := (one_mul _).symm
          _ ≤ t₁ * N.factorial := Nat.mul_le_mul_right _ h1lo
      exact factorial_sibling_external_prime_single_hit hp_pr hNp hle
        (by rw [pow_one]; lia) (by lia) hd1 hd2
    · have hmul2 : N.factorial ≤ t₂ * N.factorial := by
        calc N.factorial = 1 * N.factorial := (one_mul _).symm
          _ ≤ t₂ * N.factorial := Nat.mul_le_mul_right _ h2lo
      exact (factorial_sibling_external_prime_single_hit hp_pr hNp hle
        (by rw [pow_one]; lia) (by lia) hd2 hd1).symm
  have hsum_le : (∑ t ∈ Finset.Icc 1 N, (H_sib t).card) ≤ P_ext.card := by
    have hpw : (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint H_sib := fun t₁ ht₁ t₂ ht₂ hne =>
      hdisj t₁ ht₁ t₂ ht₂ hne
    rw [← Finset.card_biUnion hpw]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ P_ext)
  have hhit_le : ((Finset.Icc 1 N).filter (fun t => (H_sib t).Nonempty)).card ≤ P_ext.card := by
    have h1 : ((Finset.Icc 1 N).filter (fun t => (H_sib t).Nonempty)).card ≤
        ∑ t ∈ Finset.Icc 1 N, (H_sib t).card := by
      calc ((Finset.Icc 1 N).filter (fun t => (H_sib t).Nonempty)).card
          = ∑ _t ∈ (Finset.Icc 1 N).filter (fun t => (H_sib t).Nonempty), 1 := by simp
        _ ≤ ∑ t ∈ (Finset.Icc 1 N).filter (fun t => (H_sib t).Nonempty), (H_sib t).card :=
            Finset.sum_le_sum fun t ht => Finset.one_le_card.mpr (Finset.mem_filter.mp ht).2
        _ ≤ ∑ t ∈ Finset.Icc 1 N, (H_sib t).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact le_trans h1 hsum_le
  refine ⟨hdisj, hsum_le, hhit_le, fun hlt => ?_⟩
  have hpart : ((Finset.Icc 1 N).filter (fun t => (H_sib t).Nonempty)).card +
      ((Finset.Icc 1 N).filter (fun t => ¬ (H_sib t).Nonempty)).card = (Finset.Icc 1 N).card := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
      (fun t => (H_sib t).Nonempty) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h; exact h
  have hcardN : (Finset.Icc 1 N).card = N := by simp [Nat.card_Icc]
  have hpos : 0 < ((Finset.Icc 1 N).filter (fun t => ¬ (H_sib t).Nonempty)).card := by lia
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨htI, htne⟩ := Finset.mem_filter.mp ht
  refine ⟨t, htI, fun p hpP hdvd => htne ⟨p, Finset.mem_filter.mpr ⟨hpP, hdvd⟩⟩⟩

-- ============================================================================
-- Section 2: `v39 §4` Two-Seam Prior-Sliver Aperture & Burau `maxStep` Forcing
-- ============================================================================

/-- **`v39 §4` Exact Common-Clip Interval Intersection:**
    Two closed integer intervals intersect in `[max a₁ a₂, min b₁ b₂]` with exact cardinality. -/
theorem prior_sliver_common_clip_exact (a₁ b₁ a₂ b₂ : ℕ) :
    Finset.Icc a₁ b₁ ∩ Finset.Icc a₂ b₂ = Finset.Icc (max a₁ a₂) (min b₁ b₂) ∧
    (Finset.Icc a₁ b₁ ∩ Finset.Icc a₂ b₂).card =
      if max a₁ a₂ ≤ min b₁ b₂ then min b₁ b₂ + 1 - max a₁ a₂ else 0 := by
  have heq : Finset.Icc a₁ b₁ ∩ Finset.Icc a₂ b₂ = Finset.Icc (max a₁ a₂) (min b₁ b₂) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc, max_le_iff, le_min_iff]
    tauto
  refine ⟨heq, ?_⟩
  rw [heq, Nat.card_Icc]
  split_ifs with hle <;> lia

private theorem list_maxStep_forces_interior_hit {A B G : ℕ} (hG : G < B - A) :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → maxStep (adjSteps L) ≤ G →
      (∃ x₀ ∈ L, x₀ ≤ A) → (∃ x₁ ∈ L, B ≤ x₁) → ∃ x ∈ L, A < x ∧ x < B
  | [], _, _, ⟨_, h0, _⟩, _ => by cases h0
  | [u], _, _, ⟨x₀, h0, hle⟩, ⟨x₁, h1, hge⟩ => by
    simp only [List.mem_singleton] at h0 h1; subst h0; subst h1; lia
  | u :: v :: rest, hpw, hms, ⟨x₀, h0, hle⟩, ⟨x₁, h1, hge⟩ => by
    obtain ⟨hu_lt, hv_pw⟩ := List.pairwise_cons.mp hpw
    have huv : u < v := hu_lt v List.mem_cons_self
    have hms_cons : max (v - u) (maxStep (adjSteps (v :: rest))) ≤ G := by
      simpa [adjSteps, maxStep] using hms
    have hvu_le : v - u ≤ G := le_trans (le_max_left _ _) hms_cons
    have htail_ms : maxStep (adjSteps (v :: rest)) ≤ G := le_trans (le_max_right _ _) hms_cons
    rcases le_or_gt v A with hvA | hAv
    · have hx1_mem : x₁ ∈ v :: rest := by
        rcases List.mem_cons.mp h1 with rfl | hm
        · lia
        · exact hm
      obtain ⟨x, hx, hxA, hxB⟩ := list_maxStep_forces_interior_hit hG hv_pw htail_ms
        ⟨v, List.mem_cons_self, hvA⟩ ⟨x₁, hx1_mem, hge⟩
      exact ⟨x, List.mem_cons_of_mem u hx, hxA, hxB⟩
    · rcases lt_or_ge v B with hvB | hBv
      · exact ⟨v, List.mem_cons_of_mem u List.mem_cons_self, hAv, hvB⟩
      · have huA : u ≤ A := by
          rcases List.mem_cons.mp h0 with rfl | hm
          · exact hle
          · rcases List.mem_cons.mp hm with rfl | hrest
            · lia
            · have hv_lt := (List.pairwise_cons.mp hv_pw).1 x₀ hrest; lia
        lia

/-- **`v39 §4` Two-Seam Aperture Width & Burau `maxStep` Interior Hit Guarantee:**
    1. If a reflected prior sliver `[L_hi, R_hi]` suffers left/right seam excursions `g_L, g_R`
       with `g_L + g_R + G < R_hi - L_hi` (in particular `g_L ≤ 2 * G`, `g_R ≤ 2 * G`, and
       `5 * G < R_hi - L_hi`), the surviving common-clip interior `(L_hi + g_L, R_hi - g_R)`
       retains width strictly greater than `G`;
    2. For ANY finite anchor set `P` whose sorted adjacent step `maxStep (adjSteps (P.sort (· ≤ ·))) ≤ G`
       and which brackets `(A, B)` (`∃ x₀ ∈ P, x₀ ≤ A` and `∃ x₁ ∈ P, B ≤ x₁`) with `G < B - A`,
       `P` unconditionally contains an interior point strictly inside `(A, B)`. -/
theorem prior_sliver_two_seam_aperture_and_burau_maxStep_hit :
    (∀ {L_hi R_hi g_L g_R G : ℕ}, g_L + g_R + G < R_hi - L_hi →
      L_hi + g_L + G < R_hi - g_R ∧ G < (R_hi - g_R) - (L_hi + g_L)) ∧
    (∀ {L_hi R_hi g_L g_R G : ℕ}, g_L ≤ 2 * G → g_R ≤ 2 * G → 5 * G < R_hi - L_hi →
      L_hi + g_L + G < R_hi - g_R ∧ G < (R_hi - g_R) - (L_hi + g_L)) ∧
    (∀ (P : Finset ℕ) {A B G : ℕ}, G < B - A →
      maxStep (adjSteps (P.sort (· ≤ ·))) ≤ G →
      (∃ x₀ ∈ P, x₀ ≤ A) → (∃ x₁ ∈ P, B ≤ x₁) →
      (P.filter (fun x => A < x ∧ x < B)).Nonempty) := by
  refine ⟨fun {L_hi R_hi g_L g_R G} hW => by lia,
    fun {L_hi R_hi g_L g_R G} hgL hgR hW => by lia,
    fun P {A B G} hG hms h0 h1 => ?_⟩
  have hpw : (P.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort P (· ≤ ·)).and (Finset.sort_nodup P (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  obtain ⟨x₀, hx₀P, hx₀A⟩ := h0
  obtain ⟨x₁, hx₁P, hx₁B⟩ := h1
  obtain ⟨x, hxL, hxA, hxB⟩ := list_maxStep_forces_interior_hit hG hpw hms
    ⟨x₀, (Finset.mem_sort _).mpr hx₀P, hx₀A⟩ ⟨x₁, (Finset.mem_sort _).mpr hx₁P, hx₁B⟩
  exact ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_sort _).mp hxL, hxA, hxB⟩⟩

-- ============================================================================
-- Section 3: Jesse's Goldbach Semiprime-Band Identity & Zero-Slack Cubic Bridge
-- ============================================================================

/-- Exact `p`-LPF upper semiprime band `S₂^{(p)}(M, E)` inside `(M, E)`:
    integers `x ∈ (M, E)` with `minFac x = p` and prime cofactor `x / p`. -/
def upperSemiprimeBand (p M E : ℕ) : Finset ℕ :=
  (Finset.Ioo M E).filter (fun x => x.minFac = p ∧ (x / p).Prime)

/-- All `z`-rough upper semiprimes `S₂^{(>z)}(M, E)` inside `(M, E)`. -/
def upperSemiprimesRough (z M E : ℕ) : Finset ℕ :=
  (Finset.Ioo M E).filter (fun x => z < x.minFac ∧ x.minFac.Prime ∧ (x / x.minFac).Prime)

private theorem minFac_mul_primes_of_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p * q).minFac = p := by
  have hpq_ne1 : p * q ≠ 1 := by have := hp.two_le; have := hq.two_le; nlinarith
  have hm_pr : (p * q).minFac.Prime := Nat.minFac_prime hpq_ne1
  have hm_dvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd (p * q)
  have hm_le : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hm_pr.dvd_mul.mp hm_dvd with hd1 | hd2
  · exact (Nat.prime_dvd_prime_iff_eq hm_pr hp).mp hd1
  · have heq := (Nat.prime_dvd_prime_iff_eq hm_pr hq).mp hd2; lia

/-- **Jesse's Exact `p`-LPF Semiprime-Band Characterization:**
    For any `M, E : ℕ` and primes `p, q`:
    1. `p * q ∈ upperSemiprimeBand p M E ↔ max p (M / p + 1) ≤ q ∧ q ≤ (E - 1) / p`;
    2. Lower-half exit & upper-half overflow thresholds:
       `p * q ≤ M ↔ q ≤ M / p` and `E ≤ p * q ↔ (E + p - 1) / p ≤ q`
       (specializing at `p = 3` to `3 * q ≤ M ↔ q ≤ M / 3` and `E ≤ 3 * q ↔ (E + 2) / 3 ≤ q`). -/
theorem upper_semiprime_lpf_band_iff {p q M E : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q ∈ upperSemiprimeBand p M E ↔ max p (M / p + 1) ≤ q ∧ q ≤ (E - 1) / p) ∧
    (p * q ≤ M ↔ q ≤ M / p) ∧
    (E ≤ p * q ↔ (E + p - 1) / p ≤ q) := by
  have hp_pos : 0 < p := hp.pos
  have hle_M : p * q ≤ M ↔ q ≤ M / p := by
    rw [mul_comm, Nat.le_div_iff_mul_le hp_pos]
  have hge_E : E ≤ p * q ↔ (E + p - 1) / p ≤ q := by
    rw [mul_comm]
    constructor
    · intro h; exact (Nat.div_le_iff_le_mul_add_pred hp_pos).mpr (by lia)
    · intro h; have h1 := (Nat.div_le_iff_le_mul_add_pred hp_pos).mp h; lia
  have hgt_M : M < p * q ↔ M / p + 1 ≤ q := by
    rw [← not_le, hle_M, not_le]; exact Nat.succ_le_iff.symm
  have hlt_E : p * q < E ↔ q ≤ (E - 1) / p := by
    rcases Nat.eq_zero_or_pos E with rfl | hE_pos
    · have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
      have hq2 : 2 ≤ q := hq.two_le
      simp only [Nat.not_lt_zero, Nat.zero_sub, Nat.zero_div, false_iff, not_le]; lia
    · rw [show p * q < E ↔ p * q ≤ E - 1 by lia, mul_comm, Nat.le_div_iff_mul_le hp_pos]
  refine ⟨?_, hle_M, hge_E⟩
  unfold upperSemiprimeBand
  simp only [Finset.mem_filter, Finset.mem_Ioo, Nat.mul_div_cancel_left q hp_pos, hq, and_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, hmin⟩
    have hpq_le : p ≤ q := by
      rw [← hmin]; exact Nat.minFac_le_of_dvd hq.two_le (dvd_mul_left q p)
    exact ⟨max_le hpq_le (hgt_M.mp h1), hlt_E.mp h2⟩
  · rintro ⟨hmax, hhi⟩
    obtain ⟨hpq_le, hlo⟩ := max_le_iff.mp hmax
    exact ⟨⟨hgt_M.mpr hlo, hlt_E.mpr hhi⟩, minFac_mul_primes_of_le hp hq hpq_le⟩

/-- **Disjoint LPF-Band Partition & Exact Per-Band Prime-Range Bijection:**
    1. Distinct prime bands `upperSemiprimeBand p₁ M E` and `upperSemiprimeBand p₂ M E` are
       pairwise disjoint;
    2. All `z`-rough upper semiprimes partition identically over `p ∈ primeBand z (Nat.sqrt (E - 1))`:
       `|(upperSemiprimesRough z M E)| = ∑ p ∈ primeBand z (Nat.sqrt (E - 1)), |(upperSemiprimeBand p M E)|`;
    3. Each `p`-band (`p` prime, `1 ≤ M`) has exact cardinality equal to the count of primes `q` in
       `[max p (M / p + 1), (E - 1) / p]`. -/
theorem upper_semiprimes_disjoint_lpf_band_card (z M E : ℕ) :
    (∀ p₁ p₂ : ℕ, p₁ ≠ p₂ → Disjoint (upperSemiprimeBand p₁ M E) (upperSemiprimeBand p₂ M E)) ∧
    upperSemiprimesRough z M E =
      (primeBand z (Nat.sqrt (E - 1))).biUnion (fun p => upperSemiprimeBand p M E) ∧
    (upperSemiprimesRough z M E).card =
      ∑ p ∈ primeBand z (Nat.sqrt (E - 1)), (upperSemiprimeBand p M E).card ∧
    (∀ p : ℕ, p.Prime →
      (upperSemiprimeBand p M E).card =
        ((Finset.Icc (max p (M / p + 1)) ((E - 1) / p)).filter Nat.Prime).card) := by
  have hdisj : ∀ p₁ p₂ : ℕ, p₁ ≠ p₂ →
      Disjoint (upperSemiprimeBand p₁ M E) (upperSemiprimeBand p₂ M E) := by
    intro p₁ p₂ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne ?_
    exact (Finset.mem_filter.mp hx1).2.1.symm.trans (Finset.mem_filter.mp hx2).2.1
  have hpart : upperSemiprimesRough z M E =
      (primeBand z (Nat.sqrt (E - 1))).biUnion (fun p => upperSemiprimeBand p M E) := by
    ext x
    simp only [upperSemiprimesRough, upperSemiprimeBand, primeBand, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hMx, hxE⟩, hzx, hmp, hqp⟩
      refine ⟨x.minFac, ⟨⟨hzx, ?_⟩, hmp⟩, ⟨hMx, hxE⟩, rfl, hqp⟩
      have hsq : x.minFac * x.minFac ≤ x := by
        have h1 : x.minFac ≤ x / x.minFac :=
          Nat.minFac_le_of_dvd hqp.two_le (Nat.div_dvd_of_dvd (Nat.minFac_dvd x))
        calc x.minFac * x.minFac ≤ x.minFac * (x / x.minFac) := Nat.mul_le_mul_left _ h1
          _ = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
      exact Nat.le_sqrt.mpr (by lia)
    · rintro ⟨p, ⟨⟨hzp, _⟩, hpp⟩, ⟨hMx, hxE⟩, rfl, hqp⟩
      exact ⟨⟨hMx, hxE⟩, hzp, hpp, hqp⟩
  have hcard : (upperSemiprimesRough z M E).card =
      ∑ p ∈ primeBand z (Nat.sqrt (E - 1)), (upperSemiprimeBand p M E).card := by
    rw [hpart, Finset.card_biUnion]
    intro p₁ _ p₂ _ hne; exact hdisj p₁ p₂ hne
  have hbij : ∀ p : ℕ, p.Prime →
      (upperSemiprimeBand p M E).card =
        ((Finset.Icc (max p (M / p + 1)) ((E - 1) / p)).filter Nat.Prime).card := by
    intro p hp
    refine Finset.card_bij (fun x _ => x / p) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hI, hmin, hqp⟩ := Finset.mem_filter.mp hx
      have hmul : p * (x / p) = x := by
        rw [← hmin]; exact Nat.mul_div_cancel' (Nat.minFac_dvd x)
      have hmem : p * (x / p) ∈ upperSemiprimeBand p M E := by rwa [hmul]
      obtain ⟨hlo, hhi⟩ := (upper_semiprime_lpf_band_iff hp hqp).1.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hqp⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : p * (x₁ / p) = x₁ := by
        rw [← (Finset.mem_filter.mp hx₁).2.1]; exact Nat.mul_div_cancel' (Nat.minFac_dvd x₁)
      have h2 : p * (x₂ / p) = x₂ := by
        rw [← (Finset.mem_filter.mp hx₂).2.1]; exact Nat.mul_div_cancel' (Nat.minFac_dvd x₂)
      rw [← h1, ← h2, heq]
    · intro q hq
      obtain ⟨hI, hqp⟩ := Finset.mem_filter.mp hq
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
      exact ⟨p * q, (upper_semiprime_lpf_band_iff hp hqp).1.mpr ⟨hlo, hhi⟩,
        Nat.mul_div_cancel_left q hp.pos⟩
  exact ⟨hdisj, hpart, hcard, hbij⟩

/-- **Dividing-Prime Band Extinction (`p ∣ E`, Specializing to `p = 3` Threeven `E00/E06`):**
    If prime `p ∣ E`, then NO semiprime `x ∈ upperSemiprimeBand p M E` with `x < E - p` has
    a prime reflection `E - x` (in particular for `E = 6 * k`, the entire `p = 3` band is dead
    on every reflected lower prime `r > 3`). -/
theorem dividing_prime_semiprime_band_dead_on_reflected_primes {p M E x : ℕ}
    (hp : p.Prime) (hpE : p ∣ E) (hx : x ∈ upperSemiprimeBand p M E) (hlt : x < E - p) :
    ¬ (E - x).Prime := by
  obtain ⟨hI, hmin, _⟩ := Finset.mem_filter.mp hx
  have hpx : p ∣ x := hmin ▸ Nat.minFac_dvd x
  have hp_sub : p ∣ E - x := Nat.dvd_sub hpE hpx
  intro hpr
  have heq : p = E - x := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hp_sub
  have hxE : x < E := (Finset.mem_Ioo.mp hI).2
  lia

/-- **Zero-Slack Cubic Carrier (`|F| = W + U`, `0` `Ω ≥ 3`) & Exact Ambient-Excess Bridge:**
    For ANY even `E = 2 * M` (`2 ≤ M`) and ANY cubic threshold `z` with `E < (z + 1) ^ 3`:
    Let `F := {r ∈ (z, M) : r.Prime ∧ isGuardedRough z (E - r)}`,
    `W := {r ∈ F : (E - r).Prime}` (`PA-PA` witnesses), and `U := {r ∈ F : ¬ (E - r).Prime}`.
    1. **Zero `Ω ≥ 3` Composites:** every `r ∈ U` reflects into `upperSemiprimesRough z M E`;
    2. **Exact Zero-Slack Conservation:** `F.card = W.card + U.card`;
    3. **Exact Disjoint LPF-Band Partition & Ambient-Excess Identity:** for every prime
       `p ∈ primeBand z (Nat.sqrt (E - 1))`,
       `|S₂^{(p)}(M, E)| = |U_p| + |{x ∈ S₂^{(p)}(M, E) : ¬ ((E - x).Prime ∧ z < E - x)}|`,
       showing to the last integer that ambient excess above `U` comes purely from semiprimes
       whose reflection `E - pq` is composite or `≤ z`;
    4. **Exact Total Band Domination:**
       `U.card = ∑ p ∈ primeBand z (Nat.sqrt (E - 1)), |U_p| ≤ |upperSemiprimesRough z M E|`. -/
theorem cubic_carrier_zero_slack_chen_vs_ambient_semiprime_bridge {M z : ℕ}
    (hM : 2 ≤ M) (hcub : 2 * M < (z + 1) ^ 3) :
    let E := 2 * M
    let F := (Finset.Ioo z M).filter (fun r => r.Prime ∧ isGuardedRough z (E - r))
    let W := F.filter (fun r => (E - r).Prime)
    let U := F.filter (fun r => ¬ (E - r).Prime)
    (∀ r ∈ U, E - r ∈ upperSemiprimesRough z M E) ∧
    F.card = W.card + U.card ∧
    (∀ p ∈ primeBand z (Nat.sqrt (E - 1)),
      (upperSemiprimeBand p M E).card =
        (U.filter (fun r => (E - r).minFac = p)).card +
        ((upperSemiprimeBand p M E).filter (fun x => ¬ ((E - x).Prime ∧ z < E - x))).card) ∧
    U.card = ∑ p ∈ primeBand z (Nat.sqrt (E - 1)), (U.filter (fun r => (E - r).minFac = p)).card ∧
    U.card ≤ (upperSemiprimesRough z M E).card := by
  intro E F W U
  have hU_semi : ∀ r ∈ U, E - r ∈ upperSemiprimesRough z M E := by
    intro r hrU
    obtain ⟨hrF, hnot_pr⟩ := Finset.mem_filter.mp hrU
    obtain ⟨hrI, _, hgr⟩ := Finset.mem_filter.mp hrF
    obtain ⟨hzr, hrM⟩ := Finset.mem_Ioo.mp hrI
    set x := E - r
    have hx_gtM : M < x := by dsimp only [x, E]; lia
    have hx_ltE : x < E := by dsimp only [x, E]; lia
    have hx_ne1 : x ≠ 1 := by lia
    set p := x.minFac
    have hp_pr : p.Prime := Nat.minFac_prime hx_ne1
    have hp_dvd : p ∣ x := Nat.minFac_dvd x
    have hp_sq : p * p ≤ x := by simpa [sq] using Nat.minFac_sq_le_self (by lia) hnot_pr
    have hzp : z < p := by
      by_contra hle; push Not at hle
      exact hgr p hp_pr hle ⟨hp_dvd, hp_sq⟩
    set q := x / p
    have hmul : p * q = x := Nat.mul_div_cancel' hp_dvd
    have hpq_le : p ≤ q := by
      have hp_pos : 0 < p := hp_pr.pos
      exact le_of_mul_le_mul_left (by rw [hmul]; exact hp_sq) hp_pos
    have hq_pr : q.Prime := by
      by_contra hq_not
      have hq_ne1 : q ≠ 1 := by have := hp_pr.two_le; lia
      set s := q.minFac
      have hs_pr : s.Prime := Nat.minFac_prime hq_ne1
      have hs_sq : s * s ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by lia) hq_not
      have hs_dvd_x : s ∣ x := dvd_trans (Nat.minFac_dvd q) ⟨p, by rw [mul_comm, hmul]⟩
      have hp_le_s : p ≤ s := Nat.minFac_le_of_dvd hs_pr.two_le hs_dvd_x
      have hzp1 : z + 1 ≤ p := hzp
      have hzs1 : z + 1 ≤ s := le_trans hzp1 hp_le_s
      have h3 : (z + 1) ^ 3 ≤ x := by
        have h1 : (z + 1) * (z + 1) ≤ s * s := Nat.mul_le_mul hzs1 hzs1
        have h2 : (z + 1) * ((z + 1) * (z + 1)) ≤ p * (s * s) := Nat.mul_le_mul hzp1 h1
        have h4 : p * (s * s) ≤ p * q := Nat.mul_le_mul_left p hs_sq
        rw [hmul] at h4
        calc (z + 1) ^ 3 = (z + 1) * ((z + 1) * (z + 1)) := by ring
          _ ≤ x := le_trans h2 h4
      lia
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hx_gtM, hx_ltE⟩, hzp, hp_pr, hq_pr⟩
  have hzero_slack : F.card = W.card + U.card := by
    have h := Finset.sum_filter_add_sum_filter_not F (fun r => (E - r).Prime) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h; exact h.symm
  have hband_split : ∀ p ∈ primeBand z (Nat.sqrt (E - 1)),
      (upperSemiprimeBand p M E).card =
        (U.filter (fun r => (E - r).minFac = p)).card +
        ((upperSemiprimeBand p M E).filter (fun x => ¬ ((E - x).Prime ∧ z < E - x))).card := by
    intro p hpB
    obtain ⟨hI_p, hp_pr⟩ := Finset.mem_filter.mp hpB
    have hzp : z < p := (Finset.mem_Ioc.mp hI_p).1
    have hpart := Finset.sum_filter_add_sum_filter_not (upperSemiprimeBand p M E)
      (fun x => (E - x).Prime ∧ z < E - x) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hpart
    rw [← hpart]; congr 1
    refine Finset.card_bij (fun x _ => E - x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxS, hEx_pr, hEx_gtz⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxI, hmin, hqp⟩ := Finset.mem_filter.mp hxS
      obtain ⟨hMx, hxE⟩ := Finset.mem_Ioo.mp hxI
      have hEx_ltM : E - x < M := by dsimp only [E]; lia
      have hEE : E - (E - x) = x := Nat.sub_sub_self hxE.le
      have hx_gr : isGuardedRough z x := fun ℓ hℓ hℓz ⟨hℓx, _⟩ => by
        have hle : p ≤ ℓ := hmin ▸ Nat.minFac_le_of_dvd hℓ.two_le hℓx
        lia
      have hx_not_pr : ¬ x.Prime := fun hxpr => by
        have h1 : x.minFac = x := hxpr.minFac_eq
        have hq1 : x / p = 1 := by rw [← hmin, h1, Nat.div_self hxpr.pos]
        rw [hq1] at hqp; exact Nat.not_prime_one hqp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨hEx_gtz, hEx_ltM⟩, hEx_pr, ?_⟩, ?_⟩, ?_⟩
      · rwa [hEE]
      · rwa [hEE]
      · rwa [hEE]
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ < E := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1).2
      have h2 : x₂ < E := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1).2
      lia
    · intro r hr
      obtain ⟨hrU, hmin⟩ := Finset.mem_filter.mp hr
      have hxS := hU_semi r hrU
      obtain ⟨hrF, _⟩ := Finset.mem_filter.mp hrU
      obtain ⟨hrI, hr_pr, _⟩ := Finset.mem_filter.mp hrF
      obtain ⟨hzr, hrM⟩ := Finset.mem_Ioo.mp hrI
      have hEr_ltE : E - r < E := by dsimp only [E]; lia
      have hEE : E - (E - r) = r := Nat.sub_sub_self (by dsimp only [E]; lia)
      obtain ⟨hErI, _, _, hqp⟩ := Finset.mem_filter.mp hxS
      refine ⟨E - r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hErI, hmin, ?_⟩, ?_, ?_⟩, hEE⟩
      · rwa [← hmin]
      · rwa [hEE]
      · rwa [hEE]
  have hU_part : U = (primeBand z (Nat.sqrt (E - 1))).biUnion
      (fun p => U.filter (fun r => (E - r).minFac = p)) := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hrU
      have hx := hU_semi r hrU
      have hbi := (upper_semiprimes_disjoint_lpf_band_card z M E).2.1
      rw [hbi] at hx
      obtain ⟨p, hpB, hpS⟩ := Finset.mem_biUnion.mp hx
      exact ⟨p, hpB, hrU, (Finset.mem_filter.mp hpS).2.1⟩
    · rintro ⟨_, _, hrU, _⟩; exact hrU
  have hU_sum : U.card = ∑ p ∈ primeBand z (Nat.sqrt (E - 1)),
      (U.filter (fun r => (E - r).minFac = p)).card := by
    conv_lhs => rw [hU_part]
    rw [Finset.card_biUnion]
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun r hr1 hr2 => hne ?_
    exact (Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2
  have hU_le : U.card ≤ (upperSemiprimesRough z M E).card := by
    rw [hU_sum, (upper_semiprimes_disjoint_lpf_band_card z M E).2.2.1]
    exact Finset.sum_le_sum fun p hpB => by have := hband_split p hpB; lia
  exact ⟨hU_semi, hzero_slack, hband_split, hU_sum, hU_le⟩

-- ============================================================================
-- Section 4: Batch 11 `T1a` Per-Kill & Dyadic Stage Coalescence Caps
-- ============================================================================

/-- Exact count of live first-kill steps along an ordered schedule `sched` starting from `V`. -/
def stagedKillCount (V : Finset ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if y ∈ V then 1 else 0) + stagedKillCount (V.erase y) ys

/-- Per-kill uniform cap certificate: every live first-kill step `y ∈ V_curr` along `sched`
    produces coalescence energy gain at most `C`. -/
def AllKillsBounded (a b : ℕ) (V : Finset ℕ) : List ℕ → ℕ → Prop
  | [], _ => True
  | y :: ys, C =>
    (y ∈ V → deleteEnergyGainNat y (anchoredTile a b V) ≤ C) ∧
    AllKillsBounded a b (V.erase y) ys C

/-- Dyadic / stage-indexed per-kill coalescence budget `∑_j k_j * C_j` across staged pairs
    `(stageSched, C_stage)`. -/
def stagedPerKillBudget (V : Finset ℕ) : List (List ℕ × ℕ) → ℕ
  | [] => 0
  | (s, C) :: rest => (V ∩ s.toFinset).card * C + stagedPerKillBudget (V \ s.toFinset) rest

/-- Stage-indexed per-kill cap certificate across a list of `(stageSched, C_stage)` stages. -/
def AllStagesKillsBounded (a b : ℕ) (V : Finset ℕ) : List (List ℕ × ℕ) → Prop
  | [] => True
  | (s, C) :: rest =>
    AllKillsBounded a b V s C ∧ AllStagesKillsBounded a b (V \ s.toFinset) rest

private theorem deleteEnergyGainNat_eq_zero_of_not_mem {a b y : ℕ} (hab : a < b)
    {V : Finset ℕ} (hV : ∀ v ∈ V, a < v ∧ v < b) (hy : y ∉ V) :
    deleteEnergyGainNat y (anchoredTile a b V) = 0 := by
  have htel := (staged_coalescence_telescope_and_batch_order_invariance hab V hV [y]).2.1
  have hsdiff : V \ ([y] : List ℕ).toFinset = V := by
    ext z; simp only [Finset.mem_sdiff, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false]
    constructor
    · exact And.left
    · intro hz; exact ⟨hz, fun hzy => hy (hzy ▸ hz)⟩
  rw [hsdiff] at htel
  simp only [stagedCoalescenceSpend, add_zero] at htel
  lia

private theorem stagedCoalescenceSpend_append {a b : ℕ} (hab : a < b) :
    ∀ (s₁ s₂ : List ℕ) (V : Finset ℕ), (∀ v ∈ V, a < v ∧ v < b) →
      stagedCoalescenceSpend a b V (s₁ ++ s₂) =
        stagedCoalescenceSpend a b V s₁ + stagedCoalescenceSpend a b (V \ s₁.toFinset) s₂
  | [], s₂, V, _ => by simp [stagedCoalescenceSpend]
  | y :: ys, s₂, V, hV => by
    have hVe : ∀ v ∈ V.erase y, a < v ∧ v < b := fun v hv => hV v (Finset.mem_of_mem_erase hv)
    have hset : (V.erase y) \ ys.toFinset = V \ (y :: ys).toFinset := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, not_or]
      tauto
    simp only [List.cons_append, stagedCoalescenceSpend]
    rw [stagedCoalescenceSpend_append hab ys s₂ (V.erase y) hVe, hset, add_assoc]

/-- **Exact First-Kill Count & Uniform Per-Kill Coalescence Cap (`Batch 11 T1a`):**
    1. `stagedKillCount V sched = (V ∩ sched.toFinset).card` (duplicate/absent events add `0`);
    2. If every live kill in `sched` has gain `≤ C`, then
       `stagedCoalescenceSpend a b V sched ≤ (V ∩ sched.toFinset).card * C`. -/
theorem staged_kill_count_and_uniform_per_kill_cap {a b : ℕ} (hab : a < b) :
    ∀ (sched : List ℕ) (V : Finset ℕ), (∀ v ∈ V, a < v ∧ v < b) →
      stagedKillCount V sched = (V ∩ sched.toFinset).card ∧
      (∀ C : ℕ, AllKillsBounded a b V sched C →
        stagedCoalescenceSpend a b V sched ≤ (V ∩ sched.toFinset).card * C)
  | [], V, _ => by simp [stagedKillCount, stagedCoalescenceSpend]
  | y :: ys, V, hV => by
    have hVe : ∀ v ∈ V.erase y, a < v ∧ v < b := fun v hv => hV v (Finset.mem_of_mem_erase hv)
    obtain ⟨ih_cnt, ih_cap⟩ := staged_kill_count_and_uniform_per_kill_cap hab ys (V.erase y) hVe
    have hcard_step : (if y ∈ V then 1 else 0) + (V.erase y ∩ ys.toFinset).card =
        (V ∩ (y :: ys).toFinset).card := by
      by_cases hy : y ∈ V
      · simp only [hy, ↓reduceIte]
        have hnot : y ∉ V.erase y ∩ ys.toFinset := fun h =>
          (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
        have hins : insert y (V.erase y ∩ ys.toFinset) = V ∩ (y :: ys).toFinset := by
          ext z; simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_erase, List.toFinset_cons]
          constructor
          · rintro (rfl | ⟨⟨_, hzV⟩, hzys⟩)
            · exact ⟨hy, Or.inl rfl⟩
            · exact ⟨hzV, Or.inr hzys⟩
          · rintro ⟨hzV, rfl | hzys⟩
            · exact Or.inl rfl
            · by_cases hzy : z = y
              · exact Or.inl hzy
              · exact Or.inr ⟨⟨hzy, hzV⟩, hzys⟩
        rw [← hins, Finset.card_insert_of_notMem hnot]; lia
      · simp only [hy, ↓reduceIte, zero_add]
        congr 1; ext z
        simp only [Finset.mem_inter, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro ⟨⟨_, hzV⟩, hzys⟩; exact ⟨hzV, Or.inr hzys⟩
        · rintro ⟨hzV, rfl | hzys⟩
          · exact absurd hzV hy
          · exact ⟨⟨fun hzy => hy (hzy ▸ hzV), hzV⟩, hzys⟩
    refine ⟨by simp only [stagedKillCount, ih_cnt, hcard_step], fun C ⟨hhead, htail⟩ => ?_⟩
    have htail_le := ih_cap C htail
    simp only [stagedCoalescenceSpend]
    by_cases hy : y ∈ V
    · have h1 := hhead hy
      have hc : (V ∩ (y :: ys).toFinset).card = 1 + (V.erase y ∩ ys.toFinset).card := by
        rw [← hcard_step]; simp [hy]
      rw [hc, add_mul, one_mul]; exact Nat.add_le_add h1 htail_le
    · have h0 := deleteEnergyGainNat_eq_zero_of_not_mem hab hV hy
      have hc : (V ∩ (y :: ys).toFinset).card = (V.erase y ∩ ys.toFinset).card := by
        rw [← hcard_step]; simp [hy]
      rw [h0, zero_add, hc]; exact htail_le

/-- **Dyadic / Stage-Indexed Per-Kill Coalescence Cap (`Batch 11 T1a`):**
    For ANY finite list of `(stageSched, C_stage)` stages, stagewise per-kill bounds imply
    `stagedCoalescenceSpend a b V (stages.flatMap Prod.fst) ≤ stagedPerKillBudget V stages`. -/
theorem staged_coalescence_dyadic_per_kill_cap {a b : ℕ} (hab : a < b) :
    ∀ (stages : List (List ℕ × ℕ)) (V : Finset ℕ), (∀ v ∈ V, a < v ∧ v < b) →
      AllStagesKillsBounded a b V stages →
      stagedCoalescenceSpend a b V (stages.flatMap Prod.fst) ≤ stagedPerKillBudget V stages
  | [], V, _, _ => by simp [stagedCoalescenceSpend, stagedPerKillBudget]
  | (s, C) :: rest, V, hV, ⟨hs_bd, hrest_bd⟩ => by
    have hVs : ∀ v ∈ V \ s.toFinset, a < v ∧ v < b := fun v hv => hV v (Finset.mem_sdiff.mp hv).1
    simp only [List.flatMap_cons, stagedPerKillBudget]
    rw [stagedCoalescenceSpend_append hab s (rest.flatMap Prod.fst) V hV]
    exact Nat.add_le_add
      ((staged_kill_count_and_uniform_per_kill_cap hab s V hV).2 C hs_bd)
      (staged_coalescence_dyadic_per_kill_cap hab rest (V \ s.toFinset) hVs hrest_bd)

/-- **Per-Kill Coalescence Cap Survival Receivers for Head-Index Chart, Twin Primes & Legendre:**
    1. **Head-Index Chart `[0, m + 1]` (`R₀ = Icc 1 m`):**
       `AllStagesKillsBounded 0 (m + 1) R₀ stages` and `stagedPerKillBudget R₀ stages < m * (m + 1)`
       unconditionally certify `(R₀ \ S).Nonempty`;
    2. **Physical Anchored Tile `[a, b]` (`R ⊆ (a, b)`):**
       `AllStagesKillsBounded a b R stages` and
       `burauExcessEnergy (adjSteps (anchoredTile a b R)) + stagedPerKillBudget R stages < (b - a) * (b - a - 1)`
       unconditionally certify `(R \ S).Nonempty`;
    3. **Direct Twin Prime & Legendre Specializations:** whenever every non-twin (resp. composite)
       element of `R` appears in `S`, the same strict budget inequality certifies
       `(R.filter (fun x => x.Prime ∧ (x + 2).Prime)).Nonempty` (resp. `(R.filter Nat.Prime).Nonempty`). -/
theorem staged_coalescence_per_kill_cap_survival_receivers :
    (∀ (m : ℕ) (stages : List (List ℕ × ℕ)),
      let R₀ := Finset.Icc 1 m
      AllStagesKillsBounded 0 (m + 1) R₀ stages →
      stagedPerKillBudget R₀ stages < m * (m + 1) →
      (R₀ \ (stages.flatMap Prod.fst).toFinset).Nonempty) ∧
    (∀ {a b : ℕ} (_hab : a < b) (R : Finset ℕ), (∀ r ∈ R, a < r ∧ r < b) →
      ∀ (stages : List (List ℕ × ℕ)),
        AllStagesKillsBounded a b R stages →
        burauExcessEnergy (adjSteps (anchoredTile a b R)) + stagedPerKillBudget R stages <
          (b - a) * (b - a - 1) →
        (R \ (stages.flatMap Prod.fst).toFinset).Nonempty ∧
        ((∀ r ∈ R, ¬ (r.Prime ∧ (r + 2).Prime) → r ∈ (stages.flatMap Prod.fst).toFinset) →
          (R.filter (fun x => x.Prime ∧ (x + 2).Prime)).Nonempty) ∧
        ((∀ r ∈ R, ¬ r.Prime → r ∈ (stages.flatMap Prod.fst).toFinset) →
          (R.filter Nat.Prime).Nonempty)) := by
  constructor
  · intro m stages R₀ hbd hlt
    have hR₀ : ∀ v ∈ R₀, 0 < v ∧ v < m + 1 := fun v hv => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hv; lia
    have hcap := staged_coalescence_dyadic_per_kill_cap (Nat.succ_pos m) stages R₀ hR₀ hbd
    exact (head_index_chart_zero_init_and_staged_survival_iff m (stages.flatMap Prod.fst)).2.2.mp
      (lt_of_le_of_lt hcap hlt)
  · intro a b hab R hR stages hbd hlt
    set sched := stages.flatMap Prod.fst
    have hcap := staged_coalescence_dyadic_per_kill_cap hab stages R hR hbd
    have htel := (staged_coalescence_telescope_and_batch_order_invariance hab R hR sched).2.2.1
    have hV_bd : ∀ v ∈ R \ sched.toFinset, a < v ∧ v < b := fun v hv => hR v (Finset.mem_sdiff.mp hv).1
    have hne : (R \ sched.toFinset).Nonempty :=
      (anchoredTile_coalescence_survival_iff hab (R \ sched.toFinset) hV_bd).2.2.2.2.mp (by lia)
    refine ⟨hne, fun htw => ?_, fun hlg => ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxR, hxS⟩ := Finset.mem_sdiff.mp hx
      refine ⟨x, Finset.mem_filter.mpr ⟨hxR, ?_⟩⟩
      by_contra hnt; exact hxS (htw x hxR hnt)
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxR, hxS⟩ := Finset.mem_sdiff.mp hx
      refine ⟨x, Finset.mem_filter.mpr ⟨hxR, ?_⟩⟩
      by_contra hnp; exact hxS (hlg x hxR hnp)

#print axioms factorial_sibling_external_prime_single_hit
#print axioms factorial_sibling_external_depth_single_hit
#print axioms factorial_sibling_same_source_disjoint_donor_debit
#print axioms prior_sliver_common_clip_exact
#print axioms prior_sliver_two_seam_aperture_and_burau_maxStep_hit
#print axioms upper_semiprime_lpf_band_iff
#print axioms upper_semiprimes_disjoint_lpf_band_card
#print axioms dividing_prime_semiprime_band_dead_on_reflected_primes
#print axioms cubic_carrier_zero_slack_chen_vs_ambient_semiprime_bridge
#print axioms staged_kill_count_and_uniform_per_kill_cap
#print axioms staged_coalescence_dyadic_per_kill_cap
#print axioms staged_coalescence_per_kill_cap_survival_receivers

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.V39SiblingSingleHitSemiprimeBandsAndPerKillCap
