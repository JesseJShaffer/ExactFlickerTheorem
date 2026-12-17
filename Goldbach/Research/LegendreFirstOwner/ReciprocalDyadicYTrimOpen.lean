import Goldbach.Research.LegendreFirstOwner.BandwiseHarmonicInversion
import Goldbach.Research.LegendreFirstOwner.FixedParentChartHarmonic
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LemniscateOuroboros.OuroborosScaleInvariantProcession
import Goldbach.Research.ShiftedGammaPrimeRails.OperationalPowerLadderTShell

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Topologies.PureBaseN
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

variable {N b p x P L m : ℕ}

/-!
# Reciprocal-Band Pure-Semiprime `upperBand`, Exact `yTrim` Lag Kernel & `#005` Dyadic Harmonics (`v3.65` Module A)

Pure-discrete (`ℕ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ`, zero forbidden tokens) hardening of Guess 1
incorporating both Astra Dec 16 review qualifications:

1. **Pure-Semiprime `upperBand` (`p > icbrtNat (N^2 + 2N)`):**
   Every `x ∈ quadFiber P_acc N p` for `icbrtNat (N^2 + 2N) < p ≤ N` is a squarefree semiprime
   `x = p * q` with `q.Prime ∧ N < q ∧ P_acc q ∧ ¬(p^2 ∣ x)` (`ω(x) = 2`, zero `P-3`/`P-4`/squares).
2. **Exact Degree-2 `yTrim` Inner-Cofactor Open-Pair Kernel (Astra's Exact `2m / (m - 4)` Ratio):**
   Connects `OperationalPowerLadderTShell.sq_twoSided_yTrim_trimmed_and_restore` to the exact count
   of ordered open pairs `(i, j) ∈ range m ×ˢ range m` with `|i - j| > L`:
     `yTrimOpenPairs2x L m = (m - (L + 1)) * (m - L)`,
     `flatOpenPairs2x L m * (m - L) = 2 * m * yTrimOpenPairs2x L m`.
   At `L = 4`, this proves the exact pointwise ratio `2 * m / (m - 4)` (strictly `> 2×` for all
   `m ≥ 6`, locking Astra's `N = 2,000,000, p = 15,877, m = 64 → 128/60 = 2.1333...` witness!).
3. **Parametric Pure-`ℚ` Single-Chart Prime-Free Wall & `#005` Dyadic Multi-Band Telescope:**
   - Wires `#005` `OuroborosScaleInvariantProcession` dyadic rungs `2 ^ j` (`scaleInvariantY P + 1`
     bands) directly into `quad_multiband_harmonic_drop`.
   - Generalizes `FixedParentChartHarmonic`'s `52/100` wall parametrically to ANY explicit
     rational budget `rho0 > 0`: `(9524 / 1000) ^ 2 / rho0 ≤ quadEnergy` (all `M ≥ 1`) and
     `(9668 / 1000) ^ 2 / rho0 ≤ quadEnergy` (`M ≥ 100`), keeping the uniform cube-root
     `heightRate (quadPrimes P_acc (icbrtNat N) N) ≤ rho0` bound as an explicit named hypothesis.
   - Proves unconditionally that `b = icbrtNat N` preserves BOTH `N < (b + 1)^3` (`OwnerReturn`)
     and `N < (b + 1) * (icbrtNat (N^2 + 2N) + 1)` (`ReciprocalBandBalance`).
-/

-- ============================================================================
-- Section 1: Pure-Semiprime `upperBand` on Single-Chart `quadFiber`
-- ============================================================================

/-- **Pure-Semiprime `upperBand` Anatomy (`icbrtNat (N^2 + 2N) < p ≤ N`):**
every first-owner hit `x ∈ quadFiber P_acc N p` above the cube-root boundary is a squarefree
semiprime `x = p * q` with `q.Prime`, `N < q`, `P_acc q`, and `¬ (p ^ 2 ∣ x)`. -/
theorem upperBand_quadFiber_pure_semiprime (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hp : p.Prime) (hpz : icbrtNat (N * N + 2 * N) < p) (hpN : p ≤ N)
    (hx : x ∈ quadFiber P_acc N p) :
    ∃ q : ℕ, q.Prime ∧ N < q ∧ P_acc q ∧ x = p * q ∧ ¬ (p ^ 2 ∣ x) ∧ Squarefree x := by
  obtain ⟨hcar, hpdvd⟩ := mem_filter.mp hx
  have hrow := (mem_filter.mp hcar).1
  have hacc := (mem_filter.mp hcar).2
  obtain ⟨hs, hrough⟩ := mem_filter.mp hrow
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hs
  obtain ⟨q, hxq⟩ := hpdvd
  have hq_gtN : N < q := by
    by_contra hle
    have hqN : q ≤ N := Nat.le_of_not_gt hle
    have hmul : p * q ≤ N * N := Nat.mul_le_mul hpN hqN
    linarith
  have hq_gt1 : 1 < q := lt_of_le_of_lt (Nat.one_le_of_lt (hp.one_lt.trans_le hpN)) hq_gtN
  have hp_cube_gt : N * N + 2 * N < p ^ 3 := by
    have hspec := (icbrtNat_spec (N * N + 2 * N)).2
    exact hspec.trans_le (Nat.pow_le_pow_left hpz 3)
  have hq_prime : q.Prime := by
    by_contra hnq
    have hm_p : q.minFac.Prime := Nat.minFac_prime hq_gt1.ne'
    have hm_dvd_x : q.minFac ∣ x := by rw [hxq]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
    have hm_ge_p : p ≤ q.minFac := by
      have hgt : p - 1 < q.minFac := above_bank_iff.mp hrough q.minFac hm_p hm_dvd_x
      have hp1 : 1 ≤ p := hp.one_le
      have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp1
      linarith
    have hmsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by linarith) hnq
    have hp2_le_q : p ^ 2 ≤ q := (Nat.pow_le_pow_left hm_ge_p 2).trans hmsq
    have hp3_le_x : p ^ 3 ≤ x := by
      rw [hxq, pow_succ']
      exact Nat.mul_le_mul_left p hp2_le_q
    linarith
  have hp_ne_q : p ≠ q := ne_of_lt (hpN.trans_lt hq_gtN)
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq_prime).mpr hp_ne_q
  have hndvd_sq : ¬ (p ^ 2 ∣ x) := by
    intro h2
    rw [hxq, sq] at h2
    have hpdq : p ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp h2
    exact hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpdq)
  have hsqf : Squarefree x := by
    rw [hxq]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hq_prime.squarefree⟩
  have hq_acc : P_acc q := hacc q (Nat.mem_primeFactors.mpr
    ⟨hq_prime, by rw [hxq]; exact dvd_mul_left q p, (lt_of_le_of_lt (Nat.zero_le _) hlo).ne'⟩)
  exact ⟨q, hq_prime, hq_gtN, hq_acc, hxq, hndvd_sq, hsqf⟩

/-- Every `upperBand` hit `x ∈ quadFiber P_acc N p` (`icbrtNat (N^2 + 2N) < p ≤ N`) has
exact distinct prime factor count `x.primeFactors.card = 2`. -/
theorem upperBand_quadFiber_card_primeFactors_two (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hp : p.Prime) (hpz : icbrtNat (N * N + 2 * N) < p) (hpN : p ≤ N)
    (hx : x ∈ quadFiber P_acc N p) :
    x.primeFactors.card = 2 := by
  obtain ⟨q, hq, hqN, _, hxq, _, _⟩ := upperBand_quadFiber_pure_semiprime P_acc hp hpz hpN hx
  have hne : p ≠ q := ne_of_lt (hpN.trans_lt hqN)
  rw [hxq, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    card_union_of_disjoint (disjoint_singleton.mpr hne), card_singleton, card_singleton]

-- ============================================================================
-- Section 2: Exact Degree-2 `yTrim` Inner-Cofactor Open-Pair Kernel (`2m / (m - 4)`)
-- ============================================================================

/-- Flat-box `OwnerPacket` ordered open-pair upper bound on `m` equispaced grid slots with lag cutoff `L`. -/
def flatOpenPairs2x (L m : ℕ) : ℕ :=
  2 * m * (m - (L + 1))

/-- Exact `yTrim` inner-cofactor triangular ordered open-pair count on `m` grid slots with lag `> L`. -/
def yTrimOpenPairs2x (L m : ℕ) : ℕ :=
  2 * ∑ d ∈ Finset.Icc (L + 1) (m - 1), (m - d)

/-- **Exact Closed-Form `yTrim` Triangular Open-Pair Identity:**
for every `L + 1 ≤ m`, applies `OperationalPowerLadderTShell.sq_twoSided_yTrim_trimmed_and_restore`
to prove `yTrimOpenPairs2x L m = (m - (L + 1)) * (m - L)` (at `L = 4`: `(m - 5) * (m - 4)`). -/
theorem yTrimOpenPairs2x_eq_closed (hm : L + 1 ≤ m) :
    yTrimOpenPairs2x L m = (m - (L + 1)) * (m - L) := by
  unfold yTrimOpenPairs2x
  set k : ℕ := m - (L + 1)
  have hk_add : k + (L + 1) = m := Nat.sub_add_cancel hm
  have hml : m - L = k + 1 := Nat.sub_eq_of_eq_add (by linarith)
  -- Reindex `d ∈ Icc (L + 1) (m - 1)` to `j = m - d ∈ Icc 1 k`
  have hsum_eq : ∑ d ∈ Finset.Icc (L + 1) (m - 1), (m - d) = ∑ j ∈ Finset.Icc 1 k, j := by
    refine Finset.sum_nbij' (fun d => m - d) (fun j => m - j) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
      refine mem_Icc.mpr ⟨?_, ?_⟩
      · have h1 : m - 1 + 1 = m := Nat.sub_add_cancel (by linarith)
        exact Nat.le_sub_of_add_le (by linarith)
      · exact Nat.sub_le_sub_left hd1 m
    · intro j hj
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      refine mem_Icc.mpr ⟨Nat.le_sub_of_add_le (by linarith), Nat.sub_le_sub_left hj1 m⟩
    · intro d hd
      obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
      have hdm : d ≤ m := hd2.trans (Nat.sub_le m 1)
      exact Nat.sub_sub_self hdm
    · intro j hj
      obtain ⟨_, hjk⟩ := mem_Icc.mp hj
      exact Nat.sub_sub_self (by linarith)
    · intro _ _; rfl
  rw [hsum_eq, hml]
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [hk0]
  · have hy := (sq_twoSided_yTrim_trimmed_and_restore (L₀ := 1) (U₀ := k) (y := 0) (by linarith)).1
    simp only [Nat.add_zero, Nat.sub_zero, one_pow] at hy
    nlinarith

/-- **Astra's Exact Pointwise `yTrim` Ratio Identity (`2 * m / (m - L)`):**
for every `L + 1 ≤ m`, `flatOpenPairs2x L m * (m - L) = 2 * m * yTrimOpenPairs2x L m`!
At `L = 4`, the pointwise gain over flat-box `OwnerPacket` is exact `2 * m / (m - 4)`,
which is strictly `> 2×` for every `m ≥ 6` and approaches `2` from above! -/
theorem yTrimOpenPairs2x_exact_ratio_identity (hm : L + 1 ≤ m) :
    flatOpenPairs2x L m * (m - L) = 2 * m * yTrimOpenPairs2x L m := by
  rw [yTrimOpenPairs2x_eq_closed hm, flatOpenPairs2x]
  ring

/-- Strictly greater than `2×` pointwise gain at `L = 4` for every column with `m ≥ 6` grid slots. -/
theorem yTrimOpenPairs2x_strict_gt_two_at_four (hm : 6 ≤ m) :
    2 * yTrimOpenPairs2x 4 m < flatOpenPairs2x 4 m := by
  rw [yTrimOpenPairs2x_eq_closed (by linarith), flatOpenPairs2x]
  have hm4 : m - 4 + 4 = m := Nat.sub_add_cancel (by linarith)
  have hm5 : m - 5 + 5 = m := Nat.sub_add_cancel (by linarith)
  have hpos : 0 < m - 5 := by linarith
  nlinarith

/-- Regression lock on Astra's `N = 2,000,000, p = 15,877` (`C_5`, `m = 64`) column witness:
exact ratio `flatOpenPairs2x 4 64 / yTrimOpenPairs2x 4 64 = 128 / 60` (`2.1333...`). -/
theorem witness_N2M_p15877_ratio_lock :
    flatOpenPairs2x 4 64 = 7552 ∧ yTrimOpenPairs2x 4 64 = 3540 ∧
    flatOpenPairs2x 4 64 * 60 = 128 * yTrimOpenPairs2x 4 64 := by
  have hy : yTrimOpenPairs2x 4 64 = (64 - 5) * (64 - 4) := yTrimOpenPairs2x_eq_closed (by norm_num)
  have hf : flatOpenPairs2x 4 64 = 2 * 64 * (64 - 5) := rfl
  norm_num at hy hf
  exact ⟨hf, hy, by rw [hf, hy]⟩

/-- **Exact Geometric Counting Bridge (`range m ×ˢ range m` Open Pairs):**
the exact number of ordered pairs `(i, j)` in a column of `m` equispaced grid slots with lag
`|i - j| > L` (`i + L < j ∨ j + L < i`) equals `yTrimOpenPairs2x L m`! -/
theorem card_ordered_open_pairs_eq_yTrimOpenPairs2x (L m : ℕ) :
    ((Finset.range m ×ˢ Finset.range m).filter fun p => p.1 + L < p.2 ∨ p.2 + L < p.1).card =
      yTrimOpenPairs2x L m := by
  set S_hi := (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 + L < p.2
  set S_lo := (Finset.range m ×ˢ Finset.range m).filter fun p => p.2 + L < p.1
  have hunion :
      ((Finset.range m ×ˢ Finset.range m).filter fun p => p.1 + L < p.2 ∨ p.2 + L < p.1) =
        S_hi ∪ S_lo := by
    ext p; simp [S_hi, S_lo, and_or_left]
  have hdisj : Disjoint S_hi S_lo := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a1 := (mem_filter.mp h1).2
    have a2 := (mem_filter.mp h2).2
    linarith
  have hsym : S_lo.card = S_hi.card := by
    refine Finset.card_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
  rw [hunion, card_union_of_disjoint hdisj, hsym, ← two_mul, yTrimOpenPairs2x]
  congr 1
  -- Partition `S_hi` by exact lag `d = p.2 - p.1 ∈ Icc (L + 1) (m - 1)`
  have hfib : S_hi.card = ∑ d ∈ Finset.Icc (L + 1) (m - 1),
      (S_hi.filter fun p => p.2 - p.1 = d).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [mem_biUnion, mem_Icc, mem_filter]
      constructor
      · intro hp
        obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hmem
        rw [mem_range] at h1 h2
        refine ⟨p.2 - p.1, ⟨Nat.le_sub_of_add_le (by linarith), ?_⟩, hp, rfl⟩
        have hsub : p.2 - p.1 ≤ p.2 := Nat.sub_le _ _
        have hp2 : p.2 ≤ m - 1 := Nat.le_sub_one_of_lt h2
        exact hsub.trans hp2
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hfib]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
  have hdm : d ≤ m := hd2.trans (Nat.sub_le m 1)
  have hbij : (S_hi.filter fun p => p.2 - p.1 = d).card = (Finset.range (m - d)).card := by
    refine Finset.card_nbij (fun p => p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hhi, hsub⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨hmem, _⟩ := mem_filter.mp hhi
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      rw [mem_range] at h1 h2
      rw [mem_coe, mem_range]
      have hp12 : p.1 ≤ p.2 := by
        have := (mem_filter.mp hhi).2; linarith
      have hadd : p.1 + d = p.2 := by
        rw [← hsub, Nat.add_sub_cancel' hp12]
      exact Nat.lt_sub_of_add_lt (by linarith)
    · intro p hp q hq heq
      dsimp only at heq
      have hsp := (mem_filter.mp (mem_coe.mp hp)).2
      have hsq := (mem_filter.mp (mem_coe.mp hq)).2
      have hp12 : p.1 ≤ p.2 := by have := (mem_filter.mp (mem_filter.mp (mem_coe.mp hp)).1).2; linarith
      have hq12 : q.1 ≤ q.2 := by have := (mem_filter.mp (mem_filter.mp (mem_coe.mp hq)).1).2; linarith
      have hp2 : p.2 = p.1 + d := by rw [← hsp, Nat.add_sub_cancel' hp12]
      have hq2 : q.2 = q.1 + d := by rw [← hsq, Nat.add_sub_cancel' hq12]
      exact Prod.ext heq (by rw [hp2, hq2, heq])
    · intro i hi
      rw [mem_coe, mem_range] at hi
      have hi_m : i < m := lt_of_lt_of_le hi (Nat.sub_le m d)
      have hid_m : i + d < m := by
        have hdm_add : m - d + d = m := Nat.sub_add_cancel hdm
        linarith
      refine ⟨(i, i + d), mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr hi_m, mem_range.mpr hid_m⟩, by linarith⟩,
        Nat.add_sub_cancel_left i d⟩), rfl⟩
  rw [hbij, card_range]

-- ============================================================================
-- Section 3: Parametric Pure-`ℚ` Single-Chart Wall & `#005` Dyadic Multi-Band Telescope
-- ============================================================================

/-- **Multi-Band Pure-`ℚ` Single-Chart Harmonic Drop (`quadCarrier`):**
generalizes `live_multiband_harmonic_drop` to any monotone chain `c 0 = b ≤ c 1 ≤ ... ≤ c K`
on single chart `quadCarrier P_acc N b` with positive rational weights `lam j > 0`. -/
theorem quad_multiband_harmonic_drop (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N b) (K : ℕ) (c : ℕ → ℕ) (lam : ℕ → ℚ)
    (hc0 : c 0 = b) (hmono : ∀ j < K, c j ≤ c (j + 1)) (hlam : ∀ j < K, 0 < lam j) :
    harmonicQ (quadCut P_acc N (quadCount P_acc N b) b) -
      harmonicQ (quadCut P_acc N (quadCount P_acc N b) (c K)) ≤
      ∑ j ∈ range K,
        (quadBandEnergy P_acc N b (c j) (c (j + 1)) +
          (lam j) ^ 2 * heightRate (quadPrimes P_acc (c j) (c (j + 1)))) / (2 * lam j) := by
  let m := quadCount P_acc N b
  have htel :
      ∑ j ∈ range K,
        (harmonicQ (quadCut P_acc N m (c j)) - harmonicQ (quadCut P_acc N m (c (j + 1)))) =
        harmonicQ (quadCut P_acc N m (c 0)) - harmonicQ (quadCut P_acc N m (c K)) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih (fun j hj => hmono j (Nat.lt_succ_of_lt hj))
        (fun j hj => hlam j (Nat.lt_succ_of_lt hj))]
      ring
  rw [hc0] at htel
  rw [← htel]
  refine sum_le_sum fun j hj => ?_
  have hjk : j < K := mem_range.mp hj
  exact quad_band_harmonic_drop P_acc hm (hmono j hjk) (lam j) (hlam j hjk)

/-- Clamped `#005` dyadic rung `j ↦ min P (max b (2 ^ j))` mapping `0 ↦ b` (for `1 ≤ b ≤ P`)
and `scaleInvariantY P + 1 ↦ P` via `OuroborosScaleInvariantProcession`! -/
def dyadic005Rung (b P j : ℕ) : ℕ :=
  min P (max b (2 ^ j))

/-- **#005 Dyadic Rung Multi-Band Harmonic Drop on `quadCarrier`:**
wires `OuroborosScaleInvariantProcession`'s `#005` dyadic scale `scaleInvariantY P + 1`
directly into `quad_multiband_harmonic_drop` across the full active window `(b, P]`. -/
theorem quad_dyadic_005_harmonic_drop (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N b) (hb1 : 1 ≤ b) (hbP : b ≤ P)
    (lam : ℕ → ℚ) (hlam : ∀ j < scaleInvariantY P + 1, 0 < lam j) :
    harmonicQ (quadCut P_acc N (quadCount P_acc N b) b) -
      harmonicQ (quadCut P_acc N (quadCount P_acc N b) P) ≤
      ∑ j ∈ range (scaleInvariantY P + 1),
        (quadBandEnergy P_acc N b (dyadic005Rung b P j) (dyadic005Rung b P (j + 1)) +
          (lam j) ^ 2 * heightRate (quadPrimes P_acc (dyadic005Rung b P j) (dyadic005Rung b P (j + 1)))) /
        (2 * lam j) := by
  have hP1 : 1 ≤ P := hb1.trans hbP
  have hc0 : dyadic005Rung b P 0 = b := by
    unfold dyadic005Rung
    rw [pow_zero, max_eq_left hb1, min_eq_right hbP]
  have hmono : ∀ j < scaleInvariantY P + 1, dyadic005Rung b P j ≤ dyadic005Rung b P (j + 1) := by
    intro j _
    unfold dyadic005Rung
    exact min_le_min_left P (max_le_max_left b (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))
  have hcTop : dyadic005Rung b P (scaleInvariantY P + 1) = P := by
    have hspec := ouroborosScaleProcession_spec hP1 0
    have hrec : 2 ^ scaleInvariantY P + scaleInvariantZ P = P := hspec.1
    have hrem : scaleInvariantZ P < 2 ^ scaleInvariantY P := hspec.2.1
    have hPle : P ≤ 2 ^ (scaleInvariantY P + 1) := by
      rw [pow_succ]; linarith
    unfold dyadic005Rung
    exact min_eq_left (hPle.trans (le_max_right b _))
  have hdrop := quad_multiband_harmonic_drop P_acc hm (scaleInvariantY P + 1)
    (dyadic005Rung b P) lam hc0 hmono hlam
  rwa [hcTop] at hdrop

/-- **Parametric Pure-`ℚ` Single-Chart Prime-Free Wall (All `M ≥ 1`, Explicit `rho0 > 0`):**
generalizes `FixedParentChartHarmonic.quad_prime_free_wall_174_allM` to ANY explicit rational
rate budget `rho0 > 0`, keeping `heightRate ≤ rho0` as an explicit transparent hypothesis
(needed when exploring relaxed cutoffs like `b = icbrtNat N` where `rho > 52 / 100`!). -/
theorem quad_prime_free_wall_parametric_allM (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N b) (hb : b ≤ P)
    (hzero : quadCount P_acc N P = 0)
    {rho0 : ℚ} (hrho0 : 0 < rho0)
    (hrho : heightRate (quadPrimes P_acc b P) ≤ rho0) :
    (9524 / 1000 : ℚ) ^ 2 / rho0 ≤ quadEnergy P_acc N b P := by
  let D : ℚ := 9524 / 1000
  let lam : ℚ := D / rho0
  have hlam : 0 < lam := div_pos (by norm_num) hrho0
  have hdrop := quad_band_harmonic_drop P_acc hm hb lam hlam
  have hcutP : quadCut P_acc N (quadCount P_acc N b) P = liveRung (quadCount P_acc N b) 0 := by
    unfold quadCut; rw [hzero]
  have hcutb : quadCut P_acc N (quadCount P_acc N b) b =
      liveRung (quadCount P_acc N b) (quadCount P_acc N b) := rfl
  rw [hcutb, hcutP] at hdrop
  have hlow : D ≤ harmonicQ (liveRung (quadCount P_acc N b) (quadCount P_acc N b)) -
      harmonicQ (liveRung (quadCount P_acc N b) 0) := jump_zero_quarter_allM hm
  have h2lam : (0 : ℚ) < 2 * lam := by linarith
  have hmul : D * (2 * lam) ≤ quadEnergy P_acc N b P + lam ^ 2 * rho0 := by
    have h1 := (le_div_iff₀ h2lam).mp (hlow.trans hdrop)
    have h2 : lam ^ 2 * heightRate (quadPrimes P_acc b P) ≤ lam ^ 2 * rho0 :=
      mul_le_mul_of_nonneg_left hrho (sq_nonneg lam)
    unfold quadEnergy
    linarith
  have halg : D * (2 * lam) - lam ^ 2 * rho0 = D ^ 2 / rho0 := by
    dsimp only [lam]
    field_simp
    ring
  change D ^ 2 / rho0 ≤ quadEnergy P_acc N b P
  rw [← halg]
  linarith

/-- **Parametric Pure-`ℚ` Single-Chart Prime-Free Wall (`M ≥ 100`, Explicit `rho0 > 0`):**
gives `(9668 / 1000) ^ 2 / rho0 ≤ quadEnergy` for any explicit `rho0 > 0`. -/
theorem quad_prime_free_wall_parametric_ge100 (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 100 ≤ quadCount P_acc N b) (hb : b ≤ P)
    (hzero : quadCount P_acc N P = 0)
    {rho0 : ℚ} (hrho0 : 0 < rho0)
    (hrho : heightRate (quadPrimes P_acc b P) ≤ rho0) :
    (9668 / 1000 : ℚ) ^ 2 / rho0 ≤ quadEnergy P_acc N b P := by
  have hm0 : 0 < quadCount P_acc N b := by linarith
  let D : ℚ := 9668 / 1000
  let lam : ℚ := D / rho0
  have hlam : 0 < lam := div_pos (by norm_num) hrho0
  have hdrop := quad_band_harmonic_drop P_acc hm0 hb lam hlam
  have hcutP : quadCut P_acc N (quadCount P_acc N b) P = liveRung (quadCount P_acc N b) 0 := by
    unfold quadCut; rw [hzero]
  have hcutb : quadCut P_acc N (quadCount P_acc N b) b =
      liveRung (quadCount P_acc N b) (quadCount P_acc N b) := rfl
  rw [hcutb, hcutP] at hdrop
  have hlow : D ≤ harmonicQ (liveRung (quadCount P_acc N b) (quadCount P_acc N b)) -
      harmonicQ (liveRung (quadCount P_acc N b) 0) := jump_zero_quarter_ge100 hm
  have h2lam : (0 : ℚ) < 2 * lam := by linarith
  have hmul : D * (2 * lam) ≤ quadEnergy P_acc N b P + lam ^ 2 * rho0 := by
    have h1 := (le_div_iff₀ h2lam).mp (hlow.trans hdrop)
    have h2 : lam ^ 2 * heightRate (quadPrimes P_acc b P) ≤ lam ^ 2 * rho0 :=
      mul_le_mul_of_nonneg_left hrho (sq_nonneg lam)
    unfold quadEnergy
    linarith
  have halg : D * (2 * lam) - lam ^ 2 * rho0 = D ^ 2 / rho0 := by
    dsimp only [lam]
    field_simp
    ring
  change D ^ 2 / rho0 ≤ quadEnergy P_acc N b P
  rw [← halg]
  linarith

/-- Cube-root cutoff `b = icbrtNat N` unconditionally preserves BOTH `OwnerReturn`'s cube bound
`N < (b + 1)^3` AND `ReciprocalBandBalance`'s cross-cut bound `N < (b + 1) * (icbrtNat (N^2 + 2N) + 1)`! -/
theorem cube_root_cutoff_preserves_reciprocal_cross (N : ℕ) :
    N < (icbrtNat N + 1) ^ 3 ∧
    N < (icbrtNat N + 1) * (icbrtNat (N * N + 2 * N) + 1) := by
  have h1 : N < (icbrtNat N + 1) ^ 3 := (icbrtNat_spec N).2
  have h2 : N < (icbrtNat N + 1) * (icbrtNat (N * N + 2 * N) + 1) := by
    -- Show `N^3 < (icbrtNat N + 1)^3 * (icbrtNat (N^2 + 2N) + 1)^3`? Even simpler:
    -- `N^3 = N * N^2 < (icbrtNat N + 1)^3 * (N^2 + 2N) < (icbrtNat N + 1)^3 * (icbrtNat (N^2 + 2N) + 1)^3`!
    by_contra hle
    have hge : (icbrtNat N + 1) * (icbrtNat (N * N + 2 * N) + 1) ≤ N := Nat.le_of_not_gt hle
    have hcube := Nat.pow_le_pow_left hge 3
    rw [mul_pow] at hcube
    have hz : N * N + 2 * N < (icbrtNat (N * N + 2 * N) + 1) ^ 3 :=
      (icbrtNat_spec (N * N + 2 * N)).2
    have hN2 : N * N ≤ N * N + 2 * N := Nat.le_add_right _ _
    have hstrict : N * (N * N) < (icbrtNat N + 1) ^ 3 * (icbrtNat (N * N + 2 * N) + 1) ^ 3 :=
      Nat.mul_lt_mul_of_lt_of_lt h1 (hN2.trans_lt hz)
    have hN3 : N ^ 3 = N * (N * N) := by ring
    linarith
  exact ⟨h1, h2⟩

/-- Direct cube-root specialization of `ReciprocalBandBalance.reciprocal_band_account`:
at `b = icbrtNat N`, every `b`-rough shell integer already obeys the exact two-band reciprocal
account with `missedLowerRepeats`! -/
theorem cube_root_reciprocal_band_account (hx : x ∈ shellSet N) (hc : isZRough (icbrtNat N) x) :
    let z := icbrtNat (N * N + 2 * N)
    (if x.Prime then 1 else 0) + (lowerBand z x).card + (upperBand z x).card =
      1 + (lowerBand z x).card * (upperBand z x).card + missedLowerRepeats z x :=
  reciprocal_band_account hx hc (cube_root_cutoff_preserves_reciprocal_cross N).2
    (icbrtNat_spec (N * N + 2 * N)).2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
