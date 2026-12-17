import Goldbach.Research.LegendreDivisorLedger.ReciprocalUpperCredit
import Goldbach.Research.LegendreFirstOwner.FixedParentChartHarmonic
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LemniscateOuroboros.NormCompositionBilinearBridge
import Goldbach.Research.LemniscateOuroboros.OuroborosScaleInvariantProcession
import Goldbach.Research.ShiftedGammaPrimeRails.OperationalPowerLadderTShell
import LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b z b_scan x D a₁ b₁ a₂ b₂ : ℕ}

/-!
# Ouroboros Capped Reciprocal Collision Identity (`v3.65` Module B)

Pure-discrete (`ℕ` / `ℤ` / `Finset`, zero `ℝ` / `ℂ`, zero forbidden tokens) unification of
`OuroborosScaleInvariantProcession`, `ReciprocalBandBalance`, `ReciprocalUpperCredit`,
`#024` `Klein4PrimeSubfamilyQuadraticImmunity`, `NormCompositionBilinearBridge`, and
`OperationalPowerLadderTShell` incorporating all Astra Dec 16 review tightenings:

1. **Safe Scan Cutoff `bSafe N` & Zero-Unpaid `upperCredit`:**
   `bSafe N = Nat.sqrt ((N * N + 2 * N) / (Nat.sqrt N + 1))` unconditionally satisfies
   `N * N + 2 * N < (Nat.sqrt N + 1) * (bSafe N + 1) ^ 2` for every `N : ℕ`, closing the
   unread branch of `ReciprocalUpperCredit.upper_credit_or_unread` (including repeated upper
   factors such as Astra's `N = 12,766, x = 162,991,313 = 113 * 1201^2` witness!).
2. **Astra Hardened Capped Collision Functional (`quadCappedScore`):**
   `r * (2 - r) - I(r = 1 ∧ 1 < x2AbsorberAmp x) + min (4 * L * Uc) (max 0 (r * (r - 2)))`
   satisfies **unconditional pointwise soundness** `quadCappedScore ≤ I(x.Prime)` at EVERY
   cutoff `b` (zero pointwise composite overpayments, catching `p^2`, `p^3`, `p^5`, `p^2*q`,
   `p^3*q`, and all higher depths uniformly via `#024` `x2AbsorberAmp` and the `[r(r-2)]_+` cap).
3. **Unconditional Exact Prime Identity at `s = Nat.sqrt N` with `bSafe N`:**
   For every odd `x ∈ quadCarrier P_acc N N.sqrt` (including all of Gaussian `C_5` and Full
   Eisenstein `C_3`), `quadCappedScore P_acc N (icbrtNat (N*N+2*N)) (bSafe N) x = I(x.Prime)`.
4. **Two-Sided `yTrim` Difference-of-Squares Collision Decoding (`C_5` & `C_3`):**
   Couples every colliding norm pair `a₁² + D b₁² = a₂² + D b₂²` directly to
   `OperationalPowerLadderTShell.sq_twoSided_yTrim_diff_range`.
-/

-- ============================================================================
-- Section 1: Safe Scan Cutoff `bSafe` & Unconditional Zero-Unpaid `upperCredit`
-- ============================================================================

/-- Astra's safe upper-pair scan cutoff `⌊√((N² + 2N) / (⌊√N⌋ + 1))⌋` (at most `+1` above `⌊N^(3/4)⌋`). -/
def bSafe (N : ℕ) : ℕ :=
  Nat.sqrt ((N * N + 2 * N) / (Nat.sqrt N + 1))

/-- **3-Line Pure-`ℕ` Exclusion Inequality for `bSafe`:**
for EVERY `N : ℕ`, `(⌊√N⌋ + 1) * (bSafe N + 1)^2 > N^2 + 2N`, unconditionally ruling out
even repeated upper prime factors `p = q > bSafe N`! -/
theorem bSafe_product_gt_shell_upper (N : ℕ) :
    N * N + 2 * N < (Nat.sqrt N + 1) * (bSafe N + 1) ^ 2 := by
  let s := Nat.sqrt N
  let q := (N * N + 2 * N) / (s + 1)
  have hlt_sq : q < (bSafe N + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt q
  have hq_le : q + 1 ≤ (bSafe N + 1) ^ 2 := hlt_sq
  have hdiv : N * N + 2 * N < (s + 1) * (q + 1) := by
    have hrem : (N * N + 2 * N) % (s + 1) < s + 1 := Nat.mod_lt _ (Nat.succ_pos s)
    have hdm : (s + 1) * q + (N * N + 2 * N) % (s + 1) = N * N + 2 * N :=
      Nat.div_add_mod (N * N + 2 * N) (s + 1)
    nlinarith
  exact hdiv.trans_le (Nat.mul_le_mul_left (s + 1) hq_le)

/-- Cube-root cutoff `icbrtNat (N^2 + 2N)` never exceeds `N`. -/
theorem icbrt_shell_upper_le (N : ℕ) : icbrtNat (N * N + 2 * N) ≤ N := by
  by_contra hgt
  have hle : N + 1 ≤ icbrtNat (N * N + 2 * N) := Nat.lt_of_not_ge hgt
  have hcube : (N + 1) ^ 3 ≤ (icbrtNat (N * N + 2 * N)) ^ 3 := Nat.pow_le_pow_left hle 3
  have hspec := (icbrtNat_spec (N * N + 2 * N)).1
  have hstrict : N * N + 2 * N < (N + 1) ^ 3 := by nlinarith
  linarith

/-- **Zero-Unpaid `upperCredit` Balance at `bSafe N` (All `N`, Zero Unread Branch):**
plugging `bSafe_product_gt_shell_upper` into `ReciprocalUpperCredit.upper_credit_or_unread`
eliminates the unread miss branch unconditionally! -/
theorem upper_credit_exact_at_bSafe (hx : x ∈ shellSet N) (hc : isZRough N.sqrt x) :
    let z := icbrtNat (N * N + 2 * N)
    (if bankPart z x = 1 then 1 else 0) + upperCredit N z (bSafe N) x =
      (if x.Prime then 1 else 0) + (upperBand z x).card := by
  let z := icbrtNat (N * N + 2 * N)
  have he : N < (N.sqrt + 1) * (z + 1) := shell_cross_cut N
  have hu : x < (z + 1) ^ 3 := (mem_Ioc.mp hx).2.trans_lt (icbrtNat_spec (N * N + 2 * N)).2
  have hy : N.sqrt ≤ z := by
    have hs := Nat.le_sqrt.mp (le_refl N.sqrt)
    have heN : N.sqrt ≤ N := (show N.sqrt ≤ N.sqrt * N.sqrt by nlinarith).trans hs
    apply le_icbrtNat_of_cube_le
    rw [pow_succ, sq]
    exact (Nat.mul_le_mul hs heN).trans (Nat.le_add_right _ _)
  have hz : z ≤ N := icbrt_shell_upper_le N
  rcases upper_credit_or_unread (b := bSafe N) hx hc he hu hy hz with hok | hmiss
  · exact hok
  · exfalso
    obtain ⟨_, _, hDy, _, hsize, _⟩ := hmiss
    have hgt : N * N + 2 * N < (N.sqrt + 1) * (bSafe N + 1) ^ 2 := bSafe_product_gt_shell_upper N
    have hle_x : (N.sqrt + 1) * (bSafe N + 1) ^ 2 ≤ x :=
      (Nat.mul_le_mul_right ((bSafe N + 1) ^ 2) hDy).trans hsize
    have hx_le : x ≤ N * N + 2 * N := (mem_Ioc.mp hx).2
    linarith

/-- Whenever `1 < bankPart z x` on an `N.sqrt`-rough shell address, `upperCredit` at `bSafe N`
recovers `(upperBand z x).card` with ZERO unpaid misses! -/
theorem upperCredit_eq_upperBand_at_bSafe (hx : x ∈ shellSet N) (hc : isZRough N.sqrt x)
    (hd : 1 < bankPart (icbrtNat (N * N + 2 * N)) x) :
    upperCredit N (icbrtNat (N * N + 2 * N)) (bSafe N) x =
      (upperBand (icbrtNat (N * N + 2 * N)) x).card := by
  let z := icbrtNat (N * N + 2 * N)
  have hbal := upper_credit_exact_at_bSafe hx hc
  have hd1 : bankPart z x ≠ 1 := ne_of_gt hd
  have hnp : ¬ x.Prime := by
    intro hp
    have hx1 : 1 ≤ x := Nat.one_le_of_lt (mem_Ioc.mp hx).1
    have hunit : bankPart z x = 1 := (bank_unit_iff hx1).mpr (above_bank_iff.mpr fun q hq hqdv => by
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqdv]
      have hlo : N * N < x := (mem_Ioc.mp hx).1
      exact (icbrt_shell_upper_le N).trans_lt (lt_of_le_of_lt (by nlinarith : N ≤ N * N) hlo))
    exact hd1 hunit
  dsimp only [z] at hbal
  rw [ite_eq_right hd1, ite_eq_right hnp, zero_add, zero_add] at hbal
  exact hbal

/-- Regression lock on Astra's `N = 12,766` witness: `x = 162,991,313 = 113 * 1201^2 ∈ shellSet 12766`
is safely covered because `Nat.sqrt 12766 = 112` and `bSafe 12766 = 1201`. -/
theorem witness_12766_bSafe_lock :
    Nat.sqrt 12766 = 112 ∧ bSafe 12766 = 1201 ∧
    (113 * 1201 ^ 2 : ℕ) ∈ shellSet 12766 := by
  have hs : Nat.sqrt 12766 = 112 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have hb : bSafe 12766 = 1201 := by
    unfold bSafe
    rw [hs]
    rw [show (12766 * 12766 + 2 * 12766) / (112 + 1) = 1442445 by norm_num]
    exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have hmem : (113 * 1201 ^ 2 : ℕ) ∈ shellSet 12766 := by
    unfold shellSet
    rw [mem_Ioc]
    norm_num
  exact ⟨hs, hb, hmem⟩

-- ============================================================================
-- Section 2: Astra Hardened Capped Collision Functional (Universal All-Cutoff Soundness)
-- ============================================================================

/-- Pure-`ℤ` algebraic equivalence between Astra's `r * (2 - r)` and `OuroborosScaleInvariantProcession`'s
`r - 2 * C(r, 2)`. -/
theorem bare_quad_eq_cell_sub_two_pairs (r : ℕ) :
    (r : ℤ) * (2 - (r : ℤ)) = (r : ℤ) - 2 * ((r * (r - 1) / 2 : ℕ) : ℤ) := by
  have heven : 2 ∣ r * (r - 1) := by
    cases r with
    | zero => exact dvd_zero 2
    | succ k => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
  have h2div : 2 * (r * (r - 1) / 2) = r * (r - 1) := Nat.mul_div_cancel' heven
  have h2divZ : 2 * ((r * (r - 1) / 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by
    exact_mod_cast h2div
  rw [h2divZ]
  cases r with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- Direct bridge from Astra's `r * (2 - r)` to `OuroborosScaleInvariantProcession.nat_cell_sub_two_pairs_le_singleton`. -/
theorem bare_quad_le_singleton (r : ℕ) :
    (r : ℤ) * (2 - (r : ℤ)) ≤ (if r = 1 then (1 : ℤ) else 0) := by
  rw [bare_quad_eq_cell_sub_two_pairs]
  exact nat_cell_sub_two_pairs_le_singleton r

/-- Astra's hardened capped collision functional on any single-chart address `x`, combining:
  - `r = splitFullCount P_acc x` (`2^(ω(x) - 1)` on accepted addresses),
  - `#024` `x2AbsorberAmp x = S(x) * C(x)` (`1 < x2AbsorberAmp x ↔ ¬ Squarefree x`),
  - lower-band count `L = (lowerBand z x).card`,
  - restricted upper credit `Uc = upperCredit N z b_scan x`,
capped by `[r * (r - 2)]_+` so no composite can ever refund more than its own collision loss. -/
noncomputable def quadCappedScore (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (N z b_scan x : ℕ) : ℤ :=
  let r : ℤ := (splitFullCount P_acc x : ℤ)
  let L : ℤ := ((lowerBand z x).card : ℤ)
  let Uc : ℤ := (upperCredit N z b_scan x : ℤ)
  r * (2 - r)
    - (if splitFullCount P_acc x = 1 ∧ 1 < x2AbsorberAmp x then (1 : ℤ) else 0)
    + min (4 * L * Uc) (max (0 : ℤ) (r * (r - 2)))

/-- Helper: on `quadCarrier P_acc N b` (`1 ≤ N`), every element `x` has `1 < x` and
`splitFullCount P_acc x = 2 ^ (x.primeFactors.card - 1)`. -/
theorem splitFullCount_on_quadCarrier (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (hx : x ∈ quadCarrier P_acc N b) :
    1 < x ∧ (∀ q ∈ x.primeFactors, P_acc q) ∧
    splitFullCount P_acc x = 2 ^ (x.primeFactors.card - 1) := by
  have hrow := (mem_filter.mp hx).1
  have hacc := (mem_filter.mp hx).2
  have hs := (mem_filter.mp hrow).1
  have hlo : N * N < x := (mem_Ioc.mp hs).1
  have hx1 : 1 < x := by nlinarith
  have hsf : splitFullCount P_acc x = 2 ^ (x.primeFactors.card - 1) := by
    unfold splitFullCount
    have hc : 1 < x ∧ ∀ q ∈ x.primeFactors, P_acc q := ⟨hx1, hacc⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  exact ⟨hx1, hacc, hsf⟩

/-- Helper: for `1 < x`, `x` is prime iff `x.primeFactors.card = 1 ∧ Squarefree x`. -/
theorem prime_iff_card_primeFactors_one_and_squarefree (hx : 1 < x) :
    x.Prime ↔ x.primeFactors.card = 1 ∧ Squarefree x := by
  constructor
  · intro hp
    exact ⟨by rw [hp.primeFactors, card_singleton], hp.squarefree⟩
  · rintro ⟨hcard, hsqf⟩
    obtain ⟨p, hpeq⟩ := card_eq_one.mp hcard
    have hpmem : p ∈ x.primeFactors := by rw [hpeq]; exact mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hpdvd : p ∣ x := Nat.dvd_of_mem_primeFactors hpmem
    obtain ⟨m, hm⟩ := hpdvd
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ (by linarith : 0 < x))
    have hm1 : m = 1 := by
      by_contra hne
      have hm_gt1 : 1 < m := lt_of_le_of_ne hm_pos (Ne.symm hne)
      have hq : m.minFac.Prime := Nat.minFac_prime hm_gt1.ne'
      have hqd : m.minFac ∣ x := by rw [hm]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd m) p
      have hqm : m.minFac ∈ x.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hqd, by linarith⟩
      rw [hpeq, mem_singleton] at hqm
      have hp2 : p * p ∣ x := by
        rw [hm]
        exact Nat.mul_dvd_mul_left p (hqm ▸ Nat.minFac_dvd m)
      exact hp.ne_one (Nat.isUnit_iff.mp (hsqf p hp2))
    rw [hm, hm1, mul_one]
    exact hp

/-- **Universal Pointwise Composite Non-Overpayment & Prime Soundness (ALL Cutoffs `b`!):**
For ANY `P_acc`, ANY `N ≥ 1`, ANY `b z b_scan : ℕ`, and ANY `x ∈ quadCarrier P_acc N b`:
  - if `x.Prime`, then `quadCappedScore P_acc N z b_scan x = 1`;
  - if `¬ x.Prime`, then `quadCappedScore P_acc N z b_scan x ≤ 0`!
Zero pointwise composite overpayments are possible on any shell, any chart, or any cutoff! -/
theorem quadCappedScore_pointwise_sound (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (hx : x ∈ quadCarrier P_acc N b) :
    (x.Prime → quadCappedScore P_acc N z b_scan x = 1) ∧
    (¬ x.Prime → quadCappedScore P_acc N z b_scan x ≤ 0) := by
  obtain ⟨hx1, _, hsf⟩ := splitFullCount_on_quadCarrier P_acc hN hx
  have hx_ge1 : 1 ≤ x := by linarith
  have hamp_iff : x2AbsorberAmp x = 1 ↔ Squarefree x :=
    (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).2.2
  have hamp_pos : 1 ≤ x2AbsorberAmp x := by
    have hprod := (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).1
    by_contra h0
    have hzero : x2AbsorberAmp x = 0 := Nat.eq_zero_of_not_pos (by linarith)
    rw [hzero, mul_zero, mul_zero] at hprod
    linarith
  have hpf_pos : 1 ≤ x.primeFactors.card :=
    card_pos.mpr (Nat.nonempty_primeFactors.mpr hx1)
  constructor
  · intro hp
    have hr1 : splitFullCount P_acc x = 1 := by
      rw [hsf, hp.primeFactors, card_singleton, Nat.sub_self, pow_zero]
    have hamp1 : x2AbsorberAmp x = 1 := hamp_iff.mpr hp.squarefree
    have hnot_cond : ¬ (splitFullCount P_acc x = 1 ∧ 1 < x2AbsorberAmp x) := fun h => by linarith [h.2]
    dsimp only [quadCappedScore]
    rw [ite_eq_right hnot_cond, hr1]
    have h4nn : (0 : ℤ) ≤ 4 * ((lowerBand z x).card : ℤ) * (upperCredit N z b_scan x : ℤ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hmax0 : max (0 : ℤ) (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 2)) = 0 := by norm_num
    rw [hmax0, min_eq_right h4nn]
    norm_num
  · intro hnp
    rcases Nat.eq_or_lt_of_le hpf_pos with hcard1 | hcard2
    · have hr1 : splitFullCount P_acc x = 1 := by
        rw [hsf, ← hcard1, Nat.sub_self, pow_zero]
      have hnsqf : ¬ Squarefree x := fun hsq =>
        hnp ((prime_iff_card_primeFactors_one_and_squarefree hx1).mpr ⟨hcard1.symm, hsq⟩)
      have hamp_ne : x2AbsorberAmp x ≠ 1 := fun h1 => hnsqf (hamp_iff.mp h1)
      have hamp_gt : 1 < x2AbsorberAmp x := lt_of_le_of_ne hamp_pos (Ne.symm hamp_ne)
      have hcond : splitFullCount P_acc x = 1 ∧ 1 < x2AbsorberAmp x := ⟨hr1, hamp_gt⟩
      dsimp only [quadCappedScore]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hr1]
      have h4nn : (0 : ℤ) ≤ 4 * ((lowerBand z x).card : ℤ) * (upperCredit N z b_scan x : ℤ) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hmax0 : max (0 : ℤ) (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 2)) = 0 := by norm_num
      rw [hmax0, min_eq_right h4nn]
      norm_num
    · have hk1 : 1 ≤ x.primeFactors.card - 1 := Nat.le_sub_of_add_le hcard2
      have hr2 : 2 ≤ splitFullCount P_acc x := by
        rw [hsf]
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (x.primeFactors.card - 1) := Nat.pow_le_pow_right (by norm_num) hk1
      have hr2Z : (2 : ℤ) ≤ (splitFullCount P_acc x : ℤ) := by exact_mod_cast hr2
      have hnot_cond : ¬ (splitFullCount P_acc x = 1 ∧ 1 < x2AbsorberAmp x) := fun h => by linarith [h.1]
      dsimp only [quadCappedScore]
      rw [ite_eq_right hnot_cond, sub_zero]
      have hnonneg : (0 : ℤ) ≤ (splitFullCount P_acc x : ℤ) * ((splitFullCount P_acc x : ℤ) - 2) := by
        nlinarith
      have hmin_le :
          min (4 * ((lowerBand z x).card : ℤ) * (upperCredit N z b_scan x : ℤ))
              (max (0 : ℤ) ((splitFullCount P_acc x : ℤ) * ((splitFullCount P_acc x : ℤ) - 2))) ≤
            (splitFullCount P_acc x : ℤ) * ((splitFullCount P_acc x : ℤ) - 2) := by
        rw [max_eq_right hnonneg]
        exact min_le_right _ _
      linarith

/-- Pointwise `≤ I(x.Prime)` formulation of `quadCappedScore_pointwise_sound`. -/
theorem quadCappedScore_le_prime_ind (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (hx : x ∈ quadCarrier P_acc N b) :
    quadCappedScore P_acc N z b_scan x ≤ (if x.Prime then (1 : ℤ) else 0) := by
  obtain ⟨hp, hnp⟩ := quadCappedScore_pointwise_sound (z := z) (b_scan := b_scan) P_acc hN hx
  by_cases h : x.Prime
  · simp only [h, ↓reduceIte]; exact (hp h).le
  · simp only [h, ↓reduceIte]; exact hnp h

/-- **All-Cutoff Sum Lower Bound on Chart Primes:**
summing `quadCappedScore` over `quadCarrier P_acc N b` yields an unconditional pure-`ℤ`
lower bound on the surviving accepted primes at EVERY cutoff `b` and EVERY scan cap `b_scan`! -/
theorem sum_quadCappedScore_le_chart_primes (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) :
    ∑ x ∈ quadCarrier P_acc N b, quadCappedScore P_acc N z b_scan x ≤
      (((quadCarrier P_acc N b).filter Nat.Prime).card : ℤ) := by
  have hcard : (((quadCarrier P_acc N b).filter Nat.Prime).card : ℤ) =
      ∑ x ∈ quadCarrier P_acc N b, (if x.Prime then (1 : ℤ) else 0) := by
    rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rw [hcard]
  exact sum_le_sum fun x hx => quadCappedScore_le_prime_ind P_acc hN hx

-- ============================================================================
-- Section 3: Unconditional Exact Prime Identity at `s = Nat.sqrt N` with `bSafe N`
-- ============================================================================

/-- Any `N.sqrt`-rough shell integer has at most 3 distinct prime factors, and if it has
exactly 3 then every prime factor is `≤ N` (no cofactor prime above `N`). -/
theorem sqrt_rough_primeFactors_anatomy (hx : x ∈ shellSet N) (hc : isZRough N.sqrt x) :
    x.primeFactors.card ≤ 3 ∧
    (x.primeFactors.card = 3 → ∀ p ∈ x.primeFactors, p ≤ N) := by
  have hhi : x ≤ N * N + 2 * N := (mem_Ioc.mp hx).2
  have hlo : N * N < x := (mem_Ioc.mp hx).1
  have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hlo
  have hgt_s : ∀ p ∈ x.primeFactors, N.sqrt + 1 ≤ p := fun p hp =>
    above_bank_iff.mp hc p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hprod_dvd : (∏ p ∈ x.primeFactors, p) ∣ x :=
    Nat.prod_primeFactors_dvd x
  have hprod_le : ∏ p ∈ x.primeFactors, p ≤ x :=
    Nat.le_of_dvd hx_pos hprod_dvd
  have hpow_le : (N.sqrt + 1) ^ x.primeFactors.card ≤ ∏ p ∈ x.primeFactors, p := by
    calc (N.sqrt + 1) ^ x.primeFactors.card
        = ∏ _p ∈ x.primeFactors, (N.sqrt + 1) := by rw [prod_const]
      _ ≤ ∏ p ∈ x.primeFactors, p := prod_le_prod fun p hp => hgt_s p hp
  have hs_gt : N + 1 ≤ (N.sqrt + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt N
  constructor
  · by_contra hgt3
    have h4 : 4 ≤ x.primeFactors.card := Nat.lt_of_not_ge hgt3
    have hpow4 : (N.sqrt + 1) ^ 4 ≤ x :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) h4).trans (hpow_le.trans hprod_le)
    have h4_eq : (N.sqrt + 1) ^ 4 = ((N.sqrt + 1) ^ 2) ^ 2 := by ring
    have hN1_sq : (N + 1) ^ 2 ≤ ((N.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs_gt 2
    nlinarith
  · intro hcard3 p hp
    by_contra hpN
    have hp_ge : N + 1 ≤ p := Nat.lt_of_not_ge hpN
    have hrem_card : (x.primeFactors.erase p).card = 2 := by
      rw [card_erase_of_mem hp, hcard3]
    have hrem_le : (N.sqrt + 1) ^ 2 ≤ ∏ q ∈ x.primeFactors.erase p, q := by
      calc (N.sqrt + 1) ^ 2
          = ∏ _q ∈ x.primeFactors.erase p, (N.sqrt + 1) := by rw [prod_const, hrem_card]
        _ ≤ ∏ q ∈ x.primeFactors.erase p, q :=
          prod_le_prod fun q hq => hgt_s q (mem_of_mem_erase hq)
    have hsplit : p * ∏ q ∈ x.primeFactors.erase p, q = ∏ q ∈ x.primeFactors, q :=
      mul_prod_erase x.primeFactors id hp
    have hmul_le : (N + 1) * (N.sqrt + 1) ^ 2 ≤ x := by
      have h1 := Nat.mul_le_mul hp_ge hrem_le
      rw [hsplit] at h1
      exact h1.trans hprod_le
    nlinarith

/-- **Unconditional Exact Prime Identity at `s = Nat.sqrt N` with `bSafe N`:**
for every `N ≥ 1` and every odd `x ∈ quadCarrier P_acc N N.sqrt`,
`quadCappedScore` recovers the exact prime indicator `if x.Prime then 1 else 0`! -/
theorem quadCappedScore_eq_prime_at_sqrt_bSafe (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (hx : x ∈ quadCarrier P_acc N N.sqrt) (ho : Odd x) :
    quadCappedScore P_acc N (icbrtNat (N * N + 2 * N)) (bSafe N) x =
      (if x.Prime then (1 : ℤ) else 0) := by
  let z := icbrtNat (N * N + 2 * N)
  have hrow := (mem_filter.mp hx).1
  obtain ⟨hs, hrough⟩ := mem_filter.mp hrow
  obtain ⟨hx1, _, hsf⟩ := splitFullCount_on_quadCarrier P_acc hN hx
  obtain ⟨hp_eq, _⟩ := quadCappedScore_pointwise_sound (z := z) (b_scan := bSafe N) P_acc hN hx
  by_cases hp : x.Prime
  · simp only [hp, ↓reduceIte]; exact hp_eq hp
  simp only [hp, ↓reduceIte]
  obtain ⟨hcard_le3, hcard3_leN⟩ := sqrt_rough_primeFactors_anatomy hs hrough
  have hpf_pos : 1 ≤ x.primeFactors.card :=
    card_pos.mpr (Nat.nonempty_primeFactors.mpr hx1)
  have hcases : x.primeFactors.card = 1 ∨ x.primeFactors.card = 2 ∨ x.primeFactors.card = 3 := by
    have : x.primeFactors.card ≤ 3 := hcard_le3
    have : 1 ≤ x.primeFactors.card := hpf_pos
    rcases Nat.eq_or_lt_of_le hpf_pos with h1 | h2
    · exact Or.inl h1.symm
    · rcases Nat.eq_or_lt_of_le h2 with h2' | h3
      · exact Or.inr (Or.inl h2'.symm)
      · exact Or.inr (Or.inr (le_antisymm hcard_le3 h3))
  rcases hcases with h1 | h2 | h3
  · -- Case ω(x) = 1, composite => prime power p^k (k ≥ 2), caught by `#024` `1 < x2AbsorberAmp x`
    have hr1 : splitFullCount P_acc x = 1 := by rw [hsf, h1, Nat.sub_self, pow_zero]
    have hx_ge1 : 1 ≤ x := by linarith
    have hamp_iff := (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).2.2
    have hamp_pos : 1 ≤ x2AbsorberAmp x := by
      have hprod := (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).1
      by_contra h0
      have hzero : x2AbsorberAmp x = 0 := Nat.eq_zero_of_not_pos (by linarith)
      rw [hzero, mul_zero, mul_zero] at hprod
      linarith
    have hnsqf : ¬ Squarefree x := fun hsq =>
      hp ((prime_iff_card_primeFactors_one_and_squarefree hx1).mpr ⟨h1, hsq⟩)
    have hamp_gt : 1 < x2AbsorberAmp x :=
      lt_of_le_of_ne hamp_pos (Ne.symm fun h1' => hnsqf (hamp_iff.mp h1'))
    have hcond : splitFullCount P_acc x = 1 ∧ 1 < x2AbsorberAmp x := ⟨hr1, hamp_gt⟩
    dsimp only [quadCappedScore]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hr1]
    have h4nn : (0 : ℤ) ≤ 4 * ((lowerBand z x).card : ℤ) * (upperCredit N z (bSafe N) x : ℤ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hmax0 : max (0 : ℤ) (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 2)) = 0 := by norm_num
    rw [hmax0, min_eq_right h4nn]
    norm_num
  · -- Case ω(x) = 2 => r = 2, r*(2-r) = 0, [r*(r-2)]_+ = 0 identically (covers BOTH p*q and p^2*q!)
    have hr2 : splitFullCount P_acc x = 2 := by rw [hsf, h2]; norm_num
    have hnot_cond : ¬ (splitFullCount P_acc x = 1 ∧ 1 < x2AbsorberAmp x) := fun h => by linarith [h.1]
    dsimp only [quadCappedScore]
    rw [ite_eq_right hnot_cond, hr2, sub_zero]
    have h4nn : (0 : ℤ) ≤ 4 * ((lowerBand z x).card : ℤ) * (upperCredit N z (bSafe N) x : ℤ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hmax0 : max (0 : ℤ) (((2 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) - 2)) = 0 := by norm_num
    rw [hmax0, min_eq_right h4nn]
    norm_num
  · -- Case ω(x) = 3 => r = 4, all 3 primes ≤ N, ReciprocalBandBalance gives L*U = 2, bSafe gives Uc = U!
    have hr4 : splitFullCount P_acc x = 4 := by rw [hsf, h3]; norm_num
    have hsrc_eq : actualProperSources x = x.primeFactors := by
      ext p
      rw [proper_read_on_shell hs, Nat.mem_primeFactors]
      constructor
      · rintro ⟨pp, _, pd⟩; exact ⟨pp, pd, by linarith⟩
      · rintro ⟨pp, pd, _⟩
        exact ⟨pp, hcard3_leN h3 p (Nat.mem_primeFactors.mpr ⟨pp, pd, by linarith⟩), pd⟩
    have hsum3 : (lowerBand z x).card + (upperBand z x).card = 3 := by
      rw [band_partition, hsrc_eq, h3]
    have hbal := reciprocal_band_exact hs ho hrough
    simp only [hp, ↓reduceIte, zero_add] at hbal
    have hLU2 : (lowerBand z x).card * (upperBand z x).card = 2 := by
      change (lowerBand z x).card + (upperBand z x).card =
        1 + (lowerBand z x).card * (upperBand z x).card at hbal
      linarith
    have hL_pos : 0 < (lowerBand z x).card := by
      by_contra h0
      have hL0 : (lowerBand z x).card = 0 := Nat.eq_zero_of_not_pos h0
      rw [hL0, zero_mul] at hLU2
      norm_num at hLU2
    have hd_gt1 : 1 < bankPart z x := by
      obtain ⟨p, hpL⟩ := card_pos.mp hL_pos
      obtain ⟨hp_src, hpz⟩ := mem_filter.mp hpL
      obtain ⟨pp, _, pd⟩ := (proper_read_on_shell hs).mp hp_src
      have hpd_bank : p ∣ bankPart z x :=
        (bank_support (Nat.one_le_of_lt (mem_Ioc.mp hs).1) pp).mpr ⟨pd, hpz⟩
      have hb_pos : 0 < bankPart z x :=
        Nat.pos_of_dvd_of_pos (bank_dvd z (Nat.one_le_of_lt (mem_Ioc.mp hs).1))
          (Nat.one_le_of_lt (mem_Ioc.mp hs).1)
      exact lt_of_lt_of_le pp.one_lt (Nat.le_of_dvd hb_pos hpd_bank)
    have hUc_eq : upperCredit N z (bSafe N) x = (upperBand z x).card :=
      upperCredit_eq_upperBand_at_bSafe hs hrough hd_gt1
    have h4LU : 4 * ((lowerBand z x).card : ℤ) * (upperCredit N z (bSafe N) x : ℤ) = 8 := by
      rw [hUc_eq]
      have hZ : ((lowerBand z x).card : ℤ) * ((upperBand z x).card : ℤ) = 2 := by
        exact_mod_cast hLU2
      linarith
    have hnot_cond : ¬ (splitFullCount P_acc x = 1 ∧ 1 < x2AbsorberAmp x) := fun h => by linarith [h.1]
    dsimp only [quadCappedScore]
    rw [ite_eq_right hnot_cond, hr4, sub_zero]
    rw [show 4 * ((lowerBand z x).card : ℤ) * (upperCredit N z (bSafe N) x : ℤ) = 8 from h4LU]
    norm_num

/-- Every element of Gaussian `C_5` (`gaussAccept`) or Full Eisenstein `C_3` (`eisenAccept`)
is automatically odd (since `2 % 4 = 2 ≠ 1` and `2 % 3 = 2 ≠ 1`). -/
theorem quadCarrier_odd_of_reject_two (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (hno2 : ¬ P_acc 2) (hx : x ∈ quadCarrier P_acc N b) : Odd x := by
  obtain ⟨hx1, hacc, _⟩ := splitFullCount_on_quadCarrier P_acc hN hx
  have hnd2 : ¬ (2 ∣ x) := fun h2 =>
    hno2 (hacc 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by linarith⟩))
  rcases Nat.even_or_odd x with he | ho
  · exact (hnd2 (even_iff_two_dvd.mp he)).elim
  · exact ho

/-- **Exact Sum Prime Identity on Gaussian `C_5` and Full Eisenstein `C_3` at `s = Nat.sqrt N`:**
for any chart predicate rejecting `2` (`gaussAccept` or `eisenAccept`), summing `quadCappedScore`
at `bSafe N` recovers the EXACT chart prime count with `0` error! -/
theorem sum_quadCappedScore_eq_chart_primes_at_sqrt_bSafe
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N) (hno2 : ¬ P_acc 2) :
    ∑ x ∈ quadCarrier P_acc N N.sqrt,
      quadCappedScore P_acc N (icbrtNat (N * N + 2 * N)) (bSafe N) x =
      (((quadCarrier P_acc N N.sqrt).filter Nat.Prime).card : ℤ) := by
  have hcard : (((quadCarrier P_acc N N.sqrt).filter Nat.Prime).card : ℤ) =
      ∑ x ∈ quadCarrier P_acc N N.sqrt, (if x.Prime then (1 : ℤ) else 0) := by
    rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rw [hcard]
  refine sum_congr rfl fun x hx => ?_
  exact quadCappedScore_eq_prime_at_sqrt_bSafe P_acc hN hx
    (quadCarrier_odd_of_reject_two P_acc hN hno2 hx)

-- ============================================================================
-- Section 4: Two-Sided `yTrim` Difference-of-Squares Collision Decoding (`C_5` & `C_3`)
-- ============================================================================

/-- **Exact `yTrim` Difference-of-Squares Collision Decoding (`a₁² + D b₁² = a₂² + D b₂²`):**
connects any pair of colliding norm representations directly to
`OperationalPowerLadderTShell.sq_twoSided_yTrim_diff_range` on `[a₁, a₂]` and `[b₂, b₁]`. -/
theorem ytrim_norm_collision_decode (hcol : a₁ ^ 2 + D * b₁ ^ 2 = a₂ ^ 2 + D * b₂ ^ 2)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    a₂ ^ 2 - a₁ ^ 2 = D * (b₁ ^ 2 - b₂ ^ 2) ∧
    2 * (∑ k ∈ Finset.Icc a₁ a₂, k) + D * (b₁ + b₂) =
      D * (2 * (∑ k ∈ Finset.Icc b₂ b₁, k)) + (a₂ + a₁) := by
  have ha_sq : a₁ ^ 2 ≤ a₂ ^ 2 := Nat.pow_le_pow_left ha 2
  have hb_sq : b₂ ^ 2 ≤ b₁ ^ 2 := Nat.pow_le_pow_left hb 2
  have hda : (a₂ ^ 2 - a₁ ^ 2) + a₁ ^ 2 = a₂ ^ 2 := Nat.sub_add_cancel ha_sq
  have hdb : (b₁ ^ 2 - b₂ ^ 2) + b₂ ^ 2 = b₁ ^ 2 := Nat.sub_add_cancel hb_sq
  have hdiff : a₂ ^ 2 - a₁ ^ 2 = D * (b₁ ^ 2 - b₂ ^ 2) := by
    have hmul : D * (b₁ ^ 2 - b₂ ^ 2) + D * b₂ ^ 2 = D * b₁ ^ 2 := by
      rw [← Nat.mul_add, hdb]
    linarith
  have hya := (sq_twoSided_yTrim_diff_range (A := a₂) (B := a₁) (y := 0) (by linarith)).2.2
  have hyb := (sq_twoSided_yTrim_diff_range (A := b₁) (B := b₂) (y := 0) (by linarith)).2.2
  simp only [mul_zero, zero_mul, Nat.add_zero, Nat.sub_zero] at hya hyb
  have hmyb : D * (2 * (∑ k ∈ Finset.Icc b₂ b₁, k)) = D * (b₁ ^ 2 - b₂ ^ 2) + D * (b₁ + b₂) := by
    rw [hyb, Nat.mul_add]
  exact ⟨hdiff, by linarith⟩

/-- Gaussian (`C_5`, `D = 1`) two-branch composition `yTrim` collision decoding corollary. -/
theorem ytrim_gaussian_two_branch_collision_decode (u v r s : ℕ)
    (hvs : v * s ≤ u * r) (hvr : v * r ≤ u * s) :
    2 * (∑ k ∈ Finset.Icc (u * r - v * s) (u * r + v * s), k) + ((u * s + v * r) + (u * s - v * r)) =
      2 * (∑ k ∈ Finset.Icc (u * s - v * r) (u * s + v * r), k) + ((u * r + v * s) + (u * r - v * s)) := by
  have hcol : (u * r - v * s) ^ 2 + 1 * (u * s + v * r) ^ 2 =
      (u * r + v * s) ^ 2 + 1 * (u * s - v * r) ^ 2 := by
    have hz := gaussian_two_branch_composition (u : ℤ) (v : ℤ) (r : ℤ) (s : ℤ)
    have h1 : ((u * r - v * s : ℕ) : ℤ) = (u : ℤ) * (r : ℤ) - (v : ℤ) * (s : ℤ) := by
      have hcast := Nat.cast_sub (R := ℤ) hvs
      push_cast at hcast ⊢
      linarith
    have h2 : ((u * s - v * r : ℕ) : ℤ) = (u : ℤ) * (s : ℤ) - (v : ℤ) * (r : ℤ) := by
      have hcast := Nat.cast_sub (R := ℤ) hvr
      push_cast at hcast ⊢
      linarith
    zify
    rw [h1, h2]
    linarith [hz.1, hz.2.1]
  have hdec := (ytrim_norm_collision_decode hcol
    ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
    ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))).2
  simpa only [one_mul] using hdec

/-- Eisenstein (`C_3`, `D = 3`) two-branch composition `yTrim` collision decoding corollary. -/
theorem ytrim_eisenstein_two_branch_collision_decode (u v r s : ℕ)
    (hvs : 3 * v * s ≤ u * r) (hvr : v * r ≤ u * s) :
    2 * (∑ k ∈ Finset.Icc (u * r - 3 * v * s) (u * r + 3 * v * s), k) +
        3 * ((u * s + v * r) + (u * s - v * r)) =
      3 * (2 * (∑ k ∈ Finset.Icc (u * s - v * r) (u * s + v * r), k)) +
        ((u * r + 3 * v * s) + (u * r - 3 * v * s)) := by
  have hcol : (u * r - 3 * v * s) ^ 2 + 3 * (u * s + v * r) ^ 2 =
      (u * r + 3 * v * s) ^ 2 + 3 * (u * s - v * r) ^ 2 := by
    have hz := eisenstein_two_branch_composition (u : ℤ) (v : ℤ) (r : ℤ) (s : ℤ)
    have h1 : ((u * r - 3 * v * s : ℕ) : ℤ) = (u : ℤ) * (r : ℤ) - 3 * (v : ℤ) * (s : ℤ) := by
      have hcast := Nat.cast_sub (R := ℤ) hvs
      push_cast at hcast ⊢
      linarith
    have h2 : ((u * s - v * r : ℕ) : ℤ) = (u : ℤ) * (s : ℤ) - (v : ℤ) * (r : ℤ) := by
      have hcast := Nat.cast_sub (R := ℤ) hvr
      push_cast at hcast ⊢
      linarith
    zify
    rw [h1, h2]
    linarith [hz.1, hz.2.1]
  exact (ytrim_norm_collision_decode hcol
    ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
    ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))).2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
