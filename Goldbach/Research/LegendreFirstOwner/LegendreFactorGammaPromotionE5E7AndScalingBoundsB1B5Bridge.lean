import Goldbach.Research.OptionCThreeBurners.Burner1_KorialValuationSlidingE1E2E4E6AndTelescopingBridge
import Goldbach.Research.JhObstruction.JhHeadPromotion
import Goldbach.Research.FLogCurves.RulerSandwich
import Goldbach.Research.FLogCurves.StageRulers
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreFactorGammaPromotionE5E7AndScalingBoundsB1B5Bridge

open scoped BigOperators
open ExactFlickerTheorem.Research.FirstWave
  (promoted_marks promoted_prime_slots blockPure headSpill stepBank pairBank cofactorBand
   sourceBank step_antitone)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_KorialValuationSlidingE1E2E4E6AndTelescopingBridge
  (korialProd korialProd_zero korialProd_succ korialProd_pos)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
  (flexp pexp flog plog)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
  (flexp_eq_factorial)
open ExactFlickerTheorem.Research.FLogPLogGLogCurves
  (Ruler sqFlog flog_galois plog_galois sqFlog_galois flog_bracket sqFlog_bracket
   inverse_ruler_sandwich prefix_source_ceiling generated_mark cut_unique cut_mark
   factorialRuler primorialRuler pexp_step pexp_mark)
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
  (genPrimeAt genPrimorial)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (smallOmega bigOmega primeDivisorSupport eDepthExec mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
  (nextPrimeAbove)
open ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock
  (nextPrimeAbove_power_stretch_omega_lt depth_gate)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
  (minimalLockAnchor primorialProd lcmRange)

section

/-!
# Burner 2 (Legendre / Rulers & Promotion) — Carbon/Astra Stage 3: Decoupled `E5` `W → Γ·W` Promotion, `E7` K-orial & Strict-Change `#167` Rulers, `B1/B4/B5/M2` Scaling Bounds, & Universal `B2` Bilateral Paired-Roughness Discrepancy (`v3.88.0`)

Pure-discrete `ℕ / ℤ / ℚ` bridge (`0 ℝ/ℂ`, `LAW-1`–`LAW-5` clean, zero forbidden tokens) formalizing
Stage 3 (`StageD5CarbonStages234Lab_v388`, `W2`).
-/

/-! ## Section 1: `E5` Decoupled `W → Γ·W` Promotion & Same-Prime-Support Totient Scaling -/

/-- Decoupled `E5` spill monotonicity: multiplier `Γ` is completely independent of source cutoffs `(q ≤ Q, z ≤ Z, y ≤ Y)`. -/
theorem decoupled_promoted_spill_le {Γ q Q z Z y Y : ℕ}
    (hq : q ≤ Q) (hz : z ≤ Z) (hy : y ≤ Y) (W t h : ℕ) :
    headSpill (Γ * W) t h Q Z Y ≤ headSpill W (t * Γ) (h * Γ) q z y := by
  unfold headSpill stepBank pairBank cofactorBand
  rw [(promoted_marks W Γ t h).1, (promoted_marks W Γ t h).2]
  have hs : sourceBank Q ((t * Γ + h * Γ) * W - 1) ⊆ sourceBank q ((t * Γ + h * Γ) * W - 1) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc hq le_rfl)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hs)
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases he : p ≤ Z
  · rw [ite_eq_left he]; exact Nat.zero_le _
  rw [ite_eq_right he, ite_eq_right (show ¬ p ≤ z from fun a => he (a.trans hz))]
  exact Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ (step_antitone hy))

/-- Same-prime-support totient scaling: if every prime factor of `Γ` already divides `W` (`W > 0`),
    then `Nat.totient (Γ * W) = Γ * Nat.totient W` (covers `4·P_n#`, `N!`, squarorial, cuborial!). -/
theorem totient_mul_of_prime_dvd {Γ W : ℕ}
    (hsupp : ∀ p : ℕ, Nat.Prime p → p ∣ Γ → p ∣ W) :
    Nat.totient (Γ * W) = Γ * Nat.totient W := by
  induction Γ using Nat.strong_induction_on with
  | ind Γ ih =>
    rcases Nat.eq_zero_or_pos Γ with rfl | hpos
    · simp
    rcases Nat.eq_or_lt_of_le hpos with rfl | hgt1
    · simp
    set p := Γ.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
    have hpΓ : p ∣ Γ := Nat.minFac_dvd Γ
    have hpW : p ∣ W := hsupp p hp hpΓ
    obtain ⟨m, hm⟩ := hpΓ
    have hm_lt : m < Γ := by
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, mul_zero] at hm; linarith
      calc m = 1 * m := (one_mul m).symm
        _ < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt hm_pos
        _ = Γ := hm.symm
    have hsupp_m : ∀ q : ℕ, Nat.Prime q → q ∣ m → q ∣ W := fun q hq hqm =>
      hsupp q hq (hm ▸ dvd_mul_of_dvd_right hqm p)
    have hp_dvd_mW : p ∣ m * W := dvd_mul_of_dvd_right hpW m
    have htot_step : Nat.totient (p * (m * W)) = p * Nat.totient (m * W) :=
      Nat.totient_mul_of_dvd hp_dvd_mW
    rw [hm, mul_assoc, htot_step, ih m hm_lt hsupp_m, ← mul_assoc]

/-- **`E5` Decoupled `W → Γ·W` Promotion Bundle:**
    Separates multiplier `Γ ≥ 2` from source cutoffs `(q ≤ Q, z ≤ Z, y ≤ Y)` and adds exact
    same-prime-support totient invariance (`Γ = 4`, `Γ_N`, `W`, `W^2`). -/
theorem e5_decoupled_factor_gamma_promotion {W Γ t q Q z Z y Y : ℕ}
    (hW : 2 ≤ W) (hΓ : 2 ≤ Γ) (ht : 1 ≤ t)
    (hq : q ≤ Q) (hz : z ≤ Z) (hy : y ≤ Y) (h : ℕ) :
    (t * (Γ * W) = t * Γ * W ∧ (t + h) * (Γ * W) = (t * Γ + h * Γ) * W) ∧
    blockPure (Γ * W) t h = blockPure W (t * Γ) (h * Γ) ∧
    headSpill (Γ * W) t h Q Z Y ≤ headSpill W (t * Γ) (h * Γ) q z y ∧
    ((∀ p : ℕ, Nat.Prime p → p ∣ Γ → p ∣ W) → Nat.totient (Γ * W) = Γ * Nat.totient W) :=
  ⟨promoted_marks W Γ t h, promoted_prime_slots hW hΓ ht h,
   decoupled_promoted_spill_le hq hz hy W t h, fun hsupp => totient_mul_of_prime_dvd hsupp⟩

/-! ## Section 2: `E7` Fixed-Start K-orial `Ruler` & Strict-Change `#167` `minimalLockAnchor` -/

private theorem korialProd_ge_id {a : ℕ} (ha : 1 ≤ a) (k : ℕ) : k ≤ korialProd a k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k _ =>
    rw [korialProd_succ]
    rcases Nat.eq_zero_or_pos k with rfl | _
    · simp [korialProd]; exact ha
    · have h1 : 1 ≤ korialProd a k := korialProd_pos ha k
      have h2 : k + 1 ≤ a + k := by linarith
      calc k + 1 ≤ a + k := h2
        _ = 1 * (a + k) := (one_mul _).symm
        _ ≤ korialProd a k * (a + k) := Nat.mul_le_mul_right (a + k) h1

private theorem korialProd_mono {a : ℕ} (ha : 1 ≤ a) : Monotone (korialProd a) :=
  monotone_nat_of_le_succ fun k => by
    rw [korialProd_succ]
    exact Nat.le_mul_of_pos_right _ (by linarith)

/-- Inverse cut for the fixed-start K-orial sequence `L ↦ K(a, L)`. -/
def korialCut (a X : ℕ) : ℕ :=
  if X = 0 then 0
  else
    let S := (Finset.range (X + 2)).filter (fun k => korialProd a k ≤ X)
    if h : S.Nonempty then S.max' h else 0

private theorem korialCut_lower {a : ℕ} (ha : 1 ≤ a) {X : ℕ} (hX : 0 < X) (k : ℕ) :
    korialProd a k ≤ X ↔ k ≤ korialCut a X := by
  unfold korialCut
  rw [ite_eq_right hX.ne']
  set S := (Finset.range (X + 2)).filter (fun j => korialProd a j ≤ X)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), by simp [korialProd]; exact hX⟩⟩
  rw [dite_eq_left hne]
  constructor
  · intro h
    exact Finset.le_max' S k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by linarith [korialProd_ge_id ha k]), h⟩)
  · intro h
    exact (korialProd_mono ha h).trans (Finset.mem_filter.mp (Finset.max'_mem S hne)).2

/-- **`E7` Part A:** Fixed-start K-orial `Ruler` (`a ≥ 1`, skipping `0! = 1!` duplicate when `a = 1`).
    Grants K-orials the full `FLogCurves` stack (`cut_bracket`, `curve`, `CurvePincer`). -/
def korialRuler (a : ℕ) (ha : 1 ≤ a) : Ruler where
  mark := korialProd a
  cut := korialCut a
  first := if a = 1 then 1 else 0
  zero := by simp [korialCut]
  pos := korialProd_pos ha
  start := fun {X} hX => by
    by_cases ha1 : a = 1
    · rw [ite_eq_left ha1]
      exact (korialCut_lower ha hX 1).mp (by rw [ha1]; simp [korialProd]; exact hX)
    · rw [ite_eq_right ha1]
      exact Nat.zero_le _
  lower := fun hX k => korialCut_lower ha hX k
  grow := fun {k} hk => by
    rw [korialProd_succ, mul_comm 2]
    have hge2 : 2 ≤ a + k := by
      by_cases ha1 : a = 1
      · rw [ite_eq_left ha1] at hk; linarith
      · have ha2 : 2 ≤ a := Nat.lt_of_le_of_ne ha (Ne.symm ha1)
        linarith
    exact Nat.mul_le_mul_left _ hge2

/-- **`E7` Part B (Astra Doubling-Trap Witness):**
    `minimalLockAnchor 5 5 = 1800 = minimalLockAnchor 6 6`, proving that raw `(H, B)` indexing violates
    `Ruler.grow` unless indexed along a strict-change divisibility chain! -/
theorem e7_minimalLockAnchor_five_eq_six_duplicate :
    minimalLockAnchor 5 5 = 1800 ∧ minimalLockAnchor 6 6 = 1800 ∧
    minimalLockAnchor 5 5 = minimalLockAnchor 6 6 := by
  have h5 : minimalLockAnchor 5 5 = 1800 := rfl
  have h6 : minimalLockAnchor 6 6 = 1800 := rfl
  exact ⟨h5, h6, h5.trans h6.symm⟩

/-- Strict divisibility step implies exact doubling `2 * u ≤ v` (the `Ruler.grow` criterion for any
    strict-change `#167` `minimalLockAnchor` chain!). -/
theorem strict_dvd_implies_double_le {u v : ℕ} (hdvd : u ∣ v) (hlt : u < v) :
    2 * u ≤ v := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc2 : 2 ≤ c := by
    rcases c with _ | _ | c'
    · rw [mul_zero] at hlt; exact False.elim (Nat.not_lt_zero _ hlt)
    · simp at hlt
    · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c'))
  rw [mul_comm 2 u]
  exact Nat.mul_le_mul_left u hc2

/-- **`E7` Part B (Generic Strict-Change Divisibility Chain `Ruler`):**
    Any strict divisibility chain `g 0 = 1`, `g k ∣ g (k + 1)`, `g k < g (k + 1)` automatically forms a `Ruler`. -/
def strictDivisibilityCut (g : ℕ → ℕ) (X : ℕ) : ℕ :=
  if X = 0 then 0
  else
    let S := (Finset.range (X + 2)).filter (fun k => g k ≤ X)
    if h : S.Nonempty then S.max' h else 0

private theorem strict_chain_pos {g : ℕ → ℕ} (h0 : g 0 = 1) (hstrict : ∀ k, g k < g (k + 1)) (k : ℕ) :
    0 < g k := by
  induction k with
  | zero => rw [h0]; exact Nat.zero_lt_one
  | succ k ih => exact ih.trans (hstrict k)

private theorem strict_chain_ge_id {g : ℕ → ℕ} (hstrict : ∀ k, g k < g (k + 1)) (k : ℕ) :
    k ≤ g k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstrict k))

def strictDivisibilityRuler (g : ℕ → ℕ) (h0 : g 0 = 1)
    (hdvd : ∀ k, g k ∣ g (k + 1)) (hstrict : ∀ k, g k < g (k + 1)) : Ruler where
  mark := g
  cut := strictDivisibilityCut g
  first := 0
  zero := by simp [strictDivisibilityCut]
  pos := strict_chain_pos h0 hstrict
  start := fun _ => Nat.zero_le _
  lower := fun {X} hX k => by
    unfold strictDivisibilityCut
    rw [ite_eq_right hX.ne']
    set S := (Finset.range (X + 2)).filter (fun j => g j ≤ X)
    have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), h0 ▸ hX⟩⟩
    rw [dite_eq_left hne]
    have hmono : Monotone g := monotone_nat_of_le_succ fun j => (hstrict j).le
    constructor
    · intro h
      exact Finset.le_max' S k (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by linarith [strict_chain_ge_id hstrict k]), h⟩)
    · intro h
      exact (hmono h).trans (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  grow := fun {k} _ => strict_dvd_implies_double_le (hdvd k) (hstrict k)

/-! ## Section 3: `B1` Period Budget, `B4` Square Horizon, `B5` Zero-Based `ω` Cap & Discrete `M2` -/

/-- **`B1` Exact Factorial Period Budget:**
    For `N ≥ 1`, `N / 2 ≤ plog (N!) ≤ N - 1`, and for any `m ≤ plog (N!)`,
    `P_{m + k}# ≤ N! ↔ k ≤ plog (N!) - m`. -/
theorem b1_factorial_period_budget {N : ℕ} (hN : 1 ≤ N) :
    N / 2 ≤ plog N.factorial ∧ plog N.factorial + 1 ≤ N ∧
    ∀ m k : ℕ, m ≤ plog N.factorial →
      (pexp (m + k) ≤ N.factorial ↔ k ≤ plog N.factorial - m) := by
  have hpos : 0 < N.factorial := Nat.factorial_pos N
  have hf : flog N.factorial = N := by
    have h1 := cut_mark factorialRuler hN
    simpa [factorialRuler, flexp_eq_factorial] using h1
  have hs := inverse_ruler_sandwich hpos
  rw [hf] at hs
  refine ⟨hs.1, hs.2, fun m k hm => ?_⟩
  rw [plog_galois hpos (m + k), Nat.le_sub_iff_add_le' hm]

/-- **`B4` Square-Horizon Factorial Anchor:**
    Setting `N = max 3 (1 + sqFlog X)` yields `3 ≤ N` and `X < (N!)^2` for all `X ≥ 1`. -/
theorem b4_square_horizon_anchor {X : ℕ} (hX : 1 ≤ X) :
    let N := max 3 (1 + sqFlog X)
    3 ≤ N ∧ X < (N.factorial) ^ 2 := by
  dsimp only
  refine ⟨le_max_left 3 _, ?_⟩
  have hbr := (sqFlog_bracket hX).2
  rw [flexp_eq_factorial] at hbr
  have hle : sqFlog X + 1 ≤ max 3 (1 + sqFlog X) := by
    rw [add_comm]; exact le_max_right 3 _
  have hfac : (sqFlog X + 1).factorial ≤ (max 3 (1 + sqFlog X)).factorial := Nat.factorial_le hle
  exact lt_of_lt_of_le hbr (Nat.pow_le_pow_left hfac 2)

/-- **`B5` Exact Zero-Based `ω(x)` Cap (`genPrimorial n` has `n + 1` primes):**
    For `x ≥ 1`, `x.Coprime (genPrimorial n)`, `isZRough (genPrimeAt n) x`, and `x < (nextPrimeAbove (genPrimeAt n))^k`,
    proves `smallOmega x ≤ min (k - 1) (plog (genPrimorial n * x) - (n + 1))`. -/
theorem b5_prefix_rough_omega_min_cap {n k x : ℕ} (hx : 1 ≤ x)
    (hcop : x.Coprime (genPrimorial n))
    (hrough : ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar.isZRough (genPrimeAt n) x)
    (hlt : x < (nextPrimeAbove (genPrimeAt n)) ^ k) :
    smallOmega x ≤ min (k - 1) (plog (genPrimorial n * x) - (n + 1)) := by
  rw [le_min_iff]
  refine ⟨?_, prefix_source_ceiling hx le_rfl hcop⟩
  have hbig : bigOmega x < k := nextPrimeAbove_power_stretch_omega_lt hx hrough hlt
  have hsm : smallOmega x ≤ bigOmega x := by
    unfold smallOmega bigOmega
    calc (primeDivisorSupport x).card
        = ∑ _p ∈ primeDivisorSupport x, 1 := by simp
      _ ≤ ∑ p ∈ primeDivisorSupport x, eDepthExec x p := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hx).mp hp
          have h1 : p ^ 1 ∣ x := by simpa using hdvd
          exact (depth_gate hpr hx).mpr h1
  exact Nat.le_sub_one_of_lt (lt_of_le_of_lt hsm hbig)

/-- **`M2` Discrete Factorial-Log Subadditivity:**
    For all `d ≥ 1, u ≥ 1`, `flog (d * u) ≤ flog d + flog u + 1`. -/
theorem m2_discrete_flog_mul_le {d u : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u) :
    flog (d * u) ≤ flog d + flog u + 1 := by
  set a := flog d
  set b := flog u
  have hd_lt : d < (a + 1).factorial := by
    have := (flog_bracket hd).2; rwa [flexp_eq_factorial] at this
  have hu_lt : u < (b + 1).factorial := by
    have := (flog_bracket hu).2; rwa [flexp_eq_factorial] at this
  have hchoose : 1 ≤ (a + b + 2).choose (b + 1) := Nat.choose_pos (by linarith)
  have hfac_mul : (a + 1).factorial * (b + 1).factorial ≤ (a + b + 2).factorial := by
    have hch := Nat.add_choose_mul_factorial_mul_factorial (a + 1) (b + 1)
    have hsum : (a + 1) + (b + 1) = a + b + 2 := by ring
    rw [hsum] at hch
    calc (a + 1).factorial * (b + 1).factorial
        = 1 * ((a + 1).factorial * (b + 1).factorial) := (one_mul _).symm
      _ ≤ (a + b + 2).choose (b + 1) * ((a + 1).factorial * (b + 1).factorial) :=
          Nat.mul_le_mul_right _ hchoose
      _ = (a + b + 2).choose (b + 1) * (a + 1).factorial * (b + 1).factorial := by ring
      _ = (a + b + 2).factorial := hch
  have hprod_lt : d * u < (a + b + 2).factorial :=
    lt_of_lt_of_le (Nat.mul_lt_mul'' hd_lt hu_lt) hfac_mul
  have hnot : ¬ (a + b + 2 ≤ flog (d * u)) := by
    intro hge
    have hle := (flog_galois (Nat.mul_pos hd hu) (a + b + 2)).mpr hge
    rw [flexp_eq_factorial] at hle
    exact Nat.not_lt_of_ge hle hprod_lt
  exact Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hnot)

/-- **`M2` Non-Additivity Guard for `plog` (`d = 6, u = 7`):**
    `plog 42 = 3` while `plog 6 + plog 7 = 2 + 2 = 4` (`plog (6 * 7) ≠ plog 6 + plog 7`). -/
theorem m2_plog_nonadditive_witness :
    plog 42 = 3 ∧ plog 6 = 2 ∧ plog 7 = 2 ∧ plog (6 * 7) ≠ plog 6 + plog 7 := by
  -- Use `genPrimorial` spec directly: `pexp (n + 1) = genPrimorial n`, `pexp 1 = 2, pexp 2 = 6, pexp 3 = 30, pexp 4 = 210`
  have hnp0 : ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 0 = 2 := by
    have hle : ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 0 ≤ 2 := le_rfl
    have hge : 2 ≤ ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 0 :=
      (ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt_prime 0).two_le
    linarith
  have hnp1 : ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 1 = 3 := by
    have hgt : 2 < ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 1 := by
      rw [← hnp0]; exact ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt_strictMono (by norm_num)
    have hle : ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 1 ≤ 3 :=
      ExactFlickerTheorem.Research.FLogPLogGLogCurves.next_native_le (k := 0) Nat.prime_three (by rw [hnp0]; norm_num)
    linarith
  have hnp2 : ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 2 = 5 := by
    have hgt : 3 < ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 2 := by
      rw [← hnp1]; exact ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt_strictMono (by norm_num)
    have hne4 : ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 2 ≠ 4 := fun h => by
      have hp := ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt_prime 2
      rw [h] at hp; exact (by norm_num : ¬ Nat.Prime 4) hp
    have hle : ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 2 ≤ 5 :=
      ExactFlickerTheorem.Research.FLogPLogGLogCurves.next_native_le (k := 1) Nat.prime_five (by rw [hnp1]; norm_num)
    have hge5 : 5 ≤ ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 2 := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h4 | h5
      · exact False.elim (hne4 h4.symm)
      · exact h5
    linarith
  have hnp3 : ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 3 = 7 := by
    have hgt : 5 < ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 3 := by
      rw [← hnp2]; exact ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt_strictMono (by norm_num)
    have hne6 : ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 3 ≠ 6 := fun h => by
      have hp := ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt_prime 3
      rw [h] at hp; exact (by norm_num : ¬ Nat.Prime 6) hp
    have hle : ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 3 ≤ 7 :=
      ExactFlickerTheorem.Research.FLogPLogGLogCurves.next_native_le (k := 2) Nat.prime_seven (by rw [hnp2]; norm_num)
    have hge7 : 7 ≤ ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.nativePrimeAt 3 := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h6 | h7
      · exact False.elim (hne6 h6.symm)
      · exact h7
    linarith
  have hp0 : pexp 0 = 1 := by rw [← pexp_mark 0]; rfl
  have hp1 : pexp 1 = 2 := by rw [pexp_step 0, hp0, hnp0]
  have hp2 : pexp 2 = 6 := by rw [pexp_step 1, hp1, hnp1]
  have hp3 : pexp 3 = 30 := by rw [pexp_step 2, hp2, hnp2]
  have hp4 : pexp 4 = 210 := by rw [pexp_step 3, hp3, hnp3]
  have hplog_eq : ∀ {X k : ℕ}, 0 < X → pexp k ≤ X → X < pexp (k + 1) → plog X = k := by
    intro X k hX hlo hhi
    apply le_antisymm
    · exact Nat.le_of_not_gt fun hgt =>
        Nat.not_le_of_gt hhi ((plog_galois hX (k + 1)).mpr hgt)
    · exact (plog_galois hX k).mp hlo
  have h42 : plog 42 = 3 := hplog_eq (by norm_num) (by rw [hp3]; norm_num) (by rw [hp4]; norm_num)
  have h6 : plog 6 = 2 := hplog_eq (by norm_num) (by rw [hp2]) (by rw [hp3]; norm_num)
  have h7 : plog 7 = 2 := hplog_eq (by norm_num) (by rw [hp2]; norm_num) (by rw [hp3]; norm_num)
  exact ⟨h42, h6, h7, by norm_num [h42, h6, h7]⟩

/-! ## Section 4: `B2` Universal Bilateral Paired-Roughness Discrepancy Theorem (Pure `ℚ`, Goldbach + Twin!) -/

/-- Number of forbidden residues modulo `q` for the bilateral pair `(x, E - x)`:
    `1` when `(q : ℤ) ∣ E`, `2` when `¬ ((q : ℤ) ∣ E)` (`E > 0` Goldbach; `E = -2` Twin `6`-seams!). -/
def bilateralNu (E : ℤ) (q : ℕ) : ℕ :=
  if (q : ℤ) ∣ E then 1 else 2

/-- Forbidden `t`-residue set inside `Finset.range q` for a fixed slot `x0` and stride `W` (`gcd(W, q) = 1`):
    `{r ∈ [0, q) | q ∣ (x0 + r*W) ∨ q ∣ (E - (x0 + r*W))}`. -/
def forbiddenWaveResidues (E : ℤ) (x0 W q : ℕ) : Finset ℕ :=
  (Finset.range q).filter fun r =>
    ((q : ℤ) ∣ ((x0 + r * W : ℕ) : ℤ)) ∨ ((q : ℤ) ∣ (E - ((x0 + r * W : ℕ) : ℤ)))

private theorem card_single_congr_range_eq_one {q W : ℕ} (hq : Nat.Prime q) (hWq : Nat.Coprime W q)
    (c : ℤ) :
    ((Finset.range q).filter fun (r : ℕ) => (q : ℤ) ∣ (c + (r : ℤ) * (W : ℤ))).card = 1 := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq.pos
  have hbez : (1 : ℤ) = (W : ℤ) * Nat.gcdA W q + (q : ℤ) * Nat.gcdB W q := by
    have h := Nat.gcd_eq_gcd_ab W q
    rw [hWq.gcd_eq_one] at h
    exact_mod_cast h
  set a : ℤ := Nat.gcdA W q
  set b : ℤ := Nat.gcdB W q
  set r0Z : ℤ := (-c * a) % (q : ℤ)
  have hr0_nn : 0 ≤ r0Z := Int.emod_nonneg (-c * a) hq_pos.ne'
  have hr0_ltZ : r0Z < (q : ℤ) := Int.emod_lt_of_pos (-c * a) hq_pos
  set r0 : ℕ := r0Z.toNat
  have hr0_cast : (r0 : ℤ) = r0Z := Int.toNat_of_nonneg hr0_nn
  have hr0_lt : r0 < q := by exact_mod_cast (hr0_cast.symm ▸ hr0_ltZ)
  have hr0_dvd : (q : ℤ) ∣ (c + (r0 : ℤ) * (W : ℤ)) := by
    refine ⟨c * b - (-c * a / (q : ℤ)) * (W : ℤ), ?_⟩
    have hdm : (q : ℤ) * (-c * a / (q : ℤ)) + r0Z = -c * a := Int.mul_ediv_add_emod (-c * a) (q : ℤ)
    rw [hr0_cast]
    linear_combination c * hbez + (W : ℤ) * hdm
  have hmem : ∀ r ∈ Finset.range q,
      ((q : ℤ) ∣ (c + (r : ℤ) * (W : ℤ))) ↔ r = r0 := fun r hr => by
    have hr_lt : r < q := Finset.mem_range.mp hr
    constructor
    · intro hd
      have hdiff_W : (q : ℤ) ∣ ((r : ℤ) - (r0 : ℤ)) * (W : ℤ) := by
        have hsub := dvd_sub hd hr0_dvd
        have heq : (c + (r : ℤ) * (W : ℤ)) - (c + (r0 : ℤ) * (W : ℤ)) =
            ((r : ℤ) - (r0 : ℤ)) * (W : ℤ) := by ring
        rwa [heq] at hsub
      obtain ⟨k, hk⟩ := hdiff_W
      have hdiff_q : (q : ℤ) ∣ ((r : ℤ) - (r0 : ℤ)) := by
        refine ⟨k * a + ((r : ℤ) - (r0 : ℤ)) * b, ?_⟩
        linear_combination ((r : ℤ) - (r0 : ℤ)) * hbez + a * hk
      obtain ⟨m, hm⟩ := hdiff_q
      have hm_lt : m < 1 := by
        by_contra hge
        have h1 : 1 ≤ m := by linarith
        have : (q : ℤ) ≤ (r : ℤ) - (r0 : ℤ) := by nlinarith
        have hr_ltZ : (r : ℤ) < (q : ℤ) := Nat.cast_lt.mpr hr_lt
        have hr0_nnZ : (0 : ℤ) ≤ (r0 : ℤ) := Nat.cast_nonneg r0
        linarith
      have hm_gt : -1 < m := by
        by_contra hle
        have h1 : m ≤ -1 := by linarith
        have : (r : ℤ) - (r0 : ℤ) ≤ -(q : ℤ) := by nlinarith
        have hr_nnZ : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
        have hr0_ltZ' : (r0 : ℤ) < (q : ℤ) := Nat.cast_lt.mpr hr0_lt
        linarith
      have hm0 : m = 0 := by linarith
      rw [hm0, mul_zero] at hm
      exact_mod_cast sub_eq_zero.mp hm
    · rintro rfl; exact hr0_dvd
  have hfilt : (Finset.range q).filter (fun (r : ℕ) => (q : ℤ) ∣ (c + (r : ℤ) * (W : ℤ))) = {r0} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hr, hd⟩ => (hmem r hr).mp hd, fun h => h ▸ ⟨Finset.mem_range.mpr hr0_lt, hr0_dvd⟩⟩
  rw [hfilt, Finset.card_singleton]

private theorem card_forbiddenWaveResidues_eq_nu {E : ℤ} {x0 W q : ℕ}
    (hq : Nat.Prime q) (hWq : Nat.Coprime W q) :
    (forbiddenWaveResidues E x0 W q).card = bilateralNu E q := by
  set A : Finset ℕ := (Finset.range q).filter fun (r : ℕ) => (q : ℤ) ∣ ((x0 : ℤ) + (r : ℤ) * (W : ℤ))
  set B : Finset ℕ := (Finset.range q).filter fun (r : ℕ) => (q : ℤ) ∣ ((E - (x0 : ℤ)) + (r : ℤ) * (-W : ℤ))
  have hF_eq : forbiddenWaveResidues E x0 W q = A ∪ B := by
    ext r
    simp only [forbiddenWaveResidues, A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hr, h | h⟩
      · exact Or.inl ⟨hr, by push_cast at h; exact h⟩
      · exact Or.inr ⟨hr, by
          have : E - ((x0 + r * W : ℕ) : ℤ) = (E - (x0 : ℤ)) + (r : ℤ) * (-W : ℤ) := by push_cast; ring
          rwa [← this]⟩
    · rintro (⟨hr, h⟩ | ⟨hr, h⟩)
      · exact ⟨hr, Or.inl (by push_cast; exact h)⟩
      · exact ⟨hr, Or.inr (by
          have : E - ((x0 + r * W : ℕ) : ℤ) = (E - (x0 : ℤ)) + (r : ℤ) * (-W : ℤ) := by push_cast; ring
          rwa [this])⟩
  have hA_card : A.card = 1 := card_single_congr_range_eq_one hq hWq (x0 : ℤ)
  have hB_card : B.card = 1 := by
    have hB' : B = (Finset.range q).filter fun (r : ℕ) => (q : ℤ) ∣ (((x0 : ℤ) - E) + (r : ℤ) * (W : ℤ)) := by
      ext r; simp only [B, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hneg : (E - (x0 : ℤ)) + (r : ℤ) * (-W : ℤ) = -(((x0 : ℤ) - E) + (r : ℤ) * (W : ℤ)) := by ring
      rw [hneg, dvd_neg]
    rw [hB']
    exact card_single_congr_range_eq_one hq hWq ((x0 : ℤ) - E)
  rw [hF_eq]
  unfold bilateralNu
  by_cases hqE : (q : ℤ) ∣ E
  · rw [ite_eq_left hqE]
    have hAB : A = B := by
      ext r; simp only [A, B, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hdiff : (E - (x0 : ℤ)) + (r : ℤ) * (-W : ℤ) = E - ((x0 : ℤ) + (r : ℤ) * (W : ℤ)) := by ring
      rw [hdiff]
      exact ⟨fun h => dvd_sub hqE h, fun h => by
        have : (x0 : ℤ) + (r : ℤ) * (W : ℤ) = E - (E - ((x0 : ℤ) + (r : ℤ) * (W : ℤ))) := by ring
        rw [this]; exact dvd_sub hqE h⟩
    rw [hAB, Finset.union_self, hB_card]
  · rw [ite_eq_right hqE]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro r hrA hrB
      have h1 := (Finset.mem_filter.mp hrA).2
      have h2 := (Finset.mem_filter.mp hrB).2
      have hsum : ((x0 : ℤ) + (r : ℤ) * (W : ℤ)) + ((E - (x0 : ℤ)) + (r : ℤ) * (-W : ℤ)) = E := by ring
      exact hqE (hsum ▸ dvd_add h1 h2)
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]

private theorem card_congr_range_abs_sub_le_one {Γ M a : ℕ} (hM : 0 < M) :
    |(((Finset.range Γ).filter fun t => t % M = a % M).card : ℚ) - (Γ : ℚ) / (M : ℚ)| ≤ 1 := by
  set c := ((Finset.range Γ).filter fun t => t % M = a % M).card
  set r := a % M
  have hr : r < M := Nat.mod_lt a hM
  have hlo : Γ / M ≤ c := by
    let f : ℕ → ℕ := fun k => k * M + r
    have hsub : (Finset.range (Γ / M)).image f ⊆ (Finset.range Γ).filter fun t => t % M = r := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk_lt : k < Γ / M := Finset.mem_range.mp hk
      have hkM : k * M + M ≤ Γ := by
        have h1 : (k + 1) * M ≤ (Γ / M) * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hk_lt)
        have h2 : (Γ / M) * M ≤ Γ := Nat.div_mul_le_self Γ M
        linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [f]; linarith), ?_⟩
      dsimp only [f]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    have hinj : Set.InjOn f (Finset.range (Γ / M)) := fun k1 _ k2 _ heq => by
      dsimp only [f] at heq
      exact Nat.eq_of_mul_eq_mul_right hM (Nat.add_right_cancel heq)
    calc Γ / M = (Finset.range (Γ / M)).card := (Finset.card_range _).symm
      _ = ((Finset.range (Γ / M)).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ c := Finset.card_le_card hsub
  have hhi : c ≤ Γ / M + 1 := by
    let g : ℕ → ℕ := fun t => t / M
    have himg : ((Finset.range Γ).filter fun t => t % M = r).image g ⊆ Finset.range (Γ / M + 1) := by
      intro k hk
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
      have ht_lt : t < Γ := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht_lt.le))
    have hinj : Set.InjOn g ((Finset.range Γ).filter fun t => t % M = r) := fun t1 ht1 t2 ht2 heq => by
      have hm1 := (Finset.mem_filter.mp ht1).2
      have hm2 := (Finset.mem_filter.mp ht2).2
      have hd1 := Nat.div_add_mod t1 M
      have hd2 := Nat.div_add_mod t2 M
      dsimp only [g] at heq
      rw [heq, hm1, ← hm2] at hd1
      linarith
    calc c = (((Finset.range Γ).filter fun t => t % M = r).image g).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Γ / M + 1)).card := Finset.card_le_card himg
      _ = Γ / M + 1 := Finset.card_range _
  have hM_q : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hdiv_lo : ((Γ / M : ℕ) : ℚ) ≤ (Γ : ℚ) / (M : ℚ) := by
    rw [le_div_iff₀ hM_q]; exact_mod_cast Nat.div_mul_le_self Γ M
  have hdiv_hi : (Γ : ℚ) / (M : ℚ) ≤ ((Γ / M : ℕ) : ℚ) + 1 := by
    rw [div_le_iff₀ hM_q]
    have hlt : Γ < (Γ / M) * M + M := by
      have := Nat.div_add_mod Γ M
      rw [mul_comm] at this
      linarith [Nat.mod_lt Γ hM]
    have hle : Γ ≤ (Γ / M + 1) * M := by linarith
    have hq : (Γ : ℚ) ≤ (((Γ / M : ℕ) + 1) * M : ℕ) := by exact_mod_cast hle
    push_cast at hq; linarith
  have hc_lo : ((Γ / M : ℕ) : ℚ) ≤ (c : ℚ) := by exact_mod_cast hlo
  have hc_hi : (c : ℚ) ≤ ((Γ / M : ℕ) : ℚ) + 1 := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

private theorem exists_crt_residue_for_prime_set (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (α : ℕ → ℕ) :
    ∃ a : ℕ, ∀ t : ℕ, (∀ q ∈ S, t % q = α q % q) ↔ t % (∏ q ∈ S, q) = a % (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun t => ?_⟩
    simp [Nat.mod_one]
  | @insert p s hp ih =>
    have hp_pr : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨a_s, ha_s⟩ := ih hs_pr
    set M_s := ∏ q ∈ s, q
    have hcop : Nat.Coprime p M_s := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hp (heq ▸ hq)
      exact (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr hne
    let crt := Nat.chineseRemainder hcop (α p) a_s
    refine ⟨crt.val, fun t => ?_⟩
    rw [Finset.prod_insert hp]
    have hcrt_p : crt.val % p = α p % p := crt.property.1
    have hcrt_s : crt.val % M_s = a_s % M_s := crt.property.2
    constructor
    · intro hall
      have h1 : t ≡ crt.val [MOD p] := by
        change t % p = crt.val % p; rw [hcrt_p]; exact hall p (Finset.mem_insert_self p s)
      have h2 : t ≡ crt.val [MOD M_s] := by
        change t % M_s = crt.val % M_s
        rw [hcrt_s]
        exact (ha_s t).mp fun q hq => hall q (Finset.mem_insert_of_mem hq)
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    · intro hmod q hq
      have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmod
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact hboth.1.trans hcrt_p
      · exact (ha_s t).mpr (hboth.2.trans hcrt_s) q hqs

/-- Single-slot bilateral survival count discrepancy across `Γ` consecutive `W`-waves (`E : ℤ` unifies
    Goldbach `E > 0` and Twin Primes `E = -2`!). -/
theorem single_slot_bilateral_roughness_discrepancy {E : ℤ} {x0 W Γ : ℕ}
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q ∧ ¬ q ∣ W) :
    let surv := (Finset.range Γ).filter fun t =>
      ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∧ ¬ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))
    |(surv.card : ℚ) - (Γ : ℚ) * ∏ q ∈ Q, (1 - (bilateralNu E q : ℚ) / (q : ℚ))| ≤
      (∏ q ∈ Q, (1 + (bilateralNu E q : ℚ))) - 1 := by
  dsimp only
  set F : ℕ → Finset ℕ := fun q => forbiddenWaveResidues E x0 W q
  have hF_card : ∀ q ∈ Q, (F q).card = bilateralNu E q := fun q hq =>
    card_forbiddenWaveResidues_eq_nu (hQ q hq).1 ((hQ q hq).1.coprime_iff_not_dvd.mpr (hQ q hq).2).symm
  have hind : ∀ t : ℕ,
      (if ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∧ ¬ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))
       then (1 : ℚ) else 0) =
      ∏ q ∈ Q, (1 - ∑ r ∈ F q, if t % q = r then (1 : ℚ) else 0) := fun t => by
    have hfac : ∀ q ∈ Q,
        (1 - ∑ r ∈ F q, if t % q = r then (1 : ℚ) else 0) =
        if ¬ ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∧ ¬ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))
        then 1 else 0 := fun q hq => by
      have hq_pr := (hQ q hq).1
      have hmem_iff : t % q ∈ F q ↔
          ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∨ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ))) := by
        simp only [F, forbiddenWaveResidues, Finset.mem_filter, Finset.mem_range,
          Nat.mod_lt t hq_pr.pos, true_and]
        have hnat : x0 + t * W = (x0 + (t % q) * W) + (t / q) * W * q := by
          have hd := Nat.div_add_mod t q
          nlinarith
        have hmod_eq : ((x0 + t * W : ℕ) : ℤ) - ((x0 + (t % q) * W : ℕ) : ℤ) =
            ((t / q : ℕ) : ℤ) * (W : ℤ) * (q : ℤ) := by
          have hZ : ((x0 + t * W : ℕ) : ℤ) =
              ((x0 + (t % q) * W : ℕ) : ℤ) + ((t / q : ℕ) : ℤ) * (W : ℤ) * (q : ℤ) := by
            exact_mod_cast hnat
          linarith
        have hstep1 : ((q : ℤ) ∣ ((x0 + (t % q) * W : ℕ) : ℤ)) ↔ ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) := by
          have hdq : (q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ) - ((x0 + (t % q) * W : ℕ) : ℤ) :=
            ⟨((t / q : ℕ) : ℤ) * (W : ℤ), by rw [hmod_eq]; ring⟩
          exact (dvd_iff_dvd_of_dvd_sub hdq).symm
        have hstep2 : ((q : ℤ) ∣ (E - ((x0 + (t % q) * W : ℕ) : ℤ))) ↔
            ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ))) := by
          have hsub : (E - ((x0 + (t % q) * W : ℕ) : ℤ)) - (E - ((x0 + t * W : ℕ) : ℤ)) =
              ((x0 + t * W : ℕ) : ℤ) - ((x0 + (t % q) * W : ℕ) : ℤ) := by ring
          have hdq : (q : ℤ) ∣ (E - ((x0 + (t % q) * W : ℕ) : ℤ)) - (E - ((x0 + t * W : ℕ) : ℤ)) :=
            ⟨((t / q : ℕ) : ℤ) * (W : ℤ), by rw [hsub, hmod_eq]; ring⟩
          exact dvd_iff_dvd_of_dvd_sub hdq
        exact or_congr hstep1 hstep2
      have hsum_eq : (∑ r ∈ F q, if t % q = r then (1 : ℚ) else 0) = if t % q ∈ F q then 1 else 0 := by
        simp
      rw [hsum_eq]
      by_cases hm : t % q ∈ F q
      · rw [ite_eq_left hm, sub_self, ite_eq_right]
        intro ⟨h1, h2⟩
        exact (hmem_iff.mp hm).elim h1 h2
      · rw [ite_eq_right hm, sub_zero, ite_eq_left]
        exact not_or.mp (mt hmem_iff.mpr hm)
    rw [Finset.prod_congr rfl hfac]
    by_cases hall : ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∧ ¬ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))
    · rw [ite_eq_left hall]
      exact (Finset.prod_eq_one fun q hq => ite_eq_left (hall q hq)).symm
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨q, hq, hbad⟩ := hall
      symm
      exact Finset.prod_eq_zero hq (ite_eq_right fun ⟨h1, h2⟩ => h2 (hbad h1))
  have hcard_eq :
      (((Finset.range Γ).filter fun t =>
          ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∧ ¬ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))).card : ℚ) =
      ∑ S ∈ Q.powerset, (-1 : ℚ) ^ S.card *
        ∑ t ∈ Finset.range Γ, ∏ q ∈ S, ∑ r ∈ F q, if t % q = r then (1 : ℚ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    have h1 : (∑ t ∈ Finset.range Γ,
        ((if ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∧ ¬ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))
          then 1 else 0 : ℕ) : ℚ)) =
      ∑ t ∈ Finset.range Γ, ∏ q ∈ Q, (1 + (-∑ r ∈ F q, if t % q = r then (1 : ℚ) else 0)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hcast : ((if ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∧ ¬ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))
          then 1 else 0 : ℕ) : ℚ) =
        if ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 + t * W : ℕ) : ℤ)) ∧ ¬ ((q : ℤ) ∣ (E - ((x0 + t * W : ℕ) : ℤ)))
        then 1 else 0 := by split_ifs <;> simp
      rw [hcast, hind t]
      refine Finset.prod_congr rfl fun _ _ => by ring
    rw [h1]
    simp_rw [Finset.prod_one_add, Finset.prod_neg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
  have hmain_eq :
      (Γ : ℚ) * ∏ q ∈ Q, (1 - (bilateralNu E q : ℚ) / (q : ℚ)) =
      ∑ S ∈ Q.powerset, (-1 : ℚ) ^ S.card *
        ((Γ : ℚ) * ∏ q ∈ S, ((F q).card : ℚ) / (q : ℚ)) := by
    have h1 : ∏ q ∈ Q, (1 - (bilateralNu E q : ℚ) / (q : ℚ)) =
        ∏ q ∈ Q, (1 + (-(((F q).card : ℚ) / (q : ℚ)))) :=
      Finset.prod_congr rfl fun q hq => by rw [hF_card q hq]; ring
    rw [h1, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_neg]; ring
  have hS_err : ∀ S ∈ Q.powerset,
      |(∑ t ∈ Finset.range Γ, ∏ q ∈ S, ∑ r ∈ F q, if t % q = r then (1 : ℚ) else 0) -
        (Γ : ℚ) * ∏ q ∈ S, ((F q).card : ℚ) / (q : ℚ)| ≤
      if S = ∅ then 0 else ∏ q ∈ S, ((F q).card : ℚ) := fun S hS => by
    by_cases hSe : S = ∅
    · subst hSe; simp
    · rw [ite_eq_right hSe]
      have hS_sub : S ⊆ Q := Finset.mem_powerset.mp hS
      have hS_pr : ∀ q ∈ S, Nat.Prime q := fun q hq => (hQ q (hS_sub hq)).1
      have hprod_sum : ∀ t : ℕ,
          (∏ q ∈ S, ∑ r ∈ F q, if t % q = r then (1 : ℚ) else 0) =
          ∑ α ∈ S.pi F, ∏ q ∈ S.attach, if t % q.1 = α q.1 q.2 then (1 : ℚ) else 0 := fun t => by
        rw [Finset.prod_sum]
      have hLHS_eq : (∑ t ∈ Finset.range Γ, ∏ q ∈ S, ∑ r ∈ F q, if t % q = r then (1 : ℚ) else 0) =
          ∑ α ∈ S.pi F, ∑ t ∈ Finset.range Γ, ∏ q ∈ S.attach, if t % q.1 = α q.1 q.2 then (1 : ℚ) else 0 := by
        simp_rw [hprod_sum]; rw [Finset.sum_comm]
      have hM_pos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS_pr q hq).pos
      have hRHS_eq : (Γ : ℚ) * ∏ q ∈ S, ((F q).card : ℚ) / (q : ℚ) =
          ∑ _α ∈ S.pi F, (Γ : ℚ) / ((∏ q ∈ S, q : ℕ) : ℚ) := by
        rw [Finset.sum_const, Finset.card_pi, nsmul_eq_mul, Finset.prod_div_distrib, Nat.cast_prod,
          Nat.cast_prod]
        ring
      rw [hLHS_eq, hRHS_eq, ← Finset.sum_sub_distrib]
      calc |∑ α ∈ S.pi F, ((∑ t ∈ Finset.range Γ, ∏ q ∈ S.attach, if t % q.1 = α q.1 q.2 then (1 : ℚ) else 0) -
            (Γ : ℚ) / ((∏ q ∈ S, q : ℕ) : ℚ))|
          ≤ ∑ α ∈ S.pi F, |(∑ t ∈ Finset.range Γ, ∏ q ∈ S.attach, if t % q.1 = α q.1 q.2 then (1 : ℚ) else 0) -
            (Γ : ℚ) / ((∏ q ∈ S, q : ℕ) : ℚ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _α ∈ S.pi F, (1 : ℚ) := by
            refine Finset.sum_le_sum fun α hα => ?_
            let αExt : ℕ → ℕ := fun q => if hq : q ∈ S then α q hq else 0
            obtain ⟨a, ha⟩ := exists_crt_residue_for_prime_set S hS_pr αExt
            have hsum_eq : (∑ t ∈ Finset.range Γ, ∏ q ∈ S.attach, if t % q.1 = α q.1 q.2 then (1 : ℚ) else 0) =
                (((Finset.range Γ).filter fun t => t % (∏ q ∈ S, q) = a % (∏ q ∈ S, q)).card : ℚ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              have hiff : (∀ q : {x // x ∈ S}, t % q.1 = α q.1 q.2) ↔
                  t % (∏ q ∈ S, q) = a % (∏ q ∈ S, q) := by
                rw [← ha t]
                constructor
                · intro h q hq
                  have hlt : α q hq < q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_pi.mp hα q hq)).1
                  dsimp only [αExt]; rw [dite_eq_left hq, Nat.mod_eq_of_lt hlt]
                  exact h ⟨q, hq⟩
                · intro h ⟨q, hq⟩
                  have hlt : α q hq < q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_pi.mp hα q hq)).1
                  have h1 := h q hq
                  dsimp only [αExt] at h1; rwa [dite_eq_left hq, Nat.mod_eq_of_lt hlt] at h1
              by_cases hc : t % (∏ q ∈ S, q) = a % (∏ q ∈ S, q)
              · rw [ite_eq_left hc, Nat.cast_one]
                exact Finset.prod_eq_one fun q _ => ite_eq_left (hiff.mpr hc q)
              · rw [ite_eq_right hc, Nat.cast_zero]
                have hnot := mt hiff.mp hc
                push Not at hnot
                obtain ⟨q, hq_ne⟩ := hnot
                exact Finset.prod_eq_zero (Finset.mem_attach S q) (ite_eq_right hq_ne)
            rw [hsum_eq]
            exact card_congr_range_abs_sub_le_one hM_pos
        _ = ∏ q ∈ S, ((F q).card : ℚ) := by
            rw [Finset.sum_const, Finset.card_pi, nsmul_eq_mul, mul_one, Nat.cast_prod]
  have hRHS_expand : (∏ q ∈ Q, (1 + (bilateralNu E q : ℚ))) - 1 =
      ∑ S ∈ Q.powerset, if S = ∅ then (0 : ℚ) else ∏ q ∈ S, ((F q).card : ℚ) := by
    have h1 : ∏ q ∈ Q, (1 + (bilateralNu E q : ℚ)) = ∑ S ∈ Q.powerset, ∏ q ∈ S, ((F q).card : ℚ) := by
      have hcon : ∏ q ∈ Q, (1 + (bilateralNu E q : ℚ)) = ∏ q ∈ Q, (1 + ((F q).card : ℚ)) :=
        Finset.prod_congr rfl fun q hq => by rw [hF_card q hq]
      rw [hcon, Finset.prod_one_add]
    have hsplit : (∑ S ∈ Q.powerset, ∏ q ∈ S, ((F q).card : ℚ)) =
        1 + ∑ S ∈ Q.powerset, if S = ∅ then (0 : ℚ) else ∏ q ∈ S, ((F q).card : ℚ) := by
      have hmem : (∅ : Finset ℕ) ∈ Q.powerset := Finset.empty_mem_powerset Q
      rw [← Finset.add_sum_erase _ _ hmem, Finset.prod_empty]
      congr 1
      rw [← Finset.add_sum_erase _ _ hmem, ite_eq_left rfl, zero_add]
      exact Finset.sum_congr rfl fun S hS => (ite_eq_right (Finset.mem_erase.mp hS).1).symm
    linarith
  rw [hcard_eq, hmain_eq, ← Finset.sum_sub_distrib, hRHS_expand]
  calc |∑ S ∈ Q.powerset, ((-1 : ℚ) ^ S.card * (∑ t ∈ Finset.range Γ, ∏ q ∈ S, ∑ r ∈ F q, if t % q = r then (1 : ℚ) else 0) -
        (-1 : ℚ) ^ S.card * ((Γ : ℚ) * ∏ q ∈ S, ((F q).card : ℚ) / (q : ℚ)))|
      ≤ ∑ S ∈ Q.powerset, |(-1 : ℚ) ^ S.card * ((∑ t ∈ Finset.range Γ, ∏ q ∈ S, ∑ r ∈ F q, if t % q = r then (1 : ℚ) else 0) -
        (Γ : ℚ) * ∏ q ∈ S, ((F q).card : ℚ) / (q : ℚ))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun _ _ => by ring_nf
    _ ≤ ∑ S ∈ Q.powerset, if S = ∅ then (0 : ℚ) else ∏ q ∈ S, ((F q).card : ℚ) := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hS_err S hS

/-- **`B2` Full Multi-Slot Bilateral Paired-Roughness Discrepancy Theorem (Pure `ℚ`):**
    Averaged over ANY nonempty base slot set `R` (`x0 : ℕ → ℕ`) across `Γ` consecutive `W`-waves,
    `|C / (Γ · #R) - ∏_{q ∈ Q} (1 - ν_q / q)| ≤ (∏_{q ∈ Q} (1 + ν_q) - 1) / Γ`. -/
theorem b2_bilateral_paired_roughness_discrepancy {E : ℤ} {W Γ : ℕ}
    (hΓ : 0 < Γ) (R : Finset ℕ) (hR : R.Nonempty) (x0 : ℕ → ℕ)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q ∧ ¬ q ∣ W) :
    let C : ℕ := ∑ r ∈ R, ((Finset.range Γ).filter fun t =>
      ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 r + t * W : ℕ) : ℤ)) ∧
        ¬ ((q : ℤ) ∣ (E - ((x0 r + t * W : ℕ) : ℤ)))).card
    |(C : ℚ) / ((Γ : ℚ) * (R.card : ℚ)) - ∏ q ∈ Q, (1 - (bilateralNu E q : ℚ) / (q : ℚ))| ≤
      ((∏ q ∈ Q, (1 + (bilateralNu E q : ℚ))) - 1) / (Γ : ℚ) := by
  dsimp only
  set D : ℚ := ∏ q ∈ Q, (1 - (bilateralNu E q : ℚ) / (q : ℚ))
  set B : ℚ := (∏ q ∈ Q, (1 + (bilateralNu E q : ℚ))) - 1
  have hΓq : (0 : ℚ) < (Γ : ℚ) := Nat.cast_pos.mpr hΓ
  have hRq : (0 : ℚ) < (R.card : ℚ) := Nat.cast_pos.mpr hR.card_pos
  have hden : (0 : ℚ) < (Γ : ℚ) * (R.card : ℚ) := mul_pos hΓq hRq
  have hsum_err : |(∑ r ∈ R, (((Finset.range Γ).filter fun t =>
      ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 r + t * W : ℕ) : ℤ)) ∧
        ¬ ((q : ℤ) ∣ (E - ((x0 r + t * W : ℕ) : ℤ)))).card : ℚ)) -
      (R.card : ℚ) * ((Γ : ℚ) * D)| ≤ (R.card : ℚ) * B := by
    have hconst : (R.card : ℚ) * ((Γ : ℚ) * D) = ∑ _r ∈ R, ((Γ : ℚ) * D) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ R, ((((Finset.range Γ).filter fun t =>
            ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 r + t * W : ℕ) : ℤ)) ∧
              ¬ ((q : ℤ) ∣ (E - ((x0 r + t * W : ℕ) : ℤ)))).card : ℚ) - (Γ : ℚ) * D)|
        ≤ ∑ r ∈ R, |(((Finset.range Γ).filter fun t =>
            ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 r + t * W : ℕ) : ℤ)) ∧
              ¬ ((q : ℤ) ∣ (E - ((x0 r + t * W : ℕ) : ℤ)))).card : ℚ) - (Γ : ℚ) * D| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ R, B := Finset.sum_le_sum fun r _ =>
          single_slot_bilateral_roughness_discrepancy Q hQ
      _ = (R.card : ℚ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hrew : ((∑ r ∈ R, ((Finset.range Γ).filter fun t =>
      ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 r + t * W : ℕ) : ℤ)) ∧
        ¬ ((q : ℤ) ∣ (E - ((x0 r + t * W : ℕ) : ℤ)))).card : ℕ) : ℚ) / ((Γ : ℚ) * (R.card : ℚ)) - D =
      ((∑ r ∈ R, (((Finset.range Γ).filter fun t =>
        ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 r + t * W : ℕ) : ℤ)) ∧
          ¬ ((q : ℤ) ∣ (E - ((x0 r + t * W : ℕ) : ℤ)))).card : ℚ)) -
        (R.card : ℚ) * ((Γ : ℚ) * D)) / ((Γ : ℚ) * (R.card : ℚ)) := by
    rw [Nat.cast_sum]
    field_simp [hΓq.ne', hRq.ne']
  rw [hrew, abs_div, abs_of_pos hden, div_le_div_iff₀ hden hΓq]
  have hmul := mul_le_mul_of_nonneg_right hsum_err hΓq.le
  linarith

end

end ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreFactorGammaPromotionE5E7AndScalingBoundsB1B5Bridge
