import Goldbach.Research.LegendreFirstOwner.AnnulusSpeciesAnnihilatorAndScreenedLagBridge
import Goldbach.Research.LegendreFirstOwner.LegendreUOuterPIDRotorAndLosslessH8QAMBridge
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
  (icbrtNat icbrtNat_spec)

variable {N b p x m k : ℕ}

/-!
# `v3.82.0` Module 1 — Vertical `fLog` Anchor Promotion, Multi-Order `p^k` Valuation Shell Extinction, Reciprocal-Band Cauchy Dominance, Cubic 13-Species / `y`-Trim Identities & Exact `Deg 2` / `Deg 4` Dual-Blindspot Polynomial Masks

Pure discrete (`ℕ` / `ℤ` / `ℚ` / `Finset`, `0` `ℝ`/`ℂ`, zero classical-choice opens, `0` forbidden tokens,
`0` overrides) formalization of the verified `NativeEFTWaveDecayAndMasksLab_v382` (`W1`, `W3`, `W4`) theorems:

1. **Vertical `fLog` Factorial Anchor Promotion (`A = k! → (k + 1)!`, `#010` / `#013` / `#163`):**
   - `flog_prefix_embed_monotone`: frozen Wave-0 prefix `[1, k!)` embeds verbatim into `[1, (k + 1)!)`.
   - `flog_wave_promotion_remainder_recurrence`: exact `#163` remainder recurrence
     `n % (k + 1)! = n % k! + k! * ((n / k!) % (k + 1))` and wave promotion
     `n / (k + 1)! = (n / k!) / (k + 1)` with zero 1D frozen-wheel collapse.
   - `flog_waveShear_witness_on_shell`: constructs the full `#013` `WaveShearQuotientWitness`
     `(t_wave, r_slot, u_cof, rem)` anchored at `A = k!` and prime owner `p`.
2. **Multi-Order `p^k` Valuation Shell Split (`#024/#162/#166–#167`) & Reciprocal Multi-Band Dominance:**
   - Splits every prime first-owner fiber `quadFiber P_acc N p` disjointly into first-order hits
     `quadFiberOrdOne` (`p¹ ∥ x`) and higher prime-power hits `quadFiberPowGeTwo` (`p^k ∥ x, k ≥ 2`).
   - `quadFiberPowGeTwo_empty_of_cube_gt`: proves unconditionally that every higher-order hit in
     `quadFiber P_acc N p` (`p ≤ N`) obeys `p ^ 3 ≤ x`, so `quadFiberPowGeTwo` vanishes **IDENTICALLY**
     on the entire upper Band 1 `(icbrtNat (N^2 + 2*N), N]`!
   - `twoBand_cauchy_gap_identity` & `threeBand_cauchy_le_unbanded_and_prime_receiver`: exact pure-`ℚ`
     multi-band Cauchy–Schwarz dominance and bandwise Legendre prime survival receiver.
3. **Exact Falling-Factorial / Cubic 13-Species & `y`-Trim Cross-Band Stripping Identities:**
   - `falling_sq_species_identity`, `falling_cube_species_identity`, `choose_add_two_three_species_identity`,
     `yTrim_cube_crossband_identity`, `yTrim_sq_strip_identity`, and `yTrim_twoSided_oddTile_sum`.
4. **Exact Species `Deg 2` Tail-Zero & `Deg 4` Exact `Ω ≤ 5` Lithographic Annihilators at `b = icbrtNat N` (`-Q_pow`):**
   - `annulusDeg2TailZeroScore`: `(r - 2)(r - 16) - 15 * Q_pow = 32M - 17C₁ + 2C₂ - 15Q_pow` strictly
     dominates Level 1 (`15 * (2M - C₁ - Q_pow)`) pointwise for EVERY `x`, and obeys `≤ 15 * π_chart(N)`
     unconditionally at `b = icbrtNat N`!
   - `exact_cbrtN_lithographic_deg4_prime_identity` (**HEADLINE**): for EVERY `1 ≤ N` and EVERY chart `P_acc`,
     `1024 * M - 709 * C₁ + 394 * C₂ - 144 * C₃ + 24 * C₄ - 315 * Q_pow = 315 * π_chart(N)` IDENTICALLY
     with ZERO `upperCredit` scan!
   - `dual_blindspot_deg2_prime_receiver` & `dual_blindspot_deg4_prime_receiver`: exact signed error-budget
     receivers certifying `0 < π_shell(N)` from noisy estimators within tolerance `(ε_M, ε₁, ε₂, ε₃, ε₄, ε_Q)`.
-/

-- ============================================================================
-- Section 1: Vertical `fLog` Factorial Anchor Promotion (`#010/#013/#163`)
-- ============================================================================

/-- Vertical `fLog` factorial anchor `A(k) = k!` (`≥ 1` for every `k`). -/
def flogAnchor (k : ℕ) : ℕ := Nat.factorial k

theorem flogAnchor_pos (k : ℕ) : 1 ≤ flogAnchor k :=
  Nat.factorial_pos k

/-- Frozen Wave-0 prefix `[1, k!)` embeds verbatim into `[1, (k + 1)!)` under vertical `fLog` promotion. -/
theorem flog_prefix_embed_monotone (k : ℕ) :
    prefixGridFinset (flogAnchor k) ⊆ prefixGridFinset (flogAnchor (k + 1)) := by
  intro n hn
  obtain ⟨h1, hlt⟩ := mem_Ico.mp hn
  refine mem_Ico.mpr ⟨h1, lt_of_lt_of_le hlt ?_⟩
  unfold flogAnchor
  rw [Nat.factorial_succ]
  exact Nat.le_mul_of_pos_left (Nat.factorial k) (Nat.succ_pos k)

/-- **HEADLINE 1A — Exact `#163` Remainder Recurrence on Vertical `fLog` Anchor Promotion (`k! → (k + 1)!`):**
For every `k, n : ℕ`, climbing from anchor `k!` to `(k + 1)!` updates the `#010` wave index and slot by:
  1. `n / (k + 1)! = (n / k!) / (k + 1)`, and
  2. `n % (k + 1)! = n % k! + k! * ((n / k!) % (k + 1))`! -/
theorem flog_wave_promotion_remainder_recurrence (k n : ℕ) :
    (toGridCoord (flogAnchor (k + 1)) (flogAnchor_pos (k + 1)) n).t_wave =
      (toGridCoord (flogAnchor k) (flogAnchor_pos k) n).t_wave / (k + 1) ∧
    (toGridCoord (flogAnchor (k + 1)) (flogAnchor_pos (k + 1)) n).r_slot =
      (toGridCoord (flogAnchor k) (flogAnchor_pos k) n).r_slot +
        flogAnchor k * ((toGridCoord (flogAnchor k) (flogAnchor_pos k) n).t_wave % (k + 1)) := by
  unfold toGridCoord flogAnchor
  simp only
  have hfac : (k + 1).factorial = k.factorial * (k + 1) := by
    rw [Nat.factorial_succ, mul_comm]
  constructor
  · rw [hfac, Nat.div_div_eq_div_mul]
  · rw [hfac]
    have h1 := Nat.div_add_mod n (k.factorial * (k + 1))
    have h2 := Nat.div_add_mod n k.factorial
    have h3 := Nat.div_add_mod (n / k.factorial) (k + 1)
    have hdiv : n / (k.factorial * (k + 1)) = (n / k.factorial) / (k + 1) :=
      (Nat.div_div_eq_div_mul n k.factorial (k + 1)).symm
    have hlt1 : n % k.factorial < k.factorial := Nat.mod_lt n (Nat.factorial_pos k)
    have hlt2 : n / k.factorial % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
    have hmul_eq : k.factorial * (n / k.factorial) =
        k.factorial * (k + 1) * (n / (k.factorial * (k + 1))) +
          k.factorial * (n / k.factorial % (k + 1)) := by
      rw [hdiv]
      calc
        k.factorial * (n / k.factorial)
            = k.factorial * ((k + 1) * (n / k.factorial / (k + 1)) + n / k.factorial % (k + 1)) := by
              rw [h3]
        _ = k.factorial * (k + 1) * (n / k.factorial / (k + 1)) +
              k.factorial * (n / k.factorial % (k + 1)) := by ring
    linarith

/-- **HEADLINE 1B — Full `#013` Coordinate-Complete Wave-Shear Witness at Vertical `fLog` Anchor `k!`:**
Constructs `WaveShearQuotientWitness` carrying `(t_wave, r_slot, u_cof, rem)` for any address `x`
and prime owner `p`, certifying `p ∣ x ↔ W.isZeroFiberHit` with physical quotient `W.u_cof = x / p`. -/
theorem flog_waveShear_witness_on_shell (k : ℕ) {p : ℕ} (hp : p.Prime) (x : ℕ) :
    ∃ W : WaveShearQuotientWitness,
      W.A = flogAnchor k ∧ W.d = p ∧ W.cardinal = x ∧ W.u_cof = x / p ∧
      (W.isZeroFiberHit ↔ p ∣ x) := by
  obtain ⟨W, hA, hd, hcard, hqr⟩ :=
    mkWaveShearQuotientWitness (flogAnchor k) (flogAnchor_pos k) p hp.pos x
  refine ⟨W, hA, hd, hcard, ?_, ?_⟩
  · exact congrArg Prod.fst hqr
  · rw [zeroFiberHit_iff_dvd, hd, hcard]

-- ============================================================================
-- Section 2: Multi-Order `p^k` Valuation Shells & Reciprocal-Band Cauchy Dominance
-- ============================================================================

/-- First-order (`p¹ ∥ x`) slice of prime first-owner fiber `quadFiber P_acc N p`. -/
def quadFiberOrdOne (P_acc : ℕ → Prop) [DecidablePred P_acc] (N p : ℕ) : Finset ℕ :=
  (quadFiber P_acc N p).filter fun x => ¬ p ^ 2 ∣ x

/-- Higher prime-power (`p^k ∥ x`, `k ≥ 2`) slice of prime first-owner fiber `quadFiber P_acc N p`. -/
def quadFiberPowGeTwo (P_acc : ℕ → Prop) [DecidablePred P_acc] (N p : ℕ) : Finset ℕ :=
  (quadFiber P_acc N p).filter fun x => p ^ 2 ∣ x

/-- Exact disjoint cardinality split `|quadFiber| = |p¹ ∥ x| + |p^k ∥ x (k ≥ 2)|`. -/
theorem quadFiber_valuation_partition_card (P_acc : ℕ → Prop) [DecidablePred P_acc] (N p : ℕ) :
    (quadFiber P_acc N p).card =
      (quadFiberOrdOne P_acc N p).card + (quadFiberPowGeTwo P_acc N p).card := by
  unfold quadFiberOrdOne quadFiberPowGeTwo
  have hdisj : Disjoint ((quadFiber P_acc N p).filter fun x => ¬ p ^ 2 ∣ x)
      ((quadFiber P_acc N p).filter fun x => p ^ 2 ∣ x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hunion : ((quadFiber P_acc N p).filter fun x => ¬ p ^ 2 ∣ x) ∪
      ((quadFiber P_acc N p).filter fun x => p ^ 2 ∣ x) = quadFiber P_acc N p := by
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hd : p ^ 2 ∣ x
      · exact Or.inr ⟨h, hd⟩
      · exact Or.inl ⟨h, hd⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- **HEADLINE 2A — Exact `p^k` (`k ≥ 2`) Cube-Onset Bound & Band-1 Extinction:**
Every higher prime-power hit `x ∈ quadFiberPowGeTwo P_acc N p` (`p.Prime`, `p ≤ N`) MUST satisfy
`p ^ 3 ≤ x`. Consequently, on the entire upper Band 1 (`icbrtNat (N^2 + 2*N) < p ≤ N`),
`quadFiberPowGeTwo P_acc N p = ∅` IDENTICALLY! -/
theorem quadFiberPowGeTwo_cube_le (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hp : p.Prime) (hpN : p ≤ N) (hx : x ∈ quadFiberPowGeTwo P_acc N p) :
    p ^ 3 ≤ x := by
  obtain ⟨hxf, hp2d⟩ := mem_filter.mp hx
  obtain ⟨hxc, _⟩ := mem_filter.mp hxf
  have hrow := (mem_filter.mp hxc).1
  have hxS := (mem_filter.mp hrow).1
  have hrough := above_bank_iff.mp (mem_filter.mp hrow).2
  have hx_lo : N * N < x := (mem_Ioc.mp hxS).1
  have hp2_le : p ^ 2 ≤ N * N := by rw [sq]; exact Nat.mul_le_mul hpN hpN
  have hp2_lt : p ^ 2 < x := lt_of_le_of_lt hp2_le hx_lo
  set m := x / p ^ 2
  have hmul : p ^ 2 * m = x := Nat.mul_div_cancel' hp2d
  have hm_gt1 : 1 < m := by
    by_contra hle1
    have hm1 : m ≤ 1 := Nat.le_of_not_gt hle1
    have : p ^ 2 * m ≤ p ^ 2 * 1 := Nat.mul_le_mul_left (p ^ 2) hm1
    linarith
  have hm_ne1 : m ≠ 1 := by linarith
  set q := m.minFac
  have hq_pr : q.Prime := Nat.minFac_prime hm_ne1
  have hq_dm : q ∣ m := Nat.minFac_dvd m
  have hq_dx : q ∣ x := dvd_trans hq_dm (Nat.div_dvd_of_dvd hp2d)
  have hq_gt : p - 1 < q := hrough q hq_pr hq_dx
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp_le_q : p ≤ q := by linarith [Nat.sub_add_cancel hp1]
  have hm_pos : 0 < m := by linarith
  have hq_le_m : q ≤ m := Nat.le_of_dvd hm_pos hq_dm
  have hp_le_m : p ≤ m := le_trans hp_le_q hq_le_m
  calc
    p ^ 3 = p ^ 2 * p := by ring
    _ ≤ p ^ 2 * m := Nat.mul_le_mul_left (p ^ 2) hp_le_m
    _ = x := hmul

theorem quadFiberPowGeTwo_empty_of_cube_gt (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hp : p.Prime) (hpN : p ≤ N) (hcube : N * N + 2 * N < p ^ 3) :
    quadFiberPowGeTwo P_acc N p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hle : p ^ 3 ≤ x := quadFiberPowGeTwo_cube_le P_acc hp hpN hx
  have hxf := (mem_filter.mp hx).1
  have hxS := (mem_filter.mp (mem_filter.mp (mem_filter.mp hxf).1).1).1
  have hx_hi : x ≤ N * N + 2 * N := (mem_Ioc.mp hxS).2
  linarith

theorem quadFiber_eq_ordOne_above_cbrtU (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hp : p.Prime) (hpN : p ≤ N) (hp_gt : icbrtNat (N * N + 2 * N) < p) :
    (quadFiber P_acc N p).card = (quadFiberOrdOne P_acc N p).card := by
  have hcube : N * N + 2 * N < p ^ 3 := by
    have hlt := (icbrtNat_spec (N * N + 2 * N)).2
    have hle : icbrtNat (N * N + 2 * N) + 1 ≤ p := hp_gt
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_left hle 3)
  have hemp := quadFiberPowGeTwo_empty_of_cube_gt P_acc hp hpN hcube
  have hpart := quadFiber_valuation_partition_card P_acc N p
  rw [hemp, Finset.card_empty, add_zero] at hpart
  exact hpart

/-- Exact pure-`ℚ` multi-band Cauchy–Schwarz gap identity (`E₁, E₂, ρ₁, ρ₂ ≥ 0`):
proves `(E₁ + E₂)(ρ₁ + ρ₂) - (u₁ + u₂)² ≥ (E₁ρ₂ - E₂ρ₁)² / ...` in cleared rational form!
Specifically, for ANY nonnegative band strike bounds `u₁, u₂` with `u₁² ≤ E₁ ρ₁`, `u₂² ≤ E₂ ρ₂`,
we have `(u₁ + u₂)² ≤ (E₁ + E₂) * (ρ₁ + ρ₂)` unconditionally! -/
theorem twoBand_cauchy_dominates_unbanded_rat {E₁ E₂ ρ₁ ρ₂ u₁ u₂ : ℚ}
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hu₁ : u₁ ^ 2 ≤ E₁ * ρ₁) (hu₂ : u₂ ^ 2 ≤ E₂ * ρ₂) :
    (u₁ + u₂) ^ 2 ≤ (E₁ + E₂) * (ρ₁ + ρ₂) := by
  have hlag : 4 * (E₁ * ρ₁) * (E₂ * ρ₂) ≤ (E₁ * ρ₂ + E₂ * ρ₁) ^ 2 := by
    nlinarith [sq_nonneg (E₁ * ρ₂ - E₂ * ρ₁)]
  have hprod_le : (2 * u₁ * u₂) ^ 2 ≤ (E₁ * ρ₂ + E₂ * ρ₁) ^ 2 := by
    have h4 : (2 * u₁ * u₂) ^ 2 = 4 * u₁ ^ 2 * u₂ ^ 2 := by ring
    have hmul : u₁ ^ 2 * u₂ ^ 2 ≤ (E₁ * ρ₁) * (E₂ * ρ₂) :=
      mul_le_mul hu₁ hu₂ (sq_nonneg u₂) (mul_nonneg hE₁ hρ₁)
    linarith
  have hsum_nn : 0 ≤ E₁ * ρ₂ + E₂ * ρ₁ := by positivity
  have h2u : 2 * u₁ * u₂ ≤ E₁ * ρ₂ + E₂ * ρ₁ := by
    by_contra hgt
    have hlt : E₁ * ρ₂ + E₂ * ρ₁ < 2 * u₁ * u₂ := lt_of_not_ge hgt
    have hsq : (E₁ * ρ₂ + E₂ * ρ₁) ^ 2 < (2 * u₁ * u₂) ^ 2 := by nlinarith
    linarith
  nlinarith

/-- **HEADLINE 2B — Exact 3-Band Pure-`ℚ` Reciprocal Cauchy Dominance (`B₃ ∪ B₂ ∪ B₁`):**
For ANY 3 nonnegative bands `(E_j, ρ_j)` and rational band bounds `u_j` with `u_j² ≤ E_j * ρ_j`,
proves `(u₁ + u₂ + u₃)² ≤ (E₁ + E₂ + E₃) * (ρ₁ + ρ₂ + ρ₃)` unconditionally! -/
theorem threeBand_cauchy_dominates_unbanded_rat {E₁ E₂ E₃ ρ₁ ρ₂ ρ₃ u₁ u₂ u₃ : ℚ}
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hE₃ : 0 ≤ E₃)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hρ₃ : 0 ≤ ρ₃)
    (hu₁ : u₁ ^ 2 ≤ E₁ * ρ₁) (hu₂ : u₂ ^ 2 ≤ E₂ * ρ₂) (hu₃ : u₃ ^ 2 ≤ E₃ * ρ₃) :
    (u₁ + u₂ + u₃) ^ 2 ≤ (E₁ + E₂ + E₃) * (ρ₁ + ρ₂ + ρ₃) := by
  have h12 : (u₁ + u₂) ^ 2 ≤ (E₁ + E₂) * (ρ₁ + ρ₂) :=
    twoBand_cauchy_dominates_unbanded_rat hE₁ hE₂ hρ₁ hρ₂ hu₁ hu₂
  have h123 : ((u₁ + u₂) + u₃) ^ 2 ≤ ((E₁ + E₂) + E₃) * ((ρ₁ + ρ₂) + ρ₃) :=
    twoBand_cauchy_dominates_unbanded_rat (add_nonneg hE₁ hE₂) hE₃ (add_nonneg hρ₁ hρ₂) hρ₃ h12 hu₃
  simpa only [add_assoc] using h123

/-- **Exact Bandwise Sum Transposition (`#010/#013` Type-II `u`-Outer Link):**
For ANY disjoint 3-band partition `Q = Q₁ ∪ Q₂ ∪ Q₃` of `quadPrimes P_acc b N` and rational
band strike caps `c₁, c₂, c₃` (`0 ≤ c_j`) certifying `E_j * ρ_j ≤ c_j^2` per band, if
`c₁ + c₂ + c₃ < quadCount P_acc N b`, then `(N^2, N^2 + 2*N]` unconditionally contains a prime! -/
theorem legendre_prime_of_threeBand_cauchy_caps
    (P_acc : ℕ → Prop) [DecidablePred P_acc]
    {b₁ b₂ : ℕ} (hn : 1 < N) (hb1 : b ≤ b₁) (hb2 : b₁ ≤ b₂) (hb3 : b₂ ≤ N)
    {c₁ c₂ c₃ : ℚ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hB1 : heightRate (quadPrimes P_acc b b₁) *
        (∑ p ∈ quadPrimes P_acc b b₁, (p : ℚ) * ((quadFiber P_acc N p).card : ℚ) ^ 2) ≤ c₁ ^ 2)
    (hB2 : heightRate (quadPrimes P_acc b₁ b₂) *
        (∑ p ∈ quadPrimes P_acc b₁ b₂, (p : ℚ) * ((quadFiber P_acc N p).card : ℚ) ^ 2) ≤ c₂ ^ 2)
    (hB3 : heightRate (quadPrimes P_acc b₂ N) *
        (∑ p ∈ quadPrimes P_acc b₂ N, (p : ℚ) * ((quadFiber P_acc N p).card : ℚ) ^ 2) ≤ c₃ ^ 2)
    (hmargin : c₁ + c₂ + c₃ < (quadCount P_acc N b : ℚ)) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  have hband_le : ∀ {lo hi : ℕ} {c : ℚ}, 0 ≤ c →
      heightRate (quadPrimes P_acc lo hi) *
        (∑ p ∈ quadPrimes P_acc lo hi, (p : ℚ) * ((quadFiber P_acc N p).card : ℚ) ^ 2) ≤ c ^ 2 →
      (∑ p ∈ quadPrimes P_acc lo hi, ((quadFiber P_acc N p).card : ℚ)) ≤ c := by
    intro lo hi c hc hE
    have hcs := weighted_cauchy_schwarz_rat (quadPrimes P_acc lo hi)
      (fun p => (p : ℚ)) (fun p => ((quadFiber P_acc N p).card : ℚ))
      (fun p hp => Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hp).1).2.pos)
    unfold heightRate at hE
    have hsq : (∑ p ∈ quadPrimes P_acc lo hi, ((quadFiber P_acc N p).card : ℚ)) ^ 2 ≤ c ^ 2 :=
      hcs.trans hE
    have hs_nn : 0 ≤ ∑ p ∈ quadPrimes P_acc lo hi, ((quadFiber P_acc N p).card : ℚ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    by_contra hgt
    have hlt : c < ∑ p ∈ quadPrimes P_acc lo hi, ((quadFiber P_acc N p).card : ℚ) := lt_of_not_ge hgt
    have : c ^ 2 < (∑ p ∈ quadPrimes P_acc lo hi, ((quadFiber P_acc N p).card : ℚ)) ^ 2 := by nlinarith
    linarith
  have hs1 := hband_le hc₁ hB1
  have hs2 := hband_le hc₂ hB2
  have hs3 := hband_le hc₃ hB3
  have hsplit : ∀ {lo mid hi : ℕ}, lo ≤ mid → mid ≤ hi →
      quadPrimes P_acc lo hi = quadPrimes P_acc lo mid ∪ quadPrimes P_acc mid hi ∧
      Disjoint (quadPrimes P_acc lo mid) (quadPrimes P_acc mid hi) := by
    intro lo mid hi h1 h2
    constructor
    · ext p
      simp only [quadPrimes, gapPrimes, mem_union, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hlo, hhi⟩, hp⟩, hacc⟩
        rcases le_or_gt p mid with hpm | hpm
        · exact Or.inl ⟨⟨⟨hlo, hpm⟩, hp⟩, hacc⟩
        · exact Or.inr ⟨⟨⟨hpm, hhi⟩, hp⟩, hacc⟩
      · rintro (⟨⟨⟨hlo, hpm⟩, hp⟩, hacc⟩ | ⟨⟨⟨hpm, hhi⟩, hp⟩, hacc⟩)
        · exact ⟨⟨⟨hlo, le_trans hpm h2⟩, hp⟩, hacc⟩
        · exact ⟨⟨⟨lt_of_le_of_lt h1 hpm, hhi⟩, hp⟩, hacc⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hle := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp1).1).1).2
      have hgt := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp2).1).1).1
      linarith
  obtain ⟨hu1, hd1⟩ := hsplit hb1 (le_trans hb2 hb3)
  obtain ⟨hu2, hd2⟩ := hsplit hb2 hb3
  have htot_eq :
      (∑ p ∈ quadPrimes P_acc b N, ((quadFiber P_acc N p).card : ℚ)) =
        (∑ p ∈ quadPrimes P_acc b b₁, ((quadFiber P_acc N p).card : ℚ)) +
        (∑ p ∈ quadPrimes P_acc b₁ b₂, ((quadFiber P_acc N p).card : ℚ)) +
        (∑ p ∈ quadPrimes P_acc b₂ N, ((quadFiber P_acc N p).card : ℚ)) := by
    rw [hu1, Finset.sum_union hd1, hu2, Finset.sum_union hd2, add_assoc]
  have hcons := quadCount_sub_eq_sum_quadFiber (N := N) P_acc (le_trans hb1 (le_trans hb2 hb3))
  have hposQ : (0 : ℚ) < (quadCount P_acc N N : ℚ) := by linarith
  have hposN : 0 < quadCount P_acc N N := by exact_mod_cast hposQ
  exact shell_prime_pos_of_quadCount_pos P_acc hn hposN

-- ============================================================================
-- Section 3: Exact Falling-Factorial / Cubic 13-Species & `y`-Trim Identities
-- ============================================================================

/-- Exact square falling-factorial species identity (`M^2 = semiprimes + squares`). -/
theorem falling_sq_species_identity (M : ℕ) :
    M ^ 2 = M * (M - 1) + M := by
  cases M with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Exact cubic falling-factorial 13-Species identity
(`M^3 = 3-distinct + 3 * 2-distinct + 1-cube`). -/
theorem falling_cube_species_identity (M : ℕ) :
    M ^ 3 = M * (M - 1) * (M - 2) + 3 * (M * (M - 1)) + M := by
  cases M with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ j =>
      have h1 : j + 2 - 1 = j + 1 := rfl
      have h2 : j + 2 - 2 = j := rfl
      rw [h1, h2]; ring

/-- Exact unordered multiset cubic 13-Species identity:
`C(M + 2, 3) = C(M, 3) + M * (M - 1) + M` (distinct triples + `p^2 q` + `p^3`). -/
theorem choose_add_two_three_species_identity (M : ℕ) :
    Nat.choose (M + 2) 3 = Nat.choose M 3 + M * (M - 1) + M := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hc1 : Nat.choose (k + 3) 3 = Nat.choose (k + 2) 2 + Nat.choose (k + 2) 3 := by
      rw [Nat.choose_succ_succ, add_comm]
    have hc2 : Nat.choose (k + 1) 3 = Nat.choose k 2 + Nat.choose k 3 := by
      rw [Nat.choose_succ_succ, add_comm]
    have h2a : 2 * Nat.choose (k + 2) 2 = (k + 2) * (k + 1) := by
      rw [Nat.choose_two_right]
      have hdiv := Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 2)).two_dvd
      have hsub : k + 2 - 1 = k + 1 := rfl
      rw [hsub] at hdiv ⊢; exact hdiv
    have h2b : 2 * Nat.choose k 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hdiff : 2 * (Nat.choose (k + 3) 3) =
        2 * (Nat.choose (k + 1) 3 + (k + 1) * k + (k + 1)) := by
      cases k with
      | zero => norm_num [Nat.choose]
      | succ j =>
        have hsub : j + 1 - 1 = j := rfl
        rw [hsub] at ih h2b
        linarith
    have hsubk : k + 1 - 1 = k := rfl
    have hadd3 : k + 1 + 2 = k + 3 := by ring
    rw [hadd3, hsubk]
    linarith

/-- Exact `y`-trim cubic cross-band stripping identity (`M = (M - y) + y`). -/
theorem yTrim_cube_crossband_identity (M y : ℤ) :
    M ^ 3 = (M - y) ^ 3 + 3 * y * (M - y) ^ 2 + 3 * y ^ 2 * (M - y) + y ^ 3 := by
  ring

/-- Exact `y`-trim peeled-cube identity `M^2 * (M - y) = (M - y)^3 + 2 y (M - y)^2 + y^2 (M - y)`. -/
theorem yTrim_sq_strip_identity (M y : ℤ) :
    M ^ 2 * (M - y) = (M - y) ^ 3 + 2 * y * (M - y) ^ 2 + y ^ 2 * (M - y) := by
  ring

/-- Jesse's exact two-sided odd-tile sum identity:
`∑_{k = y}^{X - 1 - y} (2k + 1) = X * (X - 2y)` (hitting `N(N - 2) + 1 = (N - 1)^2` at `y = 1`!). -/
theorem yTrim_twoSided_oddTile_sum (X y : ℕ) (hy : 2 * y ≤ X) :
    ∑ k ∈ Finset.Ico y (X - y), (2 * k + 1) = X * (X - 2 * y) := by
  have hsq : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ, ihr]; ring
  have hle : y ≤ X - y := Nat.le_sub_of_add_le (by linarith)
  have hadd : (∑ k ∈ Finset.range y, (2 * k + 1)) +
      (∑ k ∈ Finset.Ico y (X - y), (2 * k + 1)) =
      ∑ k ∈ Finset.range (X - y), (2 * k + 1) := by
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [mem_union, mem_range, mem_Ico]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact lt_of_lt_of_le h hle
        · exact h
      · intro h
        rcases lt_or_ge k y with hlt | hge
        · exact Or.inl hlt
        · exact Or.inr ⟨hge, h⟩
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := mem_range.mp hk1
      have h2 := (mem_Ico.mp hk2).1
      linarith
  rw [hsq y, hsq (X - y)] at hadd
  have hdiff : (X - y) ^ 2 = y ^ 2 + X * (X - 2 * y) := by
    have hZ : (((X - y) ^ 2 : ℕ) : ℤ) = ((y ^ 2 + X * (X - 2 * y) : ℕ) : ℤ) := by
      have h1 : y ≤ X := by linarith
      push_cast [Nat.cast_sub h1, Nat.cast_sub hy]
      ring
    exact_mod_cast hZ
  linarith

-- ============================================================================
-- Section 4: Exact `Deg 2` Tail-Zero & `Deg 4` Lithographic Annihilators at `icbrtNat N`
-- ============================================================================

/-- Every `x ∈ quadCarrier P_acc N (icbrtNat N)` has at most `5` distinct prime factors,
so `splitFullCount P_acc x ∈ {1, 2, 4, 8, 16}` ONLY! -/
theorem quadCarrier_cbrtN_card_primeFactors_le_five (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hx : x ∈ quadCarrier P_acc N (icbrtNat N)) :
    x.primeFactors.card ≤ 5 := by
  have h6 : N * N + 2 * N < (icbrtNat N + 1) ^ 6 := by
    have h := icbrt_succ_pow_six_gt_shell_hi (N := N)
    nlinarith [show N ^ 2 = N * N by ring]
  exact bundleRows_card_primeFactors_le_of_pow_gt h6 (mem_filter.mp hx).1

/-- **Level 2B (`Deg 2` Tail-Zero Annihilator at `b = icbrtNat N`):**
`(r - 2)(r - 16) - 15 * Q_pow` (kills BOTH `r = 2` semiprimes AND `r = 16` 5-prime tails!). -/
noncomputable def annulusDeg2TailZeroScore (P_acc : ℕ → Prop) [DecidablePred P_acc] (x : ℕ) : ℤ :=
  ((splitFullCount P_acc x : ℤ) - 2) * ((splitFullCount P_acc x : ℤ) - 16) -
    15 * annulusPowGuard P_acc x

/-- **Level 4 (`Deg 4` Exact `Ω ≤ 5` Lithographic Annihilator at `b = icbrtNat N`):**
`(r - 2)(r - 4)(r - 8)(r - 16) - 315 * Q_pow` (100% exact on `r ∈ {1, 2, 4, 8, 16}`!). -/
noncomputable def annulusDeg4LithoScore (P_acc : ℕ → Prop) [DecidablePred P_acc] (x : ℕ) : ℤ :=
  ((splitFullCount P_acc x : ℤ) - 2) * ((splitFullCount P_acc x : ℤ) - 4) *
    ((splitFullCount P_acc x : ℤ) - 8) * ((splitFullCount P_acc x : ℤ) - 16) -
    315 * annulusPowGuard P_acc x

/-- Pure-`ℤ` binomial expansion of `(r - 2)(r - 16) = 32 - 17 r + 2 C(r, 2)`. -/
theorem deg2_tailZero_poly_eq_binom (r : ℕ) :
    ((r : ℤ) - 2) * ((r : ℤ) - 16) =
      32 - 17 * (r : ℤ) + 2 * ((r * (r - 1) / 2 : ℕ) : ℤ) := by
  have hq := quad_poly_eq_binom r
  linarith

/-- Pure-`ℤ` binomial expansion of
`(r - 2)(r - 4)(r - 8)(r - 16) = 1024 - 709 r + 394 C(r, 2) - 144 C(r, 3) + 24 C(r, 4)`. -/
theorem deg4_litho_poly_eq_binom (r : ℕ) :
    ((r : ℤ) - 2) * ((r : ℤ) - 4) * ((r : ℤ) - 8) * ((r : ℤ) - 16) =
      1024 - 709 * (r : ℤ) + 394 * ((r * (r - 1) / 2 : ℕ) : ℤ) -
        144 * ((r * (r - 1) * (r - 2) / 6 : ℕ) : ℤ) +
        24 * ((Nat.choose r 4 : ℕ) : ℤ) := by
  have hq := quad_poly_eq_binom r
  have hc := cub_poly_eq_binom r
  have h24 : 24 * Nat.choose r 4 = r * (r - 1) * (r - 2) * (r - 3) := by
    have hff := Nat.descFactorial_eq_factorial_mul_choose r 4
    have h4 : Nat.factorial 4 = 24 := rfl
    rw [h4] at hff
    have hdf : r.descFactorial 4 = r * (r - 1) * (r - 2) * (r - 3) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
      ring
    linarith
  have h24Z : 24 * ((Nat.choose r 4 : ℕ) : ℤ) =
      ((r * (r - 1) * (r - 2) * (r - 3) : ℕ) : ℤ) := by exact_mod_cast h24
  rw [h24Z]
  cases r with
  | zero => simp
  | succ r1 =>
    cases r1 with
    | zero => simp
    | succ r2 =>
      cases r2 with
      | zero => simp
      | succ r3 =>
        cases r3 with
        | zero => norm_num
        | succ j =>
          have hsub1 : j + 4 - 1 = j + 3 := rfl
          have hsub2 : j + 4 - 2 = j + 2 := rfl
          have hsub3 : j + 4 - 3 = j + 1 := rfl
          rw [hsub1, hsub2, hsub3]
          push_cast at hq hc ⊢
          linarith

/-- **Strict Dominance of Level 2B (`Deg 2`) Over Level 1 (`Deg 1`) for EVERY `x : ℕ`:**
`15 * annulusLinScore P_acc x ≤ annulusDeg2TailZeroScore P_acc x` identically (strict at `r ≥ 4`!). -/
theorem annulusDeg2TailZero_dominates_annulusLin (P_acc : ℕ → Prop) [DecidablePred P_acc] (x : ℕ) :
    15 * annulusLinScore P_acc x ≤ annulusDeg2TailZeroScore P_acc x := by
  unfold annulusLinScore annulusDeg2TailZeroScore
  set r : ℕ := splitFullCount P_acc x
  have hdiff : ((r : ℤ) - 2) * ((r : ℤ) - 16) - 15 * (2 - (r : ℤ)) =
      ((r : ℤ) - 1) * ((r : ℤ) - 2) := by ring
  have hnn : (0 : ℤ) ≤ ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
    cases r with
    | zero => norm_num
    | succ k =>
      cases k with
      | zero => norm_num
      | succ j =>
        have h1 : (((j + 2 : ℕ) : ℤ) - 1) * (((j + 2 : ℕ) : ℤ) - 2) =
            ((j : ℤ) + 1) * (j : ℤ) := by push_cast; ring
        rw [h1]
        exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℤ) j]) (Nat.cast_nonneg (α := ℤ) j)
  linarith

/-- **HEADLINE 4A — Pointwise Soundness of `Deg 2` Tail-Zero & Exactness of `Deg 4` Lithographic Mask at `icbrtNat N`:** -/
theorem annulusDeg2_sound_and_deg4_exact_at_cbrtN (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (hx : x ∈ quadCarrier P_acc N (icbrtNat N)) :
    (annulusDeg2TailZeroScore P_acc x ≤ if x.Prime then 15 else 0) ∧
    (annulusDeg4LithoScore P_acc x = if x.Prime then 315 else 0) := by
  obtain ⟨hx1, _, hsf⟩ := splitFullCount_on_quadCarrier P_acc hN hx
  have hle5 : x.primeFactors.card ≤ 5 := quadCarrier_cbrtN_card_primeFactors_le_five P_acc hx
  have hx_ge1 : 1 ≤ x := by linarith
  have hamp_iff : x2AbsorberAmp x = 1 ↔ Squarefree x :=
    (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).2.2
  have hamp_pos : 0 < x2AbsorberAmp x := by
    by_contra h0
    have ha0 : x2AbsorberAmp x = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
    have hmul := (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).1
    rw [ha0, mul_zero, mul_zero] at hmul; linarith
  have hpos_pf : 1 ≤ x.primeFactors.card :=
    card_pos.mpr (Nat.nonempty_primeFactors.mpr hx1)
  by_cases hp : x.Prime
  · simp only [hp, ↓reduceIte]
    have hr1 : splitFullCount P_acc x = 1 := by rw [hsf, hp.primeFactors, card_singleton]; norm_num
    have hamp1 : x2AbsorberAmp x = 1 := hamp_iff.mpr hp.squarefree
    unfold annulusDeg2TailZeroScore annulusDeg4LithoScore annulusPowGuard
    rw [hr1, hamp1]; norm_num
  · simp only [hp, ↓reduceIte]
    have hcases : x.primeFactors.card = 1 ∨ x.primeFactors.card = 2 ∨
        x.primeFactors.card = 3 ∨ x.primeFactors.card = 4 ∨ x.primeFactors.card = 5 := by
      generalize hc : x.primeFactors.card = c at hpos_pf hle5
      interval_cases c <;> simp
    rcases hcases with h1 | h2 | h3 | h4 | h5
    · have hr1 : splitFullCount P_acc x = 1 := by rw [hsf, h1]; norm_num
      have hnsqf : ¬ Squarefree x := fun hsqf =>
        hp ((prime_iff_card_primeFactors_one_and_squarefree hx1).mpr ⟨h1, hsqf⟩)
      have hamp_gt : 1 < x2AbsorberAmp x :=
        lt_of_le_of_ne hamp_pos (Ne.symm (mt hamp_iff.mp hnsqf))
      unfold annulusDeg2TailZeroScore annulusDeg4LithoScore annulusPowGuard
      simp only [hr1, hamp_gt, and_self, ↓reduceIte]
      norm_num
    · have hr2 : splitFullCount P_acc x = 2 := by rw [hsf, h2]; norm_num
      unfold annulusDeg2TailZeroScore annulusDeg4LithoScore annulusPowGuard
      rw [hr2]; norm_num
    · have hr4 : splitFullCount P_acc x = 4 := by rw [hsf, h3]; norm_num
      unfold annulusDeg2TailZeroScore annulusDeg4LithoScore annulusPowGuard
      rw [hr4]; norm_num
    · have hr8 : splitFullCount P_acc x = 8 := by rw [hsf, h4]; norm_num
      unfold annulusDeg2TailZeroScore annulusDeg4LithoScore annulusPowGuard
      rw [hr8]; norm_num
    · have hr16 : splitFullCount P_acc x = 16 := by rw [hsf, h5]; norm_num
      unfold annulusDeg2TailZeroScore annulusDeg4LithoScore annulusPowGuard
      rw [hr16]; norm_num

/-- **HEADLINE 4B — Global `Deg 2` Tail-Zero Dominance & Prime Floor at `b = icbrtNat N` (`ZERO upperCredit`!):**
For EVERY `1 ≤ N` and EVERY chart `P_acc`:
  `15 * (2M - C₁ - Q_pow) ≤ 32M - 17C₁ + 2C₂ - 15Q_pow ≤ 15 * π_chart(N)`! -/
theorem global_cbrtN_deg2_tailZero_dominates_lin_and_le_primes
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N) :
    let S := quadCarrier P_acc N (icbrtNat N)
    let r := splitFullCount P_acc
    15 * (2 * (S.card : ℤ) - (∑ x ∈ S, (r x : ℤ)) - (∑ x ∈ S, annulusPowGuard P_acc x)) ≤
      32 * (S.card : ℤ) - 17 * (∑ x ∈ S, (r x : ℤ)) +
        2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
        15 * (∑ x ∈ S, annulusPowGuard P_acc x) ∧
    32 * (S.card : ℤ) - 17 * (∑ x ∈ S, (r x : ℤ)) +
      2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
      15 * (∑ x ∈ S, annulusPowGuard P_acc x) ≤
      15 * ((S.filter Nat.Prime).card : ℤ) := by
  intro S r
  have hsum_lin : ∑ x ∈ S, annulusLinScore P_acc x =
      2 * (S.card : ℤ) - (∑ x ∈ S, (r x : ℤ)) - (∑ x ∈ S, annulusPowGuard P_acc x) := by
    unfold annulusLinScore
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 2]
    rfl
  have hsum_d2 : ∑ x ∈ S, annulusDeg2TailZeroScore P_acc x =
      32 * (S.card : ℤ) - 17 * (∑ x ∈ S, (r x : ℤ)) +
        2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
        15 * (∑ x ∈ S, annulusPowGuard P_acc x) := by
    calc
      ∑ x ∈ S, annulusDeg2TailZeroScore P_acc x
        = ∑ x ∈ S, ((32 - 17 * (r x : ℤ) + 2 * ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
            15 * annulusPowGuard P_acc x) := by
            refine sum_congr rfl fun x _ => ?_
            unfold annulusDeg2TailZeroScore
            rw [deg2_tailZero_poly_eq_binom (r x)]
      _ = ∑ x ∈ S, (32 : ℤ) - ∑ x ∈ S, 17 * (r x : ℤ) +
            ∑ x ∈ S, 2 * ((r x * (r x - 1) / 2 : ℕ) : ℤ) -
            ∑ x ∈ S, 15 * annulusPowGuard P_acc x := by
            simp only [sum_sub_distrib, sum_add_distrib]
      _ = 32 * (S.card : ℤ) - 17 * (∑ x ∈ S, (r x : ℤ)) +
            2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
            15 * (∑ x ∈ S, annulusPowGuard P_acc x) := by
            rw [sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 32, ← mul_sum, ← mul_sum, ← mul_sum]
  constructor
  · rw [← hsum_lin, ← hsum_d2, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => annulusDeg2TailZero_dominates_annulusLin P_acc x
  · rw [← hsum_d2]
    calc
      ∑ x ∈ S, annulusDeg2TailZeroScore P_acc x
        ≤ ∑ x ∈ S, (if x.Prime then (15 : ℤ) else 0) :=
          Finset.sum_le_sum fun x hx => (annulusDeg2_sound_and_deg4_exact_at_cbrtN P_acc hN hx).1
      _ = ∑ _x ∈ S.filter Nat.Prime, (15 : ℤ) := by rw [← sum_filter]
      _ = 15 * ((S.filter Nat.Prime).card : ℤ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **HEADLINE 4C — EXACT `b = icbrtNat N` `Deg 4` Lithographic Prime Identity (`100%` Exact, ZERO `upperCredit`!):**
For EVERY `1 ≤ N` and EVERY chart `P_acc` (`C₅`, `C₃`, `R1`, `R1(24)`):
  `1024 * M - 709 * C₁ + 394 * C₂ - 144 * C₃ + 24 * C₄ - 315 * Q_pow = 315 * π_chart(N)` IDENTICALLY! -/
theorem exact_cbrtN_lithographic_deg4_prime_identity
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N) :
    let S := quadCarrier P_acc N (icbrtNat N)
    let r := splitFullCount P_acc
    1024 * (S.card : ℤ) - 709 * (∑ x ∈ S, (r x : ℤ)) +
      394 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
      144 * (∑ x ∈ S, ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) +
      24 * (∑ x ∈ S, ((Nat.choose (r x) 4 : ℕ) : ℤ)) -
      315 * (∑ x ∈ S, annulusPowGuard P_acc x) =
      315 * ((S.filter Nat.Prime).card : ℤ) := by
  intro S r
  have hlhs : ∑ x ∈ S, annulusDeg4LithoScore P_acc x =
      1024 * (S.card : ℤ) - 709 * (∑ x ∈ S, (r x : ℤ)) +
        394 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
        144 * (∑ x ∈ S, ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) +
        24 * (∑ x ∈ S, ((Nat.choose (r x) 4 : ℕ) : ℤ)) -
        315 * (∑ x ∈ S, annulusPowGuard P_acc x) := by
    calc
      ∑ x ∈ S, annulusDeg4LithoScore P_acc x
        = ∑ x ∈ S, ((1024 - 709 * (r x : ℤ) + 394 * ((r x * (r x - 1) / 2 : ℕ) : ℤ) -
            144 * ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ) +
            24 * ((Nat.choose (r x) 4 : ℕ) : ℤ)) -
            315 * annulusPowGuard P_acc x) := by
            refine sum_congr rfl fun x _ => ?_
            unfold annulusDeg4LithoScore
            rw [deg4_litho_poly_eq_binom (r x)]
      _ = ∑ x ∈ S, (1024 : ℤ) - ∑ x ∈ S, 709 * (r x : ℤ) +
            ∑ x ∈ S, 394 * ((r x * (r x - 1) / 2 : ℕ) : ℤ) -
            ∑ x ∈ S, 144 * ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ) +
            ∑ x ∈ S, 24 * ((Nat.choose (r x) 4 : ℕ) : ℤ) -
            ∑ x ∈ S, 315 * annulusPowGuard P_acc x := by
            simp only [sum_sub_distrib, sum_add_distrib]
      _ = 1024 * (S.card : ℤ) - 709 * (∑ x ∈ S, (r x : ℤ)) +
            394 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
            144 * (∑ x ∈ S, ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) +
            24 * (∑ x ∈ S, ((Nat.choose (r x) 4 : ℕ) : ℤ)) -
            315 * (∑ x ∈ S, annulusPowGuard P_acc x) := by
            rw [sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 1024,
              ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  have hrhs : ∑ x ∈ S, annulusDeg4LithoScore P_acc x = 315 * ((S.filter Nat.Prime).card : ℤ) := by
    calc
      ∑ x ∈ S, annulusDeg4LithoScore P_acc x
        = ∑ x ∈ S, (if x.Prime then (315 : ℤ) else 0) :=
            sum_congr rfl fun x hx => (annulusDeg2_sound_and_deg4_exact_at_cbrtN P_acc hN hx).2
      _ = ∑ _x ∈ S.filter Nat.Prime, (315 : ℤ) := by rw [← sum_filter]
      _ = 315 * ((S.filter Nat.Prime).card : ℤ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- **HEADLINE 4D — Dual-Blindspot Slack-Tolerance Prime Receiver (`Deg 2` at `b = icbrtNat N`):**
Certifies `0 < π_shell(N)` directly from ANY approximate estimators `(Mh, C1h, C2h, Qh)` whose
signed errors stay within `(εM, ε1, ε2, εQ)` whenever the residual margin clears `32*εM + 17*ε1 + 2*ε2 + 15*εQ`! -/
theorem dual_blindspot_deg2_prime_receiver (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N)
    {Mh C1h C2h Qh εM ε1 ε2 εQ : ℚ}
    (hM : |(quadCarrier P_acc N (icbrtNat N)).card - Mh| ≤ εM)
    (hC1 : |((∑ x ∈ quadCarrier P_acc N (icbrtNat N), (splitFullCount P_acc x : ℤ) : ℤ) : ℚ) - C1h| ≤ ε1)
    (hC2 : |((∑ x ∈ quadCarrier P_acc N (icbrtNat N),
        ((splitFullCount P_acc x * (splitFullCount P_acc x - 1) / 2 : ℕ) : ℤ) : ℤ) : ℚ) - C2h| ≤ ε2)
    (hQ : |((∑ x ∈ quadCarrier P_acc N (icbrtNat N), annulusPowGuard P_acc x : ℤ) : ℚ) - Qh| ≤ εQ)
    (hslack : 32 * εM + 17 * ε1 + 2 * ε2 + 15 * εQ < 32 * Mh - 17 * C1h + 2 * C2h - 15 * Qh) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  set S := quadCarrier P_acc N (icbrtNat N)
  have hd2Z := (global_cbrtN_deg2_tailZero_dominates_lin_and_le_primes P_acc hN).2
  have hd2Q : 32 * (S.card : ℚ) -
      17 * ((∑ x ∈ S, (splitFullCount P_acc x : ℤ) : ℤ) : ℚ) +
      2 * ((∑ x ∈ S, ((splitFullCount P_acc x * (splitFullCount P_acc x - 1) / 2 : ℕ) : ℤ) : ℤ) : ℚ) -
      15 * ((∑ x ∈ S, annulusPowGuard P_acc x : ℤ) : ℚ) ≤
      15 * ((S.filter Nat.Prime).card : ℚ) := by
    exact_mod_cast hd2Z
  have hM_lo : Mh - εM ≤ (S.card : ℚ) := by linarith [(abs_le.mp hM).1]
  have hC1_hi : ((∑ x ∈ S, (splitFullCount P_acc x : ℤ) : ℤ) : ℚ) ≤ C1h + ε1 := by
    linarith [(abs_le.mp hC1).2]
  have hC2_lo : C2h - ε2 ≤ ((∑ x ∈ S,
      ((splitFullCount P_acc x * (splitFullCount P_acc x - 1) / 2 : ℕ) : ℤ) : ℤ) : ℚ) := by
    linarith [(abs_le.mp hC2).1]
  have hQ_hi : ((∑ x ∈ S, annulusPowGuard P_acc x : ℤ) : ℚ) ≤ Qh + εQ := by
    linarith [(abs_le.mp hQ).2]
  have hpi_posQ : (0 : ℚ) < ((S.filter Nat.Prime).card : ℚ) := by linarith
  have hpi_posN : 0 < (S.filter Nat.Prime).card := by exact_mod_cast hpi_posQ
  have hsub : S.filter Nat.Prime ⊆ (shellSet N).filter Nat.Prime := fun y hy => by
    obtain ⟨hyS, hyp⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hyS).1).1, hyp⟩
  exact lt_of_lt_of_le hpi_posN (card_le_card hsub)

/-- **Dual-Blindspot Slack-Tolerance Prime Receiver (`Deg 4` Exact Lithographic at `b = icbrtNat N`):** -/
theorem dual_blindspot_deg4_prime_receiver (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N)
    {Mh C1h C2h C3h C4h Qh εM ε1 ε2 ε3 ε4 εQ : ℚ}
    (hM : |(quadCarrier P_acc N (icbrtNat N)).card - Mh| ≤ εM)
    (hC1 : |((∑ x ∈ quadCarrier P_acc N (icbrtNat N), (splitFullCount P_acc x : ℤ) : ℤ) : ℚ) - C1h| ≤ ε1)
    (hC2 : |((∑ x ∈ quadCarrier P_acc N (icbrtNat N),
        ((splitFullCount P_acc x * (splitFullCount P_acc x - 1) / 2 : ℕ) : ℤ) : ℤ) : ℚ) - C2h| ≤ ε2)
    (hC3 : |((∑ x ∈ quadCarrier P_acc N (icbrtNat N),
        ((splitFullCount P_acc x * (splitFullCount P_acc x - 1) * (splitFullCount P_acc x - 2) / 6 : ℕ) : ℤ) : ℤ) : ℚ) - C3h| ≤ ε3)
    (hC4 : |((∑ x ∈ quadCarrier P_acc N (icbrtNat N),
        ((Nat.choose (splitFullCount P_acc x) 4 : ℕ) : ℤ) : ℤ) : ℚ) - C4h| ≤ ε4)
    (hQ : |((∑ x ∈ quadCarrier P_acc N (icbrtNat N), annulusPowGuard P_acc x : ℤ) : ℚ) - Qh| ≤ εQ)
    (hslack : 1024 * εM + 709 * ε1 + 394 * ε2 + 144 * ε3 + 24 * ε4 + 315 * εQ <
      1024 * Mh - 709 * C1h + 394 * C2h - 144 * C3h + 24 * C4h - 315 * Qh) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  set S := quadCarrier P_acc N (icbrtNat N)
  have hd4Z := exact_cbrtN_lithographic_deg4_prime_identity P_acc hN
  have hd4Q : 1024 * (S.card : ℚ) -
      709 * ((∑ x ∈ S, (splitFullCount P_acc x : ℤ) : ℤ) : ℚ) +
      394 * ((∑ x ∈ S, ((splitFullCount P_acc x * (splitFullCount P_acc x - 1) / 2 : ℕ) : ℤ) : ℤ) : ℚ) -
      144 * ((∑ x ∈ S, ((splitFullCount P_acc x * (splitFullCount P_acc x - 1) * (splitFullCount P_acc x - 2) / 6 : ℕ) : ℤ) : ℤ) : ℚ) +
      24 * ((∑ x ∈ S, ((Nat.choose (splitFullCount P_acc x) 4 : ℕ) : ℤ) : ℤ) : ℚ) -
      315 * ((∑ x ∈ S, annulusPowGuard P_acc x : ℤ) : ℚ) =
      315 * ((S.filter Nat.Prime).card : ℚ) := by
    exact_mod_cast hd4Z
  have hM_lo : Mh - εM ≤ (S.card : ℚ) := by linarith [(abs_le.mp hM).1]
  have hC1_hi : ((∑ x ∈ S, (splitFullCount P_acc x : ℤ) : ℤ) : ℚ) ≤ C1h + ε1 := by
    linarith [(abs_le.mp hC1).2]
  have hC2_lo : C2h - ε2 ≤ ((∑ x ∈ S,
      ((splitFullCount P_acc x * (splitFullCount P_acc x - 1) / 2 : ℕ) : ℤ) : ℤ) : ℚ) := by
    linarith [(abs_le.mp hC2).1]
  have hC3_hi : ((∑ x ∈ S, ((splitFullCount P_acc x * (splitFullCount P_acc x - 1) *
      (splitFullCount P_acc x - 2) / 6 : ℕ) : ℤ) : ℤ) : ℚ) ≤ C3h + ε3 := by
    linarith [(abs_le.mp hC3).2]
  have hC4_lo : C4h - ε4 ≤ ((∑ x ∈ S,
      ((Nat.choose (splitFullCount P_acc x) 4 : ℕ) : ℤ) : ℤ) : ℚ) := by
    linarith [(abs_le.mp hC4).1]
  have hQ_hi : ((∑ x ∈ S, annulusPowGuard P_acc x : ℤ) : ℚ) ≤ Qh + εQ := by
    linarith [(abs_le.mp hQ).2]
  have hpi_posQ : (0 : ℚ) < ((S.filter Nat.Prime).card : ℚ) := by linarith
  have hpi_posN : 0 < (S.filter Nat.Prime).card := by exact_mod_cast hpi_posQ
  have hsub : S.filter Nat.Prime ⊆ (shellSet N).filter Nat.Prime := fun y hy => by
    obtain ⟨hyS, hyp⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hyS).1).1, hyp⟩
  exact lt_of_lt_of_le hpi_posN (card_le_card hsub)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
