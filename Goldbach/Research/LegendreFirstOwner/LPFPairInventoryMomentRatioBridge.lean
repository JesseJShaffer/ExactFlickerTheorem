import Goldbach.Research.LegendreFirstOwner.DynamicWheelTwinLagAndAnnulusHeadroomBridge
import FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor
import Goldbach.Research.LegendreConicPairs.PairInventory
import Goldbach.Research.LemniscateOuroboros.OuroborosScaleInvariantProcession

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor

variable {N b x q u : ℕ}

/-!
# `#052` Disjoint-LPF `C₁ - M` Partition, Astra `PairInventory` (`2m = τ`), Squarorial `900`, & 2-Ray Bonferroni Lag Bridge (`v3.71.0`)

Pure discrete `ℕ` / `ℤ` / `ℚ` / `Finset` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` `Classical.` syntax).

Promotes the verified Phase-1 Option 2 discoveries from `V371_MomentRatioAndAnalyticStripLab`
(connecting `#052` `TimeDivisionGapMultiplexor`, Astra's `PairInventory`, `LemniscateOuroboros`,
and `DynamicWheelTwinLagAndAnnulusHeadroomBridge`):
  1. **Exact `#052` Disjoint-LPF First-Owner Partition of `C₁ - M` (`annulusC1_sub_M_eq_sum_tdm_lpf`):**
     Using `#052` `chiLPF` (`tdm_lpf_zero_crosstalk`, `tdm_lpf_sum_eq_one_of_ge_two`), proves the
     zero-double-counting partition of `C₁ - M` across disjoint prime owners `q ∈ (b, N² + 2N]`,
     paired with the exact cofactor doubling law `splitFullCount_cofactor_lpf_le_two_mul`
     (`r(q·u) = 2·r(u)` when `¬ q ∣ u` and `r(q·u) = r(u)` when `q ∣ u`).
  2. **High-LPF Pure-Semiprime Cutoff (`high_lpf_above_cbrt_card_primeFactors_le_two`):**
     For every `x ∈ quadCarrier P_acc N b` with `N² + 2N < x.minFac ^ 3` (`q > ∛(N² + 2N)`),
     proves `x.primeFactors.card ≤ 2` — ZERO triprimes (`ω ≥ 3`) exist above `N^(2/3)`!
  3. **Exact `√N` Headroom Conservation (`annulusLin_sqrt_eq_pi_sub_two_mul_triprimes`):**
     At `b = Nat.sqrt N`, proves identically:
       `2 * M - C₁ - Q_pow = π_chart - 2 * |{x ∈ Q : ω(x) = 3}|`,
     giving the sharp `2 * |ω=3| < π_chart` characterization of `C₁ + Q_pow < 2M`.
  4. **Astra `PairInventory` (`2m = τ`) Excess Bridge (`pairInventory_rail_excess_eq_trapezoid_hitCount`)
     & `LemniscateOuroboros` Scale-Recovery Coupling (`ouroboros_quadCarrier_den_recovery`).**
  5. **Squarorial `900 = (P₃#)²` 2nd-Timing Immunity (`squarorial_900_qpow_immune`).**
  6. **Exact 2-Ray Bonferroni Upper Bound (`twoRay_bonferroni_card_sdiff_biUnion_le`) & Formal
     `v3.71-GUARD-LEG-01` Product-Period Saturation Theorem (`guard_leg371_phase_blind_product_saturation`):**
     Breaks the phase-blind product-period wall (`W > span`) using ONLY individual prime rays `q`
     and pairwise intersections `q₁ * q₂`!
-/

-- ============================================================================
-- Section 1: `#052` Disjoint-LPF Cofactor Recurrence & Zero-Crosstalk Partition
-- ============================================================================

/-- Exact prime-factor cardinality step when dividing out `q = x.minFac`:
if `q ∣ u`, `primeFactors (q * u) = primeFactors u`; if `¬ q ∣ u`, it inserts `q`. -/
theorem card_primeFactors_mul_prime_cases {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (p * m).primeFactors.card =
      if p ∣ m then m.primeFactors.card else m.primeFactors.card + 1 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hm0 : m ≠ 0 := hm.ne'
  rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors]
  split_ifs with hdvd
  · have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩
    rw [Finset.singleton_union, Finset.insert_eq_of_mem hmem]
  · have hnot : p ∉ m.primeFactors := fun h => hdvd (Nat.mem_primeFactors.mp h).2.1
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot]

/-- **Exact Cofactor Doubling Law for `splitFullCount` Along `q = x.minFac` (`#052` + `#024`):**
for any `x = q * u` with `q.Prime`, `1 < u`, and `∀ r ∈ x.primeFactors, P_acc r`:
  - `q ∣ u` (`#024` square repeat at `q`): `splitFullCount P_acc (q * u) = splitFullCount P_acc u`
  - `¬ q ∣ u` (squarefree at `q`): `splitFullCount P_acc (q * u) = 2 * splitFullCount P_acc u`
In BOTH cases, `splitFullCount P_acc (q * u) ≤ 2 * splitFullCount P_acc u`. -/
theorem splitFullCount_mul_prime_cases (P_acc : ℕ → Prop) [DecidablePred P_acc]
    {p m : ℕ} (hp : p.Prime) (hm : 1 < m)
    (hacc : ∀ r ∈ (p * m).primeFactors, P_acc r) :
    splitFullCount P_acc (p * m) =
      (if p ∣ m then splitFullCount P_acc m else 2 * splitFullCount P_acc m) ∧
    splitFullCount P_acc (p * m) ≤ 2 * splitFullCount P_acc m := by
  have hm0 : 0 < m := lt_trans Nat.zero_lt_one hm
  have hpm1 : 1 < p * m := lt_of_lt_of_le hm (Nat.le_mul_of_pos_left m hp.pos)
  have hacc_m : ∀ r ∈ m.primeFactors, P_acc r := fun r hr => by
    apply hacc
    rw [Nat.primeFactors_mul hp.ne_zero hm0.ne']
    exact Finset.mem_union_right _ hr
  have hm_card_pos : 0 < m.primeFactors.card :=
    Finset.card_pos.mpr ⟨m.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm.ne', Nat.minFac_dvd m, hm0.ne'⟩⟩
  have hsf_pm : splitFullCount P_acc (p * m) = 2 ^ ((p * m).primeFactors.card - 1) := by
    unfold splitFullCount
    exact ite_eq_left_iff.mpr fun h => absurd ⟨hpm1, hacc⟩ h
  have hsf_m : splitFullCount P_acc m = 2 ^ (m.primeFactors.card - 1) := by
    unfold splitFullCount
    exact ite_eq_left_iff.mpr fun h => absurd ⟨hm, hacc_m⟩ h
  have hcard := card_primeFactors_mul_prime_cases hp hm0
  rw [hsf_pm, hsf_m, hcard]
  split_ifs with hdvd
  · refine ⟨rfl, ?_⟩
    have hnn : 0 ≤ 2 ^ (m.primeFactors.card - 1) := Nat.zero_le _
    linarith
  · have hsub : m.primeFactors.card + 1 - 1 = (m.primeFactors.card - 1) + 1 := by
      rw [Nat.add_sub_cancel, Nat.sub_add_cancel hm_card_pos]
    rw [hsub, pow_succ]
    exact ⟨by ring, le_of_eq (by ring)⟩

/-- Total cell count `C₁ = ∑_{x ∈ quadCarrier} splitFullCount P_acc x`. -/
noncomputable def annulusC1 (P_acc : ℕ → Prop) [DecidablePred P_acc] (N b : ℕ) : ℕ :=
  ∑ x ∈ quadCarrier P_acc N b, splitFullCount P_acc x

/-- Total carrier address count `M = (quadCarrier P_acc N b).card`. -/
def annulusM (P_acc : ℕ → Prop) [DecidablePred P_acc] (N b : ℕ) : ℕ :=
  (quadCarrier P_acc N b).card

/-- Total `#024` prime-power absorber count `Q_pow = ∑ annulusPowGuard`. -/
noncomputable def annulusQPow (P_acc : ℕ → Prop) [DecidablePred P_acc] (N b : ℕ) : ℤ :=
  ∑ x ∈ quadCarrier P_acc N b, annulusPowGuard P_acc x

/-- Exact global sum of Level-1 `annulusLinScore` equals `2 * M - C₁ - Q_pow`. -/
theorem sum_annulusLinScore_eq (P_acc : ℕ → Prop) [DecidablePred P_acc] (N b : ℕ) :
    ∑ x ∈ quadCarrier P_acc N b, annulusLinScore P_acc x =
      2 * (annulusM P_acc N b : ℤ) - (annulusC1 P_acc N b : ℤ) - annulusQPow P_acc N b := by
  unfold annulusLinScore annulusM annulusC1 annulusQPow
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  push_cast
  ring

/-- **`#052` Disjoint-LPF First-Owner Partition of `C₁ - M` (`chiLPF` Zero Crosstalk):**
every `x ∈ quadCarrier P_acc N b` (`1 ≤ N`) satisfies `2 ≤ x ≤ N² + 2N`, so `#052`
`tdm_lpf_sum_eq_one_of_ge_two` partitions the total excess `C₁ - M` across disjoint prime
owners `q ∈ (Icc 2 (N² + 2N)).filter Nat.Prime` with ZERO double-counting! -/
theorem annulusC1_sub_M_eq_sum_tdm_lpf (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) :
    (annulusC1 P_acc N b : ℤ) - (annulusM P_acc N b : ℤ) =
      ∑ q ∈ (Finset.Icc 2 (N * N + 2 * N)).filter Nat.Prime,
        ∑ x ∈ quadCarrier P_acc N b,
          chiLPF x q * ((splitFullCount P_acc x : ℤ) - 1) := by
  rw [Finset.sum_comm]
  unfold annulusC1 annulusM
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hIoc := (mem_filter.mp (mem_filter.mp hx).1).1
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
  have h2x : 2 ≤ x := by nlinarith
  have hsum1 : ∑ q ∈ (Finset.Icc 2 (N * N + 2 * N)).filter Nat.Prime, chiLPF x q = 1 := by
    have hpr : x.minFac.Prime := Nat.minFac_prime (by linarith)
    have hmem : x.minFac ∈ (Finset.Icc 2 (N * N + 2 * N)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, le_trans (Nat.minFac_le (by linarith)) hhi⟩, hpr⟩
    rw [Finset.sum_eq_single_of_mem x.minFac hmem]
    · simp [chiLPF, h2x]
    · intro q _ hne
      unfold chiLPF
      exact ite_eq_right_iff.mpr fun h => absurd h.2.symm hne
  rw [← Finset.sum_mul, hsum1, one_mul]

/-- Zero crosstalk between distinct LPF owners on every shell address (`#052` direct lift). -/
theorem annulus_lpf_zero_crosstalk {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) (x : ℕ) :
    chiLPF x p₁ * chiLPF x p₂ = 0 :=
  tdm_lpf_zero_crosstalk x p₁ p₂ hne

-- ============================================================================
-- Section 2: High-LPF Pure-Semiprime Cutoff (`q > ∛(N² + 2N)`) & Exact `√N` Identity
-- ============================================================================

/-- **High-LPF Pure-Semiprime Cutoff (`q > ∛(N² + 2N)`):**
if `x ∈ quadCarrier P_acc N b` has least prime factor `q = x.minFac` obeying `N² + 2N < q^3`,
then `x.primeFactors.card ≤ 2` — ZERO triprimes (`ω ≥ 3`) exist in `H_q^LPF` above `N^(2/3)`! -/
theorem high_lpf_above_cbrt_card_primeFactors_le_two (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hx : x ∈ quadCarrier P_acc N b) (hcube : N * N + 2 * N < x.minFac ^ 3) :
    x.primeFactors.card ≤ 2 := by
  have hIoc := (mem_filter.mp (mem_filter.mp hx).1).1
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hIoc
  have hx0 : x ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hlo).ne'
  have hprod_le : ∏ r ∈ x.primeFactors, r ≤ x :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) (Nat.prod_primeFactors_dvd x)
  have hmin_le : ∀ r ∈ x.primeFactors, x.minFac ≤ r := fun r hr => by
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.minFac_le_of_dvd hrp.two_le hrd
  have hpow_le_prod : x.minFac ^ x.primeFactors.card ≤ ∏ r ∈ x.primeFactors, r := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hmin_le
  by_contra hgt
  have h3 : 3 ≤ x.primeFactors.card := Nat.lt_of_not_ge hgt
  have hpos : 0 < x.minFac := Nat.minFac_pos x
  have h3le : x.minFac ^ 3 ≤ x.minFac ^ x.primeFactors.card := Nat.pow_le_pow_right hpos h3
  linarith

/-- **EXACT `√N` Headroom Conservation (`2M - C₁ - Q_pow = π_chart - 2·|ω=3|`):**
at `b = Nat.sqrt N`, because every `x ∈ quadCarrier P_acc N N.sqrt` has `ω(x) ∈ {1, 2, 3}`
(`splitFullCount ∈ {1, 2, 4}`), the Level-1 linear score `2M - C₁ - Q_pow` equals
`π_chart - 2 * |{x ∈ Q : x.primeFactors.card = 3}|` IDENTICALLY! -/
theorem annulusLin_sqrt_eq_pi_sub_two_mul_triprimes (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) :
    2 * (annulusM P_acc N N.sqrt : ℤ) - (annulusC1 P_acc N N.sqrt : ℤ) -
        (annulusQPow P_acc N N.sqrt : ℤ) =
      (((quadCarrier P_acc N N.sqrt).filter Nat.Prime).card : ℤ) -
        2 * (((quadCarrier P_acc N N.sqrt).filter (fun x => x.primeFactors.card = 3)).card : ℤ) := by
  rw [← sum_annulusLinScore_eq P_acc N N.sqrt]
  have hpi : (((quadCarrier P_acc N N.sqrt).filter Nat.Prime).card : ℤ) =
      ∑ x ∈ quadCarrier P_acc N N.sqrt, if x.Prime then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  have htri : (((quadCarrier P_acc N N.sqrt).filter (fun x => x.primeFactors.card = 3)).card : ℤ) =
      ∑ x ∈ quadCarrier P_acc N N.sqrt, if x.primeFactors.card = 3 then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  rw [hpi, htri, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hle3 : x.primeFactors.card ≤ 3 := quadCarrier_sqrt_card_primeFactors_le_three P_acc hx
  obtain ⟨hx1, _, hsf⟩ := splitFullCount_on_quadCarrier P_acc hN hx
  have hx_ge1 : 1 ≤ x := by linarith
  have hamp_iff : x2AbsorberAmp x = 1 ↔ Squarefree x :=
    (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).2.2
  have hamp_pos : 0 < x2AbsorberAmp x := by
    by_contra h0
    have ha0 : x2AbsorberAmp x = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
    have hmul := (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).1
    rw [ha0, mul_zero, mul_zero] at hmul; linarith
  have hcard_pos : 1 ≤ x.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx1)
  have hcases : x.primeFactors.card = 1 ∨ x.primeFactors.card = 2 ∨ x.primeFactors.card = 3 := by
    by_cases h1 : x.primeFactors.card = 1
    · exact Or.inl h1
    · by_cases h2 : x.primeFactors.card = 2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by
          have hge2 : 2 ≤ x.primeFactors.card := Nat.succ_le_of_lt (lt_of_le_of_ne hcard_pos (Ne.symm h1))
          have hge3 : 3 ≤ x.primeFactors.card := Nat.succ_le_of_lt (lt_of_le_of_ne hge2 (Ne.symm h2))
          exact le_antisymm hle3 hge3))
  unfold annulusLinScore annulusPowGuard
  rw [hsf]
  rcases hcases with hc1 | hc2 | hc3
  · rw [hc1]
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, show (1 : ℕ) ≠ 3 by norm_num, ↓reduceIte, mul_zero, sub_zero, true_and]
    by_cases hp : x.Prime
    · have hamp1 : x2AbsorberAmp x = 1 := hamp_iff.mpr hp.squarefree
      rw [hamp1]
      simp [hp]
    · have hnsqf : ¬ Squarefree x := fun hsqf =>
        hp ((prime_iff_card_primeFactors_one_and_squarefree hx1).mpr ⟨hc1, hsqf⟩)
      have hamp_gt : 1 < x2AbsorberAmp x :=
        lt_of_le_of_ne hamp_pos (Ne.symm (mt hamp_iff.mp hnsqf))
      simp [hp, hamp_gt]
  · rw [hc2]
    have hnp : ¬ x.Prime := fun hp => by
      have := hp.primeFactors; rw [this, Finset.card_singleton] at hc2; linarith
    simp [hnp]
  · rw [hc3]
    have hnp : ¬ x.Prime := fun hp => by
      have := hp.primeFactors; rw [this, Finset.card_singleton] at hc3; linarith
    simp [hnp]

/-- **Sharp `√N` Triprime-Comparison Prime Receiver:**
`C₁ + Q_pow < 2M` at `b = Nat.sqrt N` is EQUIVALENT to `2 * |ω=3| < π_chart`, and immediately
forces `0 < ((shellSet N).filter Nat.Prime).card`! -/
theorem legendre_prime_of_two_mul_triprimes_lt_pi (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N)
    (h : 2 * ((quadCarrier P_acc N N.sqrt).filter (fun x => x.primeFactors.card = 3)).card <
      ((quadCarrier P_acc N N.sqrt).filter Nat.Prime).card) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply legendre_prime_of_annulus_headroom P_acc (b := N.sqrt) hN
  have hid := annulusLin_sqrt_eq_pi_sub_two_mul_triprimes P_acc hN
  have hz : (0 : ℤ) < (((quadCarrier P_acc N N.sqrt).filter Nat.Prime).card : ℤ) -
      2 * (((quadCarrier P_acc N N.sqrt).filter (fun x => x.primeFactors.card = 3)).card : ℤ) := by
    have : (2 * ((quadCarrier P_acc N N.sqrt).filter (fun x => x.primeFactors.card = 3)).card : ℤ) <
        (((quadCarrier P_acc N N.sqrt).filter Nat.Prime).card : ℤ) := by exact_mod_cast h
    linarith
  have hhead_z : (annulusC1 P_acc N N.sqrt : ℤ) + annulusQPow P_acc N N.sqrt <
      2 * (annulusM P_acc N N.sqrt : ℤ) := by linarith
  unfold annulusC1 annulusQPow annulusM at hhead_z
  push_cast at hhead_z
  exact hhead_z

-- ============================================================================
-- Section 3: Astra `PairInventory` (`2m = τ`), `LemniscateOuroboros`, & Squarorial `900`
-- ============================================================================

/-- **Astra `PairInventory` Excess Sum Bridge (`2m = τ`):**
for ANY subset `S ⊆ fullRows N`, the total conic-cell excess `∑ (railCells N x).card - S.card`
equals the exact sum of `trapezoid_hitCount 6 N x` over `S`! -/
theorem pairInventory_rail_excess_eq_trapezoid_hitCount (S : Finset ℕ) (hS : S ⊆ fullRows N) :
    ∑ x ∈ S, (railCells N x).card =
      S.card + ∑ x ∈ S, trapezoid_hitCount 6 N x := by
  have h1 : ∑ x ∈ S, (railCells N x).card = ∑ x ∈ S, (trapezoid_hitCount 6 N x + 1) :=
    Finset.sum_congr rfl fun x hx => rail_total_hits (hS hx)
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_comm]

/-- **`LemniscateOuroboros` Scale-Recovery Coupling on `quadCarrier` (`#024` + All 4 Unit Rails):**
for EVERY `x ∈ quadCarrier P_acc N b` with `1 ≤ N`, `3 ≤ b`, and ANY unit-rail representation
`UnitRailForm x a c` (`a²+c²`, `a²+3c²`, `3c²-a²`), `x.Coprime 6` holds automatically, so
`ouroborosGammaEntry_exact_den_recovery` recovers the exact reduced denominator `x / g²`,
scale factor `g = Nat.gcd a c`, and primitivity equivalence `(den = x) ↔ a.Coprime c`! -/
theorem ouroboros_quadCarrier_den_recovery (P_acc : ℕ → Prop) [DecidablePred P_acc]
    {a c : ℕ} (hb : 3 ≤ b) (hx : x ∈ quadCarrier P_acc N b)
    (hform : UnitRailForm x a c) :
    let g := Nat.gcd a c
    (ouroborosGammaEntry x a c).den = x / g ^ 2 ∧
    (ouroborosGammaEntry x a c).den * g ^ 2 = x ∧
    ((ouroborosGammaEntry x a c).den = x ↔ a.Coprime c) := by
  have hIoc := (mem_filter.mp (mem_filter.mp hx).1).1
  have hrough := (mem_filter.mp (mem_filter.mp hx).1).2
  obtain ⟨hlo, _⟩ := mem_Ioc.mp hIoc
  have hxpos : 0 < x := by nlinarith
  have hndvd : ∀ p : ℕ, p.Prime → p ≤ 3 → ¬ p ∣ x := fun p hp hle hdvd => by
    have hgt := above_bank_iff.mp hrough p hp hdvd
    linarith
  have hcop2 : x.Coprime 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (hndvd 2 Nat.prime_two (by norm_num))).symm
  have hcop3 : x.Coprime 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (hndvd 3 Nat.prime_three (by norm_num))).symm
  have h6 : x.Coprime 6 := by
    have : (6 : ℕ) = 2 * 3 := by norm_num
    rw [this]
    exact hcop2.mul_right hcop3
  obtain ⟨h1, _, h3, h4, _⟩ := ouroborosGammaEntry_exact_den_recovery hxpos h6 hform
  exact ⟨h1, h3, h4⟩

/-- **Squarorial `W_sq = 900 = (P₃#)² = 2² · 3² · 5²` 2nd-Timing Immunity (Gem Vault #23):**
every `x ∈ quadCarrier P_acc N b` with `b ≥ 5` is strictly coprime to `900` (eliminating all
`2²`, `3²`, and `5²` square-power leaks identically). -/
theorem squarorial_900_qpow_immune (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : 5 ≤ b) (hx : x ∈ quadCarrier P_acc N b) :
    Nat.Coprime x 900 ∧ ¬ (4 ∣ x) ∧ ¬ (9 ∣ x) ∧ ¬ (25 ∣ x) := by
  have hrough := (mem_filter.mp (mem_filter.mp hx).1).2
  have hndvd : ∀ p : ℕ, p.Prime → p ≤ 5 → ¬ p ∣ x := fun p hp hle hdvd => by
    have hgt := above_bank_iff.mp hrough p hp hdvd
    linarith
  have h2 : ¬ 2 ∣ x := hndvd 2 Nat.prime_two (by norm_num)
  have h3 : ¬ 3 ∣ x := hndvd 3 Nat.prime_three (by norm_num)
  have h5 : ¬ 5 ∣ x := hndvd 5 Nat.prime_five (by norm_num)
  have hcop2 : Nat.Coprime x 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
  have hcop3 : Nat.Coprime x 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3 |>.symm
  have hcop5 : Nat.Coprime x 5 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5 |>.symm
  have h900 : (900 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 ^ 2 := by norm_num
  refine ⟨?_, fun h => h2 (dvd_trans (by norm_num : 2 ∣ 4) h),
      fun h => h3 (dvd_trans (by norm_num : 3 ∣ 9) h),
      fun h => h5 (dvd_trans (by norm_num : 5 ∣ 25) h)⟩
  rw [h900]
  exact ((hcop2.pow_right 2).mul_right (hcop3.pow_right 2)).mul_right (hcop5.pow_right 2)

-- ============================================================================
-- Section 4: Exact 2-Ray Bonferroni Lag Upper Bound & `v3.71-GUARD-LEG-01`
-- ============================================================================

/-- Pointwise pure-`ℤ` Bonferroni-2 kernel: for EVERY `m : ℕ`,
`if m = 0 then 1 else 0 ≤ 1 - m + m * (m - 1) / 2` (exact `= 0` for `m ∈ {1, 2}`, `≥ 1` for `m ≥ 3`!). -/
private theorem bonf2_pointwise_le (m : ℕ) :
    (if m = 0 then (1 : ℤ) else 0) ≤
      1 - (m : ℤ) + ((m.choose 2 : ℕ) : ℤ) := by
  cases m with
  | zero => norm_num
  | succ k =>
    cases k with
    | zero => norm_num
    | succ j =>
      have hchoose : ((j + 2).choose 2 : ℕ) = (j + 2) * (j + 1) / 2 := Nat.choose_two_right (j + 2)
      have h2 : 2 * ((j + 2).choose 2) = (j + 2) * (j + 1) := by
        rw [hchoose]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (j + 1) |>.two_dvd |> fun h => by
          simpa [Nat.mul_comm] using h)
      have h2z : 2 * (((j + 2).choose 2 : ℕ) : ℤ) = ((j : ℤ) + 2) * ((j : ℤ) + 1) := by
        exact_mod_cast h2
      have hsq : (0 : ℤ) ≤ (j : ℤ) * ((j : ℤ) + 1) := by positivity
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      linarith

/-- **Exact 2-Ray Bonferroni Survival Upper Bound (Breaks `v3.71-GUARD-LEG-01` Product Overflow!):**
for ANY universe `U : Finset α` and ANY finite family of strike sets `B : Fin k → Finset α`
(e.g. individual prime twin-admissible strike sets `B_q` where `q ≪ span` even when `∏ q ≫ span`),
  `|U \ ⋃ i, B i| ≤ |U| - ∑ i, |U ∩ B i| + ∑_{i < j}, |U ∩ B i ∩ B j|`! -/
theorem twoRay_bonferroni_card_sdiff_biUnion_le {α : Type*} [DecidableEq α] {k : ℕ}
    (U : Finset α) (B : Fin k → Finset α) :
    ((U \ (Finset.univ.biUnion B)).card : ℤ) ≤
      (U.card : ℤ) - (∑ i : Fin k, ((U ∩ B i).card : ℤ)) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
          ((U ∩ B p.1 ∩ B p.2).card : ℤ) := by
  let hitCount : α → ℕ := fun a => (Finset.univ.filter (fun i : Fin k => a ∈ B i)).card
  have hlhs : ((U \ (Finset.univ.biUnion B)).card : ℤ) =
      ∑ a ∈ U, if hitCount a = 0 then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
    congr 1
    congr 1
    ext a
    simp only [mem_sdiff, mem_biUnion, mem_univ, true_and, mem_filter, hitCount, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, not_exists, forall_const]
  have hs1 : (∑ i : Fin k, ((U ∩ B i).card : ℤ)) = ∑ a ∈ U, (hitCount a : ℤ) := by
    have hnat : ∑ i : Fin k, (U ∩ B i).card = ∑ a ∈ U, hitCount a := by
      simp_rw [Finset.card_eq_sum_ones]
      calc ∑ i : Fin k, ∑ _ ∈ U ∩ B i, 1
          = ∑ i : Fin k, ∑ a ∈ U, if a ∈ B i then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_ite_mem]
        _ = ∑ a ∈ U, ∑ i : Fin k, if a ∈ B i then 1 else 0 := Finset.sum_comm
        _ = ∑ a ∈ U, hitCount a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              simp [hitCount, Finset.sum_boole]
    exact_mod_cast hnat
  have hs2 :
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
          ((U ∩ B p.1 ∩ B p.2).card : ℤ)) =
        ∑ a ∈ U, (((hitCount a).choose 2 : ℕ) : ℤ) := by
    have hnat :
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin k × Fin k => pq.1 < pq.2),
          (U ∩ B p.1 ∩ B p.2).card =
        ∑ a ∈ U, (hitCount a).choose 2 := by
      let P := (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin k × Fin k => pq.1 < pq.2)
      calc ∑ p ∈ P, (U ∩ B p.1 ∩ B p.2).card
          = ∑ p ∈ P, ∑ a ∈ U, if a ∈ B p.1 ∧ a ∈ B p.2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
              congr 1
              ext a
              simp [mem_inter, mem_filter]
        _ = ∑ a ∈ U, ∑ p ∈ P, if a ∈ B p.1 ∧ a ∈ B p.2 then 1 else 0 := Finset.sum_comm
        _ = ∑ a ∈ U, (hitCount a).choose 2 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              let S := Finset.univ.filter (fun i : Fin k => a ∈ B i)
              have hP_card : (∑ p ∈ P, if a ∈ B p.1 ∧ a ∈ B p.2 then 1 else 0) =
                  ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.1 < pq.2)).card := by
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1
                ext ⟨i, j⟩
                simp [P, S, mem_filter, mem_product, and_comm]
              rw [hP_card]
              have h2 : 2 * ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.1 < pq.2)).card =
                  S.card * (S.card - 1) := by
                have hgt : ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.2 < pq.1)).card =
                    ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.1 < pq.2)).card := by
                  refine Finset.card_nbij (fun pq => (pq.2, pq.1)) ?_ ?_ ?_
                  · intro ⟨i, j⟩ hij
                    simp only [mem_coe, mem_filter, mem_product] at hij ⊢
                    exact ⟨⟨hij.1.2, hij.1.1⟩, hij.2⟩
                  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
                    cases h; rfl
                  · intro ⟨i, j⟩ hij
                    simp only [mem_coe, mem_filter, mem_product] at hij
                    exact ⟨(j, i), mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hij.1.2, hij.1.1⟩, hij.2⟩), rfl⟩
                have hoff : ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.1 ≠ pq.2)).card =
                    ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.1 < pq.2)).card +
                    ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.2 < pq.1)).card := by
                  rw [← Finset.card_union_of_disjoint]
                  · congr 1; ext ⟨i, j⟩
                    simp only [mem_filter, mem_union]
                    constructor
                    · rintro ⟨hm, hne⟩
                      rcases lt_or_gt_of_ne hne with h | h
                      · exact Or.inl ⟨hm, h⟩
                      · exact Or.inr ⟨hm, h⟩
                    · rintro (⟨hm, h⟩ | ⟨hm, h⟩)
                      · exact ⟨hm, ne_of_lt h⟩
                      · exact ⟨hm, ne_of_gt h⟩
                  · rw [Finset.disjoint_left]
                    intro ⟨i, j⟩ h1 h2
                    exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
                have hdiag : ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.1 = pq.2)).card = S.card := by
                  refine Finset.card_nbij (fun pq => pq.1) ?_ ?_ ?_
                  · intro ⟨i, j⟩ hij; exact (mem_product.mp (mem_filter.mp (mem_coe.mp hij)).1).1
                  · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
                    have e1 := (mem_filter.mp (mem_coe.mp h1)).2
                    have e2 := (mem_filter.mp (mem_coe.mp h2)).2
                    simp only at heq e1 e2
                    ext <;> simp [heq, ← e1, ← e2]
                  · intro i hi
                    exact ⟨(i, i), mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hi, hi⟩, rfl⟩), rfl⟩
                have htot : ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.1 ≠ pq.2)).card +
                    ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.1 = pq.2)).card =
                    (S ×ˢ S).card := by
                  rw [← Finset.card_union_of_disjoint]
                  · congr 1; ext ⟨i, j⟩; simp [mem_filter, mem_union]; tauto
                  · rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
                    exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
                rw [Finset.card_product, hdiag] at htot
                rw [hoff, hgt] at htot
                have hmul : S.card * S.card = S.card * (S.card - 1) + S.card := by
                  cases hc : S.card with
                  | zero => simp
                  | succ n => simp [Nat.mul_succ, add_comm]
                linarith
              have hch : S.card.choose 2 * 2 = S.card * (S.card - 1) := by
                rw [Nat.choose_two_right, Nat.mul_comm]
                exact Nat.mul_div_cancel' (by
                  cases hc : S.card with
                  | zero => simp
                  | succ n =>
                    have := Nat.even_mul_succ_self n
                    simpa [Nat.mul_comm] using this.two_dvd)
              change ((S ×ˢ S).filter (fun pq : Fin k × Fin k => pq.1 < pq.2)).card = S.card.choose 2
              linarith
    exact_mod_cast hnat
  rw [hlhs, hs1, hs2]
  have hu : (U.card : ℤ) = ∑ _ ∈ U, (1 : ℤ) := by simp
  rw [hu, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => bonf2_pointwise_le (hitCount a)

/-- **Formal `v3.71-GUARD-LEG-01` (Phase-Blind Product-Period Overflow Saturation):**
whenever the wheel period `W` exceeds the progression length `span` (`span < W`) AND
`span ≤ surv`, the phase-blind periodic bound `(span / W) * surv + min (span % W) surv`
collapses identically to `span` (ZERO tightening past `W > span`!). -/
theorem guard_leg371_phase_blind_product_saturation {span W surv : ℕ}
    (hlt : span < W) (hle : span ≤ surv) :
    (span / W) * surv + min (span % W) surv = span := by
  rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_mul, zero_add, min_eq_left hle]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
