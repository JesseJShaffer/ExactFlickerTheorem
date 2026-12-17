import Goldbach.Research.LegendreFirstOwner.OuroborosReciprocalCollisionIdentity
import Goldbach.Research.LegendreFirstOwner.ReciprocalDyadicYTrimOpen

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b p x m L a d : ℕ}

/-!
# Exact-Species Lattice-Annulus Annihilator Tower, Screened Lag-Transposed `openBandEnergy` & Primitive Characters (`v3.69`)

Pure-discrete (`ℕ` / `ℤ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens)
formalization of the discrete core validated in `LegendreNeonPathsPart2Lab_v369`:

1. **Exact-Species Lattice-Annulus Annihilator Tower (ZERO `upperCredit` Scan!):**
   Let `r = splitFullCount P_acc x = 2 ^ (ω(x) - 1)` on `quadCarrier P_acc N b`,
   `Q_pow = #{x : r = 1 ∧ 1 < x2AbsorberAmp x}` (`#024` prime-power guard), and
   `M = ∑ 1`, `C₁ = ∑ r`, `C₂ = ∑ C(r, 2)`, `C₃ = ∑ C(r, 3)`.
   - **Level 1 (`annulusLinScore`, Universal ALL Cutoffs `b`):**
     `(2 - r) - I(r = 1 ∧ 1 < x2AbsorberAmp x)` sums to `2 * M - C₁ - Q_pow`, is unconditionally
     pointwise sound (`x.Prime → 1`, `¬ x.Prime → ≤ 0`) at EVERY cutoff `b`, and strictly dominates
     `v3.67`'s `C₁ - 2 * C₂` on every `r ≥ 4` (empirical `93.0%` at `√N` & `64.5%–67.6%` at `cbrt`).
   - **Level 2 (`annulusQuadScore`, UNCONDITIONAL EXACT `100%` Prime Identity at `s = Nat.sqrt N`):**
     Because `(Nat.sqrt N + 1) ^ 4 > N^2 + 2N` for EVERY `N ≥ 1`, every `x ∈ quadCarrier P_acc N N.sqrt`
     has `x.primeFactors.card ≤ 3` (`r ∈ {1, 2, 4}` ONLY!). Therefore
       `annulusQuadScore = (r - 2) * (r - 4) - 3 * I(r = 1 ∧ 1 < x2AbsorberAmp x)`
     equals **`if x.Prime then 3 else 0` IDENTICALLY**, yielding the exact global prime-counting law
       `8 * M - 5 * C₁ + 2 * C₂ - 3 * Q_pow = 3 * π_chart(N)`
     with ZERO `upperCredit` scan and ZERO `T₃` penalty (`v3.69-GUARD-LEG-02` records `(8-2)(8-4) = 24 > 0`
     below `√N`).
   - **Level 3 (`annulusCubScore`, Universal ALL Cutoffs `b` & Exact at `N^2 + 2N < (b+1)^5`):**
     `-(r - 2) * (r - 4) * (r - 8) - 21 * I(r = 1 ∧ 1 < x2AbsorberAmp x)` sums to
       `64 * M - 43 * C₁ + 22 * C₂ - 6 * C₃ - 21 * Q_pow`,
     is unconditionally pointwise sound (`≤ 21 * I(x.Prime)`) at EVERY cutoff `b` (`r ∈ {2,4,8} → 0`,
     `r ≥ 16 → < 0`), and is **100% EXACT (`= 21 * π_chart`)** whenever `N^2 + 2N < (b + 1)^5`!
2. **`#010/#013` Screened Cofactor-Slot Lag Transposition & Monotonicity (`openBandEnergy`):**
   For any screened slot subset `S ⊆ range m`, proves exact lag transposition
     `screenedOpenPairs2x L S = 2 * ∑ Δ ∈ Icc (L + 1) (m - 1), lagHitCount S Δ`,
   monotonicity `S₁ ⊆ S₂ → screenedOpenPairs2x L S₁ ≤ screenedOpenPairs2x L S₂`, and simultaneous
   tight upper bounds `≤ S.card * (S.card - 1)` AND `≤ yTrimOpenPairs2x L m`.
3. **Pure-`ℤ` Primitive Quadratic Characters `chi4Nat` (`C₅`) & `chi3Nat` (`C₃`):**
   Complete multiplicativity, `|chi_q n| ≤ 1`, sharp window partial-sum bound `|∑_{Ioc a b} chi_q| ≤ 1`
   (`3×` sharper than period-12 `chartSign`), and exact prime-acceptance bridges for `gaussAccept`/`eisenAccept`.
-/

-- ============================================================================
-- Section 1: Species Multiplicity Caps at `√N` (`ω ≤ 3`) and `N^(2/5)` (`ω ≤ 4`)
-- ============================================================================

/-- Pure-`ℕ` universal fourth-power shell exclusion: for EVERY `N : ℕ`,
`N^2 + 2N < (Nat.sqrt N + 1)^4` (so no `N.sqrt`-rough shell address can have `≥ 4` prime factors!). -/
theorem shell_upper_lt_succ_sqrt_pow_four (N : ℕ) :
    N * N + 2 * N < (Nat.sqrt N + 1) ^ 4 := by
  have hs : N < (Nat.sqrt N + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt N
  have hs1 : N + 1 ≤ (Nat.sqrt N + 1) ^ 2 := hs
  have hsq : (N + 1) ^ 2 ≤ ((Nat.sqrt N + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs1 2
  have hpow4 : ((Nat.sqrt N + 1) ^ 2) ^ 2 = (Nat.sqrt N + 1) ^ 4 := by ring
  nlinarith

/-- General `k`-factor upper bound on `b`-rough shell addresses: if `N^2 + 2N < (b + 1)^(k + 1)`,
then every `x ∈ bundleRows N b` has `x.primeFactors.card ≤ k`. -/
theorem bundleRows_card_primeFactors_le_of_pow_gt {k : ℕ}
    (hpow : N * N + 2 * N < (b + 1) ^ (k + 1)) (hx : x ∈ bundleRows N b) :
    x.primeFactors.card ≤ k := by
  obtain ⟨hs, hrough⟩ := mem_filter.mp hx
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hs
  have hx0 : x ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hlo).ne'
  have hprod_dvd : (∏ q ∈ x.primeFactors, q) ∣ x := Nat.prod_primeFactors_dvd x
  have hprod_le : (∏ q ∈ x.primeFactors, q) ≤ x :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hprod_dvd
  have hlower : (b + 1) ^ x.primeFactors.card ≤ ∏ q ∈ x.primeFactors, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun q hq => by
      obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      exact above_bank_iff.mp hrough q hqp hqd
  by_contra hgt
  have hge : k + 1 ≤ x.primeFactors.card := Nat.lt_of_not_ge hgt
  have hpow_le : (b + 1) ^ (k + 1) ≤ (b + 1) ^ x.primeFactors.card :=
    Nat.pow_le_pow_right (Nat.succ_pos b) hge
  linarith

/-- Every `x ∈ quadCarrier P_acc N (Nat.sqrt N)` (`1 ≤ N`) has at most `3` distinct prime factors,
so `splitFullCount P_acc x ∈ {1, 2, 4}` ONLY! -/
theorem quadCarrier_sqrt_card_primeFactors_le_three (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hx : x ∈ quadCarrier P_acc N N.sqrt) :
    x.primeFactors.card ≤ 3 :=
  bundleRows_card_primeFactors_le_of_pow_gt (shell_upper_lt_succ_sqrt_pow_four N)
    (mem_filter.mp hx).1

/-- Every `x ∈ quadCarrier P_acc N b` with `N^2 + 2N < (b + 1)^5` (in particular `b = ⌊N^(2/5)⌋`)
has at most `4` distinct prime factors, so `splitFullCount P_acc x ∈ {1, 2, 4, 8}` ONLY! -/
theorem quadCarrier_twoFifths_card_primeFactors_le_four (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hpow : N * N + 2 * N < (b + 1) ^ 5) (hx : x ∈ quadCarrier P_acc N b) :
    x.primeFactors.card ≤ 4 :=
  bundleRows_card_primeFactors_le_of_pow_gt hpow (mem_filter.mp hx).1

-- ============================================================================
-- Section 2: Exact-Species Lattice-Annulus Annihilator Tower (`Lin`, `Quad`, `Cub`)
-- ============================================================================

/-- `#024` prime-power absorber indicator (`1` iff `r = 1 ∧ 1 < x2AbsorberAmp x`, else `0`). -/
noncomputable def annulusPowGuard (P_acc : ℕ → Prop) [DecidablePred P_acc] (x : ℕ) : ℤ :=
  if splitFullCount P_acc x = 1 ∧ 1 < x2AbsorberAmp x then 1 else 0

/-- Level 1 (Universal ALL Cutoffs): linear lattice-annulus score `(2 - r) - Q_pow(x)`. -/
noncomputable def annulusLinScore (P_acc : ℕ → Prop) [DecidablePred P_acc] (x : ℕ) : ℤ :=
  (2 - (splitFullCount P_acc x : ℤ)) - annulusPowGuard P_acc x

/-- Level 2 (Exact `√N` Annihilator, ZERO `upperCredit`!): `(r - 2)(r - 4) - 3 * Q_pow(x)`. -/
noncomputable def annulusQuadScore (P_acc : ℕ → Prop) [DecidablePred P_acc] (x : ℕ) : ℤ :=
  ((splitFullCount P_acc x : ℤ) - 2) * ((splitFullCount P_acc x : ℤ) - 4) -
    3 * annulusPowGuard P_acc x

/-- Level 3 (Universal ALL Cutoffs & Exact at `N^(2/5)`): `-(r - 2)(r - 4)(r - 8) - 21 * Q_pow(x)`. -/
noncomputable def annulusCubScore (P_acc : ℕ → Prop) [DecidablePred P_acc] (x : ℕ) : ℤ :=
  -(((splitFullCount P_acc x : ℤ) - 2) * ((splitFullCount P_acc x : ℤ) - 4) *
      ((splitFullCount P_acc x : ℤ) - 8)) -
    21 * annulusPowGuard P_acc x

/-- Pure-`ℤ` algebraic expansion of `(r - 2)(r - 4)` in terms of `1, r, C(r, 2)`. -/
theorem quad_poly_eq_binom (r : ℕ) :
    ((r : ℤ) - 2) * ((r : ℤ) - 4) =
      8 - 5 * (r : ℤ) + 2 * ((r * (r - 1) / 2 : ℕ) : ℤ) := by
  have h2 := bare_quad_eq_cell_sub_two_pairs r
  linarith

/-- Pure-`ℤ` algebraic expansion of `-(r - 2)(r - 4)(r - 8)` in terms of `1, r, C(r, 2), C(r, 3)`. -/
theorem cub_poly_eq_binom (r : ℕ) :
    -((r : ℤ) - 2) * ((r : ℤ) - 4) * ((r : ℤ) - 8) =
      64 - 43 * (r : ℤ) + 22 * ((r * (r - 1) / 2 : ℕ) : ℤ) -
        6 * ((r * (r - 1) * (r - 2) / 6 : ℕ) : ℤ) := by
  have h2 := bare_quad_eq_cell_sub_two_pairs r
  have h6div : 6 ∣ r * (r - 1) * (r - 2) := by
    cases r with
    | zero => exact dvd_zero 6
    | succ k =>
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel]
        have h2d : 2 ∣ (j + 2) * (j + 1) * j := by
          rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨(t + t + 2) * (t + t + 1) * t, by ring⟩
          · rw [ht]; exact ⟨(2 * t + 3) * (t + 1) * (2 * t + 1), by ring⟩
        have h3d : 3 ∣ (j + 2) * (j + 1) * j := by
          set q := j / 3
          have hm3 : j % 3 < 3 := Nat.mod_lt j (by norm_num)
          have hdm : 3 * q + j % 3 = j := Nat.div_add_mod j 3
          cases hr : j % 3 with
          | zero =>
            have hj : j = 3 * q := by linarith
            rw [hj]; exact ⟨(3 * q + 2) * (3 * q + 1) * q, by ring⟩
          | succ r1 =>
            cases r1 with
            | zero =>
              have hj : j = 3 * q + 1 := by linarith
              rw [hj]; exact ⟨(q + 1) * (3 * q + 2) * (3 * q + 1), by ring⟩
            | succ r2 =>
              cases r2 with
              | zero =>
                have hj : j = 3 * q + 2 := by linarith
                rw [hj]; exact ⟨(3 * q + 4) * (q + 1) * (3 * q + 2), by ring⟩
              | succ r3 => exfalso; linarith
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2d h3d
  have h6eq : 6 * (r * (r - 1) * (r - 2) / 6) = r * (r - 1) * (r - 2) :=
    Nat.mul_div_cancel' h6div
  have h6Z : 6 * ((r * (r - 1) * (r - 2) / 6 : ℕ) : ℤ) =
      ((r * (r - 1) * (r - 2) : ℕ) : ℤ) := by exact_mod_cast h6eq
  rw [h6Z]
  cases r with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel] at h2 ⊢
      push_cast at h2 ⊢
      linarith

/-- Strict dominance of Level 1 (`2 - r`) over `v3.67`'s bare quadratic `r * (2 - r)` for ALL `r ≥ 1`
(equal at `r ∈ {1, 2}`, strictly stronger at every `r ≥ 3`!). -/
theorem annulusLin_dominates_bareQuad {r : ℕ} (hr : 1 ≤ r) :
    (r : ℤ) * (2 - (r : ℤ)) ≤ 2 - (r : ℤ) := by
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
  rcases eq_or_lt_of_le hr1 with h1 | hgt
  · rw [← h1]; norm_num
  · nlinarith

/-- **Level 1 Universal Pointwise Soundness (ALL Cutoffs `b`):**
on ANY `quadCarrier P_acc N b` (`1 ≤ N`), `annulusLinScore` equals `1` on primes and `≤ 0` on composites! -/
theorem annulusLinScore_pointwise_sound (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (hx : x ∈ quadCarrier P_acc N b) :
    (x.Prime → annulusLinScore P_acc x = 1) ∧
    (¬ x.Prime → annulusLinScore P_acc x ≤ 0) := by
  obtain ⟨hx1, _, hsf⟩ := splitFullCount_on_quadCarrier P_acc hN hx
  have hx_ge1 : 1 ≤ x := by linarith
  have hamp_iff : x2AbsorberAmp x = 1 ↔ Squarefree x :=
    (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).2.2
  have hamp_pos : 0 < x2AbsorberAmp x := by
    by_contra h0
    have ha0 : x2AbsorberAmp x = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
    have hmul := (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).1
    rw [ha0, mul_zero, mul_zero] at hmul; linarith
  constructor
  · intro hp
    have hr1 : splitFullCount P_acc x = 1 := by rw [hsf, hp.primeFactors, card_singleton]; norm_num
    have hamp1 : x2AbsorberAmp x = 1 := hamp_iff.mpr hp.squarefree
    unfold annulusLinScore annulusPowGuard
    rw [hr1, hamp1]; norm_num
  · intro hnp
    have hpos_pf : 1 ≤ x.primeFactors.card :=
      card_pos.mpr (Nat.nonempty_primeFactors.mpr hx1)
    rcases eq_or_lt_of_le hpos_pf with h1 | hge2
    · have hr1 : splitFullCount P_acc x = 1 := by rw [hsf, ← h1]; norm_num
      have hnsqf : ¬ Squarefree x := fun hsqf =>
        hnp ((prime_iff_card_primeFactors_one_and_squarefree hx1).mpr ⟨h1.symm, hsqf⟩)
      have hamp_gt : 1 < x2AbsorberAmp x :=
        lt_of_le_of_ne hamp_pos (Ne.symm (mt hamp_iff.mp hnsqf))
      unfold annulusLinScore annulusPowGuard
      simp only [hr1, hamp_gt, and_self, ↓reduceIte]
      norm_num
    · have h2le : 2 ≤ splitFullCount P_acc x := by
        rw [hsf]
        have hsub : 1 ≤ x.primeFactors.card - 1 := Nat.le_sub_of_add_le (by linarith)
        exact (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) hsub)
      have h2Z : (2 : ℤ) ≤ (splitFullCount P_acc x : ℤ) := by exact_mod_cast h2le
      have hg_nn : 0 ≤ annulusPowGuard P_acc x := by unfold annulusPowGuard; split_ifs <;> norm_num
      unfold annulusLinScore; linarith

/-- **Level 2 HEADLINE — Unconditional Exact Prime Identity at `s = Nat.sqrt N` (ZERO `upperCredit`!):**
for EVERY `1 ≤ N` and EVERY `x ∈ quadCarrier P_acc N N.sqrt`,
`annulusQuadScore P_acc x = if x.Prime then 3 else 0`! -/
theorem annulusQuadScore_exact_at_sqrt (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (hx : x ∈ quadCarrier P_acc N N.sqrt) :
    annulusQuadScore P_acc x = if x.Prime then 3 else 0 := by
  obtain ⟨hx1, _, hsf⟩ := splitFullCount_on_quadCarrier P_acc hN hx
  have hle3 : x.primeFactors.card ≤ 3 := quadCarrier_sqrt_card_primeFactors_le_three P_acc hx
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
    unfold annulusQuadScore annulusPowGuard
    rw [hr1, hamp1]; norm_num
  · simp only [hp, ↓reduceIte]
    rcases eq_or_lt_of_le hpos_pf with h1 | hge2
    · have hr1 : splitFullCount P_acc x = 1 := by rw [hsf, ← h1]; norm_num
      have hnsqf : ¬ Squarefree x := fun hsqf =>
        hp ((prime_iff_card_primeFactors_one_and_squarefree hx1).mpr ⟨h1.symm, hsqf⟩)
      have hamp_gt : 1 < x2AbsorberAmp x :=
        lt_of_le_of_ne hamp_pos (Ne.symm (mt hamp_iff.mp hnsqf))
      unfold annulusQuadScore annulusPowGuard
      simp only [hr1, hamp_gt, and_self, ↓reduceIte]
      norm_num
    · have h23 : x.primeFactors.card = 2 ∨ x.primeFactors.card = 3 := by
        cases hcard : x.primeFactors.card with
        | zero => linarith
        | succ k =>
          cases k with
          | zero => linarith
          | succ k2 =>
            cases k2 with
            | zero => exact Or.inl rfl
            | succ k3 =>
              cases k3 with
              | zero => exact Or.inr rfl
              | succ k4 => exfalso; linarith
      rcases h23 with h2 | h3
      · have hr2 : splitFullCount P_acc x = 2 := by rw [hsf, h2]; norm_num
        unfold annulusQuadScore annulusPowGuard
        rw [hr2]; norm_num
      · have hr4 : splitFullCount P_acc x = 4 := by rw [hsf, h3]; norm_num
        unfold annulusQuadScore annulusPowGuard
        rw [hr4]; norm_num

/-- **EXACT GLOBAL `√N` THIN-ANNULUS PRIME-COUNTING LAW (ZERO `upperCredit`, ZERO `T₃` LOSS!):**
for EVERY `1 ≤ N` and EVERY single chart `P_acc` (`C₅`, `C₃`, etc.):
`8 * M - 5 * C₁ + 2 * C₂ - 3 * Q_pow = 3 * π_chart(N)` identically! -/
theorem exact_sqrt_annulus_prime_identity (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N) :
    let S := quadCarrier P_acc N N.sqrt
    let r := splitFullCount P_acc
    8 * (S.card : ℤ) - 5 * (∑ x ∈ S, (r x : ℤ)) +
      2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
      3 * (∑ x ∈ S, annulusPowGuard P_acc x) =
      3 * ((S.filter Nat.Prime).card : ℤ) := by
  intro S r
  have hlhs : ∑ x ∈ S, annulusQuadScore P_acc x =
      8 * (S.card : ℤ) - 5 * (∑ x ∈ S, (r x : ℤ)) +
        2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
        3 * (∑ x ∈ S, annulusPowGuard P_acc x) := by
    calc
      ∑ x ∈ S, annulusQuadScore P_acc x
        = ∑ x ∈ S, ((8 - 5 * (r x : ℤ) + 2 * ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
            3 * annulusPowGuard P_acc x) := by
            refine sum_congr rfl fun x _ => ?_
            unfold annulusQuadScore
            rw [quad_poly_eq_binom (r x)]
      _ = ∑ x ∈ S, (8 : ℤ) - ∑ x ∈ S, 5 * (r x : ℤ) +
            ∑ x ∈ S, 2 * ((r x * (r x - 1) / 2 : ℕ) : ℤ) -
            ∑ x ∈ S, 3 * annulusPowGuard P_acc x := by
            simp only [sum_sub_distrib, sum_add_distrib]
      _ = 8 * (S.card : ℤ) - 5 * (∑ x ∈ S, (r x : ℤ)) +
            2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
            3 * (∑ x ∈ S, annulusPowGuard P_acc x) := by
            rw [sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 8, ← mul_sum, ← mul_sum, ← mul_sum]
  have hrhs : ∑ x ∈ S, annulusQuadScore P_acc x = 3 * ((S.filter Nat.Prime).card : ℤ) := by
    calc
      ∑ x ∈ S, annulusQuadScore P_acc x
        = ∑ x ∈ S, (if x.Prime then (3 : ℤ) else 0) :=
            sum_congr rfl fun x hx => annulusQuadScore_exact_at_sqrt P_acc hN hx
      _ = ∑ _x ∈ S.filter Nat.Prime, (3 : ℤ) := by rw [← sum_filter]
      _ = 3 * ((S.filter Nat.Prime).card : ℤ) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- Guardrail lock (`v3.69-GUARD-LEG-02`): Level 2 `(r - 2)(r - 4)` MUST stay at `b ≥ √N` because
at `ω = 4` (`r = 8`), `(8 - 2)(8 - 4) = +24 > 0` overpays composites. -/
theorem guard_v369_quad_overpays_at_omega4 :
    ((8 : ℤ) - 2) * ((8 : ℤ) - 4) = 24 ∧ (0 : ℤ) < 24 := by norm_num

/-- **Level 3 HEADLINE — Universal All-Cutoff Pointwise Soundness (ZERO `upperCredit`!):**
for EVERY `P_acc`, EVERY `1 ≤ N`, EVERY cutoff `b`, and EVERY `x ∈ quadCarrier P_acc N b`:
  - `x.Prime → annulusCubScore P_acc x = 21`,
  - `¬ x.Prime → annulusCubScore P_acc x ≤ 0`!
(Zero pointwise composite overpayments at ALL cutoffs — including `N^(2/5)`, `N^(7/19)`, and `icbrtNat N`!) -/
theorem annulusCubScore_pointwise_sound (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (hx : x ∈ quadCarrier P_acc N b) :
    (x.Prime → annulusCubScore P_acc x = 21) ∧
    (¬ x.Prime → annulusCubScore P_acc x ≤ 0) := by
  obtain ⟨hx1, _, hsf⟩ := splitFullCount_on_quadCarrier P_acc hN hx
  have hx_ge1 : 1 ≤ x := by linarith
  have hamp_iff : x2AbsorberAmp x = 1 ↔ Squarefree x :=
    (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).2.2
  have hamp_pos : 0 < x2AbsorberAmp x := by
    by_contra h0
    have ha0 : x2AbsorberAmp x = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
    have hmul := (x2Absorber_reconstruct_and_squarefree_iff hx_ge1).1
    rw [ha0, mul_zero, mul_zero] at hmul; linarith
  constructor
  · intro hp
    have hr1 : splitFullCount P_acc x = 1 := by rw [hsf, hp.primeFactors, card_singleton]; norm_num
    have hamp1 : x2AbsorberAmp x = 1 := hamp_iff.mpr hp.squarefree
    unfold annulusCubScore annulusPowGuard
    rw [hr1, hamp1]; norm_num
  · intro hnp
    have hpos_pf : 1 ≤ x.primeFactors.card :=
      card_pos.mpr (Nat.nonempty_primeFactors.mpr hx1)
    rcases eq_or_lt_of_le hpos_pf with h1 | hge2
    · have hr1 : splitFullCount P_acc x = 1 := by rw [hsf, ← h1]; norm_num
      have hnsqf : ¬ Squarefree x := fun hsqf =>
        hnp ((prime_iff_card_primeFactors_one_and_squarefree hx1).mpr ⟨h1.symm, hsqf⟩)
      have hamp_gt : 1 < x2AbsorberAmp x :=
        lt_of_le_of_ne hamp_pos (Ne.symm (mt hamp_iff.mp hnsqf))
      unfold annulusCubScore annulusPowGuard
      simp only [hr1, hamp_gt, and_self, ↓reduceIte]
      norm_num
    · have hg_nn : 0 ≤ annulusPowGuard P_acc x := by unfold annulusPowGuard; split_ifs <;> norm_num
      cases hcard : x.primeFactors.card with
      | zero => linarith
      | succ k =>
        cases k with
        | zero => linarith
        | succ k2 =>
          cases k2 with
          | zero =>
            have hr2 : splitFullCount P_acc x = 2 := by rw [hsf, hcard]; norm_num
            unfold annulusCubScore; rw [hr2]; push_cast; linarith
          | succ k3 =>
            cases k3 with
            | zero =>
              have hr4 : splitFullCount P_acc x = 4 := by rw [hsf, hcard]; norm_num
              unfold annulusCubScore; rw [hr4]; push_cast; linarith
            | succ k4 =>
              cases k4 with
              | zero =>
                have hr8 : splitFullCount P_acc x = 8 := by rw [hsf, hcard]; norm_num
                unfold annulusCubScore; rw [hr8]; push_cast; linarith
              | succ k5 =>
                have h16 : 16 ≤ splitFullCount P_acc x := by
                  rw [hsf, hcard]
                  have hge4 : 4 ≤ k5 + 4 := by linarith
                  exact (show 16 = 2 ^ 4 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) hge4)
                have h16Z : (16 : ℤ) ≤ (splitFullCount P_acc x : ℤ) := by exact_mod_cast h16
                unfold annulusCubScore
                have hprod : (0 : ℤ) ≤ ((splitFullCount P_acc x : ℤ) - 2) *
                    ((splitFullCount P_acc x : ℤ) - 4) * ((splitFullCount P_acc x : ℤ) - 8) :=
                  mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
                linarith

/-- **Level 3 Exact Prime Identity at `N^2 + 2N < (b + 1)^5` (e.g. `b = ⌊N^(2/5)⌋`):**
recovers `21 * I(x.Prime)` identically with ZERO `upperCredit`! -/
theorem annulusCubScore_exact_at_twoFifths (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (hpow : N * N + 2 * N < (b + 1) ^ 5) (hx : x ∈ quadCarrier P_acc N b) :
    annulusCubScore P_acc x = if x.Prime then 21 else 0 := by
  by_cases hp : x.Prime
  · simp only [hp, ↓reduceIte]; exact (annulusCubScore_pointwise_sound P_acc hN hx).1 hp
  · simp only [hp, ↓reduceIte]
    obtain ⟨hx1, _, hsf⟩ := splitFullCount_on_quadCarrier P_acc hN hx
    have hle4 := quadCarrier_twoFifths_card_primeFactors_le_four P_acc hpow hx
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
    cases hcard : x.primeFactors.card with
    | zero => linarith
    | succ k =>
      cases k with
      | zero =>
        have hr1 : splitFullCount P_acc x = 1 := by rw [hsf, hcard]; norm_num
        have hnsqf : ¬ Squarefree x := fun hsqf =>
          hp ((prime_iff_card_primeFactors_one_and_squarefree hx1).mpr ⟨hcard, hsqf⟩)
        have hamp_gt : 1 < x2AbsorberAmp x :=
          lt_of_le_of_ne hamp_pos (Ne.symm (mt hamp_iff.mp hnsqf))
        unfold annulusCubScore annulusPowGuard
        simp only [hr1, hamp_gt, and_self, ↓reduceIte]
        norm_num
      | succ k2 =>
        cases k2 with
        | zero =>
          have hr2 : splitFullCount P_acc x = 2 := by rw [hsf, hcard]; norm_num
          unfold annulusCubScore annulusPowGuard; rw [hr2]; norm_num
        | succ k3 =>
          cases k3 with
          | zero =>
            have hr4 : splitFullCount P_acc x = 4 := by rw [hsf, hcard]; norm_num
            unfold annulusCubScore annulusPowGuard; rw [hr4]; norm_num
          | succ k4 =>
            cases k4 with
            | zero =>
              have hr8 : splitFullCount P_acc x = 8 := by rw [hsf, hcard]; norm_num
              unfold annulusCubScore annulusPowGuard; rw [hr8]; norm_num
            | succ k5 => exfalso; linarith

/-- **Universal All-Cutoff Global Cubic Lattice-Annulus Prime Floor (ZERO `upperCredit`!):**
for EVERY `1 ≤ N`, EVERY chart `P_acc`, and EVERY cutoff `b`:
`64 * M - 43 * C₁ + 22 * C₂ - 6 * C₃ - 21 * Q_pow ≤ 21 * π_shell(N)`! -/
theorem global_cubic_annulus_le_21_primes (P_acc : ℕ → Prop) [DecidablePred P_acc] (hN : 1 ≤ N) :
    let S := quadCarrier P_acc N b
    let r := splitFullCount P_acc
    64 * (S.card : ℤ) - 43 * (∑ x ∈ S, (r x : ℤ)) +
      22 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
      6 * (∑ x ∈ S, ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) -
      21 * (∑ x ∈ S, annulusPowGuard P_acc x) ≤
      21 * (((shellSet N).filter Nat.Prime).card : ℤ) := by
  intro S r
  have hlhs : ∑ x ∈ S, annulusCubScore P_acc x =
      64 * (S.card : ℤ) - 43 * (∑ x ∈ S, (r x : ℤ)) +
        22 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
        6 * (∑ x ∈ S, ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) -
        21 * (∑ x ∈ S, annulusPowGuard P_acc x) := by
    calc
      ∑ x ∈ S, annulusCubScore P_acc x
        = ∑ x ∈ S, ((64 - 43 * (r x : ℤ) + 22 * ((r x * (r x - 1) / 2 : ℕ) : ℤ) -
            6 * ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) -
            21 * annulusPowGuard P_acc x) := by
            refine sum_congr rfl fun x _ => ?_
            unfold annulusCubScore
            have hcub := cub_poly_eq_binom (r x)
            linarith
      _ = ∑ x ∈ S, (64 : ℤ) - ∑ x ∈ S, 43 * (r x : ℤ) +
            ∑ x ∈ S, 22 * ((r x * (r x - 1) / 2 : ℕ) : ℤ) -
            ∑ x ∈ S, 6 * ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ) -
            ∑ x ∈ S, 21 * annulusPowGuard P_acc x := by
            simp only [sum_sub_distrib, sum_add_distrib]
      _ = 64 * (S.card : ℤ) - 43 * (∑ x ∈ S, (r x : ℤ)) +
            22 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
            6 * (∑ x ∈ S, ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) -
            21 * (∑ x ∈ S, annulusPowGuard P_acc x) := by
            rw [sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 64,
              ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  have hle : ∑ x ∈ S, annulusCubScore P_acc x ≤
      ∑ x ∈ S, (if x.Prime then (21 : ℤ) else 0) := by
    refine sum_le_sum fun x hx => ?_
    by_cases hp : x.Prime
    · simp only [hp, ↓reduceIte]; exact (annulusCubScore_pointwise_sound P_acc hN hx).1 hp |>.le
    · simp only [hp, ↓reduceIte]; exact (annulusCubScore_pointwise_sound P_acc hN hx).2 hp
  have hsub : S.filter Nat.Prime ⊆ (shellSet N).filter Nat.Prime := fun y hy => by
    obtain ⟨hyS, hyp⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hyS).1).1, hyp⟩
  have hcard : (S.filter Nat.Prime).card ≤ ((shellSet N).filter Nat.Prime).card :=
    card_le_card hsub
  have hsum_eq : ∑ x ∈ S, (if x.Prime then (21 : ℤ) else 0) =
      21 * ((S.filter Nat.Prime).card : ℤ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hcardZ : ((S.filter Nat.Prime).card : ℤ) ≤ (((shellSet N).filter Nat.Prime).card : ℤ) := by
    exact_mod_cast hcard
  linarith

/-- **Universal All-Cutoff Linear Lattice-Annulus Prime Receiver:**
`2 * M - C₁ - Q_pow > 0` at ANY cutoff `b` directly proves `0 < π_shell(N)`! -/
theorem legendre_prime_of_annulusLin_pos (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N)
    (hpos : 0 < 2 * ((quadCarrier P_acc N b).card : ℤ) -
      (∑ x ∈ quadCarrier P_acc N b, (splitFullCount P_acc x : ℤ)) -
      (∑ x ∈ quadCarrier P_acc N b, annulusPowGuard P_acc x)) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  set S := quadCarrier P_acc N b
  have hlhs : ∑ x ∈ S, annulusLinScore P_acc x =
      2 * (S.card : ℤ) - (∑ x ∈ S, (splitFullCount P_acc x : ℤ)) -
        (∑ x ∈ S, annulusPowGuard P_acc x) := by
    unfold annulusLinScore
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 2]
  have hle : ∑ x ∈ S, annulusLinScore P_acc x ≤ ((S.filter Nat.Prime).card : ℤ) := by
    calc
      ∑ x ∈ S, annulusLinScore P_acc x
        ≤ ∑ x ∈ S, (if x.Prime then (1 : ℤ) else 0) := by
            refine sum_le_sum fun x hx => ?_
            by_cases hp : x.Prime
            · simp only [hp, ↓reduceIte]; exact (annulusLinScore_pointwise_sound P_acc hN hx).1 hp |>.le
            · simp only [hp, ↓reduceIte]; exact (annulusLinScore_pointwise_sound P_acc hN hx).2 hp
      _ = ((S.filter Nat.Prime).card : ℤ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hsub : S.filter Nat.Prime ⊆ (shellSet N).filter Nat.Prime := fun y hy => by
    obtain ⟨hyS, hyp⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hyS).1).1, hyp⟩
  have hsubZ : ((S.filter Nat.Prime).card : ℤ) ≤ (((shellSet N).filter Nat.Prime).card : ℤ) := by
    exact_mod_cast card_le_card hsub
  have hcardZ : (0 : ℤ) < (((shellSet N).filter Nat.Prime).card : ℤ) := by linarith
  exact_mod_cast hcardZ

-- ============================================================================
-- Section 3: `#010/#013` Screened Cofactor-Slot Lag Transposition (`openBandEnergy`)
-- ============================================================================

/-- Ordered open pairs `(i, j)` in a screened cofactor-slot subset `S` with physical lag `|i - j| > L`. -/
def screenedOpenPairs2x (L : ℕ) (S : Finset ℕ) : ℕ :=
  ((S ×ˢ S).filter fun p => p.1 + L < p.2 ∨ p.2 + L < p.1).card

/-- Exact count of shifted pairs `(i, i + Δ)` both surviving inside screened slot set `S`. -/
def lagHitCount (S : Finset ℕ) (Δ : ℕ) : ℕ :=
  (S.filter fun i => i + Δ ∈ S).card

/-- Monotonicity under tighter `#010/#013` wheel/rough cofactor screening (`S₁ ⊆ S₂`):
certifies `actual ≤ √N-screened ≤ W13-screened ≤ W7-screened ≤ yTrim ≤ flat`! -/
theorem screenedOpenPairs2x_mono {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) (L : ℕ) :
    screenedOpenPairs2x L S₁ ≤ screenedOpenPairs2x L S₂ :=
  card_le_card (filter_subset_filter _ (product_subset_product hsub hsub))

/-- Simultaneous upper bound: for ANY screened slot subset `S ⊆ range m`:
  (1) `screenedOpenPairs2x L S ≤ S.card * (S.card - 1)` (pure off-diagonal cap), AND
  (2) `screenedOpenPairs2x L S ≤ yTrimOpenPairs2x L m` (monotone vs unscreened `yTrim`). -/
theorem screenedOpenPairs2x_le_offDiag_and_yTrim {S : Finset ℕ} (hsub : S ⊆ Finset.range m) (L : ℕ) :
    screenedOpenPairs2x L S ≤ S.card * (S.card - 1) ∧
    screenedOpenPairs2x L S ≤ yTrimOpenPairs2x L m := by
  constructor
  · have hsub_off : ((S ×ˢ S).filter fun p => p.1 + L < p.2 ∨ p.2 + L < p.1) ⊆ S.offDiag := by
      intro p hp
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      refine mem_offDiag.mpr ⟨h1, h2, ?_⟩
      intro heq
      rcases hlt with h | h <;> linarith
    have hcard := card_le_card hsub_off
    have hoff : S.offDiag.card = S.card * (S.card - 1) := by
      rw [offDiag_card]
      cases h : S.card with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        exact Nat.sub_eq_of_eq_add (by ring)
    exact hcard.trans_eq hoff
  · rw [← card_ordered_open_pairs_eq_yTrimOpenPairs2x L m]
    exact screenedOpenPairs2x_mono hsub L

/-- **HEADLINE — Exact Screened Lag-Transposition Identity:**
for ANY screened cofactor-slot subset `S ⊆ Finset.range m`,
`screenedOpenPairs2x L S = 2 * ∑ Δ ∈ Finset.Icc (L + 1) (m - 1), lagHitCount S Δ`! -/
theorem screenedOpenPairs2x_eq_two_mul_sum_lagHits {S : Finset ℕ} (hsub : S ⊆ Finset.range m) (L : ℕ) :
    screenedOpenPairs2x L S = 2 * ∑ Δ ∈ Finset.Icc (L + 1) (m - 1), lagHitCount S Δ := by
  unfold screenedOpenPairs2x
  set S_hi := (S ×ˢ S).filter fun p => p.1 + L < p.2
  set S_lo := (S ×ˢ S).filter fun p => p.2 + L < p.1
  have hunion :
      ((S ×ˢ S).filter fun p => p.1 + L < p.2 ∨ p.2 + L < p.1) = S_hi ∪ S_lo := by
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
  rw [hunion, card_union_of_disjoint hdisj, hsym, ← two_mul]
  congr 1
  have hfib : S_hi.card = ∑ Δ ∈ Finset.Icc (L + 1) (m - 1),
      (S_hi.filter fun p => p.2 - p.1 = Δ).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [mem_biUnion, mem_Icc, mem_filter]
      constructor
      · intro hp
        obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
        obtain ⟨_, h2⟩ := mem_product.mp hmem
        have h2m : p.2 < m := mem_range.mp (hsub h2)
        refine ⟨p.2 - p.1, ⟨Nat.le_sub_of_add_le (by linarith), ?_⟩, hp, rfl⟩
        exact (Nat.sub_le _ _).trans (Nat.le_sub_one_of_lt h2m)
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hfib]
  refine sum_congr rfl fun Δ hΔ => ?_
  unfold lagHitCount
  refine Finset.card_nbij (fun p => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hhi, hsub_eq⟩ := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨hmem, hlt⟩ := mem_filter.mp hhi
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    have hp12 : p.1 ≤ p.2 := by linarith
    have hadd : p.1 + Δ = p.2 := by rw [← hsub_eq, Nat.add_sub_cancel' hp12]
    exact mem_coe.mpr (mem_filter.mpr ⟨h1, hadd ▸ h2⟩)
  · intro p hp q hq heq
    obtain ⟨hhi_p, hsub_p⟩ := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨hhi_q, hsub_q⟩ := mem_filter.mp (mem_coe.mp hq)
    have hp12 : p.1 ≤ p.2 := by have := (mem_filter.mp hhi_p).2; linarith
    have hq12 : q.1 ≤ q.2 := by have := (mem_filter.mp hhi_q).2; linarith
    have h2eq : p.2 = q.2 := by
      have hp2 := Nat.add_sub_cancel' hp12
      have hq2 := Nat.add_sub_cancel' hq12
      rw [hsub_p] at hp2; rw [hsub_q] at hq2
      linarith
    exact Prod.ext heq h2eq
  · intro i hi
    obtain ⟨hiS, hiΔ⟩ := mem_filter.mp (mem_coe.mp hi)
    have hΔ1 : L + 1 ≤ Δ := (mem_Icc.mp hΔ).1
    refine ⟨(i, i + Δ), mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hiS, hiΔ⟩, by linarith⟩, Nat.add_sub_cancel_left i Δ⟩), rfl⟩

-- ============================================================================
-- Section 4: Pure-`ℤ` Primitive Quadratic Characters `chi4Nat` (`C₅`) & `chi3Nat` (`C₃`)
-- ============================================================================

/-- Primitive Dirichlet character `χ₄` mod `4` (`+1` at `1`, `-1` at `3`, `0` on evens). -/
def chi4Nat (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Primitive Dirichlet character `χ₃` mod `3` (`+1` at `1`, `-1` at `2`, `0` on multiples of `3`). -/
def chi3Nat (n : ℕ) : ℤ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- Boundedness `|χ₄(n)| ≤ 1` and `|χ₃(n)| ≤ 1`. -/
theorem abs_chi4Nat_le_one (n : ℕ) : |chi4Nat n| ≤ 1 := by
  unfold chi4Nat; split_ifs <;> norm_num

theorem abs_chi3Nat_le_one (n : ℕ) : |chi3Nat n| ≤ 1 := by
  unfold chi3Nat; split_ifs <;> norm_num

/-- Complete multiplicativity of `χ₄` on `ℕ`. -/
theorem chi4Nat_mul (a b : ℕ) : chi4Nat (a * b) = chi4Nat a * chi4Nat b := by
  unfold chi4Nat
  rw [Nat.mul_mod]
  have ha : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt b (by norm_num)
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

/-- Complete multiplicativity of `χ₃` on `ℕ`. -/
theorem chi3Nat_mul (a b : ℕ) : chi3Nat (a * b) = chi3Nat a * chi3Nat b := by
  unfold chi3Nat
  rw [Nat.mul_mod]
  have ha : a % 3 < 3 := Nat.mod_lt a (by norm_num)
  have hb : b % 3 < 3 := Nat.mod_lt b (by norm_num)
  interval_cases (a % 3) <;> interval_cases (b % 3) <;> norm_num

/-- Running partial-sum level of `χ₄` (`∈ {0, 1}`): `∑_{j=1}^n χ₄(j) = chi4Level n`. -/
def chi4Level (n : ℕ) : ℤ :=
  if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0

/-- Running partial-sum level of `χ₃` (`∈ {0, 1}`): `∑_{j=1}^n χ₃(j) = chi3Level n`. -/
def chi3Level (n : ℕ) : ℤ :=
  if n % 3 = 1 then 1 else 0

theorem sum_Icc_chi4Nat (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, chi4Nat j = chi4Level n := by
  induction n with
  | zero => simp [chi4Level]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
    unfold chi4Level chi4Nat
    rw [Nat.add_mod]
    have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    interval_cases (k % 4) <;> norm_num

theorem sum_Icc_chi3Nat (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, chi3Nat j = chi3Level n := by
  induction n with
  | zero => simp [chi3Level]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
    unfold chi3Level chi3Nat
    rw [Nat.add_mod]
    have hk : k % 3 < 3 := Nat.mod_lt k (by norm_num)
    interval_cases (k % 3) <;> norm_num

/-- **3× Sharper Primitive Window Partial-Sum Bound (`|∑_{Ioc a b} χ₄| ≤ 1`, vs `≤ 3` on `chartSign`!):** -/
theorem abs_sum_Ioc_chi4Nat_le_one (a b : ℕ) :
    |∑ j ∈ Finset.Ioc a b, chi4Nat j| ≤ 1 := by
  rcases le_or_gt a b with hab | hgt
  · have hadd : (∑ j ∈ Finset.Icc 1 a, chi4Nat j) + ∑ j ∈ Finset.Ioc a b, chi4Nat j =
        ∑ j ∈ Finset.Icc 1 b, chi4Nat j := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Finset.sum_Ioc_succ_top hk, ← add_assoc, ih]
    rw [sum_Icc_chi4Nat, sum_Icc_chi4Nat] at hadd
    have hdiff : ∑ j ∈ Finset.Ioc a b, chi4Nat j = chi4Level b - chi4Level a := by linarith
    rw [hdiff]
    unfold chi4Level; split_ifs <;> norm_num
  · rw [Finset.Ioc_eq_empty_of_le hgt.le, sum_empty]; norm_num

/-- **3× Sharper Primitive Window Partial-Sum Bound (`|∑_{Ioc a b} χ₃| ≤ 1`, vs `≤ 3` on `chartSign`!):** -/
theorem abs_sum_Ioc_chi3Nat_le_one (a b : ℕ) :
    |∑ j ∈ Finset.Ioc a b, chi3Nat j| ≤ 1 := by
  rcases le_or_gt a b with hab | hgt
  · have hadd : (∑ j ∈ Finset.Icc 1 a, chi3Nat j) + ∑ j ∈ Finset.Ioc a b, chi3Nat j =
        ∑ j ∈ Finset.Icc 1 b, chi3Nat j := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Finset.sum_Ioc_succ_top hk, ← add_assoc, ih]
    rw [sum_Icc_chi3Nat, sum_Icc_chi3Nat] at hadd
    have hdiff : ∑ j ∈ Finset.Ioc a b, chi3Nat j = chi3Level b - chi3Level a := by linarith
    rw [hdiff]
    unfold chi3Level; split_ifs <;> norm_num
  · rw [Finset.Ioc_eq_empty_of_le hgt.le, sum_empty]; norm_num

/-- Exact prime-acceptance bridge for Gaussian `C₅`: for every odd prime `p > 2`,
`1 + chi4Nat p = if gaussAccept p then 2 else 0`. -/
theorem one_add_chi4Nat_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    1 + chi4Nat p = if gaussAccept p then 2 else 0 := by
  have hodd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp |>.resolve_left (by linarith)
  have h42 : (p % 4) % 2 = 1 := by rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4)]; exact hodd
  have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hcases : ∀ k : ℕ, k < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      intro k hk; rcases k with _ | _ | _ | _ | _ <;> simp
      linarith
    rcases hcases (p % 4) hlt with h0 | h1 | h2 | h3
    · rw [h0] at h42; norm_num at h42
    · exact Or.inl h1
    · rw [h2] at h42; norm_num at h42
    · exact Or.inr h3
  unfold chi4Nat gaussAccept
  rcases h13 with h1 | h3
  · simp [h1]
  · simp [h3]

/-- Exact prime-acceptance bridge for Eisenstein `C₃`: for every prime `p > 3`,
`1 + chi3Nat p = if eisenAccept p then 2 else 0`. -/
theorem one_add_chi3Nat_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    1 + chi3Nat p = if eisenAccept p then 2 else 0 := by
  have hnd3 : p % 3 ≠ 0 := by
    intro h0
    have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd3
    linarith
  have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
  have h12 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hcases : ∀ k : ℕ, k < 3 → k = 0 ∨ k = 1 ∨ k = 2 := by
      intro k hk; rcases k with _ | _ | _ | _ <;> simp
      linarith
    rcases hcases (p % 3) hlt with h0 | h1 | h2
    · exact absurd h0 hnd3
    · exact Or.inl h1
    · exact Or.inr h2
  unfold chi3Nat eisenAccept
  rcases h12 with h1 | h2
  · simp [h1]
  · simp [h2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
