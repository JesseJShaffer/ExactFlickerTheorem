module

public import Topologies.EuclideanFractionSignatures
public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge

@[expose] public section

open Topologies

/-!
# Module #151 — `FlickerWaveform.EuclideanAnchorBridge`

Stage 4 pure discrete (`ℕ / ℤ / ℚ`, `quarantined_rc = false`) bridge welding Stage 1 `#150`
(`Topologies.EuclideanFractionSignatures`) to Stage 4 Lighthouses `#036`
(`FactorialPrimorial_Anchor_Lighthouse`), `#037` (`SquariorialCuborial_Anchor_Lighthouse`),
and `#039` (`NumberLine_ObstructionDensity_Bisection`) with zero edits to `#001`–`#149`:

1. Binds `nativePrimeAt j := stageMaxPrime (j + 1)` directly to `#039`'s computable symbolic
   prime tower (`0` hardcoded tables), proving primality, strict monotonicity, and exact
   primorial/lighthouse equality (`primorialAnchor.prod m = stagePrimorial m = primorialLighthouse (stageMaxPrime m)`).
2. Instantiates `korialAnchorOf`, `primorialAnchor`, `korialAnchor`, `squareorialAnchor`,
   and `cuborialAnchor` as `#150` `AnchorSeq` carriers.
3. Exports all Stage 4 bridge laws `fp_ef01`–`fp_ef07` and `sc_ef01`–`sc_ef07`: exact
   next-prime recurrences, `k`-orial obstruction (`q^(k+1) ∣ cDen`) & `k`-power-free
   termination, predicted next-prime termination gates, primorial-to-factorial Kempner
   dominance, monotone `k`-orial lifting, and exact Stage 4 Lighthouse product equality.
-/

-- ============================================================================
-- 1. Native Symbolic Stage-4 Prime Enumerator (Bound Directly to `#039`)
-- ============================================================================

/-- 0-indexed native computable symbolic prime enumerator bound directly to `#039` (`2, 3, 5, 7, ...`). -/
def nativePrimeAt (j : ℕ) : ℕ :=
  NumberLine_ObstructionDensity_Bisection.stageMaxPrime (j + 1)

private theorem getLastD_append_singleton : ∀ (xs : List ℕ) (a d : ℕ),
    (xs ++ [a]).getLastD d = a
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: y :: ys, a, d => getLastD_append_singleton (y :: ys) a d

/-- Every `nativePrimeAt j` is prime (direct from `#039`). -/
theorem nativePrimeAt_prime (j : ℕ) : Nat.Prime (nativePrimeAt j) := by
  cases j with
  | zero => exact Nat.prime_two
  | succ k =>
      exact (NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
        (s := k + 1) (n := 2) (Nat.succ_pos k)).2.1

private theorem stagePrimeList_append_and_coprime (s : ℕ) (hs1 : 1 ≤ s) :
    NumberLine_ObstructionDensity_Bisection.stagePrimeList (s + 1) =
      NumberLine_ObstructionDensity_Bisection.stagePrimeList s ++
        [NumberLine_ObstructionDensity_Bisection.stageNextPrime s] ∧
    Nat.Coprime (NumberLine_ObstructionDensity_Bisection.stageNextPrime s)
      (NumberLine_ObstructionDensity_Bisection.stagePrimorial s) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, (Nat.sub_add_cancel hs1).symm⟩
  cases k with
  | zero =>
      refine ⟨rfl, ?_⟩
      change Nat.Coprime 3 2
      exact (Nat.coprime_primes (by norm_num) Nat.prime_two).mpr (by norm_num)
  | succ m =>
      have happ : NumberLine_ObstructionDensity_Bisection.stagePrimeList (m + 3) =
          NumberLine_ObstructionDensity_Bisection.stagePrimeList (m + 2) ++
            [NumberLine_ObstructionDensity_Bisection.stageNextPrime (m + 2)] := by
        obtain ⟨p, hp_eq⟩ : ∃ p, NumberLine_ObstructionDensity_Bisection.stagePrimeList (m + 3) =
            NumberLine_ObstructionDensity_Bisection.stagePrimeList (m + 2) ++ [p] := ⟨_, rfl⟩
        unfold NumberLine_ObstructionDensity_Bisection.stageNextPrime
          NumberLine_ObstructionDensity_Bisection.stageMaxPrime
        rw [hp_eq, getLastD_append_singleton]
      refine ⟨happ, ?_⟩
      set W := NumberLine_ObstructionDensity_Bisection.stagePrimorial (m + 2)
      set U_nonunit := (Topologies.ModularTopologies.unitResidueFinset W).erase 1
      have hp_def : NumberLine_ObstructionDensity_Bisection.stageNextPrime (m + 2) =
          if h : U_nonunit.Nonempty then U_nonunit.min' h else W + 1 := by
        unfold NumberLine_ObstructionDensity_Bisection.stageNextPrime
          NumberLine_ObstructionDensity_Bisection.stageMaxPrime
          NumberLine_ObstructionDensity_Bisection.stagePrimeList
        rw [getLastD_append_singleton]; rfl
      rw [hp_def]
      by_cases hU : U_nonunit.Nonempty
      · rw [dite_eq_left hU]
        exact (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.min'_mem U_nonunit hU)).2).2
      · rw [dite_eq_right hU]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left W)

private theorem stagePrimorial_step (s : ℕ) (hs1 : 1 ≤ s) :
    NumberLine_ObstructionDensity_Bisection.stagePrimorial (s + 1) =
      NumberLine_ObstructionDensity_Bisection.stagePrimorial s *
        NumberLine_ObstructionDensity_Bisection.stageNextPrime s := by
  unfold NumberLine_ObstructionDensity_Bisection.stagePrimorial
  rw [(stagePrimeList_append_and_coprime s hs1).1, List.prod_append, List.prod_singleton]

private theorem prime_le_stageMaxPrime_dvd_stagePrimorial :
    ∀ s : ℕ, 1 ≤ s →
      (∀ q : ℕ, Nat.Prime q → q ≤ NumberLine_ObstructionDensity_Bisection.stageMaxPrime s →
        q ∣ NumberLine_ObstructionDensity_Bisection.stagePrimorial s) ∧
      (NumberLine_ObstructionDensity_Bisection.stageMaxPrime s <
        NumberLine_ObstructionDensity_Bisection.stageNextPrime s) := by
  intro s hs1
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, (Nat.sub_add_cancel hs1).symm⟩
  induction k with
  | zero =>
      refine ⟨fun q hq hle => ?_, ?_⟩
      · have hq2 : q = 2 := le_antisymm hle hq.two_le
        subst hq2; exact dvd_refl 2
      · change 2 < 3; norm_num
  | succ m ih =>
      obtain ⟨_, _⟩ := ih (Nat.succ_pos m)
      have hdvd_cur : ∀ q : ℕ, Nat.Prime q →
          q ≤ NumberLine_ObstructionDensity_Bisection.stageMaxPrime (m + 2) →
          q ∣ NumberLine_ObstructionDensity_Bisection.stagePrimorial (m + 2) := by
        intro q hq hle
        rw [stagePrimorial_step (m + 1) (Nat.succ_pos m)]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact dvd_mul_left _ _
        · by_cases hd : q ∣ NumberLine_ObstructionDensity_Bisection.stagePrimorial (m + 1)
          · exact dvd_mul_of_dvd_left hd _
          · exfalso
            have hcop : Nat.Coprime q (NumberLine_ObstructionDensity_Bisection.stagePrimorial (m + 1)) :=
              hq.coprime_iff_not_dvd.mpr hd
            have hge := NumberLine_ObstructionDensity_Bisection.rough_prime_divisor_ge_q1
              (Nat.succ_pos m) hcop hq (dvd_refl q)
            exact Nat.not_lt_of_ge hge hlt
      refine ⟨hdvd_cur, ?_⟩
      by_contra hnotlt
      have hle : NumberLine_ObstructionDensity_Bisection.stageNextPrime (m + 2) ≤
          NumberLine_ObstructionDensity_Bisection.stageMaxPrime (m + 2) := Nat.le_of_not_gt hnotlt
      have hpr2 := (NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
        (s := m + 2) (n := 2) (Nat.succ_pos (m + 1))).2.1
      have hdvd2 := hdvd_cur _ hpr2 hle
      have hcop2 := (stagePrimeList_append_and_coprime (m + 2) (Nat.succ_pos (m + 1))).2
      exact hpr2.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hdvd2)

/-- Strict monotonicity of `nativePrimeAt` (`i < j → nativePrimeAt i < nativePrimeAt j`). -/
theorem nativePrimeAt_strictMono : ∀ {i j : ℕ}, i < j → nativePrimeAt i < nativePrimeAt j := by
  intro i j hij
  induction hij with
  | refl =>
      exact (prime_le_stageMaxPrime_dvd_stagePrimorial (i + 1) (Nat.succ_pos i)).2
  | @step m _ ih =>
      exact lt_trans ih (prime_le_stageMaxPrime_dvd_stagePrimorial (m + 1) (Nat.succ_pos m)).2

-- ============================================================================
-- 2. Stage 4 Anchor Constructors (`k`-orial, Primorial, Squareorial, Cuborial)
-- ============================================================================

/-- Generic `k`-orial `AnchorSeq` driven by any 0-indexed prime generator `primeSeq`. -/
def korialAnchorOf (primeSeq : ℕ → ℕ) (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j)) (k : ℕ) :
    EuclideanFractionSignatures.AnchorSeq where
  factor
    | 0 => 1
    | m + 1 => (primeSeq m) ^ k
  hpos
    | 0 => Nat.le_refl 1
    | m + 1 => Nat.one_le_pow k (primeSeq m) (Nat.Prime.pos (hPrime m))

/-- Primorial `AnchorSeq` (`k = 1`, `prod m = p_m#`) driven by `primeSeq`. -/
def primorialAnchorOf (primeSeq : ℕ → ℕ) (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j)) :
    EuclideanFractionSignatures.AnchorSeq :=
  korialAnchorOf primeSeq hPrime 1

/-- Canonical Stage 4 `k`-orial fraction anchor bound to `nativePrimeAt`. -/
def korialAnchor (k : ℕ) : EuclideanFractionSignatures.AnchorSeq :=
  korialAnchorOf nativePrimeAt nativePrimeAt_prime k

/-- Canonical Stage 4 primorial fraction anchor (`k = 1`, `prod m = stagePrimorial m`). -/
def primorialAnchor : EuclideanFractionSignatures.AnchorSeq :=
  primorialAnchorOf nativePrimeAt nativePrimeAt_prime

/-- Canonical Stage 4 squareorial fraction anchor (`k = 2`, `prod m = (stagePrimorial m)^2`). -/
def squareorialAnchor : EuclideanFractionSignatures.AnchorSeq :=
  korialAnchor 2

/-- Canonical Stage 4 cuborial fraction anchor (`k = 3`, `prod m = (stagePrimorial m)^3`). -/
def cuborialAnchor : EuclideanFractionSignatures.AnchorSeq :=
  korialAnchor 3

-- ============================================================================
-- 3. Native `ℕ` Helpers (Pure Structural Algebra, Zero Forbidden Tactics)
-- ============================================================================

private def stripPrimeFactor (q n : ℕ) (hq : 1 < q) (hn : 0 < n) : ℕ × ℕ :=
  if h : q ∣ n then
    have hpos : 0 < n / q :=
      Nat.div_pos (Nat.le_of_dvd hn h) (Nat.lt_trans Nat.zero_lt_one hq)
    let (e, rest) := stripPrimeFactor q (n / q) hq hpos
    (e + 1, rest)
  else
    (0, n)
termination_by n
decreasing_by exact Nat.div_lt_self hn hq

private theorem stripPrimeFactor_spec (q n : ℕ) (hq : 1 < q) (hn : 0 < n) :
    let res := stripPrimeFactor q n hq hn
    n = q ^ res.1 * res.2 ∧ ¬ (q ∣ res.2) ∧ 0 < res.2 := by
  unfold stripPrimeFactor
  by_cases h : q ∣ n
  · rw [dite_eq_left h]
    have hpos : 0 < n / q :=
      Nat.div_pos (Nat.le_of_dvd hn h) (Nat.lt_trans Nat.zero_lt_one hq)
    have ih := stripPrimeFactor_spec q (n / q) hq hpos
    refine ⟨?_, ih.2.1, ih.2.2⟩
    calc
      n = q * (n / q) := (Nat.mul_div_cancel' h).symm
      _ = q * (q ^ (stripPrimeFactor q (n / q) hq hpos).1 *
            (stripPrimeFactor q (n / q) hq hpos).2) := by rw [← ih.1]
      _ = (q ^ (stripPrimeFactor q (n / q) hq hpos).1 * q) *
            (stripPrimeFactor q (n / q) hq hpos).2 := by
            rw [← Nat.mul_assoc, Nat.mul_comm q (q ^ _)]
      _ = q ^ ((stripPrimeFactor q (n / q) hq hpos).1 + 1) *
            (stripPrimeFactor q (n / q) hq hpos).2 := by rw [Nat.pow_succ]
  · rw [dite_eq_right h]
    exact ⟨by rw [Nat.pow_zero, Nat.one_mul], h, hn⟩
termination_by n
decreasing_by exact Nat.div_lt_self hn hq

private theorem korialAnchorOf_factor_dvd_prod (primeSeq : ℕ → ℕ)
    (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j)) (k : ℕ) :
    ∀ {m j : ℕ}, j < m → (primeSeq j) ^ k ∣ (korialAnchorOf primeSeq hPrime k).prod m
  | 0, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | m + 1, j, hj => by
      simp only [EuclideanFractionSignatures.AnchorSeq.prod, korialAnchorOf]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · exact Nat.dvd_mul_right_of_dvd (korialAnchorOf_factor_dvd_prod primeSeq hPrime k hlt) _
      · rw [heq]; exact Nat.dvd_mul_left _ _

private theorem korialAnchorOf_not_dvd_of_gt (primeSeq : ℕ → ℕ)
    (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j)) (k q : ℕ) (hq : Nat.Prime q) :
    ∀ m : ℕ, (∀ j < m, primeSeq j < q) →
      ¬ (q ∣ (korialAnchorOf primeSeq hPrime k).prod m)
  | 0, _ => by
      simp only [EuclideanFractionSignatures.AnchorSeq.prod]
      exact Nat.Prime.not_dvd_one hq
  | m + 1, hlt => by
      simp only [EuclideanFractionSignatures.AnchorSeq.prod, korialAnchorOf]
      intro hdvd
      rcases hq.dvd_mul.mp hdvd with hdPrev | hdPow
      · exact korialAnchorOf_not_dvd_of_gt primeSeq hPrime k q hq m
          (fun j hj => hlt j (Nat.lt_succ_of_lt hj)) hdPrev
      · have hdP : q ∣ primeSeq m := hq.dvd_of_dvd_pow hdPow
        have hle : q ≤ primeSeq m := Nat.le_of_dvd (Nat.Prime.pos (hPrime m)) hdP
        exact Nat.not_lt_of_ge hle (hlt m (Nat.lt_succ_self m))

private theorem korialAnchorOf_power_ndvd (primeSeq : ℕ → ℕ)
    (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j))
    (hStrict : ∀ {i j : ℕ}, i < j → primeSeq i < primeSeq j)
    (k q : ℕ) (hq : Nat.Prime q) :
    ∀ m : ℕ, ¬ (q ^ (k + 1) ∣ (korialAnchorOf primeSeq hPrime k).prod m)
  | 0 => by
      simp only [EuclideanFractionSignatures.AnchorSeq.prod]
      intro hdvd
      have hdq : q ∣ 1 := Nat.dvd_trans (dvd_pow_self q (Nat.succ_ne_zero k)) hdvd
      exact hq.not_dvd_one hdq
  | m + 1 => by
      have hstep : (korialAnchorOf primeSeq hPrime k).prod (m + 1) =
          (korialAnchorOf primeSeq hPrime k).prod m * (primeSeq m) ^ k := rfl
      rw [hstep]
      intro hdvd
      by_cases heq : q = primeSeq m
      · have hPosPow : 0 < (primeSeq m) ^ k :=
          Nat.pow_pos (Nat.Prime.pos (hPrime m))
        have hqpow : q * (primeSeq m) ^ k = q ^ (k + 1) := by
          rw [← heq, Nat.mul_comm, ← Nat.pow_succ]
        have hdMul : q * (primeSeq m) ^ k ∣
            (korialAnchorOf primeSeq hPrime k).prod m * (primeSeq m) ^ k := by
          rw [hqpow]
          exact hdvd
        have hdPrev : q ∣ (korialAnchorOf primeSeq hPrime k).prod m :=
          (Nat.mul_dvd_mul_iff_right hPosPow).mp hdMul
        have hgt : ∀ j < m, primeSeq j < q := fun j hj => heq ▸ hStrict hj
        exact korialAnchorOf_not_dvd_of_gt primeSeq hPrime k q hq m hgt hdPrev
      · have hCop : Nat.Coprime q (primeSeq m) :=
          (Nat.coprime_primes hq (hPrime m)).mpr heq
        have hCopPow : Nat.Coprime (q ^ (k + 1)) ((primeSeq m) ^ k) :=
          (hCop.pow_left (k + 1)).pow_right k
        have hdPrev : q ^ (k + 1) ∣ (korialAnchorOf primeSeq hPrime k).prod m :=
          hCopPow.dvd_of_dvd_mul_right hdvd
        exact korialAnchorOf_power_ndvd primeSeq hPrime hStrict k q hq m hdPrev

private theorem korialAnchorOf_power_free_dvd_aux (primeSeq : ℕ → ℕ)
    (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j)) (k m : ℕ) :
    ∀ n : ℕ, 0 < n →
      (∀ q : ℕ, Nat.Prime q → q ∣ n → ∃ j < m, primeSeq j = q) →
      (∀ q : ℕ, Nat.Prime q → ¬ (q ^ (k + 1) ∣ n)) →
      n ∣ (korialAnchorOf primeSeq hPrime k).prod m := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn hCover hFree
  by_cases hn1 : n = 1
  · rw [hn1]; exact Nat.one_dvd _
  · set q := Nat.minFac n
    have hqPrime : Nat.Prime q := Nat.minFac_prime hn1
    have hqGt1 : 1 < q := hqPrime.one_lt
    have hqDvd : q ∣ n := Nat.minFac_dvd n
    set res := stripPrimeFactor q n hqGt1 hn
    set e := res.1
    set rest := res.2
    have hSpec := stripPrimeFactor_spec q n hqGt1 hn
    change n = q ^ e * rest ∧ ¬ (q ∣ rest) ∧ 0 < rest at hSpec
    rcases hSpec with ⟨hEq, hndvdRest, hRestPos⟩
    have hePos : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h0 | hpos
      · exfalso
        rw [h0, Nat.pow_zero, Nat.one_mul] at hEq
        exact hndvdRest (hEq ▸ hqDvd)
      · exact hpos
    have heLeK : e ≤ k := by
      rcases le_or_gt e k with hle | hgt
      · exact hle
      · exfalso
        have hdPow : q ^ (k + 1) ∣ q ^ e := Nat.pow_dvd_pow q hgt
        have hdN : q ^ (k + 1) ∣ n := hEq ▸ Nat.dvd_mul_right_of_dvd hdPow rest
        exact hFree q hqPrime hdN
    have hqeGt1 : 1 < q ^ e := by
      calc
        1 < q := hqGt1
        _ = q ^ 1 := (Nat.pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right (Nat.Prime.pos hqPrime) hePos
    have hRestLt : rest < n := by
      rw [hEq]
      calc
        rest = 1 * rest := (Nat.one_mul rest).symm
        _ < q ^ e * rest := Nat.mul_lt_mul_of_pos_right hqeGt1 hRestPos
    have hRestDvdN : rest ∣ n := ⟨q ^ e, by rw [Nat.mul_comm, ← hEq]⟩
    have hRestDvdP : rest ∣ (korialAnchorOf primeSeq hPrime k).prod m :=
      ih rest hRestLt hRestPos
        (fun r hr hdr => hCover r hr (Nat.dvd_trans hdr hRestDvdN))
        (fun r hr hdr => hFree r hr (Nat.dvd_trans hdr hRestDvdN))
    rcases hCover q hqPrime hqDvd with ⟨j, hjLt, hjEq⟩
    have hqkDvdP : q ^ k ∣ (korialAnchorOf primeSeq hPrime k).prod m := by
      rw [← hjEq]; exact korialAnchorOf_factor_dvd_prod primeSeq hPrime k hjLt
    have hqeDvdP : q ^ e ∣ (korialAnchorOf primeSeq hPrime k).prod m :=
      Nat.dvd_trans (Nat.pow_dvd_pow q heLeK) hqkDvdP
    have hCop : Nat.Coprime (q ^ e) rest :=
      (hqPrime.coprime_iff_not_dvd.mpr hndvdRest).pow_left e
    rw [hEq]
    exact hCop.mul_dvd_of_dvd_of_dvd hqeDvdP hRestDvdP

-- ============================================================================
-- 4. Stage 4 Primorial & Generic `k`-orial Bridge Theorems (`fp_ef01`–`fp_ef07`)
-- ============================================================================

/-- `fp_ef01`: Exact step recurrence explicitly exposing the predicted next prime `primeSeq m`. -/
theorem fp_ef01_primorialAnchor_prod_step (primeSeq : ℕ → ℕ)
    (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j)) (m : ℕ) :
    (primorialAnchorOf primeSeq hPrime).prod (m + 1) =
      (primorialAnchorOf primeSeq hPrime).prod m * primeSeq m := by
  simp only [EuclideanFractionSignatures.AnchorSeq.prod, primorialAnchorOf, korialAnchorOf, Nat.pow_one]

/-- `fp_ef02`: Power identity `korialAnchorOf.prod m = (primorialAnchorOf.prod m) ^ k`. -/
theorem fp_ef02_korial_prod_eq_primorial_pow (primeSeq : ℕ → ℕ)
    (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j)) (k m : ℕ) :
    (korialAnchorOf primeSeq hPrime k).prod m =
      ((primorialAnchorOf primeSeq hPrime).prod m) ^ k := by
  induction m with
  | zero => simp only [EuclideanFractionSignatures.AnchorSeq.prod, Nat.one_pow]
  | succ j ih =>
      change (korialAnchorOf primeSeq hPrime k).prod j * (primeSeq j) ^ k =
        ((primorialAnchorOf primeSeq hPrime).prod j * (primeSeq j) ^ 1) ^ k
      rw [Nat.pow_one, ih, Nat.mul_pow]

/-- `fp_ef03`: Unconditional `k`-orial non-termination if any prime `q` satisfies `q^(k+1) ∣ cDen`. -/
theorem fp_ef03_korial_power_obstruction (primeSeq : ℕ → ℕ)
    (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j))
    (hStrict : ∀ {i j : ℕ}, i < j → primeSeq i < primeSeq j)
    (k : ℕ) (x : EuclideanFractionSignatures.FractionPair) (q : ℕ) (hq : Nat.Prime q)
    (hdvdDen : q ^ (k + 1) ∣
      (EuclideanFractionSignatures.terminalConvergent
        (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen)
    (m : ℕ) :
    (EuclideanFractionSignatures.mixedRadixPlaceExec (korialAnchorOf primeSeq hPrime k) x m).rem ≠ 0 :=
  EuclideanFractionSignatures.ef20_anchor_power_obstruction (korialAnchorOf primeSeq hPrime k) x m q (k + 1)
    hdvdDen (korialAnchorOf_power_ndvd primeSeq hPrime hStrict k q hq m)

/-- `fp_ef04`: Exact `k`-orial termination whenever `cDen` is `k`-power-free and prime-covered by stage `m`. -/
theorem fp_ef04_korial_power_free_termination (primeSeq : ℕ → ℕ)
    (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j))
    (k m : ℕ) (x : EuclideanFractionSignatures.FractionPair)
    (hCover : ∀ q : ℕ, Nat.Prime q →
      q ∣ (EuclideanFractionSignatures.terminalConvergent
        (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen →
      ∃ j < m, primeSeq j = q)
    (hFree : ∀ q : ℕ, Nat.Prime q →
      ¬ (q ^ (k + 1) ∣ (EuclideanFractionSignatures.terminalConvergent
        (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen)) :
    (EuclideanFractionSignatures.mixedRadixPlaceExec (korialAnchorOf primeSeq hPrime k) x m).rem = 0 := by
  set cDen := (EuclideanFractionSignatures.terminalConvergent
    (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen
  have ⟨_, hv⟩ := EuclideanFractionSignatures.ef07_convergent_terminal_scale_preservation x
  change (EuclideanFractionSignatures.euclideanFractionSigExec x).scaleGcd * cDen = x.v at hv
  have hcDenPos : 0 < cDen := by
    rcases Nat.eq_zero_or_pos cDen with h0 | hpos
    · rw [h0, Nat.mul_zero] at hv; exact False.elim (Nat.ne_of_gt x.hv hv.symm)
    · exact hpos
  rw [EuclideanFractionSignatures.ef18_anchor_terminates_iff_dvd]
  exact korialAnchorOf_power_free_dvd_aux primeSeq hPrime k m cDen hcDenPos hCover hFree

/-- `fp_ef05`: Predicted next-prime gate: terminating at `m + 1` forces `primeSeq m ∣ cDen`. -/
theorem fp_ef05_nextPrime_termination_gate (primeSeq : ℕ → ℕ)
    (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j))
    (k m : ℕ) (x : EuclideanFractionSignatures.FractionPair)
    (hNotBefore : (EuclideanFractionSignatures.mixedRadixPlaceExec
      (korialAnchorOf primeSeq hPrime k) x m).rem ≠ 0)
    (hTermNow : (EuclideanFractionSignatures.mixedRadixPlaceExec
      (korialAnchorOf primeSeq hPrime k) x (m + 1)).rem = 0) :
    primeSeq m ∣ (EuclideanFractionSignatures.terminalConvergent
      (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen := by
  set cDen := (EuclideanFractionSignatures.terminalConvergent
    (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen
  rw [ne_eq, EuclideanFractionSignatures.ef18_anchor_terminates_iff_dvd] at hNotBefore
  rw [EuclideanFractionSignatures.ef18_anchor_terminates_iff_dvd] at hTermNow
  change ¬ (cDen ∣ (korialAnchorOf primeSeq hPrime k).prod m) at hNotBefore
  change cDen ∣ (korialAnchorOf primeSeq hPrime k).prod m * (primeSeq m) ^ k at hTermNow
  by_cases hdvd : primeSeq m ∣ cDen
  · exact hdvd
  · exfalso
    have hCop : Nat.Coprime cDen ((primeSeq m) ^ k) :=
      ((Nat.Prime.coprime_iff_not_dvd (hPrime m)).mpr hdvd).symm.pow_right k
    exact hNotBefore (hCop.dvd_of_dvd_mul_right hTermNow)

/-- `fp_ef06`: Primorial-to-factorial dominance (`p_m# ∣ N!`) and Kempner depth bound `K(cDen) ≤ N`. -/
theorem fp_ef06_primorial_dvd_factorial_and_kempner_dom (primeSeq : ℕ → ℕ)
    (hPrime : ∀ j : ℕ, Nat.Prime (primeSeq j))
    (hStrict : ∀ {i j : ℕ}, i < j → primeSeq i < primeSeq j)
    (m N : ℕ) (hBound : ∀ j < m, primeSeq j ≤ N) :
    (primorialAnchorOf primeSeq hPrime).prod m ∣ Nat.factorial N ∧
    ∀ x : EuclideanFractionSignatures.FractionPair,
      (EuclideanFractionSignatures.mixedRadixPlaceExec (primorialAnchorOf primeSeq hPrime) x m).rem = 0 →
      EuclideanFractionSignatures.kempnerDepthExec
        (EuclideanFractionSignatures.terminalConvergent
          (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen ≤ N := by
  have hDvdFact : ∀ r : ℕ, (∀ j < r, primeSeq j ≤ N) →
      (primorialAnchorOf primeSeq hPrime).prod r ∣ Nat.factorial N := by
    intro r
    induction r with
    | zero => intro _; simp only [EuclideanFractionSignatures.AnchorSeq.prod]; exact Nat.one_dvd _
    | succ s ih =>
        intro hB
        rw [fp_ef01_primorialAnchor_prod_step]
        have hdPrev : (primorialAnchorOf primeSeq hPrime).prod s ∣ Nat.factorial N :=
          ih (fun j hj => hB j (Nat.lt_succ_of_lt hj))
        have hdCur : primeSeq s ∣ Nat.factorial N :=
          Nat.dvd_factorial (Nat.Prime.pos (hPrime s)) (hB s (Nat.lt_succ_self s))
        have hndvd : ¬ (primeSeq s ∣ (primorialAnchorOf primeSeq hPrime).prod s) :=
          korialAnchorOf_not_dvd_of_gt primeSeq hPrime 1 (primeSeq s) (hPrime s) s
            (fun j hj => hStrict hj)
        have hCop : Nat.Coprime ((primorialAnchorOf primeSeq hPrime).prod s) (primeSeq s) :=
          ((Nat.Prime.coprime_iff_not_dvd (hPrime s)).mpr hndvd).symm
        exact hCop.mul_dvd_of_dvd_of_dvd hdPrev hdCur
  have hMain := hDvdFact m hBound
  refine ⟨hMain, ?_⟩
  intro x hZero
  rw [EuclideanFractionSignatures.ef18_anchor_terminates_iff_dvd] at hZero
  have hcFact : (EuclideanFractionSignatures.terminalConvergent
      (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen ∣ Nat.factorial N :=
    Nat.dvd_trans hZero hMain
  have ⟨_, hmin, _⟩ := EuclideanFractionSignatures.ef19_factorial_always_terminates_at_kempner x
  rcases le_or_gt
      (EuclideanFractionSignatures.kempnerDepthExec
        (EuclideanFractionSignatures.terminalConvergent
          (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen) N with
    hle | hgt
  · exact hle
  · exfalso
    have hFactZero : (EuclideanFractionSignatures.mixedRadixPlaceExec
        EuclideanFractionSignatures.factorialAnchor x N).rem = 0 := by
      rw [EuclideanFractionSignatures.ef18_anchor_terminates_iff_dvd,
        EuclideanFractionSignatures.factorialAnchor_prod]
      exact hcFact
    exact hmin N hgt hFactZero

/-- `fp_ef07`: Direct 1-line specialization of `#150` `FD-1`–`FD-3` and Euclidean Bridge to `primorialAnchor`. -/
theorem fp_ef07_primorial_fd_specialization (x : EuclideanFractionSignatures.FractionPair) (m : ℕ) :
    let P := EuclideanFractionSignatures.mixedRadixPlaceExec primorialAnchor x m
    let S := EuclideanFractionSignatures.signedQRPairExec ((primorialAnchor.prod m : ℤ) * x.u) x.v
    ((P.rem : ℤ) = (((primorialAnchor.prod m : ℤ) * x.u) % (x.v : ℤ))) ∧
    ((primorialAnchor.prod m : ℤ) * x.u = P.partialNum * (x.v : ℤ) + (P.rem : ℤ)) ∧
    (P.partialNum = S.quot ∧ P.rem = S.rem) ∧
    ((EuclideanFractionSignatures.euclideanFractionSigExec x).scaleGcd ∣ P.rem) :=
  ⟨EuclideanFractionSignatures.ef11_mixedRadix_fd1_rem_eq_scaled_mod primorialAnchor x m,
   EuclideanFractionSignatures.ef12_mixedRadix_fd2_exact_identity primorialAnchor x m,
   EuclideanFractionSignatures.ef13_mixedRadix_fd3_eq_signedQR primorialAnchor x m,
   EuclideanFractionSignatures.ef16_bridge_gcd_divides_rem primorialAnchor x m⟩

-- ============================================================================
-- 5. Stage 4 Squareorial / Cuborial & Lighthouse Weld (`sc_ef01`–`sc_ef07`)
-- ============================================================================

/-- `sc_ef01`: Step recurrences explicitly exposing predicted next-prime powers `(p_m)^2` and `(p_m)^3`. -/
theorem sc_ef01_squareorial_cuborial_prod_steps (m : ℕ) :
    squareorialAnchor.prod (m + 1) = squareorialAnchor.prod m * (nativePrimeAt m) ^ 2 ∧
    cuborialAnchor.prod (m + 1) = cuborialAnchor.prod m * (nativePrimeAt m) ^ 3 :=
  ⟨rfl, rfl⟩

/-- `sc_ef02`: Exact power links back to `primorialAnchor`: `(p_m#)^2` and `(p_m#)^3`. -/
theorem sc_ef02_squareorial_cuborial_pow_identities (m : ℕ) :
    squareorialAnchor.prod m = (primorialAnchor.prod m) ^ 2 ∧
    cuborialAnchor.prod m = (primorialAnchor.prod m) ^ 3 :=
  ⟨fp_ef02_korial_prod_eq_primorial_pow nativePrimeAt nativePrimeAt_prime 2 m,
   fp_ef02_korial_prod_eq_primorial_pow nativePrimeAt nativePrimeAt_prime 3 m⟩

/-- `sc_ef03`: Squareorial (`k = 2`) obstruction (`q^3 ∣ cDen`) and sufficiency (`v_q(cDen) ≤ 2`). -/
theorem sc_ef03_squareorial_termination_laws (x : EuclideanFractionSignatures.FractionPair) :
    (∀ (q : ℕ), Nat.Prime q →
      q ^ 3 ∣ (EuclideanFractionSignatures.terminalConvergent
        (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen →
      ∀ m : ℕ, (EuclideanFractionSignatures.mixedRadixPlaceExec squareorialAnchor x m).rem ≠ 0) ∧
    (∀ m : ℕ,
      (∀ q : ℕ, Nat.Prime q →
        q ∣ (EuclideanFractionSignatures.terminalConvergent
          (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen →
        ∃ j < m, nativePrimeAt j = q) →
      (∀ q : ℕ, Nat.Prime q →
        ¬ (q ^ 3 ∣ (EuclideanFractionSignatures.terminalConvergent
          (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen)) →
      (EuclideanFractionSignatures.mixedRadixPlaceExec squareorialAnchor x m).rem = 0) :=
  ⟨fun q hq hdvd m =>
      fp_ef03_korial_power_obstruction nativePrimeAt nativePrimeAt_prime
        nativePrimeAt_strictMono 2 x q hq hdvd m,
   fun m hCover hFree =>
      fp_ef04_korial_power_free_termination nativePrimeAt nativePrimeAt_prime
        2 m x hCover hFree⟩

/-- `sc_ef04`: Cuborial (`k = 3`) obstruction (`q^4 ∣ cDen`) and sufficiency (`v_q(cDen) ≤ 3`). -/
theorem sc_ef04_cuborial_termination_laws (x : EuclideanFractionSignatures.FractionPair) :
    (∀ (q : ℕ), Nat.Prime q →
      q ^ 4 ∣ (EuclideanFractionSignatures.terminalConvergent
        (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen →
      ∀ m : ℕ, (EuclideanFractionSignatures.mixedRadixPlaceExec cuborialAnchor x m).rem ≠ 0) ∧
    (∀ m : ℕ,
      (∀ q : ℕ, Nat.Prime q →
        q ∣ (EuclideanFractionSignatures.terminalConvergent
          (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen →
        ∃ j < m, nativePrimeAt j = q) →
      (∀ q : ℕ, Nat.Prime q →
        ¬ (q ^ 4 ∣ (EuclideanFractionSignatures.terminalConvergent
          (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen)) →
      (EuclideanFractionSignatures.mixedRadixPlaceExec cuborialAnchor x m).rem = 0) :=
  ⟨fun q hq hdvd m =>
      fp_ef03_korial_power_obstruction nativePrimeAt nativePrimeAt_prime
        nativePrimeAt_strictMono 3 x q hq hdvd m,
   fun m hCover hFree =>
      fp_ef04_korial_power_free_termination nativePrimeAt nativePrimeAt_prime
        3 m x hCover hFree⟩

/-- `sc_ef05`: Next-prime activation gates for `squareorialAnchor` and `cuborialAnchor`. -/
theorem sc_ef05_squareorial_cuborial_nextPrime_gates (m : ℕ)
    (x : EuclideanFractionSignatures.FractionPair) :
    ((EuclideanFractionSignatures.mixedRadixPlaceExec squareorialAnchor x m).rem ≠ 0 →
      (EuclideanFractionSignatures.mixedRadixPlaceExec squareorialAnchor x (m + 1)).rem = 0 →
      nativePrimeAt m ∣ (EuclideanFractionSignatures.terminalConvergent
        (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen) ∧
    ((EuclideanFractionSignatures.mixedRadixPlaceExec cuborialAnchor x m).rem ≠ 0 →
      (EuclideanFractionSignatures.mixedRadixPlaceExec cuborialAnchor x (m + 1)).rem = 0 →
      nativePrimeAt m ∣ (EuclideanFractionSignatures.terminalConvergent
        (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen) :=
  ⟨fp_ef05_nextPrime_termination_gate nativePrimeAt nativePrimeAt_prime 2 m x,
   fp_ef05_nextPrime_termination_gate nativePrimeAt nativePrimeAt_prime 3 m x⟩

/-- `sc_ef06`: Monotone `k`-orial lifting (`kLo ≤ kHi`, covering `primorial → squareorial → cuborial`). -/
theorem sc_ef06_korial_monotone_termination (kLo kHi m : ℕ) (hle : kLo ≤ kHi)
    (x : EuclideanFractionSignatures.FractionPair)
    (hTermLo : (EuclideanFractionSignatures.mixedRadixPlaceExec (korialAnchor kLo) x m).rem = 0) :
    (EuclideanFractionSignatures.mixedRadixPlaceExec (korialAnchor kHi) x m).rem = 0 := by
  rw [EuclideanFractionSignatures.ef18_anchor_terminates_iff_dvd] at hTermLo ⊢
  unfold korialAnchor at hTermLo ⊢
  rw [fp_ef02_korial_prod_eq_primorial_pow] at hTermLo
  rw [fp_ef02_korial_prod_eq_primorial_pow]
  exact Nat.dvd_trans hTermLo (Nat.pow_dvd_pow _ hle)

private theorem primorialAnchor_prod_eq_stagePrimorial (m : ℕ) :
    primorialAnchor.prod m = NumberLine_ObstructionDensity_Bisection.stagePrimorial m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [primorialAnchor, fp_ef01_primorialAnchor_prod_step]
      change primorialAnchor.prod k * NumberLine_ObstructionDensity_Bisection.stageMaxPrime (k + 1) =
        NumberLine_ObstructionDensity_Bisection.stagePrimorial (k + 1)
      cases k with
      | zero => rfl
      | succ r =>
          rw [ih, stagePrimorial_step (r + 1) (Nat.succ_pos r)]
          rfl

private theorem stagePrimorial_eq_primorialLighthouse {m : ℕ} (hm1 : 1 ≤ m) :
    NumberLine_ObstructionDensity_Bisection.stagePrimorial m =
      FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse
        (NumberLine_ObstructionDensity_Bisection.stageMaxPrime m) := by
  have h1 : NumberLine_ObstructionDensity_Bisection.stagePrimorial m ∣
      FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse
        (NumberLine_ObstructionDensity_Bisection.stageMaxPrime m) := by
    rw [← primorialAnchor_prod_eq_stagePrimorial]
    have hDvd : ∀ r : ℕ, r ≤ m →
        primorialAnchor.prod r ∣ FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse
          (NumberLine_ObstructionDensity_Bisection.stageMaxPrime m) := by
      intro r hr
      induction r with
      | zero => exact Nat.one_dvd _
      | succ s ih =>
          rw [primorialAnchor, fp_ef01_primorialAnchor_prod_step]
          have hprev := ih (Nat.le_of_succ_le hr)
          have hps_pr : Nat.Prime (nativePrimeAt s) := nativePrimeAt_prime s
          have hps_le : nativePrimeAt s ≤ NumberLine_ObstructionDensity_Bisection.stageMaxPrime m := by
            rcases Nat.lt_or_eq_of_le hr with hlt | heq
            · have hlt2 : s + 1 < m - 1 + 1 := by rw [Nat.sub_add_cancel hm1]; exact hlt
              have hlt' : s < m - 1 := Nat.lt_of_add_lt_add_right hlt2
              have hmono := nativePrimeAt_strictMono hlt'
              unfold nativePrimeAt at hmono ⊢
              rw [Nat.sub_add_cancel hm1] at hmono
              exact Nat.le_of_lt hmono
            · unfold nativePrimeAt; rw [heq]
          have hps_dvd : nativePrimeAt s ∣ FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse
              (NumberLine_ObstructionDensity_Bisection.stageMaxPrime m) :=
            (PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff
              hps_pr).mpr hps_le
          have hndvd : ¬ (nativePrimeAt s ∣ primorialAnchor.prod s) :=
            korialAnchorOf_not_dvd_of_gt nativePrimeAt nativePrimeAt_prime 1
              (nativePrimeAt s) hps_pr s (fun j hj => nativePrimeAt_strictMono hj)
          have hCop : Nat.Coprime (primorialAnchor.prod s) (nativePrimeAt s) :=
            (hps_pr.coprime_iff_not_dvd.mpr hndvd).symm
          exact hCop.mul_dvd_of_dvd_of_dvd hprev hps_dvd
    exact hDvd m (Nat.le_refl m)
  have h2 : FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse
      (NumberLine_ObstructionDensity_Bisection.stageMaxPrime m) ∣
      NumberLine_ObstructionDensity_Bisection.stagePrimorial m := by
    unfold FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse
      PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
    have hfin : ∀ S : Finset ℕ,
        (∀ p ∈ S, Nat.Prime p ∧ p ∣ NumberLine_ObstructionDensity_Bisection.stagePrimorial m) →
        (∏ p ∈ S, p) ∣ NumberLine_ObstructionDensity_Bisection.stagePrimorial m := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
          intro hS
          rw [Finset.prod_insert ha]
          have ⟨ha_pr, ha_dvd⟩ := hS a (Finset.mem_insert_self a t)
          have ht_dvd := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
            refine Nat.Coprime.prod_right fun p hp => ?_
            have hp_pr := (hS p (Finset.mem_insert_of_mem hp)).1
            exact (Nat.coprime_primes ha_pr hp_pr).mpr fun heq => ha (heq ▸ hp)
          exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd
    apply hfin
    intro p hp
    obtain ⟨hp_le, hp_pr⟩ :=
      PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hp
    exact ⟨hp_pr, (prime_le_stageMaxPrime_dvd_stagePrimorial m hm1).1 p hp_pr hp_le⟩
  exact Nat.dvd_antisymm h1 h2

/-- `sc_ef07`: Exact identity welding `#150` Stage 4 fraction anchors directly to `#039` `stagePrimorial`
    and `#036`/`#037` Lighthouses (`primorialLighthouse`, `squareorialLighthouse`, `cuborialLighthouse`). -/
theorem sc_ef07_anchor_prod_eq_stage_and_lighthouses (m : ℕ) :
    primorialAnchor.prod m = NumberLine_ObstructionDensity_Bisection.stagePrimorial m ∧
    squareorialAnchor.prod m = (NumberLine_ObstructionDensity_Bisection.stagePrimorial m) ^ 2 ∧
    cuborialAnchor.prod m = (NumberLine_ObstructionDensity_Bisection.stagePrimorial m) ^ 3 ∧
    (1 ≤ m →
      primorialAnchor.prod m = FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse
        (NumberLine_ObstructionDensity_Bisection.stageMaxPrime m) ∧
      squareorialAnchor.prod m = SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse
        (NumberLine_ObstructionDensity_Bisection.stageMaxPrime m) ∧
      cuborialAnchor.prod m = SquariorialCuborial_Anchor_Lighthouse.cuborialLighthouse
        (NumberLine_ObstructionDensity_Bisection.stageMaxPrime m)) := by
  have hP := primorialAnchor_prod_eq_stagePrimorial m
  have ⟨hSq, hCb⟩ := sc_ef02_squareorial_cuborial_pow_identities m
  refine ⟨hP, hSq.trans (by rw [hP]), hCb.trans (by rw [hP]), fun hm1 => ?_⟩
  have hL := stagePrimorial_eq_primorialLighthouse hm1
  refine ⟨hP.trans hL, ?_, ?_⟩
  · rw [hSq, hP, hL]; rfl
  · rw [hCb, hP, hL]; rfl

-- ============================================================================
-- 5. Compressed Chebyshev Anchor `L_m = lcm(1..m)` as a `#150` `AnchorSeq`
-- ============================================================================

/-- Cumulative compressed LCM anchor `L_0 = 1`, `L_{m+1} = lcm(L_m, m + 1) = lcm(1..m+1)`. -/
def lcmAnchorNat : ℕ → ℕ
  | 0 => 1
  | m + 1 => Nat.lcm (lcmAnchorNat m) (m + 1)

theorem lcmAnchorNat_pos : ∀ m : ℕ, 0 < lcmAnchorNat m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.lcm_pos (lcmAnchorNat_pos m) (Nat.succ_pos m)

theorem lcmAnchorNat_dvd_succ (m : ℕ) : lcmAnchorNat m ∣ lcmAnchorNat (m + 1) :=
  Nat.dvd_lcm_left (lcmAnchorNat m) (m + 1)

/-- Incremental step factor of the compressed LCM anchor: `L_{m+1} / L_m` (`= p` at prime powers `p^k`, `1` otherwise). -/
def lcmAnchorStep : ℕ → ℕ
  | 0 => 1
  | m + 1 => lcmAnchorNat (m + 1) / lcmAnchorNat m

theorem lcmAnchorStep_pos : ∀ m : ℕ, 1 ≤ lcmAnchorStep m
  | 0 => Nat.le_refl 1
  | m + 1 => by
      unfold lcmAnchorStep
      have hpos : 0 < lcmAnchorNat m := lcmAnchorNat_pos m
      have hle : lcmAnchorNat m ≤ lcmAnchorNat (m + 1) :=
        Nat.le_of_dvd (lcmAnchorNat_pos (m + 1)) (lcmAnchorNat_dvd_succ m)
      exact Nat.div_pos hle hpos

/-- Canonical `#150` `AnchorSeq` instance for the compressed Chebyshev anchor `L_m = lcm(1..m) = exp(ψ(m))`. -/
def lcmAnchorSeq : EuclideanFractionSignatures.AnchorSeq where
  factor := lcmAnchorStep
  hpos := lcmAnchorStep_pos

/-- Exact product identity: `lcmAnchorSeq.prod m = lcmAnchorNat m = (Finset.Icc 1 m).lcm id`. -/
theorem lcm_ef01_prod_eq_lcmAnchorNat_and_finset_lcm (m : ℕ) :
    lcmAnchorSeq.prod m = lcmAnchorNat m ∧
    lcmAnchorNat m = (Finset.Icc 1 m).lcm id := by
  have hprod : ∀ k : ℕ, lcmAnchorSeq.prod k = lcmAnchorNat k := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
        rw [EuclideanFractionSignatures.AnchorSeq.prod, ih]
        change lcmAnchorNat r * (lcmAnchorNat (r + 1) / lcmAnchorNat r) = lcmAnchorNat (r + 1)
        exact Nat.mul_div_cancel' (lcmAnchorNat_dvd_succ r)
  have hfin : ∀ k : ℕ, lcmAnchorNat k = (Finset.Icc 1 k).lcm id := by
    intro k
    induction k with
    | zero => simp [lcmAnchorNat]
    | succ r ih =>
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          constructor
          · intro ⟨h1, h2⟩
            rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Nat.succ_pos r, Nat.le_refl _⟩
            · exact ⟨h1, Nat.le_succ_of_le h2⟩
        rw [lcmAnchorNat, ih, hIcc, Finset.lcm_insert, id_eq, Nat.lcm_comm]; rfl
  exact ⟨hprod m, hfin m⟩

/-- `lcm_ef02`: Exact divisibility hierarchy `primorialLighthouse m ∣ lcmAnchorSeq.prod m ∣ m!`
    and exact termination transfer across the three `#150` anchors (`primorial ≤ lcmAnchor ≤ factorial`). -/
theorem lcm_ef02_divisibility_hierarchy_and_termination_sandwich (m : ℕ) :
    FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse m ∣ lcmAnchorSeq.prod m ∧
    lcmAnchorSeq.prod m ∣ Nat.factorial m ∧
    (∀ x : EuclideanFractionSignatures.FractionPair,
      ((EuclideanFractionSignatures.mixedRadixPlaceExec lcmAnchorSeq x m).rem = 0 →
        (EuclideanFractionSignatures.mixedRadixPlaceExec EuclideanFractionSignatures.factorialAnchor x m).rem = 0)) := by
  have hprod := (lcm_ef01_prod_eq_lcmAnchorNat_and_finset_lcm m).1
  have hfin := (lcm_ef01_prod_eq_lcmAnchorNat_and_finset_lcm m).2
  have hdiv_all : ∀ k : ℕ, 1 ≤ k → k ≤ m → k ∣ lcmAnchorNat m := by
    intro k hk1 hkm
    rw [hfin]
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)
  have hP_dvd : FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse m ∣ lcmAnchorNat m := by
    unfold FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse
      PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
    have hfinP : ∀ S : Finset ℕ,
        (∀ p ∈ S, Nat.Prime p ∧ p ∣ lcmAnchorNat m) → (∏ p ∈ S, p) ∣ lcmAnchorNat m := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
          intro hS
          rw [Finset.prod_insert ha]
          have ⟨ha_pr, ha_dvd⟩ := hS a (Finset.mem_insert_self a t)
          have ht_dvd := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
            refine Nat.Coprime.prod_right fun p hp => ?_
            have hp_pr := (hS p (Finset.mem_insert_of_mem hp)).1
            exact (Nat.coprime_primes ha_pr hp_pr).mpr fun heq => ha (heq ▸ hp)
          exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd
    apply hfinP
    intro p hp
    obtain ⟨hp_le, hp_pr⟩ :=
      PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hp
    exact ⟨hp_pr, hdiv_all p hp_pr.one_le hp_le⟩
  have hL_dvd_F : ∀ k : ℕ, lcmAnchorNat k ∣ Nat.factorial k := by
    intro k
    induction k with
    | zero => exact dvd_refl 1
    | succ r ih =>
        rw [lcmAnchorNat, Nat.factorial_succ]
        exact Nat.lcm_dvd (dvd_mul_of_dvd_right ih (r + 1)) (dvd_mul_right (r + 1) (Nat.factorial r))
  rw [hprod]
  refine ⟨hP_dvd, hL_dvd_F m, fun x hrem => ?_⟩
  rw [EuclideanFractionSignatures.ef18_anchor_terminates_iff_dvd] at hrem ⊢
  rw [EuclideanFractionSignatures.factorialAnchor_prod]
  rw [hprod] at hrem
  exact dvd_trans hrem (hL_dvd_F m)

end

#print axioms nativePrimeAt_prime
#print axioms nativePrimeAt_strictMono
#print axioms fp_ef01_primorialAnchor_prod_step
#print axioms fp_ef02_korial_prod_eq_primorial_pow
#print axioms fp_ef03_korial_power_obstruction
#print axioms fp_ef04_korial_power_free_termination
#print axioms fp_ef05_nextPrime_termination_gate
#print axioms fp_ef06_primorial_dvd_factorial_and_kempner_dom
#print axioms fp_ef07_primorial_fd_specialization
#print axioms sc_ef01_squareorial_cuborial_prod_steps
#print axioms sc_ef02_squareorial_cuborial_pow_identities
#print axioms sc_ef03_squareorial_termination_laws
#print axioms sc_ef04_cuborial_termination_laws
#print axioms sc_ef05_squareorial_cuborial_nextPrime_gates
#print axioms sc_ef06_korial_monotone_termination
#print axioms sc_ef07_anchor_prod_eq_stage_and_lighthouses
#print axioms lcmAnchorNat_pos
#print axioms lcmAnchorNat_dvd_succ
#print axioms lcmAnchorStep_pos
#print axioms lcm_ef01_prod_eq_lcmAnchorNat_and_finset_lcm
#print axioms lcm_ef02_divisibility_hierarchy_and_termination_sandwich

end ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
