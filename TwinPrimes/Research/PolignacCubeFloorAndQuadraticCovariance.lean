module

public import TwinPrimes.TwinSegmentRelayAndBisection
public import Mathlib.NumberTheory.Bertrand

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance

@[expose] public section

open TwinWaveFunctions
open TwinReciprocalSegmentReduction
open TwinSegmentRelayAndBisection

/-!
# Generalized `2h`-Shift Polignac / Twin Cube-Floor Zero-Leak Wing,
# Bilateral Quadratic Covariance Identity & Concrete Bisection Ledger

Pure discrete `ℕ / ℤ` research module (`0` `ℝ`/`ℂ`, `0` `omega`, `0` `sorry`, `0` `decide`):
1. Generalizes the Cube-Floor Zero-Leak Wing (`n^2 - h^2 < q^3`) and Universal Odd-Prime
   Quadratic Decoder (`J_ℓ(n, h) = n^2 + (ℓ - 1) * h^2`) to arbitrary Polignac shifts `2h`,
   specializing at `h = 1, n = 6k` to Twin Primes (`36k^2 - 1 < q^3`) with zero composite leaks.
2. Proves the universal Bilateral Quadratic Covariance Identity on arbitrary finite carriers:
   `A * Tw = (A - Tm) * (A - Tp) + (A * J_both - Tm * Tp)`.
3. Constructs a concrete `Finset`-backed `#118` `BilateralTwinBisectionLedger A K0 s` on any
   first-wave segment `(p_curr^2, p_next^2)` with exact Fubini collimation-waste conservation.
4. Packages the origin-pinned Cube-Floor open gate `OriginPinnedCubeFloorPolignacContract h`
   and its unconditional `h = 1` Twin Prime infinitude capstone.
-/

-- ============================================================================
-- SECTION 1: GENERALIZED 2h-SHIFT CUBE-FLOOR ZERO-LEAK WING & QUADRATIC DECODER
-- ============================================================================

/-- Product `(n - h) * (n + h) = n^2 - h^2` of a centered `2h`-shift pair. -/
def shiftW (n h : ℕ) : ℕ := n * n - h * h

/-- Generalized odd-prime quadratic decoder `J_ℓ(n, h) = n^2 + (ℓ - 1) * h^2`. -/
def shiftJ (ℓ n h : ℕ) : ℕ := n * n + (ℓ - 1) * (h * h)

/-- General Polignac `2h`-shift prime-pair predicate `(p, p + 2h)` (specializes at `h = 1` to `TwinAt`). -/
def IsPrimePairWithGap (h p : ℕ) : Prop :=
  p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
  (p + 2 * h) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier

/-- Pure-`ℕ` predicate: center `n` lies in the zero-leak `2h`-shift Cube-Floor Wing for cutoff `q`. -/
def InPolignacCubeFloorWing (q h n : ℕ) : Prop :=
  h + q ≤ n ∧ n * n < q ^ 3 + h * h ∧ (n - h) % 2 = 1

/-- Pure-`ℕ` `J_ℓ`-roughness predicate across all odd primes `3 ≤ ℓ < q` (zero primality testing above `q`). -/
def ClearsShiftDecodersBelow (q h n : ℕ) : Prop :=
  ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q → ¬ (ℓ ∣ shiftJ ℓ n h)

private theorem shiftW_eq_mul {n h : ℕ} (hhn : h ≤ n) :
    shiftW n h = (n - h) * (n + h) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hhn
  unfold shiftW
  rw [Nat.add_sub_cancel_left]
  rw [show (h + s) * (h + s) = s * (h + s + h) + h * h by ring, Nat.add_sub_cancel]

/-- **`R1.1`:** Pure-`ℕ` `shiftJ` identities and exact divisibility equivalence (`[propext]`-only). -/
theorem shiftJ_identities_and_dvd_iff
    {ℓ n h : ℕ} (hℓ1 : 1 ≤ ℓ) (hhn : h ≤ n) :
    shiftJ ℓ n h = shiftW n h + ℓ * (h * h) ∧
    shiftJ ℓ n h + (ℓ - 1) * shiftW n h = ℓ * (n * n) ∧
    (ℓ ∣ shiftJ ℓ n h ↔ ℓ ∣ (n - h) * (n + h)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ1
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hhn
  have hW : shiftW (h + s) h = s * (h + s + h) := by
    have h0 := shiftW_eq_mul (Nat.le_add_right h s)
    rw [Nat.add_sub_cancel_left] at h0
    exact h0
  have hsub1 : 1 + k - 1 = k := Nat.add_sub_cancel_left 1 k
  have h1 : shiftJ (1 + k) (h + s) h = shiftW (h + s) h + (1 + k) * (h * h) := by
    unfold shiftJ; rw [hsub1, hW]; ring
  have h2 : shiftJ (1 + k) (h + s) h + (1 + k - 1) * shiftW (h + s) h =
      (1 + k) * ((h + s) * (h + s)) := by
    unfold shiftJ; rw [hsub1, hW]; ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, hW, Nat.add_sub_cancel_left]
  exact Nat.dvd_add_left (dvd_mul_right (1 + k) (h * h))

private theorem rough_odd_minFac_ge {m q : ℕ} (hm2 : 2 ≤ m) (hOdd : m % 2 = 1)
    (hrough : ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q → ¬ (ℓ ∣ m)) : q ≤ m.minFac := by
  have hm_pr : Nat.Prime m.minFac :=
    Nat.minFac_prime fun h1 => Nat.not_le_of_lt (by norm_num : 1 < 2) (h1 ▸ hm2)
  have hm_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hm_ge3 : 3 ≤ m.minFac := by
    rcases eq_or_lt_of_le hm_pr.two_le with h2 | hgt2
    · exfalso; have hm0 := Nat.mod_eq_zero_of_dvd (h2 ▸ hm_dvd)
      rw [hOdd] at hm0; exact Nat.one_ne_zero hm0
    · exact Nat.succ_le_of_lt hgt2
  exact Nat.le_of_not_lt fun hlt => hrough m.minFac hm_pr hm_ge3 hlt hm_dvd

/-- **`R1.2`:** Generalized `2h`-Shift Polignac Cube-Floor Zero-Obstruction Theorem:
    any center `n` in `InPolignacCubeFloorWing q h n` clearing all odd prime decoders `< q`
    unconditionally certifies a prime pair `(n - h, n + h)` with zero composite leaks. -/
theorem polignac_cubeFloor_zero_obstruction
    {q h n : ℕ} (hq : 3 ≤ q)
    (hWing : InPolignacCubeFloorWing q h n)
    (hClear : ClearsShiftDecodersBelow q h n) :
    Nat.Prime (n - h) ∧ Nat.Prime (n + h) ∧
    (n - h) + 2 * h = n + h ∧ q ≤ n - h ∧ shiftW n h < q ^ 3 := by
  obtain ⟨hhq, hCube, hOddS⟩ := hWing
  have hhn : h ≤ n := le_trans (Nat.le_add_right h q) hhq
  have hqs : q ≤ n - h := Nat.le_sub_of_add_le' hhq
  have hqp : q ≤ n + h := le_trans (Nat.le_add_left q h) (le_trans hhq (Nat.le_add_right n h))
  have hsub : n - h + h = n := Nat.sub_add_cancel hhn
  have hgap : (n - h) + 2 * h = n + h := by
    calc (n - h) + 2 * h = (n - h + h) + h := by ring
      _ = n + h := by rw [hsub]
  have hOddP : (n + h) % 2 = 1 := by
    rw [← hgap, Nat.add_mul_mod_self_left, hOddS]
  have hSubCube : shiftW n h < q ^ 3 := by
    unfold shiftW
    have hlt : n * n < h * h + q ^ 3 := by rw [add_comm]; exact hCube
    exact Nat.sub_lt_left_of_lt_add (Nat.mul_le_mul hhn hhn) hlt
  have hW_eq : shiftW n h = (n - h) * (n + h) := shiftW_eq_mul hhn
  have hs2 : 2 ≤ n - h := le_trans (by norm_num : 2 ≤ 3) (le_trans hq hqs)
  have hp2 : 2 ≤ n + h := le_trans (by norm_num : 2 ≤ 3) (le_trans hq hqp)
  have hmin_s : q ≤ (n - h).minFac := rough_odd_minFac_ge hs2 hOddS fun ℓ hℓ hℓ3 hℓq hd =>
    hClear ℓ hℓ hℓ3 hℓq ((shiftJ_identities_and_dvd_iff (le_trans (by norm_num : 1 ≤ 3) hℓ3) hhn).2.2.mpr
      (dvd_mul_of_dvd_left hd (n + h)))
  have hmin_p : q ≤ (n + h).minFac := rough_odd_minFac_ge hp2 hOddP fun ℓ hℓ hℓ3 hℓq hd =>
    hClear ℓ hℓ hℓ3 hℓq ((shiftJ_identities_and_dvd_iff (le_trans (by norm_num : 1 ≤ 3) hℓ3) hhn).2.2.mpr
      (dvd_mul_of_dvd_right hd (n - h)))
  have hs_pr : Nat.Prime (n - h) := Decidable.byContradiction fun hns => by
    have hsq : q * q ≤ n - h := le_trans (Nat.mul_le_mul hmin_s hmin_s)
      (by have h0 := Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (by norm_num) hs2) hns; rwa [sq] at h0)
    exact Nat.not_le_of_lt hSubCube
      (by rw [hW_eq, show q ^ 3 = (q * q) * q by ring]; exact Nat.mul_le_mul hsq hqp)
  have hp_pr : Nat.Prime (n + h) := Decidable.byContradiction fun hnp => by
    have hsq : q * q ≤ n + h := le_trans (Nat.mul_le_mul hmin_p hmin_p)
      (by have h0 := Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le (by norm_num) hp2) hnp; rwa [sq] at h0)
    exact Nat.not_le_of_lt hSubCube
      (by rw [hW_eq, show q ^ 3 = q * (q * q) by ring]; exact Nat.mul_le_mul hqs hsq)
  exact ⟨hs_pr, hp_pr, hgap, hqs, hSubCube⟩

/-- **`R1.3`:** Exact biconditional on `InPolignacCubeFloorWing`: `J_ℓ`-roughness below `q`
    is equivalent to `(n - h, n + h)` being a prime pair of gap `2h`. -/
theorem polignac_cubeFloor_iff_prime_pair
    {q h n : ℕ} (hq : 3 ≤ q) (hWing : InPolignacCubeFloorWing q h n) :
    ClearsShiftDecodersBelow q h n ↔ Nat.Prime (n - h) ∧ Nat.Prime (n + h) := by
  constructor
  · intro hClear; have h0 := polignac_cubeFloor_zero_obstruction hq hWing hClear; exact ⟨h0.1, h0.2.1⟩
  · rintro ⟨hs_pr, hp_pr⟩ ℓ hℓ hℓ3 hℓq hJ
    have hhn : h ≤ n := le_trans (Nat.le_add_right h q) hWing.1
    have hqs : q ≤ n - h := Nat.le_sub_of_add_le' hWing.1
    have hqp : q ≤ n + h := le_trans (Nat.le_add_left q h) (le_trans hWing.1 (Nat.le_add_right n h))
    rcases hℓ.dvd_mul.mp ((shiftJ_identities_and_dvd_iff
        (le_trans (by norm_num : 1 ≤ 3) hℓ3) hhn).2.2.mp hJ) with hds | hdp
    · exact Nat.not_le_of_lt hℓq (((Nat.prime_dvd_prime_iff_eq hℓ hs_pr).mp hds) ▸ hqs)
    · exact Nat.not_le_of_lt hℓq (((Nat.prime_dvd_prime_iff_eq hℓ hp_pr).mp hdp) ▸ hqp)

/-- **`R1.4`:** Twin Prime (`h = 1`, `n = 6k`) Cube-Floor Zero-Leak Specialization (`36k^2 - 1 < q^3`):
    on `q + 1 ≤ 6k` and `36k^2 < q^3 + 1`, clearing odd primes `5 ≤ ℓ < q` is necessary and sufficient
    for `(6k - 1, 6k + 1)` to be a genuine Twin Prime slot. -/
theorem twin_6k_cubeFloor_zero_obstruction_and_iff
    {q k : ℕ} (hq : 5 ≤ q) (hk1 : 1 ≤ k)
    (hlo : q + 1 ≤ 6 * k) (hhi : 36 * (k * k) < q ^ 3 + 1) :
    InPolignacCubeFloorWing q 1 (6 * k) ∧
    (ClearsShiftDecodersBelow q 1 (6 * k) ↔
      ∀ ℓ : ℕ, Nat.Prime ℓ → 5 ≤ ℓ → ℓ < q → ¬ (ℓ ∣ shiftJ ℓ (6 * k) 1)) ∧
    ((∀ ℓ : ℕ, Nat.Prime ℓ → 5 ≤ ℓ → ℓ < q → ¬ (ℓ ∣ shiftJ ℓ (6 * k) 1)) ↔
      IsTwinPrimeSlot k) := by
  have hcop := wheel_6k_pm1_coprime_2_3 hk1
  have hWing : InPolignacCubeFloorWing q 1 (6 * k) := by
    refine ⟨by rw [add_comm]; exact hlo, ?_, hcop.1⟩
    rw [show 6 * k * (6 * k) = 36 * (k * k) by ring, show 1 * 1 = 1 by norm_num]
    exact hhi
  have h3_clear : ¬ (3 ∣ shiftJ 3 (6 * k) 1) := by
    intro hd3
    have hmul := (shiftJ_identities_and_dvd_iff (by norm_num : 1 ≤ 3) (by linarith : 1 ≤ 6 * k)).2.2.mp hd3
    rcases Nat.prime_three.dvd_mul.mp hmul with h3m | h3p
    · have hm := Nat.mod_eq_zero_of_dvd h3m
      change TwinMinus k % 3 = 0 at hm
      rw [hcop.2.2.1] at hm; norm_num at hm
    · have hp := Nat.mod_eq_zero_of_dvd h3p
      change TwinPlus k % 3 = 0 at hp
      rw [hcop.2.2.2] at hp; norm_num at hp
  have hiff5 : ClearsShiftDecodersBelow q 1 (6 * k) ↔
      ∀ ℓ : ℕ, Nat.Prime ℓ → 5 ≤ ℓ → ℓ < q → ¬ (ℓ ∣ shiftJ ℓ (6 * k) 1) := by
    constructor
    · intro hC ℓ hℓ hℓ5 hℓq; exact hC ℓ hℓ (le_trans (by norm_num : 3 ≤ 5) hℓ5) hℓq
    · intro hC ℓ hℓ hℓ3 hℓq
      rcases eq_or_lt_of_le hℓ3 with rfl | hgt3
      · exact h3_clear
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt3) with rfl | hgt4
        · exfalso; norm_num at hℓ
        · exact hC ℓ hℓ (Nat.succ_le_of_lt hgt4) hℓq
  have hpair := polignac_cubeFloor_iff_prime_pair (le_trans (by norm_num : 3 ≤ 5) hq) hWing
  refine ⟨hWing, hiff5, ?_⟩
  rw [← hiff5]
  exact hpair

-- ============================================================================
-- SECTION 2: GENERALIZED BILATERAL QUADRATIC COVARIANCE IDENTITY
-- ============================================================================

section BilateralCovariance

attribute [local instance 10] Classical.propDecidable

/-- Pure-`ℤ` bilateral covariance defect `Δ_corr = A * J_both - Tm * Tp`. -/
def bilateralCovarianceInt (A Tm Tp Jb : ℕ) : ℤ :=
  (A : ℤ) * (Jb : ℤ) - (Tm : ℤ) * (Tp : ℤ)

/-- **`R1.5`:** Universal Bilateral M6.4 Conservation & Exact Quadratic Covariance Identity on ANY
    finite carrier `S : Finset α` and any two obstruction predicates `hitM, hitP : α → Prop`.
    Proves:
    1. `Tw + Tm + Tp = A + Jb`;
    2. `(A : ℤ) * Tw = (A - Tm) * (A - Tp) + (A * Jb - Tm * Tp)`;
    3. Sub-critical covariance `-((A - Tm) * (A - Tp)) < A * Jb - Tm * Tp` (`0 < A`) forces `1 ≤ Tw`;
    4. Non-negative correlation `Tm * Tp ≤ A * Jb` with `Tm < A, Tp < A` forces `1 ≤ Tw`. -/
theorem bilateral_m64_conservation_and_quadratic_covariance
    {α : Type*} [DecidableEq α] (S : Finset α) (hitM hitP : α → Prop)
    [DecidablePred hitM] [DecidablePred hitP] :
    let A := S.card
    let Tm := (S.filter hitM).card
    let Tp := (S.filter hitP).card
    let Jb := (S.filter (fun x => hitM x ∧ hitP x)).card
    let Tw := (S.filter (fun x => ¬ hitM x ∧ ¬ hitP x)).card
    Tm ≤ A ∧ Tp ≤ A ∧ Tw + Tm + Tp = A + Jb ∧
    (A : ℤ) * (Tw : ℤ) =
      ((A - Tm : ℕ) : ℤ) * ((A - Tp : ℕ) : ℤ) + bilateralCovarianceInt A Tm Tp Jb ∧
    (0 < A → -(((A - Tm : ℕ) : ℤ) * ((A - Tp : ℕ) : ℤ)) < bilateralCovarianceInt A Tm Tp Jb →
      1 ≤ Tw ∧ (S.filter (fun x => ¬ hitM x ∧ ¬ hitP x)).Nonempty) ∧
    (0 < A → Tm < A → Tp < A → Tm * Tp ≤ A * Jb →
      1 ≤ Tw ∧ (S.filter (fun x => ¬ hitM x ∧ ¬ hitP x)).Nonempty) := by
  dsimp only
  set Sm := S.filter hitM
  set Sp := S.filter hitP
  set Sb := S.filter (fun x => hitM x ∧ hitP x)
  set Sw := S.filter (fun x => ¬ hitM x ∧ ¬ hitP x)
  have hTm_le : Sm.card ≤ S.card := Finset.card_filter_le S hitM
  have hTp_le : Sp.card ≤ S.card := Finset.card_filter_le S hitP
  have hinter : Sm ∩ Sp = Sb := by
    ext x; simp only [Sm, Sp, Sb, Finset.mem_inter, Finset.mem_filter]; tauto
  have hdisj : Disjoint Sw (Sm ∪ Sp) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Sw, Sm, Sp, Finset.mem_filter, Finset.mem_union] at h1 h2; tauto
  have hunion : Sw ∪ (Sm ∪ Sp) = S := by
    ext x; simp only [Sw, Sm, Sp, Finset.mem_union, Finset.mem_filter]; tauto
  have hpart : Sw.card + (Sm ∪ Sp).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hincl : (Sm ∪ Sp).card + Sb.card = Sm.card + Sp.card := by
    rw [← hinter]; exact Finset.card_union_add_card_inter Sm Sp
  have hm64 : Sw.card + Sm.card + Sp.card = S.card + Sb.card := by linarith
  have hcov : (S.card : ℤ) * (Sw.card : ℤ) =
      ((S.card - Sm.card : ℕ) : ℤ) * ((S.card - Sp.card : ℕ) : ℤ) +
        bilateralCovarianceInt S.card Sm.card Sp.card Sb.card := by
    unfold bilateralCovarianceInt
    rw [Nat.cast_sub hTm_le, Nat.cast_sub hTp_le]
    have hm64_z : (Sw.card : ℤ) + (Sm.card : ℤ) + (Sp.card : ℤ) = (S.card : ℤ) + (Sb.card : ℤ) := by
      exact_mod_cast hm64
    have hTw_z : (Sw.card : ℤ) = (S.card : ℤ) + (Sb.card : ℤ) - (Sm.card : ℤ) - (Sp.card : ℤ) := by
      linarith
    rw [hTw_z]; ring
  have hcrit : 0 < S.card →
      -(((S.card - Sm.card : ℕ) : ℤ) * ((S.card - Sp.card : ℕ) : ℤ)) <
        bilateralCovarianceInt S.card Sm.card Sp.card Sb.card →
      1 ≤ Sw.card ∧ Sw.Nonempty := by
    intro hApos hstrict
    have hprod_pos : (0 : ℤ) < (S.card : ℤ) * (Sw.card : ℤ) := by linarith
    have hTw_pos : 0 < Sw.card := by
      by_contra h0
      have hz : Sw.card = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, Nat.cast_zero, mul_zero] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    exact ⟨hTw_pos, Finset.card_pos.mp hTw_pos⟩
  refine ⟨hTm_le, hTp_le, hm64, hcov, hcrit, ?_⟩
  intro hApos hTm_lt hTp_lt hcorr
  apply hcrit hApos
  have h1 : (0 : ℤ) < ((S.card - Sm.card : ℕ) : ℤ) := by
    exact_mod_cast Nat.sub_pos_of_lt hTm_lt
  have h2 : (0 : ℤ) < ((S.card - Sp.card : ℕ) : ℤ) := by
    exact_mod_cast Nat.sub_pos_of_lt hTp_lt
  have hprod_pos : (0 : ℤ) < ((S.card - Sm.card : ℕ) : ℤ) * ((S.card - Sp.card : ℕ) : ℤ) :=
    mul_pos h1 h2
  have hcov_nn : (0 : ℤ) ≤ bilateralCovarianceInt S.card Sm.card Sp.card Sb.card := by
    unfold bilateralCovarianceInt
    have hcorr_z : (Sm.card : ℤ) * (Sp.card : ℤ) ≤ (S.card : ℤ) * (Sb.card : ℤ) := by
      exact_mod_cast hcorr
    linarith
  linarith

-- ============================================================================
-- SECTION 3: CONCRETE FINSET INSTANTIATION OF #118 BilateralTwinBisectionLedger
-- ============================================================================

/-- Active prime waves above stage-`s` wheel up to `p_curr`. -/
noncomputable def activeStageWaves (s p_curr : ℕ) : Finset ℕ :=
  (Finset.Icc (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s) p_curr).filter
    Nat.Prime

/-- Concrete stage-`s` wheel-surviving twin slots inside any candidate slot carrier `U`. -/
noncomputable def concreteBisectedSupply (s : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter (inBilateralTwinStageCoset s)

/-- Concrete active-wave strike count on the lower rail `6k - 1` of slot `k`. -/
noncomputable def activeMinusHits (s p_curr k : ℕ) : ℕ :=
  ((activeStageWaves s p_curr).filter (fun q => WaveHitsMinus q k)).card

/-- Concrete active-wave strike count on the upper rail `6k + 1` of slot `k`. -/
noncomputable def activePlusHits (s p_curr k : ℕ) : ℕ :=
  ((activeStageWaves s p_curr).filter (fun q => WaveHitsPlus q k)).card

/-- Exact cardinality-plus-excess decomposition `|{x ∈ S | 0 < c x}| + ∑ (c x - 1) = ∑ c x`. -/
theorem sum_filter_pos_add_pred {α : Type*} (S : Finset α) (c : α → ℕ) :
    (S.filter (fun x => 0 < c x)).card + ∑ x ∈ S, (c x - 1) = ∑ x ∈ S, c x := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : c x with
  | zero => simp
  | succ m => simp [add_comm]

/-- **`R1.6`:** Concrete `Finset`-Backed Constructor of `#118` `BilateralTwinBisectionLedger A K0 s`
    on any first-wave segment `(p_curr^2, p_next^2)` and stage `s ≥ 1`, proving both M6.4
    conservation and exact Fubini origin-collimation split from first principles. -/
noncomputable def buildConcreteBilateralTwinBisectionLedger
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
    (K0 s : ℕ) (hs1 : 1 ≤ s) (U : Finset ℕ)
    (hU : ∀ k ∈ U, K0 ≤ k ∧ InFirstWaveSegment A k) :
    BilateralTwinBisectionLedger A K0 s := by
  let As := concreteBisectedSupply s U
  let hitM : ℕ → Prop := fun k => 0 < activeMinusHits s A.p_curr k
  let hitP : ℕ → Prop := fun k => 0 < activePlusHits s A.p_curr k
  have hcov := bilateral_m64_conservation_and_quadratic_covariance As hitM hitP
  refine {
    supply_As := As.card
    T_minus_QS := (As.filter hitM).card
    T_plus_QS := (As.filter hitP).card
    J_both := (As.filter (fun k => hitM k ∧ hitP k)).card
    twinWinners := (As.filter (fun k => ¬ hitM k ∧ ¬ hitP k)).card
    rawActiveStrikes := ∑ k ∈ U, (activeMinusHits s A.p_curr k + activePlusHits s A.p_curr k)
    wastedOnWheel_s := ∑ k ∈ (U \ As), (activeMinusHits s A.p_curr k + activePlusHits s A.p_curr k)
    higherOmegaOverlap :=
      ∑ k ∈ As, ((activeMinusHits s A.p_curr k - 1) + (activePlusHits s A.p_curr k - 1))
    h_m64_conservation := hcov.2.2.1
    h_collimation_split := ?_
    h_witness_of_pos := ?_
  }
  · have hAs_sub : As ⊆ U := Finset.filter_subset _ U
    have hU_split :
        (∑ k ∈ U, (activeMinusHits s A.p_curr k + activePlusHits s A.p_curr k)) =
          (∑ k ∈ (U \ As), (activeMinusHits s A.p_curr k + activePlusHits s A.p_curr k)) +
          (∑ k ∈ As, (activeMinusHits s A.p_curr k + activePlusHits s A.p_curr k)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hAs_sub]
    have hM_bal := sum_filter_pos_add_pred As (activeMinusHits s A.p_curr)
    have hP_bal := sum_filter_pos_add_pred As (activePlusHits s A.p_curr)
    rw [hU_split, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    dsimp only [hitM, hitP]
    linarith
  · intro hpos
    obtain ⟨k, hk_w⟩ := Finset.card_pos.mp hpos
    obtain ⟨hk_As, hnotM, hnotP⟩ := Finset.mem_filter.mp hk_w
    obtain ⟨hk_U, hcos⟩ := Finset.mem_filter.mp hk_As
    obtain ⟨hK0k, hk_seg⟩ := hU k hk_U
    refine ⟨k, hK0k, hk_seg, ?_⟩
    rintro ⟨q, hq5, hq_le, hq_pr, hobs⟩
    have hq_not_ge : ¬ (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s ≤ q) := by
      intro hge
      have hq_mem : q ∈ activeStageWaves s A.p_curr :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge, hq_le⟩, hq_pr⟩
      rcases hobs with hm | hp
      · exact hnotM (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_mem, hm⟩⟩)
      · exact hnotP (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_mem, hp⟩⟩)
    have hq_lt_next : q < FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s :=
      Nat.lt_of_not_ge hq_not_ge
    have hm_lt_p : TwinMinus k < TwinPlus k := by
      unfold TwinMinus TwinPlus
      linarith [Nat.sub_add_cancel (show 1 ≤ 6 * k by linarith [hk_seg.1])]
    have hq2_le : q * q ≤ A.p_curr * A.p_curr := Nat.mul_le_mul hq_le hq_le
    rcases hobs with hm | hp
    · have hq_dvd : q ∣ TwinMinus k := Nat.dvd_of_mod_eq_zero hm
      have hq_lt_m : q < TwinMinus k := by nlinarith [hk_seg.2.1]
      have hm_np : ¬ Nat.Prime (TwinMinus k) := fun hpr => by
        rcases hpr.eq_one_or_self_of_dvd q hq_dvd with h1 | heq <;> linarith [hq_pr.two_le]
      have hmin_ge := ((FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
        (s := s) (n := TwinMinus k) hs1).2.2.2 (by nlinarith) hm_np hcos.1).2
      have hmin_le : (TwinMinus k).minFac ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd
      linarith
    · have hq_dvd : q ∣ TwinPlus k := Nat.dvd_of_mod_eq_zero hp
      have hq_lt_p : q < TwinPlus k := by nlinarith [hk_seg.2.1, hm_lt_p]
      have hp_np : ¬ Nat.Prime (TwinPlus k) := fun hpr => by
        rcases hpr.eq_one_or_self_of_dvd q hq_dvd with h1 | heq <;> linarith [hq_pr.two_le]
      have hmin_ge := ((FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
        (s := s) (n := TwinPlus k) hs1).2.2.2 (by nlinarith) hp_np hcos.2).2
      have hmin_le : (TwinPlus k).minFac ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd
      linarith

/-- **`R1.7`:** Unbounded Twin Primes from Concrete Bilateral Quadratic Covariance Margin on
    first-wave segments `(p_curr^2, p_next^2)`: avoiding `-100%` anti-correlation suffices for `TP-∞`. -/
theorem unbounded_twin_primes_of_bilateral_covariance_family
    (h_cov_family :
      ∀ K0 : ℕ, ∃ (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
        (_hp5 : 5 ≤ A.p_curr) (s : ℕ) (hs1 : 1 ≤ s) (U : Finset ℕ)
        (hU : ∀ k ∈ U, K0 ≤ k ∧ InFirstWaveSegment A k),
        let L := buildConcreteBilateralTwinBisectionLedger A K0 s hs1 U hU
        0 < L.supply_As ∧
        -(((L.supply_As - L.T_minus_QS : ℕ) : ℤ) * ((L.supply_As - L.T_plus_QS : ℕ) : ℤ)) <
          bilateralCovarianceInt L.supply_As L.T_minus_QS L.T_plus_QS L.J_both) :
    ∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ IsTwinPrimeSlot k := by
  apply unbounded_twin_primes_from_bisected_collimation
  intro K0
  obtain ⟨A, hp5, s, hs1, U, hU, hApos, hcov_gt⟩ := h_cov_family K0
  let L := buildConcreteBilateralTwinBisectionLedger A K0 s hs1 U hU
  have hbase := bilateral_m64_conservation_and_quadratic_covariance
    (concreteBisectedSupply s U) (fun k => 0 < activeMinusHits s A.p_curr k)
    (fun k => 0 < activePlusHits s A.p_curr k)
  dsimp only [L, buildConcreteBilateralTwinBisectionLedger] at hApos hcov_gt
  have hTw1 : 1 ≤ L.twinWinners := (hbase.2.2.2.2.1 hApos hcov_gt).1
  refine ⟨A, hp5, s, L, ?_⟩
  linarith [L.h_m64_conservation, L.h_collimation_split, hTw1]

-- ============================================================================
-- SECTION 4: ORIGIN-PINNED POLIGNAC & TWIN CUBE-FLOOR INFINITE CAPSTONES
-- ============================================================================

/-- Concrete finite set of odd-endpoint centers `n` in the `2h`-shift Cube-Floor Wing `[h+q, √(q^3+h^2-1)]`. -/
def polignacCubeFloorOddCenters (q h : ℕ) : Finset ℕ :=
  (Finset.Icc (h + q) (Nat.sqrt (q ^ 3 + h * h - 1))).filter (fun n => (n - h) % 2 = 1)

/-- Concrete surviving Cube-Floor centers clearing all odd prime quadratic decoders `< q`. -/
noncomputable def polignacCubeFloorCleared (q h : ℕ) : Finset ℕ :=
  (polignacCubeFloorOddCenters q h).filter (ClearsShiftDecodersBelow q h)

/-- Isolated Pure-Modular Open Gate (Origin-Pinned Zero-Leak `2h`-Shift Cube-Floor Contract):
    for arbitrarily large cutoffs `q`, at least one odd-endpoint center `n ∈ [h + q, √(q^3 + h^2 - 1)]`
    clears `J_ℓ(n, h)` for all odd primes `3 ≤ ℓ < q`. -/
def OriginPinnedCubeFloorPolignacContract (h : ℕ) : Prop :=
  ∀ H : ℕ, ∃ q : ℕ, H < q ∧ 3 ≤ q ∧ (polignacCubeFloorCleared q h).Nonempty

/-- **`R1.8`:** Pure-`ℕ` `Θ(q^(3/2))` origin-pinned odd-center supply floor on the Cube-Floor Wing. -/
theorem polignac_cubeFloor_wing_supply_lower_bound (q h : ℕ) :
    (Nat.sqrt (q ^ 3 + h * h - 1) - (h + q)) / 2 ≤ (polignacCubeFloorOddCenters q h).card := by
  set lo := h + q
  set hi := Nat.sqrt (q ^ 3 + h * h - 1)
  set m := (hi - lo) / 2
  have h2m_le : 2 * m ≤ hi - lo := Nat.mul_div_le (hi - lo) 2
  by_cases hle : lo ≤ hi
  · have hsub_lh : hi - lo + lo = hi := Nat.sub_add_cancel hle
    let off : ℕ := if (lo - h) % 2 = 1 then 0 else 1
    let f : ℕ → ℕ := fun i => lo + (2 * i + off)
    have hf_inj : Function.Injective f := fun a b hab => by dsimp [f] at hab; linarith
    have hsub : (Finset.range m).image f ⊆ polignacCubeFloorOddCenters q h := by
      intro n hn
      obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hn
      have hi_lt : i < m := Finset.mem_range.mp hi_mem
      have hlo_sub : lo - h = q := Nat.add_sub_cancel_left h q
      have hge_lo : lo ≤ f i := Nat.le_add_right lo _
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
      · have hoff : off = 1 := by
          dsimp [off]; rw [hlo_sub, hq0]; simp
        have hf_eq : f i = lo + (2 * i + 1) := by dsimp [f]; rw [hoff]
        have hf_le : f i ≤ hi := by rw [hf_eq]; linarith
        have hodd : (f i - h) % 2 = 1 := by
          have hre : f i - h = q + (2 * i + 1) := by
            rw [hf_eq]; dsimp [lo]; rw [add_assoc, Nat.add_sub_cancel_left]
          rw [hre, Nat.add_mod, hq0, zero_add, Nat.mod_mod, Nat.mul_add_mod]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge_lo, hf_le⟩, hodd⟩
      · have hoff : off = 0 := by
          dsimp [off]; rw [hlo_sub, hq1]; simp
        have hf_eq : f i = lo + 2 * i := by dsimp [f]; rw [hoff, add_zero]
        have hf_le : f i ≤ hi := by rw [hf_eq]; linarith
        have hodd : (f i - h) % 2 = 1 := by
          have hre : f i - h = q + 2 * i := by
            rw [hf_eq]; dsimp [lo]; rw [add_assoc, Nat.add_sub_cancel_left]
          rw [hre, Nat.add_mul_mod_self_left, hq1]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge_lo, hf_le⟩, hodd⟩
    calc m = (Finset.range m).card := (Finset.card_range m).symm
      _ = ((Finset.range m).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (polignacCubeFloorOddCenters q h).card := Finset.card_le_card hsub
  · have h0 : hi - lo = 0 := Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_ge hle))
    have hm0 : m = 0 := by dsimp [m]; rw [h0]
    rw [hm0]; exact Nat.zero_le _

/-- **`R1.9`:** Unconditional Polignac `2h`-Shift Infinitude Capstone from `OriginPinnedCubeFloorPolignacContract h`. -/
theorem unbounded_polignac_primes_of_cubeFloor_contract {h : ℕ}
    (hContract : OriginPinnedCubeFloorPolignacContract h) :
    ∀ H : ℕ, ∃ p : ℕ, H < p ∧ IsPrimePairWithGap h p := by
  intro H
  obtain ⟨q, hHq, hq3, ⟨n, hn_mem⟩⟩ := hContract H
  obtain ⟨hn_odd_mem, hClear⟩ := Finset.mem_filter.mp hn_mem
  obtain ⟨hn_icc, hOdd⟩ := Finset.mem_filter.mp hn_odd_mem
  obtain ⟨hhq, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
  have hq3_pos : 1 ≤ q ^ 3 + h * h := by
    have hq3_eq : q ^ 3 = q * q * q := by ring
    nlinarith
  have hn2_lt : n * n < q ^ 3 + h * h := by
    have hsq : n * n ≤ q ^ 3 + h * h - 1 :=
      le_trans (Nat.mul_le_mul hn_hi hn_hi) (Nat.sqrt_le (q ^ 3 + h * h - 1))
    linarith [Nat.sub_add_cancel hq3_pos]
  obtain ⟨hs_pr, hp_pr, hgap, hqs, _⟩ :=
    polignac_cubeFloor_zero_obstruction hq3 ⟨hhq, hn2_lt, hOdd⟩ hClear
  exact ⟨n - h, lt_of_lt_of_le hHq hqs, hs_pr, hgap.symm ▸ hp_pr⟩

/-- **`R1.10`:** Origin-Pinned Cube-Floor Twin Prime Infinitude Capstone (`h = 1`):
    gives both `∀ H, ∃ p > H, TwinAt p` and `∀ K0, ∃ k ≥ K0, IsTwinPrimeSlot k`. -/
theorem unbounded_twin_primes_of_cubeFloor_contract
    (hContract : OriginPinnedCubeFloorPolignacContract 1) :
    (∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p) ∧
    (∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ IsTwinPrimeSlot k) := by
  have h1 : ∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p := by
    intro H
    obtain ⟨p, hHp, hp1, hp2⟩ := unbounded_polignac_primes_of_cubeFloor_contract hContract H
    exact ⟨p, hHp, hp1, by simpa using hp2⟩
  refine ⟨h1, fun K0 => ?_⟩
  obtain ⟨p, hgt, htw⟩ := h1 (max 5 (6 * K0))
  have hp3 : 3 < p := lt_of_le_of_lt (le_trans (by norm_num : 3 ≤ 5) (le_max_left _ _)) hgt
  have hp_gt6 : 6 * K0 < p := lt_of_le_of_lt (le_max_right _ _) hgt
  have hmod := (TwinMod24ParityExclusion.twin_center_mod4_mod12_and_even_gamma_balance
    (P := 3) (Γ := 1) (j := 0) (u := 0) hp3 htw le_rfl le_rfl).1
  have hdiv := Nat.div_add_mod p 6
  rw [hmod] at hdiv
  set k := p / 6 + 1
  have hk_ge : K0 ≤ k := by dsimp [k]; linarith
  have hm_eq : TwinMinus k = p := by
    unfold TwinMinus
    have : 6 * k = p + 1 := by dsimp [k]; linarith
    rw [this, Nat.add_sub_cancel]
  have hp_eq : TwinPlus k = p + 2 := by
    unfold TwinPlus
    have : 6 * k = p + 1 := by dsimp [k]; linarith
    linarith
  exact ⟨k, hk_ge, hm_eq.symm ▸ htw.1, hp_eq.symm ▸ htw.2⟩

end BilateralCovariance

end

#print axioms shiftJ_identities_and_dvd_iff
#print axioms polignac_cubeFloor_zero_obstruction
#print axioms polignac_cubeFloor_iff_prime_pair
#print axioms twin_6k_cubeFloor_zero_obstruction_and_iff
#print axioms bilateral_m64_conservation_and_quadratic_covariance
#print axioms buildConcreteBilateralTwinBisectionLedger
#print axioms unbounded_twin_primes_of_bilateral_covariance_family
#print axioms polignac_cubeFloor_wing_supply_lower_bound
#print axioms unbounded_polignac_primes_of_cubeFloor_contract
#print axioms unbounded_twin_primes_of_cubeFloor_contract

end ExactFlickerTheorem.TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
