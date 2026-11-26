module

public import PrimePulseGenerator.PrimePulseGeneratorSource
public import PrimePulseGenerator.FTDMPrimeSourceGenerator
public import LimitsAndBounds.LocalModularRestrictions
public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap
public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity
public import LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
public import LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate
public import Operations.OvercomingSelbergParity
public import TwinPrimes.TwinSegmentRelayAndBisection
public import LegendreClosure.Gate1WPhaseTemplates
public import LegendreClosure.KorialFTDMFilterBank
public import LegendreClosure.KRootReciprocalTower
public import LegendreClosure.TwinLaneBlockageAndDualGears

set_option autoImplicit false

namespace ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.PrimePulseGeneratorSource
open ExactFlickerTheorem.LegendreClosure.Gate1WPhaseTemplates
open ExactFlickerTheorem.LegendreClosure.KorialFTDMFilterBank
open ExactFlickerTheorem.LegendreClosure.KRootReciprocalTower
open ExactFlickerTheorem.LegendreClosure.TwinLaneBlockageAndDualGears

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: CORE DEFINITIONS, SUBSET-EXACT INTERFACE & OPEN GATE G6
-- ============================================================================

/-- Legendre's Conjecture in native `ℕ`: every open square shell `(S^2, (S+1)^2)` contains a prime. -/
def LegendreConjectureTarget : Prop :=
  ∀ S : ℕ, 1 ≤ S → ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p

/-- First-Incidence Floor predicate: every prime-gap witness `(p₁, p₁ + g)` with composite interior has `L ≤ p₁`. -/
def FirstIncidenceFloor (g L : ℕ) : Prop :=
  ∀ p₁ : ℕ, Nat.Prime p₁ → Nat.Prime (p₁ + g) →
    (∀ m : ℕ, p₁ < m → m < p₁ + g → ¬ Nat.Prime m) → L ≤ p₁

/-- Single Square-Shell shorthand `S^2 < A ≤ B < (S + 1)^2` (`SingleKPowerShell 2`). -/
abbrev SingleSquareShell (S A B : ℕ) : Prop :=
  SingleKPowerShell 2 S A B

/-- Coset-clean Band-1 rough survivors `R_{z₃}(W_s, A, B)` inside `[A, B]`. -/
noncomputable def bp1RoughSurvivors (W_s z₃ A B : ℕ) : Finset ℕ :=
  (Finset.Icc A B).filter (fun n => 2 ≤ n ∧ Nat.Coprime n W_s ∧ ∀ p, Nat.Prime p → p ≤ z₃ → ¬ (p ∣ n))

/-- Active `BP_2` prime owners `(z₃, S]` for a single square shell `S^2 < A ≤ B < (S + 1)^2`. -/
noncomputable def bp2Primes (z₃ S : ℕ) : Finset ℕ :=
  (Finset.Ioc z₃ S).filter Nat.Prime

/-- Exact prime survivors on ANY selected subset `T ⊆ bp1RoughSurvivors W_s z₃ A B`
    (fixes the `S = 2, W = 2, z₃ = 5, [5, 8]` `1 = 2 + 0` edge case by filtering `T` directly). -/
noncomputable def primesOnSubset (T : Finset ℕ) : Finset ℕ :=
  T.filter Nat.Prime

/-- Exact `BP_2`-closed slots on ANY selected subset `T ⊆ bp1RoughSurvivors W_s z₃ A B`. -/
noncomputable def bp2ClosedOnSubset (T : Finset ℕ) (z₃ S : ℕ) : Finset ℕ :=
  T.filter (fun n => ∃ q ∈ bp2Primes z₃ S, q ∣ n)

/-- Fiber of `T` owned by a single `BP_2` prime `q ∈ (z₃, S]`. -/
noncomputable def bp2OwnerFiberOnSubset (T : Finset ℕ) (q : ℕ) : Finset ℕ :=
  T.filter (fun n => q ∣ n)

/-- Full-shell shorthands recovered by specialization `T = bp1RoughSurvivors W_s z₃ A B`. -/
noncomputable def bp2ClosedSlots (W_s z₃ S A B : ℕ) : Finset ℕ :=
  bp2ClosedOnSubset (bp1RoughSurvivors W_s z₃ A B) z₃ S

noncomputable def survivingPrimesInBP1 (W_s z₃ A B : ℕ) : Finset ℕ :=
  primesOnSubset (bp1RoughSurvivors W_s z₃ A B)

/-- Goldbach-reflected shell subset for a prescribed even target `E`:
    rough `BP_1` survivors `n ∈ R_{z₃}(A, B)` whose complement `E - n` is already certified prime. -/
noncomputable def goldbachReflectedShellSubset (W_s z₃ A B E : ℕ) : Finset ℕ :=
  (bp1RoughSurvivors W_s z₃ A B).filter (fun n => n < E ∧ Nat.Prime (E - n))

/-- **Three-Band Capacity Certificate on a Single Square-Shell (`#078`–`#080` + `#126`):**
    Bundles the shell, cube-root, and wheel hypotheses together with the single isolated **Open Gate `G6`** (`hCapacity`). -/
structure ThreeBandCapacityCert (W_s z₃ S A B : ℕ) where
  hShell    : SingleSquareShell S A B
  hCube     : B < (z₃ + 1) ^ 3
  hEvenW    : 2 ∣ W_s
  hWheelLe  : ∀ p, Nat.Prime p → p ∣ W_s → p ≤ z₃
  hCapacity : (bp2ClosedSlots W_s z₃ S A B).card < (bp1RoughSurvivors W_s z₃ A B).card

/-- **Isolated Open Gate `G6` (`LegendreThreeBandMarginAbove S₀`):**
    Asserts existence of a valid Stage-`s` wheel `W_s` and cube-root horizon `z₃` satisfying
    `T_{z₃} < |R_{z₃}|` on the Legendre shell `[S^2 + 1, (S+1)^2 - 1]` for every `S ≥ S₀`. -/
def LegendreThreeBandMarginAbove (S₀ : ℕ) : Prop :=
  ∀ S : ℕ, S₀ ≤ S →
    ∃ W_s z₃ : ℕ, Nonempty (ThreeBandCapacityCert W_s z₃ S (S * S + 1) ((S + 1) * (S + 1) - 1))

-- ============================================================================
-- SECTION 2: GATE-1 ACTIVE TRUNCATION & SADDLE DICHOTOMY (`#128.1`–`#128.3`)
-- ============================================================================

/-- **`#128.1a` (Gate-1 Active Truncation on Composites):** -/
theorem gate1_minFac_sq_le_of_composite {n : ℕ} (hn2 : 2 ≤ n) (hcomp : ¬ Nat.Prime n) :
    n.minFac * n.minFac ≤ n ∧ n.minFac ≤ Nat.sqrt n := by
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by linarith) hcomp
  exact ⟨hsq, Nat.le_sqrt.mpr hsq⟩

/-- **`#128.1b` (Gate-1 Inactive Above `Nat.sqrt B`):** -/
theorem gate1_inactive_above_sqrt {B n : ℕ} (hn2 : 2 ≤ n) (hnB : n ≤ B)
    (hfree : ∀ q : ℕ, Nat.Prime q → q ≤ Nat.sqrt B → ¬ (q ∣ n)) :
    Nat.Prime n := by
  by_contra hcomp
  obtain ⟨_, hle_sn⟩ := gate1_minFac_sq_le_of_composite hn2 hcomp
  have hpr : Nat.Prime n.minFac := Nat.minFac_prime (Nat.ne_of_gt (by linarith : 1 < n))
  exact hfree n.minFac hpr (hle_sn.trans (Nat.sqrt_le_sqrt hnB)) (Nat.minFac_dvd n)

/-- **`#128.2` (Gate-1 Saddle Above: Exact Two-Hit Dichotomy `{+q, -q}`):** -/
theorem gate1_saddle_above_exact_two_hits {W q R : ℕ} (_hq : Nat.Prime q)
    (hW : ∀ p : ℕ, Nat.Prime p → p < q → p ∣ W) (_hqR : q ≤ R) (hR : R < q * q)
    {u : ℤ} (hu0 : u ≠ 0) (huR : u.natAbs ≤ R) (hcop : Nat.Coprime u.natAbs W)
    (hqu : (q : ℤ) ∣ u) :
    u = (q : ℤ) ∨ u = -(q : ℤ) := by
  have hqd : q ∣ u.natAbs := Int.natCast_dvd.mp hqu
  rcases hqd with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hm
    exact hu0 (Int.natAbs_eq_zero.mp hm)
  have hm1 : m = 1 := by
    by_contra hne1
    set r := m.minFac
    have hr_pr : Nat.Prime r := Nat.minFac_prime hne1
    have hrm : r ∣ m := Nat.minFac_dvd m
    have hru : r ∣ u.natAbs := hm ▸ dvd_mul_of_dvd_right hrm q
    have hr_nW : ¬ (r ∣ W) := fun hrW =>
      hr_pr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hru hrW))
    have hqr : q ≤ r := by
      by_contra hlt
      exact hr_nW (hW r hr_pr (Nat.lt_of_not_ge hlt))
    have hrm_le : r ≤ m := Nat.le_of_dvd hm_pos hrm
    have hqq : q * q ≤ u.natAbs := by
      rw [hm]
      exact Nat.mul_le_mul_left q (le_trans hqr hrm_le)
    linarith
  have habs : u.natAbs = q := by rw [hm, hm1, mul_one]
  rcases Int.natAbs_eq u with hpos | hneg
  · exact Or.inl (by rw [hpos, habs])
  · exact Or.inr (by rw [hneg, habs])

/-- **`#128.3` (Gate-1 Saddle Below: At Least Four `W`-Coprime Hits `{-q^2, -q, +q, +q^2}`):** -/
theorem gate1_saddle_below_at_least_four_hits {W q R : ℕ} (hq : Nat.Prime q)
    (hR : q * q ≤ R) (hnW : ¬ (q ∣ W)) :
    let hits : Finset ℤ := {-(q : ℤ) * (q : ℤ), -(q : ℤ), (q : ℤ), (q : ℤ) * (q : ℤ)}
    hits.card = 4 ∧
    ∀ u ∈ hits, u ≠ 0 ∧ u.natAbs ≤ R ∧ Nat.Coprime u.natAbs W ∧ (q : ℤ) ∣ u := by
  dsimp only
  have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
  have hqq_gt : (q : ℤ) < (q : ℤ) * (q : ℤ) := by nlinarith
  have hcop_q : Nat.Coprime q W := hq.coprime_iff_not_dvd.mpr hnW
  have hcop_q2 : Nat.Coprime (q * q) W := hcop_q.mul_left hcop_q
  have hq_le_R : q ≤ R := le_trans (by nlinarith [hq.two_le]) hR
  constructor
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; intro h; linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;> linarith
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · refine ⟨by nlinarith, ?_, ?_, ⟨-(q : ℤ), by ring⟩⟩
      · have habs : (-(q : ℤ) * (q : ℤ)).natAbs = q * q := by
          rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
        rw [habs]; exact hR
      · have habs : (-(q : ℤ) * (q : ℤ)).natAbs = q * q := by
          rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
        rw [habs]; exact hcop_q2
    · refine ⟨by linarith, ?_, ?_, ⟨-1, by ring⟩⟩
      · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hq_le_R
      · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hcop_q
    · refine ⟨by linarith, ?_, ?_, ⟨1, by ring⟩⟩
      · rw [Int.natAbs_natCast]; exact hq_le_R
      · rw [Int.natAbs_natCast]; exact hcop_q
    · refine ⟨by nlinarith, ?_, ?_, ⟨(q : ℤ), by ring⟩⟩
      · rw [Int.natAbs_mul, Int.natAbs_natCast]; exact hR
      · rw [Int.natAbs_mul, Int.natAbs_natCast]; exact hcop_q2

-- ============================================================================
-- SECTION 3: SUBSET-EXACT SINGLE-SQUARE-SHELL PARTITION, ZERO BP2 OVERLAP,
--            FIBERWISE OWNER BUDGET & GOLDBACH TRANSFER (`#128.4`–`#128.8`)
-- ============================================================================

private theorem singleSquareShell_S_pos {S A B : ℕ} (hshell : SingleSquareShell S A B) :
    1 ≤ S ∧ 2 ≤ A := by
  have hS1 : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := Nat.eq_zero_of_not_pos h0
    rw [hS0] at hshell
    norm_num [SingleSquareShell, SingleKPowerShell] at hshell
    linarith [hshell.1, hshell.2.1, hshell.2.2]
  have hA2 : 2 ≤ A := by
    have h1 : 1 ≤ S ^ 2 := by nlinarith
    linarith [hshell.1]
  exact ⟨hS1, hA2⟩

private theorem mem_zRoughSlice_of_mem_bp1 {W_s z₃ A B n : ℕ}
    (hn : n ∈ bp1RoughSurvivors W_s z₃ A B) :
    n ∈ zRoughSlice z₃ A B := by
  simp only [bp1RoughSurvivors, Finset.mem_filter] at hn
  simp only [zRoughSlice, Finset.mem_filter]
  exact ⟨hn.1, hn.2.1, hn.2.2.2⟩

/-- **`#128.4` (Universal Subset-Exact BP2 Zero Self-Overlap & FTDM `WaveShearQuotientWitness`):**
    On ANY subset `T ⊆ bp1RoughSurvivors W_s z₃ A B` inside a single square shell `S^2 < A ≤ B < (S + 1)^2`
    with `B < (z₃ + 1)^3`: every `n ∈ bp2ClosedOnSubset T z₃ S` has a UNIQUE prime owner
    `q = n.minFac ∈ bp2Primes z₃ S` with prime reciprocal cofactor `Z = n / q > S` (`q * Z = n`),
    retaining its full `GUARD-44` `WaveShearQuotientWitness`, and the owner fibers are pairwise disjoint. -/
theorem subset_bp2_zero_self_overlap_and_exact_owner_witness
    {W_s z₃ S A B A_lh : ℕ} {T : Finset ℕ}
    (hshell : SingleSquareShell S A B) (hCube : B < (z₃ + 1) ^ 3)
    (hT : T ⊆ bp1RoughSurvivors W_s z₃ A B) (hA_lh : 1 ≤ A_lh) :
    (∀ n ∈ bp2ClosedOnSubset T z₃ S,
      let q := n.minFac
      let Z := n / q
      q ∈ bp2Primes z₃ S ∧
      (∀ q' ∈ bp2Primes z₃ S, q' ∣ n → q' = q) ∧
      S < Z ∧ Nat.Prime Z ∧ q * Z = n ∧
      ∃ W : Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness,
        W.A = A_lh ∧ W.d = q ∧ W.cardinal = n ∧ W.u_cof = Z ∧ W.isZeroFiberHit) ∧
    (bp2Primes z₃ S : Set ℕ).PairwiseDisjoint (bp2OwnerFiberOnSubset T) := by
  have huniq : ∀ n ∈ bp2ClosedOnSubset T z₃ S,
      let q := n.minFac
      let Z := n / q
      q ∈ bp2Primes z₃ S ∧
      (∀ q' ∈ bp2Primes z₃ S, q' ∣ n → q' = q) ∧
      S < Z ∧ Nat.Prime Z ∧ q * Z = n ∧
      ∃ W : Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness,
        W.A = A_lh ∧ W.d = q ∧ W.cardinal = n ∧ W.u_cof = Z ∧ W.isZeroFiberHit := by
    intro n hn
    dsimp only
    obtain ⟨hnT, q₀, hq₀_mem, hq₀_dvd⟩ := Finset.mem_filter.mp hn
    have hn_bp1 : n ∈ bp1RoughSurvivors W_s z₃ A B := hT hnT
    have hn_zr : n ∈ zRoughSlice z₃ A B := mem_zRoughSlice_of_mem_bp1 hn_bp1
    have hn2 : 2 ≤ n := (Finset.mem_filter.mp hn_bp1).2.1
    obtain ⟨hq₀_Ioc, hq₀_pr⟩ := Finset.mem_filter.mp hq₀_mem
    obtain ⟨hq₀_gt, hq₀_le⟩ := Finset.mem_Ioc.mp hq₀_Ioc
    set fl := n.primeFactorsList.filter (fun p => Nat.blt z₃ p && Nat.ble p S)
    have hmem_fl : ∀ q' ∈ bp2Primes z₃ S, q' ∣ n → q' ∈ fl := fun q' hq' hq'd => by
      obtain ⟨hq'_Ioc, hq'_pr⟩ := Finset.mem_filter.mp hq'
      obtain ⟨hq'_gt, hq'_le⟩ := Finset.mem_Ioc.mp hq'_Ioc
      refine List.mem_filter.mpr ⟨Nat.mem_primeFactorsList (by linarith) |>.mpr ⟨hq'_pr, hq'd⟩, ?_⟩
      exact (Bool.and_eq_true _ _).mpr ⟨Nat.blt_eq.mpr hq'_gt, Nat.ble_eq.mpr hq'_le⟩
    have hq₀_fl : q₀ ∈ fl := hmem_fl q₀ hq₀_mem hq₀_dvd
    have hcap_all := singleKPowerShell_band_hit_cap_and_top_prime (k := 2) (by norm_num) hshell hCube hn_zr
    have hlen_le1 : fl.length ≤ 1 := hcap_all.1
    have hlen_ge1 : 1 ≤ fl.length := List.length_pos_of_mem hq₀_fl
    have hlen1 : fl.length = 1 := le_antisymm hlen_le1 hlen_ge1
    rcases List.length_eq_one_iff.mp hlen1 with ⟨r₀, hfl_eq⟩
    have hr₀_eq : r₀ = q₀ := by
      rw [hfl_eq, List.mem_singleton] at hq₀_fl; exact hq₀_fl.symm
    have hfl_q0 : fl = [q₀] := hr₀_eq ▸ hfl_eq
    have htop := hcap_all.2 hlen1
    have hQ_eq : fl.prod = q₀ := by rw [hfl_q0, List.prod_singleton]
    change fl.prod ∣ n ∧ S < n / fl.prod ∧ Nat.Prime (n / fl.prod) at htop
    rw [hQ_eq] at htop
    obtain ⟨_, hS_lt_Z0, hZ0_pr⟩ := htop
    have hmul0 : q₀ * (n / q₀) = n := Nat.mul_div_cancel' hq₀_dvd
    have hmin_eq : n.minFac = q₀ := by
      have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (Nat.ne_of_gt (by linarith : 1 < n))
      have hm_le : n.minFac ≤ q₀ := Nat.minFac_le_of_dvd hq₀_pr.two_le hq₀_dvd
      have hm_dvd : n.minFac ∣ q₀ * (n / q₀) := by rw [hmul0]; exact Nat.minFac_dvd n
      rcases hm_pr.dvd_mul.mp hm_dvd with h1 | h2
      · exact (Nat.prime_dvd_prime_iff_eq hm_pr hq₀_pr).mp h1
      · have heq := (Nat.prime_dvd_prime_iff_eq hm_pr hZ0_pr).mp h2
        linarith
    have huniq_q : ∀ q' ∈ bp2Primes z₃ S, q' ∣ n → q' = n.minFac := fun q' hq' hq'd => by
      have hq'_in : q' ∈ fl := hmem_fl q' hq' hq'd
      rw [hfl_q0, List.mem_singleton] at hq'_in
      rw [hq'_in, hmin_eq]
    obtain ⟨W, hWA, hWd, hWcard, hWqr⟩ :=
      Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.mkWaveShearQuotientWitness
        A_lh hA_lh n.minFac (hmin_eq ▸ hq₀_pr.pos) n
    have hWu : W.u_cof = n / n.minFac := congrArg Prod.fst hWqr
    have hWzero : W.isZeroFiberHit :=
      (Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.zeroFiberHit_iff_dvd W).mpr
        (by rw [hWd, hWcard]; exact Nat.minFac_dvd n)
    refine ⟨hmin_eq ▸ hq₀_mem, huniq_q, hmin_eq ▸ hS_lt_Z0, hmin_eq ▸ hZ0_pr,
      hmin_eq ▸ hmul0, ⟨W, hWA, hWd, hWcard, hWu, hWzero⟩⟩
  refine ⟨huniq, ?_⟩
  intro q₁ hq₁ q₂ hq₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  obtain ⟨hnT, hq₁n⟩ := Finset.mem_filter.mp hn1
  obtain ⟨_, hq₂n⟩ := Finset.mem_filter.mp hn2
  have hn_cl : n ∈ bp2ClosedOnSubset T z₃ S := Finset.mem_filter.mpr ⟨hnT, q₁, hq₁, hq₁n⟩
  have hrec := (huniq n hn_cl).2.1
  exact hne ((hrec q₁ hq₁ hq₁n).trans (hrec q₂ hq₂ hq₂n).symm)

/-- **`#128.5a` (Universal Subset-Exact Single-Square-Shell Partition — Zero `hWheelLe` Needed!):** -/
theorem subset_single_square_shell_exact_partition
    {W_s z₃ S A B : ℕ} {T : Finset ℕ}
    (hshell : SingleSquareShell S A B) (_hCube : B < (z₃ + 1) ^ 3)
    (hT : T ⊆ bp1RoughSurvivors W_s z₃ A B) :
    T.card = (primesOnSubset T).card + (bp2ClosedOnSubset T z₃ S).card := by
  obtain ⟨hS1, _⟩ := singleSquareShell_S_pos hshell
  have hdisj : Disjoint (primesOnSubset T) (bp2ClosedOnSubset T z₃ S) := by
    rw [Finset.disjoint_left]
    intro n hn_pr hn_cl
    obtain ⟨hnT, hpr⟩ := Finset.mem_filter.mp hn_pr
    obtain ⟨_, q, hq_mem, hq_dvd⟩ := Finset.mem_filter.mp hn_cl
    obtain ⟨hq_Ioc, hq_pr⟩ := Finset.mem_filter.mp hq_mem
    have hn_Icc := (Finset.mem_filter.mp (hT hnT)).1
    have hAn : A ≤ n := (Finset.mem_Icc.mp hn_Icc).1
    have hnq : q = n := (Nat.prime_dvd_prime_iff_eq hq_pr hpr).mp hq_dvd
    have hS_le_S2 : S ≤ S ^ 2 := by nlinarith
    linarith [(Finset.mem_Ioc.mp hq_Ioc).2, hshell.1]
  have hunion : primesOnSubset T ∪ bp2ClosedOnSubset T z₃ S = T := by
    ext n
    simp only [Finset.mem_union, primesOnSubset, bp2ClosedOnSubset, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hnT
      by_cases hpr : Nat.Prime n
      · exact Or.inl ⟨hnT, hpr⟩
      · refine Or.inr ⟨hnT, n.minFac, ?_, Nat.minFac_dvd n⟩
        have hn_bp1 := Finset.mem_filter.mp (hT hnT)
        have hnB : n ≤ B := (Finset.mem_Icc.mp hn_bp1.1).2
        have hn2 : 2 ≤ n := hn_bp1.2.1
        have hrough := hn_bp1.2.2.2
        have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (Nat.ne_of_gt (by linarith : 1 < n))
        have hm_sq : n.minFac * n.minFac ≤ n := (gate1_minFac_sq_le_of_composite hn2 hpr).1
        have hm_le_S : n.minFac ≤ S := by
          by_contra hgt
          have hge : S + 1 ≤ n.minFac := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
          have hsq_ge : (S + 1) ^ 2 ≤ n.minFac * n.minFac := by
            rw [sq]; exact Nat.mul_le_mul hge hge
          linarith [hshell.2.2]
        have hm_gt_z : z₃ < n.minFac :=
          Nat.lt_of_not_ge fun hle => hrough n.minFac hm_pr hle (Nat.minFac_dvd n)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_gt_z, hm_le_S⟩, hm_pr⟩
  conv_lhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint hdisj]

/-- **`#128.5b` (Full-Shell Single-Square-Shell Exact Partition Corollary):** -/
theorem single_square_shell_exact_partition
    {W_s z₃ S A B : ℕ}
    (hshell : SingleSquareShell S A B) (hCube : B < (z₃ + 1) ^ 3) :
    (bp1RoughSurvivors W_s z₃ A B).card =
      (survivingPrimesInBP1 W_s z₃ A B).card + (bp2ClosedSlots W_s z₃ S A B).card :=
  subset_single_square_shell_exact_partition hshell hCube (Finset.Subset.refl _)

/-- **`#128.6` (Exact Fiberwise Owner-Count Identity for `PeanoOwnerWindow.lean`):** -/
theorem subset_bp2_card_eq_sum_owner_fibers
    {W_s z₃ S A B : ℕ} {T : Finset ℕ}
    (hshell : SingleSquareShell S A B) (hCube : B < (z₃ + 1) ^ 3)
    (hT : T ⊆ bp1RoughSurvivors W_s z₃ A B) :
    (bp2ClosedOnSubset T z₃ S).card =
      ∑ q ∈ bp2Primes z₃ S, (bp2OwnerFiberOnSubset T q).card := by
  have hdisj :=
    (subset_bp2_zero_self_overlap_and_exact_owner_witness hshell hCube hT (A_lh := 1) le_rfl).2
  have hbi : bp2ClosedOnSubset T z₃ S = (bp2Primes z₃ S).biUnion (bp2OwnerFiberOnSubset T) := by
    ext n
    simp only [bp2ClosedOnSubset, bp2OwnerFiberOnSubset, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hnT, q, hq, hqd⟩; exact ⟨q, hq, hnT, hqd⟩
    · rintro ⟨q, hq, hnT, hqd⟩; exact ⟨hnT, q, hq, hqd⟩
  rw [hbi, Finset.card_biUnion hdisj]

/-- **`#128.7` (Strict Owner-Budget Margin Certifies a Prime in Any Rough Shell Subset `T`):** -/
theorem prime_in_subset_of_owner_budget_lt
    {W_s z₃ S A B : ℕ} {T : Finset ℕ}
    (hshell : SingleSquareShell S A B) (hCube : B < (z₃ + 1) ^ 3)
    (hT : T ⊆ bp1RoughSurvivors W_s z₃ A B)
    (hMargin : (∑ q ∈ bp2Primes z₃ S, (bp2OwnerFiberOnSubset T q).card) < T.card) :
    ∃ n ∈ T, Nat.Prime n := by
  have hpart := subset_single_square_shell_exact_partition hshell hCube hT
  have hsum := subset_bp2_card_eq_sum_owner_fibers hshell hCube hT
  have hpos : 0 < (primesOnSubset T).card := by linarith
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos
  exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩

/-- **`#128.8` (Immediate Goldbach Pair Transfer on Reflected Single-Square-Shell Subsets):**
    Specializes `#128.7` to `T = goldbachReflectedShellSubset W_s z₃ A B E` without waiting on universal Gate `G6`. -/
theorem goldbach_pair_of_reflected_shell_owner_budget_lt
    {W_s z₃ S A B E : ℕ}
    (hshell : SingleSquareShell S A B) (hCube : B < (z₃ + 1) ^ 3)
    (hMargin :
      (∑ q ∈ bp2Primes z₃ S,
          (bp2OwnerFiberOnSubset (goldbachReflectedShellSubset W_s z₃ A B E) q).card)
        < (goldbachReflectedShellSubset W_s z₃ A B E).card) :
    ∃ n ∈ bp1RoughSurvivors W_s z₃ A B, Nat.Prime n ∧ Nat.Prime (E - n) ∧ (E - n) + n = E := by
  have hsub : goldbachReflectedShellSubset W_s z₃ A B E ⊆ bp1RoughSurvivors W_s z₃ A B :=
    Finset.filter_subset _ _
  obtain ⟨n, hn_mem, hn_pr⟩ := prime_in_subset_of_owner_budget_lt hshell hCube hsub hMargin
  obtain ⟨hn_bp1, hn_lt, hEn_pr⟩ := Finset.mem_filter.mp hn_mem
  exact ⟨n, hn_bp1, hn_pr, hEn_pr, Nat.sub_add_cancel hn_lt.le⟩

-- ============================================================================
-- SECTION 4: PARSEVAL JAMMING FLOOR, CAPACITY CERT & FINITE PREFIX (`#128.9`–`#128.12`)
-- ============================================================================

/-- **`#128.9` (Parseval `E_2` Short-Cell Jammed Lower Bound):**
    If a single square shell experiences zero-prime jamming (`survivingPrimesInBP1 = ∅`),
    then `∑_{q ∈ BP_2} h_q(R) = |R|` and `#125`'s `parsevalE2Q R (bp2Primes z₃ S)` satisfies
    the exact rational lower bound forced by `∑ h_q^2 ≥ ∑ h_q = |R|`. -/
theorem parsevalE2Q_short_cell_jammed_lower_bound
    {W_s z₃ S A B : ℕ}
    (hshell : SingleSquareShell S A B) (hCube : B < (z₃ + 1) ^ 3)
    (hJammed : survivingPrimesInBP1 W_s z₃ A B = ∅) :
    let R := bp1RoughSurvivors W_s z₃ A B
    let Q := bp2Primes z₃ S
    (∑ q ∈ Q, (channelHitCount R q : ℚ)) = (R.card : ℚ) ∧
    (R.card : ℚ) - 2 * (R.card : ℚ) * (∑ q ∈ Q, (channelHitCount R q : ℚ) / (q : ℚ)) +
      (R.card : ℚ) ^ 2 * (∑ q ∈ Q, 1 / ((q : ℚ) ^ 2)) ≤ parsevalE2Q R Q := by
  dsimp only
  set R := bp1RoughSurvivors W_s z₃ A B
  set Q := bp2Primes z₃ S
  have hpart := single_square_shell_exact_partition (W_s := W_s) hshell hCube
  rw [hJammed, Finset.card_empty, zero_add] at hpart
  have hfib := subset_bp2_card_eq_sum_owner_fibers hshell hCube (T := R) (Finset.Subset.refl R)
  have hsumN : ∑ q ∈ Q, channelHitCount R q = R.card := by
    have hcl : (bp2ClosedSlots W_s z₃ S A B).card = ∑ q ∈ Q, channelHitCount R q := hfib
    linarith
  have hsumQ : (∑ q ∈ Q, (channelHitCount R q : ℚ)) = (R.card : ℚ) := by
    exact_mod_cast hsumN
  refine ⟨hsumQ, ?_⟩
  rw [parsevalE2Q_expand, ← hsumQ]
  have hsq_ge : (∑ q ∈ Q, (channelHitCount R q : ℚ)) ≤ ∑ q ∈ Q, (channelHitCount R q : ℚ) ^ 2 := by
    refine Finset.sum_le_sum fun q _ => ?_
    have hnat : channelHitCount R q ≤ channelHitCount R q * channelHitCount R q :=
      Nat.le_mul_self (channelHitCount R q)
    have hq_le : (channelHitCount R q : ℚ) ≤ ((channelHitCount R q * channelHitCount R q : ℕ) : ℚ) := by
      exact_mod_cast hnat
    simpa [sq] using hq_le
  linarith

/-- **`#128.10` (Unconditional Prime Existence From a Single-Square-Shell Capacity Certificate):** -/
theorem prime_exists_of_threeBandCapacityCert {W_s z₃ S A B : ℕ}
    (C : ThreeBandCapacityCert W_s z₃ S A B) :
    ∃ r ∈ Finset.Icc A B, Nat.Prime r := by
  have hpart := single_square_shell_exact_partition (W_s := W_s) C.hShell C.hCube
  have hpos : 0 < (survivingPrimesInBP1 W_s z₃ A B).card := by linarith [C.hCapacity]
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  obtain ⟨hr_bp1, hr_pr⟩ := Finset.mem_filter.mp hr
  exact ⟨r, (Finset.mem_filter.mp hr_bp1).1, hr_pr⟩

/-- **`#128.11` (Constructive Zero-Search Finite Legendre Prefix Verification for `1 ≤ S ≤ 32`):** -/
theorem legendre_finite_prefix_verified :
    ∀ S : ℕ, 1 ≤ S → S ≤ 32 →
      ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p := by
  intro S h1 h32
  rcases S with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | S'
  · linarith
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩
  · linarith

/-- **`#128.12` (Master Legendre Closure Receiver From Open Gate `G6`):**
    Combines `legendre_finite_prefix_verified` (`1 ≤ S ≤ 32`) with `LegendreThreeBandMarginAbove S₀`
    (`S₀ ≤ 33`) to prove `LegendreConjectureTarget`. -/
theorem legendre_conjecture_of_threeBandMargin {S₀ : ℕ} (hS₀ : S₀ ≤ 33)
    (hMargin : LegendreThreeBandMarginAbove S₀) :
    LegendreConjectureTarget := by
  intro S hS1
  by_cases hle : S ≤ 32
  · exact legendre_finite_prefix_verified S hS1 hle
  · have hge : S₀ ≤ S := by linarith
    obtain ⟨W_s, z₃, ⟨C⟩⟩ := hMargin S hge
    obtain ⟨p, hp_Icc, hp_pr⟩ := prime_exists_of_threeBandCapacityCert C
    obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Icc.mp hp_Icc
    have hsub : (S + 1) * (S + 1) - 1 + 1 = (S + 1) * (S + 1) :=
      Nat.sub_add_cancel (by nlinarith)
    exact ⟨p, by linarith, by linarith, hp_pr⟩

-- ============================================================================
-- SECTION 5: UNCONDITIONAL LEGENDRE ⇒ NEXT PRIME GAP, FIRST-INCIDENCE FLOOR
--            & STAGE 2 NATIVE PULSE-SOURCE BINDING (`#128.13`–`#128.15`)
-- ============================================================================

private theorem foldl_mul_eq_one_of_all_one {l : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ l, f x = 1) (acc : ℕ) :
    l.foldl (fun a x => a * f x) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, hf x List.mem_cons_self, mul_one]
    exact ih (fun y hy => hf y (List.mem_cons_of_mem x hy)) acc

private theorem foldl_mul_zero_of_zero {l : List ℕ} {f : ℕ → ℕ} {a₀ : ℕ}
    (ha₀ : a₀ ∈ l) (hf0 : f a₀ = 0) (acc : ℕ) :
    l.foldl (fun a x => a * f x) acc = 0 := by
  induction l generalizing acc with
  | nil => cases ha₀
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha₀ with rfl | hmem
    · rw [hf0, mul_zero]
      have hzero : ∀ (m : List ℕ), m.foldl (fun a y => a * f y) 0 = 0 := fun m => by
        induction m with
        | nil => rfl
        | cons y ys ihy => simp only [List.foldl_cons, zero_mul, ihy]
      exact hzero xs
    · exact ih hmem (acc * f x)

private theorem failPrefixProdNat_le_one (primes : List ℕ) (p_n k : ℕ) :
    failPrefixProdNat primes p_n k ≤ 1 := by
  unfold failPrefixProdNat
  have hgen : ∀ (l : List ℕ) (acc : ℕ), acc ≤ 1 →
      l.foldl (fun a j => a * (1 - survivorIndicator primes p_n (j + 1))) acc ≤ 1 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      simp only [List.foldl_cons]
      exact ih _ (le_trans (Nat.mul_le_mul h (Nat.sub_le 1 _)) (by norm_num))
  exact hgen _ 1 le_rfl

private theorem foldl_add_le_of_zero_above (f : ℕ → ℕ) (M K : ℕ)
    (hle1 : ∀ k : ℕ, f k ≤ 1) (hzero : ∀ k : ℕ, K ≤ k → f k = 0) :
    (List.range M).foldl (fun s k => s + f k) 0 ≤ K := by
  have hsum : ∀ n : ℕ, (List.range n).foldl (fun s k => s + f k) 0 ≤ K := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hKm : K ≤ m
      · rw [hzero m hKm, add_zero]; exact ih
      · have h_prefix : ∀ r : ℕ, (List.range r).foldl (fun s k => s + f k) 0 ≤ r := by
          intro r
          induction r with
          | zero => simp
          | succ j ihj =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            linarith [hle1 j]
        have hm_lt : m < K := Nat.lt_of_not_ge hKm
        linarith [h_prefix m, hle1 m]
  exact hsum M

private theorem small_prime_next_witness {p : ℕ} (hp : Nat.Prime p) (hlt : p < 25) :
    ∃ q : ℕ, p < q ∧ q < 2 * p ∧ q ≤ p + 6 ∧ Nat.Prime q := by
  rcases p with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | p'
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · linarith

/-- **`#128.13` (Unconditional Legendre `⇒` Sharp `4 * √p + 2` Next-Prime Gap & Stage 2 Native Binding):**
    Proves BOTH the sharp next-prime existence bound `q ≤ p + 4 * Nat.sqrt p + 2` (`q < 2 * p`)
    AND the direct upper bound on Stage 2's native `nextPrimeGapNat primes p` and `nextPrimeNat primes p`
    (`PrimePulseGeneratorSource`). -/
theorem nextPrime_gap_le_four_sqrt_add_two_of_legendre
    (hLeg : LegendreConjectureTarget) {p : ℕ} (hp : Nat.Prime p) :
    (∃ q : ℕ, p < q ∧ q < 2 * p ∧ q ≤ p + 4 * Nat.sqrt p + 2 ∧ Nat.Prime q) ∧
    (∀ primes : List ℕ, (∀ r ∈ primes, 2 ≤ r ∧ r ≤ p) →
      nextPrimeGapNat primes p ≤ 4 * Nat.sqrt p + 2 ∧
      nextPrimeNat primes p ≤ p + 4 * Nat.sqrt p + 2) := by
  have hEx : ∃ q : ℕ, p < q ∧ q < 2 * p ∧ q ≤ p + 4 * Nat.sqrt p + 2 ∧ Nat.Prime q := by
    by_cases hlt25 : p < 25
    · obtain ⟨q, h1, h2, h6, hq⟩ := small_prime_next_witness hp hlt25
      have hsq1 : 1 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by linarith [hp.two_le])
      exact ⟨q, h1, h2, by linarith, hq⟩
    · have hp25 : 25 ≤ p := Nat.le_of_not_lt hlt25
      set S := Nat.sqrt p
      have hS5 : 5 ≤ S := Nat.le_sqrt.mpr (by linarith)
      have hS2_le : S * S ≤ p := Nat.sqrt_le p
      have hS2_ne : S * S ≠ p := fun heq => by
        have hSd : S ∣ p := ⟨S, heq.symm⟩
        rcases hp.eq_one_or_self_of_dvd S hSd with h1 | hself
        · linarith
        · nlinarith
      have hS2_lt : S * S < p := lt_of_le_of_ne hS2_le hS2_ne
      have hp_lt : p < (S + 1) * (S + 1) := Nat.lt_succ_sqrt p
      obtain ⟨q, hq_lo, hq_hi, hq_pr⟩ := hLeg (S + 1) (by linarith)
      have hq_le : q ≤ p + 4 * S + 2 := by nlinarith
      have hq_2p : q < 2 * p := by nlinarith
      exact ⟨q, lt_trans hp_lt hq_lo, hq_2p, hq_le, hq_pr⟩
  refine ⟨hEx, fun primes hprimes => ?_⟩
  obtain ⟨q, hpq, hq2p, hq_bd, hq_pr⟩ := hEx
  set dStar := q - p
  have hd_add : p + dStar = q := Nat.add_sub_of_le hpq.le
  have hd_pos : 1 ≤ dStar := by linarith
  have hsurv : survivorIndicator primes p dStar = 1 := by
    unfold survivorIndicator
    refine foldl_mul_eq_one_of_all_one (fun r hr => ?_) 1
    obtain ⟨hr2, hrp⟩ := hprimes r hr
    have hnd : ¬ (r ∣ p + dStar) := by
      rw [hd_add]
      intro hdvd
      rcases hq_pr.eq_one_or_self_of_dvd r hdvd with h1 | hself <;> linarith
    rw [bPulse_eq_zero_iff_not_dvd (by linarith) (by linarith) |>.mpr hnd]
  have hzero_above : ∀ k : ℕ, dStar - 1 ≤ k → failPrefixProdNat primes p (k + 1) = 0 := fun k hk => by
    unfold failPrefixProdNat
    refine foldl_mul_zero_of_zero (a₀ := dStar - 1) ?_ ?_ 1
    · exact List.mem_range.mpr (by linarith)
    · rw [Nat.sub_add_cancel hd_pos, hsurv]
  have hgap_le : nextPrimeGapNat primes p ≤ dStar := by
    unfold nextPrimeGapNat
    have hbd := foldl_add_le_of_zero_above
      (fun k => failPrefixProdNat primes p (k + 1)) (p - 1) (dStar - 1)
      (fun k => failPrefixProdNat_le_one primes p (k + 1)) hzero_above
    have hsub := Nat.sub_add_cancel hd_pos
    linarith
  have hd_le_bd : dStar ≤ 4 * Nat.sqrt p + 2 := by linarith
  exact ⟨le_trans hgap_le hd_le_bd, by unfold nextPrimeNat; linarith⟩

/-- **`#128.14a` (Unconditional Gap Bound `⇒` Exact First-Incidence Floor `((g - 3) / 4 + 1)^2 + 1`):** -/
theorem firstIncidenceFloor_of_gap_bound
    (hGap : ∀ p : ℕ, Nat.Prime p → ∃ q : ℕ, p < q ∧ q ≤ p + 4 * Nat.sqrt p + 2 ∧ Nat.Prime q)
    {g : ℕ} (hg : 3 ≤ g) :
    FirstIncidenceFloor g (((g - 3) / 4 + 1) ^ 2 + 1) := by
  intro p₁ hp₁ _hp₂ hfree
  obtain ⟨q, hpq, hq_le, hq_pr⟩ := hGap p₁ hp₁
  have hq_ge : p₁ + g ≤ q := by
    by_contra hlt
    exact hfree q hpq (Nat.lt_of_not_ge hlt) hq_pr
  set S := Nat.sqrt p₁
  have hg_le : g ≤ 4 * S + 2 := by linarith
  have hsub3 : g - 3 + 3 = g := Nat.sub_add_cancel hg
  have hdiv_lt : (g - 3) / 4 < S := by
    have hdm := Nat.div_add_mod (g - 3) 4
    linarith [Nat.zero_le ((g - 3) % 4)]
  have hS_ge : (g - 3) / 4 + 1 ≤ S := hdiv_lt
  have hS2_le : S * S ≤ p₁ := Nat.sqrt_le p₁
  have hS2_ne : S * S ≠ p₁ := fun heq => by
    have hS1 : 1 ≤ S := by linarith
    have hSd : S ∣ p₁ := ⟨S, heq.symm⟩
    rcases hp₁.eq_one_or_self_of_dvd S hSd with h1 | hself
    · rw [h1] at heq; norm_num at heq; exact hp₁.ne_one heq.symm
    · have hS2 : 2 ≤ S := by linarith [hp₁.two_le]
      nlinarith
  have hS2_lt : S * S < p₁ := lt_of_le_of_ne hS2_le hS2_ne
  have hpow : ((g - 3) / 4 + 1) ^ 2 ≤ S * S := by
    rw [sq]; exact Nat.mul_le_mul hS_ge hS_ge
  linarith

/-- **`#128.14b` (Unconditional Legendre `⇒` Exact First-Incidence Floor):** -/
theorem firstIncidenceFloor_of_legendre
    (hLeg : LegendreConjectureTarget) {g : ℕ} (hg : 3 ≤ g) :
    FirstIncidenceFloor g (((g - 3) / 4 + 1) ^ 2 + 1) :=
  firstIncidenceFloor_of_gap_bound
    (fun p hp => by
      obtain ⟨⟨q, h1, _, h3, h4⟩, _⟩ := nextPrime_gap_le_four_sqrt_add_two_of_legendre hLeg hp
      exact ⟨q, h1, h3, h4⟩) hg

/-- **`#128.15` (Stage 2 / `#124` Gate-1 / `#126` `k`-Like / `#005` Square-Onset Binding):**
    Binds any consecutive prime gap `(p, p + g)` simultaneously to `#124`'s `wAdmissiblePhases W g`,
    `#126`'s `k`-like minimal-factor floor, and `#005`/`#045`'s exact `interiorGapSum` identity. -/
theorem nextPrime_gate1_active_owner_and_kLike_floor
    {p g W : ℕ} (hg : 1 ≤ g) (hW : 1 ≤ W)
    (hcop_p : Nat.Coprime p W) (hcop_pg : Nat.Coprime (p + g) W) :
    p % W ∈ wAdmissiblePhases W g ∧
    (∀ k m : ℕ, 1 ≤ k → p < m → m < p + g → IsKLike k m →
      peelPrime m 0 ^ k ≤ m ∧ m < p + g) ∧
    (p + g) * (p + g) - p * p =
      (p + (p + g)) + 2 * Topologies.PureBaseN.interiorGapSum p (p + g) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold wAdmissiblePhases unitCarrier
    have hcop_mod : Nat.Coprime (p % W) W := by
      rw [Nat.Coprime, ← Nat.gcd_rec W p]; exact hcop_p.symm
    have hcop_add : Nat.Coprime (p % W + g) W := by
      have heq : (p % W + g) % W = (p + g) % W := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec W (p % W + g), heq, ← Nat.gcd_rec W (p + g)]
      exact hcop_pg.symm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hW), hcop_mod⟩, hcop_add⟩
  · intro k m hk _hpm hmpg hK
    have hstep := (kRoot_peel_step_bounds hK (by linarith : 0 < k)).1
    exact ⟨by simpa [peelCofactor] using hstep, hmpg⟩
  · exact (Topologies.PureBaseN.diff_sq_eq_endpoints_add_two_mul_interiorGapSum (by linarith)).1

end

-- ============================================================================
-- SECTION 6: `#print axioms` HYGIENE AUDIT (`#128.16` + CROSS-STAGE VERIFICATION)
-- ============================================================================

#print axioms gate1_minFac_sq_le_of_composite
#print axioms gate1_inactive_above_sqrt
#print axioms gate1_saddle_above_exact_two_hits
#print axioms gate1_saddle_below_at_least_four_hits
#print axioms subset_bp2_zero_self_overlap_and_exact_owner_witness
#print axioms subset_single_square_shell_exact_partition
#print axioms single_square_shell_exact_partition
#print axioms subset_bp2_card_eq_sum_owner_fibers
#print axioms prime_in_subset_of_owner_budget_lt
#print axioms goldbach_pair_of_reflected_shell_owner_budget_lt
#print axioms parsevalE2Q_short_cell_jammed_lower_bound
#print axioms prime_exists_of_threeBandCapacityCert
#print axioms legendre_finite_prefix_verified
#print axioms legendre_conjecture_of_threeBandMargin
#print axioms nextPrime_gap_le_four_sqrt_add_two_of_legendre
#print axioms firstIncidenceFloor_of_gap_bound
#print axioms firstIncidenceFloor_of_legendre
#print axioms nextPrime_gate1_active_owner_and_kLike_floor
#print axioms ExactFlickerTheorem.LegendreClosure.KRootReciprocalTower.legendre_universal_bp_r_cascade_injective_and_antitone
#print axioms ExactFlickerTheorem.LegendreClosure.TwinLaneBlockageAndDualGears.fib_sq_strict_sandwich_and_dual_gear_disjoint

end ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
