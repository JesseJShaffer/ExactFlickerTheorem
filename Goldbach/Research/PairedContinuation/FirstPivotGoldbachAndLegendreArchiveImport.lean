import Goldbach.Research.PairedContinuation.FirstPivotMobiusEngineArchiveImport

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FirstPivotGoldbachAndLegendreArchiveImport

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (omcWitnessPA FactorialCosetSteppingSurvivalGate
   binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
   binary_goldbach_of_factorial_coset_stepping_above_fact6_sq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FirstPivotMobiusEngineArchiveImport

/-!
# Package 1B Archive Import: `R020C`/`R023`/`R027` Goldbach Chain & Legendre Open-Shell Transfer

`LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`/`ℚ`, zero forbidden tactics/overrides) consumer of
`FirstPivotMobiusEngineArchiveImport`, imported from `PartialResearchData/ProjectReview/MathReview/`:
1. **`R023` Cubic Cofactor = Finite Small-Prime Wheel** & **`R020C` Cubic Signed Exchange** (`S - U ≤ G(E)`).
2. **`R025` Physical Conductor Frontier:** `B_d = 0` and `A_d ≤ 1` for odd `d > M`.
3. **`R027` Master Goldbach Certificate Chain:** `L25 ≤ L26 ≤ L27_site ≤ L27_grp ≤ G(E)` wired into
   `HasGoldbachPair` and `FactorialCosetSteppingSurvivalGate`.
4. **Cross-Conjecture Legendre Open-Shell `(n^2, (n+1)^2)` Transfer:** Exact primorial classifier (`F0305`),
   single-slot frontier `d > 2 * n → #(multiples) ≤ 1`, and direct Legendre prime-existence certificate.
-/

-- ============================================================================
-- Section 1: `R020C` / `R023` Cubic Physical Carrier & Exact Signed Exchange
-- ============================================================================

/-- Odd lower half-frame `3 ≤ x ≤ E / 2`. -/
def oddLower (E : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (E / 2)).filter fun x => x % 2 = 1

/-- Odd primes `3 ≤ p ≤ z`. -/
def oddPrimesLe (z : ℕ) : Finset ℕ :=
  (Finset.Icc 3 z).filter Nat.Prime

/-- Full odd-prime wheel `∏_{3 ≤ p ≤ z} p`. -/
def oddWheel (z : ℕ) : ℕ :=
  ∏ p ∈ oddPrimesLe z, p

/-- Non-resonant active odd primes `3 ≤ p ≤ z` with `p ∤ E`. -/
def activePrimes (E z : ℕ) : Finset ℕ :=
  (oddPrimesLe z).filter fun p => ¬ p ∣ E

/-- Active non-resonant wheel `W* = ∏_{r ∈ activePrimes E z} r`. -/
def activeWheel (E z : ℕ) : ℕ :=
  ∏ p ∈ activePrimes E z, p

/-- Two prime factors strictly above cutoff `z` (`p = q` includes prime squares), decidable form. -/
def roughSemiprime (z n : ℕ) : Prop :=
  ∃ p ∈ Finset.Icc (z + 1) n, p.Prime ∧ p ∣ n ∧ p ≤ n / p ∧ (n / p).Prime

instance (z n : ℕ) : Decidable (roughSemiprime z n) :=
  inferInstanceAs (Decidable (∃ p ∈ Finset.Icc (z + 1) n, p.Prime ∧ p ∣ n ∧ p ≤ n / p ∧ (n / p).Prime))

/-- Lower `PA-PA` Goldbach witness set inside `oddLower E`. -/
def goldbachOddLowerSet (E : ℕ) : Finset ℕ :=
  (oddLower E).filter fun x => x.Prime ∧ (E - x).Prime

/-- Unscreened lower prime-source pool `A = {odd prime a : z < a ≤ E / 2}`. -/
def sourcePoolA (E z : ℕ) : Finset ℕ :=
  (oddLower E).filter fun a => z < a ∧ a.Prime

/-- Unscreened upper rough-semiprime pool `B` (indexed by lower slot `x ∈ oddLower E`). -/
def upperPoolB (E z : ℕ) : Finset ℕ :=
  (oddLower E).filter fun x => roughSemiprime z (E - x)

/-- Prime-lower source core `S_0`: `z < x ≤ E / 2`, `x` prime, `gcd(E - x, oddWheel z) = 1`. -/
def sourceCore (E z : ℕ) : Finset ℕ :=
  (sourcePoolA E z).filter fun x => Nat.Coprime (E - x) (oddWheel z)

/-- Upper rough-semiprime core `U_0`: `E - x` rough semiprime and `gcd(x, oddWheel z) = 1`. -/
def upperCore (E z : ℕ) : Finset ℕ :=
  (upperPoolB E z).filter fun x => Nat.Coprime x (oddWheel z)

/-- Small lower prime-self coordinates `s`: `x ≤ z` prime with `gcd(E - x, oddWheel z) = 1`. -/
def sourceSelf (E z : ℕ) : Finset ℕ :=
  (oddLower E).filter fun x => x ≤ z ∧ x.Prime ∧ Nat.Coprime (E - x) (oddWheel z)

/-- Upper rough semiprimes paired with a small lower prime `u`: `x ≤ z` prime and `roughSemiprime`. -/
def upperSelf (E z : ℕ) : Finset ℕ :=
  (oddLower E).filter fun x => x ≤ z ∧ x.Prime ∧ roughSemiprime z (E - x)


/-- **`R023` Cubic Cofactor = Complete Small-Prime Wheel:**
    Whenever `z < p ≤ q` and `p * q < (z + 1) ^ 3`, `q` is prime iff no prime `r ≤ z` divides `q`. -/
theorem r023_cubic_cofactor_prime_iff_wheel_clear {z p q : ℕ}
    (hp : z < p) (hpq : p ≤ q) (hcub : p * q < (z + 1) ^ 3) :
    q.Prime ↔ ∀ r : ℕ, r.Prime → r ≤ z → ¬ r ∣ q := by
  have hz1 : z + 1 ≤ p := hp
  have hq_lt : q < (z + 1) ^ 2 := by
    by_contra hge
    have hge' : (z + 1) ^ 2 ≤ q := Nat.le_of_not_lt hge
    have hmul : (z + 1) ^ 3 ≤ p * q := by
      calc (z + 1) ^ 3 = (z + 1) * (z + 1) ^ 2 := by ring
        _ ≤ p * q := Nat.mul_le_mul hz1 hge'
    exact not_lt_of_ge hmul hcub
  constructor
  · intro hq r hr hrz hrq
    have hreq : r = q := (hq.eq_one_or_self_of_dvd r hrq).resolve_left hr.ne_one
    lia
  · intro hclear
    have hq2 : 2 ≤ q := by
      by_cases hz0 : z = 0
      · subst hz0
        have : p * q < 1 := by simpa using hcub
        lia
      · lia
    by_contra hnp
    set d := q.minFac
    have hd_pr : d.Prime := Nat.minFac_prime (by lia)
    have hd_dvd : d ∣ q := Nat.minFac_dvd q
    have hd_sq : d ^ 2 ≤ q := Nat.minFac_sq_le_self (by lia) hnp
    have hd_le_z : d ≤ z := by
      by_contra hgt
      have hge : z + 1 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hsq : (z + 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hge 2
      exact not_lt_of_ge (le_trans hsq hd_sq) hq_lt
    exact hclear d hd_pr hd_le_z hd_dvd

/-- **`R019C` / `R020C` Cubic Dichotomy:**
    Every odd `n ≥ 3` with `n < (z + 1) ^ 3` and `Nat.Coprime n (oddWheel z)` is either prime
    or a `z`-rough semiprime `p * q` (`z < p ≤ q`). -/
theorem r019c_cubic_prime_or_rough_semiprime {z n : ℕ}
    (hn3 : 3 ≤ n) (hnOdd : n % 2 = 1) (hcub : n < (z + 1) ^ 3)
    (hcop : Nat.Coprime n (oddWheel z)) :
    n.Prime ∨ roughSemiprime z n := by
  have hno_small : ∀ r : ℕ, r.Prime → r ≤ z → ¬ r ∣ n := by
    intro r hr hrz hrn
    by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨k, hk⟩ := hrn
      lia
    · have hr3 : 3 ≤ r := by have := hr.two_le; lia
      have hmem : r ∈ oddPrimesLe z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr3, hrz⟩, hr⟩
      have hP : ∀ p ∈ oddPrimesLe z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
      exact (coprime_prod_primes_iff hP n).mp hcop r hmem hrn
  by_cases hpr : n.Prime
  · exact Or.inl hpr
  · right
    set p := n.minFac
    set q := n / p
    have hp_pr : p.Prime := Nat.minFac_prime (by lia)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hpq_eq : p * q = n := Nat.mul_div_cancel' hp_dvd
    have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by lia) hpr
    have hp_gt_z : z < p := by
      by_contra hle
      exact hno_small p hp_pr (Nat.le_of_not_lt hle) hp_dvd
    have hp_le_q : p ≤ q := by
      have : p * p ≤ p * q := by rw [hpq_eq]; simpa [sq] using hp_sq
      exact le_of_mul_le_mul_left this hp_pr.pos
    have hq_pr : q.Prime := by
      refine (r023_cubic_cofactor_prime_iff_wheel_clear hp_gt_z hp_le_q ?_).mpr ?_
      · rwa [hpq_eq]
      · intro r hr hrz hrq
        exact hno_small r hr hrz (dvd_trans hrq ⟨p, by rw [← hpq_eq, mul_comm]⟩)
    have hp_le_n : p ≤ n := Nat.le_of_dvd (by lia) hp_dvd
    exact ⟨p, Finset.mem_Icc.mpr ⟨hp_gt_z, hp_le_n⟩, hp_pr, hp_dvd, hp_le_q, hq_pr⟩

/-- Exact signed species exchange in `ℤ` (`R019C`/`R020C`). -/
theorem r020c_four_species_signed_exchange (PP PS SS : ℕ) :
    ((PP : ℤ) + PS) - ((PS : ℤ) + SS) = (PP : ℤ) - SS := by
  ring

/-- Universal rational coupled-phase identity (`R020C`). -/
theorem r020c_coupled_phase_identity
    (S0 U0 P T smallSource smallUpper : ℕ) (alpha : ℚ) :
    ((S0 : ℚ) + smallSource) - ((U0 : ℚ) + smallUpper) =
      alpha * ((P : ℚ) - T) +
      (((S0 : ℚ) - alpha * P) - ((U0 : ℚ) - alpha * T)) +
      ((smallSource : ℚ) - smallUpper) := by
  ring

/-- One-sided coupled-error positivity gate (`R020C`). -/
theorem r020c_strict_from_coupled_error
    (main coupledError selfCorrection errorCap edgeCap : ℚ)
    (hError : -errorCap ≤ coupledError)
    (hEdge : -edgeCap ≤ selfCorrection)
    (hMain : errorCap + edgeCap < main) :
    0 < main + coupledError + selfCorrection := by
  linarith

/-- **`R020C` Unconditional Cubic Host Bound (`S_z - U_z ≤ G(E)`):**
    For EVERY even `E ≥ 6` and cutoff `z` with `E < (z + 1) ^ 3`, the full signed source-minus-upper
    margin `(S_0 + s) - (U_0 + u)` is bounded above by the exact `PA-PA` witness count `G(E)`. -/
theorem r020c_cubic_source_minus_upper_le_goldbach {E z : ℕ}
    (hEven : E % 2 = 0) (hE6 : 6 ≤ E) (hcub : E < (z + 1) ^ 3) :
    ((sourceCore E z).card : ℤ) + ((sourceSelf E z).card : ℤ) -
      (((upperCore E z).card : ℤ) + ((upperSelf E z).card : ℤ)) ≤
      ((goldbachOddLowerSet E).card : ℤ) := by
  have hdisjS : Disjoint (sourceCore E z) (sourceSelf E z) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hgt : z < x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.1
    have hle : x ≤ z := (Finset.mem_filter.mp hx2).2.1
    exact not_lt_of_ge hle hgt
  have hdisjU : Disjoint (upperCore E z) (upperSelf E z) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hcopx : Nat.Coprime x (oddWheel z) := (Finset.mem_filter.mp hx1).2
    have hx_odd : x ∈ oddLower E := (Finset.mem_filter.mp hx2).1
    have hx_le : x ≤ z := (Finset.mem_filter.mp hx2).2.1
    have hx_pr : x.Prime := (Finset.mem_filter.mp hx2).2.2.1
    have hx3 : 3 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx_odd).1).1
    have hxmem : x ∈ oddPrimesLe z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx3, hx_le⟩, hx_pr⟩
    have hP : ∀ p ∈ oddPrimesLe z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    exact (coprime_prod_primes_iff hP x).mp hcopx x hxmem (dvd_refl x)
  have hsub : sourceCore E z ∪ sourceSelf E z ⊆
      goldbachOddLowerSet E ∪ (upperCore E z ∪ upperSelf E z) := by
    intro x hx
    have hcases : x ∈ oddLower E ∧ x.Prime ∧ Nat.Coprime (E - x) (oddWheel z) ∧
        (z < x ∨ x ≤ z) := by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · obtain ⟨hxA, hcop⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxO, hgt, hpr⟩ := Finset.mem_filter.mp hxA
        exact ⟨hxO, hpr, hcop, Or.inl hgt⟩
      · obtain ⟨hxO, hle, hpr, hcop⟩ := Finset.mem_filter.mp hx2
        exact ⟨hxO, hpr, hcop, Or.inr hle⟩
    obtain ⟨hxO, hx_pr, hcop_comp, hsplit⟩ := hcases
    obtain ⟨hxIcc, hxOdd⟩ := Finset.mem_filter.mp hxO
    obtain ⟨hx3, hxHalf⟩ := Finset.mem_Icc.mp hxIcc
    have hcomp3 : 3 ≤ E - x := by lia
    have hcompOdd : (E - x) % 2 = 1 := by lia
    have hcompCub : E - x < (z + 1) ^ 3 := lt_of_le_of_lt (Nat.sub_le E x) hcub
    rcases r019c_cubic_prime_or_rough_semiprime hcomp3 hcompOdd hcompCub hcop_comp with hUpr | hUsemi
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxO, hx_pr, hUpr⟩)
    · apply Finset.mem_union_right
      rcases hsplit with hgt | hle
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨hxO, hUsemi⟩
        · have hP : ∀ p ∈ oddPrimesLe z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
          refine (coprime_prod_primes_iff hP x).mpr fun p hp hpx => ?_
          have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
          have hp_le : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          have hpeq : p = x := (hx_pr.eq_one_or_self_of_dvd p hpx).resolve_left hp_pr.ne_one
          lia
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hxO, hle, hx_pr, hUsemi⟩
  have hcard : (sourceCore E z).card + (sourceSelf E z).card ≤
      (goldbachOddLowerSet E).card + ((upperCore E z).card + (upperSelf E z).card) := by
    calc (sourceCore E z).card + (sourceSelf E z).card
        = (sourceCore E z ∪ sourceSelf E z).card := (Finset.card_union_of_disjoint hdisjS).symm
      _ ≤ (goldbachOddLowerSet E ∪ (upperCore E z ∪ upperSelf E z)).card :=
          Finset.card_le_card hsub
      _ ≤ (goldbachOddLowerSet E).card + (upperCore E z ∪ upperSelf E z).card :=
          Finset.card_union_le _ _
      _ = (goldbachOddLowerSet E).card + ((upperCore E z).card + (upperSelf E z).card) := by
          rw [Finset.card_union_of_disjoint hdisjU]
  have hcardZ : ((sourceCore E z).card : ℤ) + ((sourceSelf E z).card : ℤ) ≤
      ((goldbachOddLowerSet E).card : ℤ) +
      (((upperCore E z).card : ℤ) + ((upperSelf E z).card : ℤ)) := by
    exact_mod_cast hcard
  linarith

/-- Any strict positive lower bound on `goldbachOddLowerSet E` immediately yields an `omcWitnessPA`
    element and `HasGoldbachPair E`. -/
theorem hasGoldbachPair_of_goldbachOddLower_pos {E : ℕ}
    (hpos : 0 < (goldbachOddLowerSet E).card) :
    (omcWitnessPA E (Finset.Icc 3 (E / 2))).Nonempty ∧ HasGoldbachPair E := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hxO, hx_pr, hcomp_pr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx3, hxHalf⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hxO).1
  have hmem : x ∈ omcWitnessPA E (Finset.Icc 3 (E / 2)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx3, hxHalf⟩, hx_pr, hcomp_pr⟩
  exact ⟨⟨x, hmem⟩, ⟨x, by lia, hxHalf, hx_pr, hcomp_pr⟩⟩


-- ============================================================================
-- Section 2: `R025` Physical Conductor Frontier (`B_d = 0`, `A_d ≤ 1` for `d > M`)
-- ============================================================================

/-- **`R025` Physical Conductor Frontier — Cofactor Vanishing (`B_d = 0` for `d > M`):**
    For `E = 2 * M`, any upper-semiprime complement `0 < E - b ≤ M` has NO divisor `d > M`. -/
theorem r025_cofactor_big_conductor_empty {M d : ℕ} {B : Finset ℕ}
    (hd : M < d) (hB : ∀ b ∈ B, M ≤ b ∧ b < 2 * M) :
    (B.filter fun b => d ∣ 2 * M - b).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hdiv
  obtain ⟨hbM, hb2M⟩ := hB b hb
  have hpos : 0 < 2 * M - b := by lia
  have hle : d ≤ 2 * M - b := Nat.le_of_dvd hpos hdiv
  lia

/-- **`R025` Physical Conductor Frontier — Source Singleton (`A_d ≤ 1` for odd `d > M`):**
    For `E = 2 * M` and odd `d > M`, at most ONE odd `a < 2 * M` satisfies `d ∣ 2 * M - a`
    (namely `a = 2 * M - d`, since `(2 * M - a) / d` must be odd and `< 2`, forcing quotient `1`). -/
theorem r025_source_big_conductor_singleton {M d : ℕ} {A : Finset ℕ}
    (hd : M < d) (hdOdd : d % 2 = 1)
    (hA : ∀ a ∈ A, a % 2 = 1 ∧ a < 2 * M) :
    (A.filter fun a => d ∣ 2 * M - a).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ => ?_
  obtain ⟨ha₁A, hd₁⟩ := Finset.mem_filter.mp ha₁
  obtain ⟨ha₂A, hd₂⟩ := Finset.mem_filter.mp ha₂
  obtain ⟨hodd₁, hlt₁⟩ := hA a₁ ha₁A
  obtain ⟨hodd₂, hlt₂⟩ := hA a₂ ha₂A
  obtain ⟨k₁, hk₁⟩ := hd₁
  obtain ⟨k₂, hk₂⟩ := hd₂
  have hk1_eq : k₁ = 1 := by
    have hk1_pos : 1 ≤ k₁ := by
      by_contra h0
      have : k₁ = 0 := by lia
      rw [this, mul_zero] at hk₁
      lia
    have hk1_lt2 : k₁ < 2 := by
      by_contra hge
      have hge2 : 2 ≤ k₁ := Nat.le_of_not_lt hge
      have : 2 * d ≤ d * k₁ := by nlinarith
      lia
    lia
  have hk2_eq : k₂ = 1 := by
    have hk2_pos : 1 ≤ k₂ := by
      by_contra h0
      have : k₂ = 0 := by lia
      rw [this, mul_zero] at hk₂
      lia
    have hk2_lt2 : k₂ < 2 := by
      by_contra hge
      have hge2 : 2 ≤ k₂ := Nat.le_of_not_lt hge
      have : 2 * d ≤ d * k₂ := by nlinarith
      lia
    lia
  rw [hk1_eq, mul_one] at hk₁
  rw [hk2_eq, mul_one] at hk₂
  lia


-- ============================================================================
-- Section 3: `R027` Master Goldbach Certificate Chain & Stepping Gate Wiring
-- ============================================================================

/-- **`R025 → R026 → R027` Master Goldbach Certificate Chain:**
    Unconditionally establishes the complete ladder
    `L25 ≤ L26 ≤ L27_site ≤ L27_grp ≤ (S_0 + s) - (U_0 + u) ≤ G(E)`
    for every even `E ≥ 6`, cubic cutoff `E < (z + 1)^3`, and `1 ≤ D`, and extracts `HasGoldbachPair E`
    whenever `0 < L27_grp`. -/
theorem r027_goldbach_master_chain {E z D : ℕ}
    (hEven : E % 2 = 0) (hE6 : 6 ≤ E) (hcub : E < (z + 1) ^ 3) (hD : 1 ≤ D) :
    let R := oddPrimesLe z
    let A := sourcePoolA E z
    let B := upperPoolB E z
    let V := lowConductorMain R D A B (fun a => E - a) (fun b => b)
    let s : ℤ := (sourceSelf E z).card
    let u : ℤ := (upperSelf E z).card
    let L25 := V - chargeR025 R D A B (fun a => E - a) (fun b => b) + s - u
    let L26 := V - chargeR026 R D A B (fun a => E - a) (fun b => b) + s - u
    let L27s := V - chargeR027Site R D A B (fun a => E - a) (fun b => b) + s - u
    let L27g := V - chargeR027Group R D A B (fun a => E - a) (fun b => b) + s - u
    L25 ≤ L26 ∧ L26 ≤ L27s ∧ L27s ≤ L27g ∧ L27g ≤ ((goldbachOddLowerSet E).card : ℤ) := by
  have hP : ∀ p ∈ oddPrimesLe z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hch := r027_charge_hierarchy hP hD (A := sourcePoolA E z) (B := upperPoolB E z)
    (fun a => E - a) (fun b => b)
  have hgap := r027_exact_gap_identity hP hD (A := sourcePoolA E z) (B := upperPoolB E z)
    (fun a => E - a) (fun b => b)
  have hgap_nn : 0 ≤ ∑ r ∈ oddPrimesLe z,
      (max 0 (groupedPivotTail (oddPrimesLe z) (sourcePoolA E z) (fun a => E - a) D r) +
       max 0 (-groupedPivotTail (oddPrimesLe z) (upperPoolB E z) (fun b => b) D r)) :=
    Finset.sum_nonneg fun r _ => add_nonneg (le_max_left 0 _) (le_max_left 0 _)
  have hcore_le : lowConductorMain (oddPrimesLe z) D (sourcePoolA E z) (upperPoolB E z)
      (fun a => E - a) (fun b => b) -
      chargeR027Group (oddPrimesLe z) D (sourcePoolA E z) (upperPoolB E z)
        (fun a => E - a) (fun b => b) ≤
      ((sourceCore E z).card : ℤ) - ((upperCore E z).card : ℤ) := by
    change _ ≤ (((sourcePoolA E z).filter fun a => Nat.Coprime (E - a) (∏ r ∈ oddPrimesLe z, r)).card : ℤ) -
      (((upperPoolB E z).filter fun b => Nat.Coprime b (∏ r ∈ oddPrimesLe z, r)).card : ℤ)
    linarith
  have hG := r020c_cubic_source_minus_upper_le_goldbach hEven hE6 hcub
  dsimp only
  refine ⟨by linarith [hch.2.2], by linarith [hch.2.1], by linarith [hch.1], by linarith⟩

/-- Direct Goldbach witness extraction from strict positivity of the `R027` first-pivot group floor. -/
theorem hasGoldbachPair_of_r027_pos {E z D : ℕ}
    (hEven : E % 2 = 0) (hE6 : 6 ≤ E) (hcub : E < (z + 1) ^ 3) (hD : 1 ≤ D)
    (hpos : 0 < lowConductorMain (oddPrimesLe z) D (sourcePoolA E z) (upperPoolB E z)
        (fun a => E - a) (fun b => b) -
      chargeR027Group (oddPrimesLe z) D (sourcePoolA E z) (upperPoolB E z)
        (fun a => E - a) (fun b => b) +
      ((sourceSelf E z).card : ℤ) - ((upperSelf E z).card : ℤ)) :
    (omcWitnessPA E (Finset.Icc 3 (E / 2))).Nonempty ∧ HasGoldbachPair E := by
  have hchain := r027_goldbach_master_chain hEven hE6 hcub hD
  have hGpos : (0 : ℤ) < ((goldbachOddLowerSet E).card : ℤ) := lt_of_lt_of_le hpos hchain.2.2.2
  exact hasGoldbachPair_of_goldbachOddLower_pos (by exact_mod_cast hGpos)

/-- Uniform `R027` first-pivot survival gate above `(N₀!)^2`. -/
def FirstPivotR027SurvivalGate (N₀ : ℕ) : Prop :=
  ∀ E : ℕ, (factorialExec N₀) ^ 2 ≤ E → 2 ∣ E →
    ∃ z D : ℕ, E < (z + 1) ^ 3 ∧ 1 ≤ D ∧
      0 < lowConductorMain (oddPrimesLe z) D (sourcePoolA E z) (upperPoolB E z)
        (fun a => E - a) (fun b => b) -
      chargeR027Group (oddPrimesLe z) D (sourcePoolA E z) (upperPoolB E z)
        (fun a => E - a) (fun b => b) +
      ((sourceSelf E z).card : ℤ) - ((upperSelf E z).card : ℤ)

/-- Direct main-chain wiring into `FactorialCosetOMCRatchet.FactorialCosetSteppingSurvivalGate`. -/
theorem factorialCosetSteppingSurvivalGate_of_r027 {N₀ : ℕ} (hN : 3 ≤ N₀)
    (hcert : FirstPivotR027SurvivalGate N₀) :
    FactorialCosetSteppingSurvivalGate N₀ := by
  intro E hE hEven
  have hfac6 : 6 ≤ factorialExec N₀ := by
    have hfac_eq : ∀ n : ℕ, factorialExec n = Nat.factorial n := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        change (k + 1) * factorialExec k = (k + 1) * Nat.factorial k
        rw [ih]
    rw [hfac_eq N₀]
    exact le_trans (by norm_num : 6 ≤ Nat.factorial 3) (Nat.factorial_le hN)
  have hE6 : 6 ≤ E := by nlinarith
  have hmod : E % 2 = 0 := Nat.mod_eq_zero_of_dvd hEven
  obtain ⟨z, D, hcub, hD, hpos⟩ := hcert E hE hEven
  exact ⟨Finset.Icc 3 (E / 2), Finset.Subset.refl _, (hasGoldbachPair_of_r027_pos hmod hE6 hcub hD hpos).1⟩

/-- Main-chain `(7!)^2` Goldbach capstone via `FirstPivotR027SurvivalGate 7`. -/
theorem binary_goldbach_of_r027_above_fact7_sq
    (hcert : FirstPivotR027SurvivalGate 7) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E :=
  binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
    (factorialCosetSteppingSurvivalGate_of_r027 (by norm_num) hcert)

/-- Main-chain `(6!)^2` Goldbach capstone via `FirstPivotR027SurvivalGate 6`. -/
theorem binary_goldbach_of_r027_above_fact6_sq
    (hcert : FirstPivotR027SurvivalGate 6) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E :=
  binary_goldbach_of_factorial_coset_stepping_above_fact6_sq
    (factorialCosetSteppingSurvivalGate_of_r027 (by norm_num) hcert)

-- ============================================================================
-- Section 5: Cross-Conjecture Transfer — Legendre Open-Shell `(n^2, (n+1)^2)`
-- ============================================================================

/-- Open Legendre square shell `I_n = (n^2, (n + 1)^2)` (exact cardinality `2 * n`). -/
def legendreOpenShell (n : ℕ) : Finset ℕ :=
  Finset.Ioo (n ^ 2) ((n + 1) ^ 2)

/-- Complete prime alphabet `P_n = {prime p : 2 ≤ p ≤ n}` governing `legendreOpenShell n`. -/
def primesLe (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter Nat.Prime

/-- Exact cardinality `|I_n| = 2 * n` of the Legendre open square shell. -/
theorem card_legendreOpenShell (n : ℕ) : (legendreOpenShell n).card = 2 * n := by
  unfold legendreOpenShell
  rw [Nat.card_Ioo]
  have h1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  rw [h1]
  lia

/-- **Legendre Exact Primorial Classifier (`F0305`):**
    For `n ≥ 1` and `m ∈ (n^2, (n + 1)^2)`, `m` is prime iff `Nat.Coprime m (∏_{p ≤ n} p)`. -/
theorem legendre_shell_prime_iff_coprime {n m : ℕ} (hn : 1 ≤ n) (hm : m ∈ legendreOpenShell n) :
    m.Prime ↔ Nat.Coprime m (∏ p ∈ primesLe n, p) := by
  have hP : ∀ p ∈ primesLe n, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  rw [coprime_prod_primes_iff hP m]
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hm
  have hm2 : 2 ≤ m := by nlinarith
  constructor
  · intro hm_pr p hp hpm
    obtain ⟨hpIcc, hp_pr⟩ := Finset.mem_filter.mp hp
    have hp_le_n : p ≤ n := (Finset.mem_Icc.mp hpIcc).2
    have hpeq : p = m := (hm_pr.eq_one_or_self_of_dvd p hpm).resolve_left hp_pr.ne_one
    have hle_sq : p ≤ n ^ 2 := le_trans hp_le_n (by nlinarith)
    lia
  · intro hno
    by_contra hnp
    set p := m.minFac
    have hp_pr : p.Prime := Nat.minFac_prime (by lia)
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp_sq : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by lia) hnp
    have hp_le_n : p ≤ n := by
      by_contra hgt
      have hge : n + 1 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hsq : (n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
      exact not_lt_of_ge (le_trans hsq hp_sq) hhi
    exact hno p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le_n⟩, hp_pr⟩) hp_dvd

/-- **Legendre Single-Slot Conductor Frontier (`d > 2 * n`):**
    Inside `legendreOpenShell n`, EVERY conductor `d > 2 * n` hits at most ONE integer! -/
theorem legendre_conductor_gt_two_n_at_most_one {n d : ℕ} (hd : 2 * n < d) :
    ((legendreOpenShell n).filter fun m => d ∣ m).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ => ?_
  obtain ⟨hI₁, hd₁⟩ := Finset.mem_filter.mp hm₁
  obtain ⟨hI₂, hd₂⟩ := Finset.mem_filter.mp hm₂
  obtain ⟨hlo₁, hhi₁⟩ := Finset.mem_Ioo.mp hI₁
  obtain ⟨hlo₂, hhi₂⟩ := Finset.mem_Ioo.mp hI₂
  have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff_dvd : d ∣ m₂ - m₁ := Nat.dvd_sub hd₂ hd₁
    have hdiff_pos : 0 < m₂ - m₁ := Nat.sub_pos_of_lt hlt
    have hd_le : d ≤ m₂ - m₁ := Nat.le_of_dvd hdiff_pos hdiff_dvd
    lia
  · have hdiff_dvd : d ∣ m₁ - m₂ := Nat.dvd_sub hd₁ hd₂
    have hdiff_pos : 0 < m₁ - m₂ := Nat.sub_pos_of_lt hgt
    have hd_le : d ≤ m₁ - m₂ := Nat.le_of_dvd hdiff_pos hdiff_dvd
    lia

/-- **Legendre First-Pivot Signed Group Lower Certificate (Direct `R026`/`R027` Transfer):**
    Instantiating `R027` with `A = legendreOpenShell n`, `B = ∅`, `R = primesLe n`, and `fA = id`
    proves `V_D(n) - ∑_{p ≤ n} (-T_leg(p; D))_+ ≤ #{primes in (n^2, (n+1)^2)}` unconditionally
    for all `n ≥ 1` and `D ≥ 1`, so positivity certifies a Legendre prime in `(n^2, (n + 1)^2)`! -/
theorem legendre_firstPivot_group_lower_le_primeCount {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) :
    let R := primesLe n
    let I := legendreOpenShell n
    lowConductorMain R D I ∅ id id - chargeR027Group R D I ∅ id id ≤
      ((I.filter Nat.Prime).card : ℤ) := by
  have hP : ∀ p ∈ primesLe n, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hgap := r027_exact_gap_identity hP hD (A := legendreOpenShell n) (B := ∅) id id
  have hgap_nn : 0 ≤ ∑ r ∈ primesLe n,
      (max 0 (groupedPivotTail (primesLe n) (legendreOpenShell n) id D r) +
       max 0 (-groupedPivotTail (primesLe n) ∅ id D r)) :=
    Finset.sum_nonneg fun r _ => add_nonneg (le_max_left 0 _) (le_max_left 0 _)
  have hcard_eq : (legendreOpenShell n).filter (fun m => Nat.Coprime m (∏ r ∈ primesLe n, r)) =
      (legendreOpenShell n).filter Nat.Prime := by
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hm, hc⟩ => ⟨hm, (legendre_shell_prime_iff_coprime hn hm).mpr hc⟩,
      fun ⟨hm, hp⟩ => ⟨hm, (legendre_shell_prime_iff_coprime hn hm).mp hp⟩⟩
  have hB0 : (((∅ : Finset ℕ).filter fun b => Nat.Coprime b (∏ r ∈ primesLe n, r)).card : ℤ) = 0 := by
    simp
  simp only [id_eq] at hgap
  rw [hcard_eq, hB0, sub_zero] at hgap
  dsimp only
  linarith

/-- Direct Legendre prime-existence witness from strict positivity of the `R027` first-pivot floor. -/
theorem exists_legendre_prime_of_r027_pos {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hpos : 0 < lowConductorMain (primesLe n) D (legendreOpenShell n) ∅ id id -
      chargeR027Group (primesLe n) D (legendreOpenShell n) ∅ id id) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hle := legendre_firstPivot_group_lower_le_primeCount hn hD
  have hcard_pos : 0 < ((legendreOpenShell n).filter Nat.Prime).card := by
    have : (0 : ℤ) < (((legendreOpenShell n).filter Nat.Prime).card : ℤ) := lt_of_lt_of_le hpos hle
    exact_mod_cast this
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hI
  exact ⟨p, hlo, hhi, hpr⟩

#print axioms r023_cubic_cofactor_prime_iff_wheel_clear
#print axioms r019c_cubic_prime_or_rough_semiprime
#print axioms r020c_cubic_source_minus_upper_le_goldbach
#print axioms r025_cofactor_big_conductor_empty
#print axioms r025_source_big_conductor_singleton
#print axioms r027_goldbach_master_chain
#print axioms hasGoldbachPair_of_r027_pos
#print axioms binary_goldbach_of_r027_above_fact7_sq
#print axioms binary_goldbach_of_r027_above_fact6_sq
#print axioms legendre_shell_prime_iff_coprime
#print axioms legendre_conductor_gt_two_n_at_most_one
#print axioms legendre_firstPivot_group_lower_le_primeCount
#print axioms exists_legendre_prime_of_r027_pos

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FirstPivotGoldbachAndLegendreArchiveImport
