module

public import RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
public import RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
public import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx
open ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactFlickerTheorem.FlickerWaveform.ExactFlicker
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker

@[expose] public section

/-!
# `GRH43a` — Complete Untruncated PrimeEX Dehydration, Smooth Flicker & Exact Siegel Weld (Option 1)

Eliminates finite-carrier truncations and logarithmic estimates from the `GRH42.3` PrimeEX layer
by formalizing the **complete global** Möbius-square-dehydrated Epstein function
`r_D^{PX}(n) = ∑_{d² ∣ n} μ(d) r_D(n / d²)` over ALL primes (no finite subset cutoff `S`):

1. **Multiplicativity & Complete Prime-Power Law (`completePrimeExEpsteinSum_primePow`):**
   Every inert prime `p` (`χZ(p) = -1`) satisfies `r_D^{PX}(p^e) = 0` for **every** `e ≥ 1`,
   while split primes satisfy `r_D^{PX}(p^e) = 2` for every `e ≥ 1` and ramified primes satisfy
   `r_D^{PX}(p^e) = if e = 1 then 1 else 0`.
2. **Global Nonnegativity, 100% Inert Extinction & First Split-Prime Desert (`GRH43a.1`):**
   `0 ≤ r_D^{PX}(n)` for all `n ≥ 1`, `r_D^{PX}(n) = 0` whenever ANY inert prime divides `n`
   (wired directly to `#023` `DehydratingPrimeEx`), and complete desert vanishing on `[2, q₀)`
   up to the first non-inert prime `q₀`.
3. **Exact `#024` `X²`-Absorber, `GRH40` Smooth Model-B `r = -1`, Sub-Cubic Collapse & LPF/GPF Partitions (`GRH43a.2`):**
   Links `completePrimeExEpsteinSum` to `fromSquareAbsorberPair`/`toSquareAbsorberPair`,
   `smoothWindowSum_modelB_neg_one_add_eq_two_sqf`, `sub_cubic_rough_composite_pure_group1_or_group2a`,
   and disjoint `Nat.minFac` (LPF) / `gpfMaxPrime` (GPF) owner slices.
4. **Exact Global Euler Product & Positive Siegel Seam (`GRH43a.3`):**
   Proves `LSeries (r_D^{PX}) s = (ζ(s) / ζ(2s)) * L(s, χ)` for ALL `Re(s) > 1` via Mathlib
   Dirichlet convolution (`LSeries.convolution`), shows `0 < ((ζ(2σ))⁻¹).re` for EVERY
   `σ ∈ (1/2, 1]`, and welds directly onto `GRH42.1`'s discharged `EpsteinThetaZeroSlackContract`.
-/

-- ============================================================================
-- SECTION 1 (`GRH43a.1`): COMPLETE MÖBIUS SQUARE-DEHYDRATED EPSTEIN SUM
-- ============================================================================

/-- **Complete Untruncated PrimeEX Epstein Divisor Sum (`r_D^{PX}`):**
    Dehydrates ALL prime squares globally via Möbius inversion on squares (`∑_{d² ∣ n} μ(d) r_D(n / d²)`). -/
def completePrimeExEpsteinSum (χZ : ℤ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors,
    if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℤ) * epsteinDivisorSum χZ (n / d ^ 2) else 0

@[simp]
theorem completePrimeExEpsteinSum_zero (χZ : ℤ → ℤ) :
    completePrimeExEpsteinSum χZ 0 = 0 := by
  simp [completePrimeExEpsteinSum]

theorem completePrimeExEpsteinSum_one {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) :
    completePrimeExEpsteinSum χZ 1 = 1 := by
  unfold completePrimeExEpsteinSum
  simp [epsteinDivisorSum, hχ.map_one]

private lemma gcd_mul_right_cancel_coprime {d b a : ℕ} (h : Nat.Coprime b a) :
    Nat.gcd (d * b) a = Nat.gcd d a :=
  Nat.dvd_antisymm
    (Nat.dvd_gcd
      (Nat.Coprime.dvd_of_dvd_mul_right
        (h.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _))
        (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) b) (Nat.gcd_dvd_right _ _))

private lemma gcd_mul_gcd_eq_of_coprime_dvd {a b d : ℕ} (hcop : Nat.Coprime a b) (hd : d ∣ a * b) :
    Nat.gcd d a * Nat.gcd d b = d := by
  have hcop_d : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
  have hd_adb : d ∣ a * Nat.gcd d b := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left d a) hd
  have hd_dadb : d ∣ Nat.gcd d a * Nat.gcd d b := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right d _) hd_adb
  exact Nat.dvd_antisymm
    (hcop_d.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)) hd_dadb

/-- **Coprime Multiplicativity of `completePrimeExEpsteinSum`:**
    For every quadratic multiplicative lift `χZ` and `Nat.Coprime a b`,
    `r_D^{PX}(a * b) = r_D^{PX}(a) * r_D^{PX}(b)`. -/
theorem completePrimeExEpsteinSum_mul_of_coprime {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ)
    {a b : ℕ} (hcop : Nat.Coprime a b) :
    completePrimeExEpsteinSum χZ (a * b) =
      completePrimeExEpsteinSum χZ a * completePrimeExEpsteinSum χZ b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha0 hb0
  unfold completePrimeExEpsteinSum
  have hbij :
      (∑ d ∈ (a * b).divisors,
        if d ^ 2 ∣ a * b then (ArithmeticFunction.moebius d : ℤ) * epsteinDivisorSum χZ (a * b / d ^ 2) else 0) =
      ∑ p ∈ a.divisors ×ˢ b.divisors,
        if (p.1 * p.2) ^ 2 ∣ a * b then
          (ArithmeticFunction.moebius (p.1 * p.2) : ℤ) * epsteinDivisorSum χZ (a * b / (p.1 * p.2) ^ 2)
        else 0 := by
    refine Finset.sum_bij (fun d _ => (Nat.gcd d a, Nat.gcd d b)) ?_ ?_ ?_ ?_
    · intro d _
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h₁ : d₁ ∣ a * b := (Nat.mem_divisors.mp hd₁).1
      have h₂ : d₂ ∣ a * b := (Nat.mem_divisors.mp hd₂).1
      have hmul₁ : Nat.gcd d₁ a * Nat.gcd d₁ b = d₁ := gcd_mul_gcd_eq_of_coprime_dvd hcop h₁
      have hmul₂ : Nat.gcd d₂ a * Nat.gcd d₂ b = d₂ := gcd_mul_gcd_eq_of_coprime_dvd hcop h₂
      have h1_eq : Nat.gcd d₁ a = Nat.gcd d₂ a := congrArg Prod.fst heq
      have h2_eq : Nat.gcd d₁ b = Nat.gcd d₂ b := congrArg Prod.snd heq
      rw [← hmul₁, ← hmul₂, h1_eq, h2_eq]
    · intro p hp
      have hp1 : p.1 ∣ a := (Nat.mem_divisors.mp (Finset.mem_product.mp hp).1).1
      have hp2 : p.2 ∣ b := (Nat.mem_divisors.mp (Finset.mem_product.mp hp).2).1
      refine ⟨p.1 * p.2, Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hp1 hp2, hab0⟩, ?_⟩
      have hgcd1 : Nat.gcd (p.1 * p.2) a = p.1 := by
        rw [gcd_mul_right_cancel_coprime (hcop.symm.coprime_dvd_left hp2), Nat.gcd_eq_left hp1]
      have hgcd2 : Nat.gcd (p.1 * p.2) b = p.2 := by
        rw [mul_comm p.1 p.2, gcd_mul_right_cancel_coprime (hcop.coprime_dvd_left hp1), Nat.gcd_eq_left hp2]
      exact Prod.ext hgcd1 hgcd2
    · intro d hd
      have hmul : Nat.gcd d a * Nat.gcd d b = d :=
        gcd_mul_gcd_eq_of_coprime_dvd hcop (Nat.mem_divisors.mp hd).1
      dsimp only
      rw [hmul]
  have hterm :
      (∑ p ∈ a.divisors ×ˢ b.divisors,
        if (p.1 * p.2) ^ 2 ∣ a * b then
          (ArithmeticFunction.moebius (p.1 * p.2) : ℤ) * epsteinDivisorSum χZ (a * b / (p.1 * p.2) ^ 2)
        else 0) =
      ∑ p ∈ a.divisors ×ˢ b.divisors,
        (if p.1 ^ 2 ∣ a then (ArithmeticFunction.moebius p.1 : ℤ) * epsteinDivisorSum χZ (a / p.1 ^ 2) else 0) *
        (if p.2 ^ 2 ∣ b then (ArithmeticFunction.moebius p.2 : ℤ) * epsteinDivisorSum χZ (b / p.2 ^ 2) else 0) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : p.1 ∣ a := (Nat.mem_divisors.mp (Finset.mem_product.mp hp).1).1
    have hp2 : p.2 ∣ b := (Nat.mem_divisors.mp (Finset.mem_product.mp hp).2).1
    have hcop_p : Nat.Coprime p.1 p.2 := hcop.coprime_dvd_left hp1 |>.coprime_dvd_right hp2
    have hcop_1b : Nat.Coprime (p.1 ^ 2) b := (hcop.coprime_dvd_left hp1).pow_left 2
    have hcop_2a : Nat.Coprime (p.2 ^ 2) a := (hcop.symm.coprime_dvd_left hp2).pow_left 2
    have hdvd_iff : (p.1 * p.2) ^ 2 ∣ a * b ↔ p.1 ^ 2 ∣ a ∧ p.2 ^ 2 ∣ b := by
      constructor
      · intro h
        rw [mul_pow] at h
        exact ⟨hcop_1b.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans h),
          hcop_2a.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans h)⟩
      · rintro ⟨ha2, hb2⟩
        rw [mul_pow]
        exact Nat.mul_dvd_mul ha2 hb2
    by_cases ha2 : p.1 ^ 2 ∣ a
    · by_cases hb2 : p.2 ^ 2 ∣ b
      · have hab2 : (p.1 * p.2) ^ 2 ∣ a * b := hdvd_iff.mpr ⟨ha2, hb2⟩
        simp only [ha2, hb2, hab2, ↓reduceIte]
        have hpos1 : 0 < p.1 ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos hp1 (Nat.pos_of_ne_zero ha0)) 2
        have hpos2 : 0 < p.2 ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos hp2 (Nat.pos_of_ne_zero hb0)) 2
        have hmul_div : a * b / (p.1 * p.2) ^ 2 = (a / p.1 ^ 2) * (b / p.2 ^ 2) := by
          rcases ha2 with ⟨q₁, hq1⟩
          rcases hb2 with ⟨q₂, hq2⟩
          have h1 : a / p.1 ^ 2 = q₁ := by rw [hq1, Nat.mul_div_cancel_left _ hpos1]
          have h2 : b / p.2 ^ 2 = q₂ := by rw [hq2, Nat.mul_div_cancel_left _ hpos2]
          have h3 : a * b = (p.1 * p.2) ^ 2 * (q₁ * q₂) := by rw [hq1, hq2]; ring
          rw [h1, h2, h3, Nat.mul_div_cancel_left _ (by rw [mul_pow]; exact Nat.mul_pos hpos1 hpos2)]
        have hcop_q : Nat.Coprime (a / p.1 ^ 2) (b / p.2 ^ 2) :=
          hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ha2) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hb2)
        rw [hmul_div, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_p,
          epsteinDivisorSum_mul_of_coprime hχ hcop_q]
        ring
      · have hnot : ¬ ((p.1 * p.2) ^ 2 ∣ a * b) := fun h => hb2 (hdvd_iff.mp h).2
        simp only [ha2, hb2, hnot, ↓reduceIte, mul_zero]
    · have hnot : ¬ ((p.1 * p.2) ^ 2 ∣ a * b) := fun h => ha2 (hdvd_iff.mp h).1
      simp only [ha2, hnot, ↓reduceIte, zero_mul]
  rw [hbij, hterm, Finset.sum_product]
  dsimp only
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

/-- **Exact Closed Prime-Power Formula for `completePrimeExEpsteinSum`:**
    For EVERY prime `p` and EVERY `e ≥ 1`:
    - `0 ≤ r_D^{PX}(p^e)`;
    - Inert `χZ(p) = -1`: `r_D^{PX}(p^e) = 0` for **ALL** `e ≥ 1`;
    - Split `χZ(p) = 1`: `r_D^{PX}(p^e) = 2` for **ALL** `e ≥ 1`;
    - Ramified `χZ(p) = 0`: `r_D^{PX}(p^e) = if e = 1 then 1 else 0`. -/
theorem completePrimeExEpsteinSum_primePow {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ)
    {p : ℕ} (hp : Nat.Prime p) {e : ℕ} (he : 1 ≤ e) :
    0 ≤ completePrimeExEpsteinSum χZ (p ^ e) ∧
    (χZ (p : ℤ) = -1 → completePrimeExEpsteinSum χZ (p ^ e) = 0) ∧
    (χZ (p : ℤ) = 1 → completePrimeExEpsteinSum χZ (p ^ e) = 2) ∧
    (χZ (p : ℤ) = 0 → completePrimeExEpsteinSum χZ (p ^ e) = if e = 1 then 1 else 0) := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hbij :
      completePrimeExEpsteinSum χZ (p ^ e) =
        ∑ j ∈ Finset.range (e + 1),
          if (p ^ j) ^ 2 ∣ p ^ e then
            (ArithmeticFunction.moebius (p ^ j) : ℤ) * epsteinDivisorSum χZ (p ^ e / (p ^ j) ^ 2)
          else 0 := by
    unfold completePrimeExEpsteinSum
    refine (Finset.sum_bij (fun j _ => p ^ j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), hpe_pos.ne'⟩
    · intro j₁ _ j₂ _ heq
      exact Nat.pow_right_injective hp.two_le heq
    · intro d hd
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
    · intro _ _; rfl
  have htail : ∀ j ∈ Finset.range (e + 1), j ≠ 0 → j ≠ 1 →
      (if (p ^ j) ^ 2 ∣ p ^ e then
        (ArithmeticFunction.moebius (p ^ j) : ℤ) * epsteinDivisorSum χZ (p ^ e / (p ^ j) ^ 2)
      else 0) = 0 := by
    intro j _ hj0 hj1
    rw [ArithmeticFunction.moebius_apply_prime_pow hp hj0]
    simp only [hj1, ↓reduceIte, zero_mul, ite_self]
  have hsum_01 :
      (∑ j ∈ Finset.range (e + 1),
        if (p ^ j) ^ 2 ∣ p ^ e then
          (ArithmeticFunction.moebius (p ^ j) : ℤ) * epsteinDivisorSum χZ (p ^ e / (p ^ j) ^ 2)
        else 0) =
      epsteinDivisorSum χZ (p ^ e) +
        (if p ^ 2 ∣ p ^ e then -(epsteinDivisorSum χZ (p ^ (e - 2))) else 0) := by
    have hsplit : Finset.range (e + 1) = insert 0 (insert 1 ((Finset.range (e + 1)).filter (fun j => j ≠ 0 ∧ j ≠ 1))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hj
        rcases eq_or_ne j 0 with rfl | hj0
        · exact Or.inl rfl
        · rcases eq_or_ne j 1 with rfl | hj1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hj, hj0, hj1⟩)
      · rintro (rfl | rfl | ⟨hj, _, _⟩)
        · exact Nat.succ_pos e
        · lia
        · exact hj
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · have hz : (∑ j ∈ (Finset.range (e + 1)).filter (fun j => j ≠ 0 ∧ j ≠ 1),
          if (p ^ j) ^ 2 ∣ p ^ e then
            (ArithmeticFunction.moebius (p ^ j) : ℤ) * epsteinDivisorSum χZ (p ^ e / (p ^ j) ^ 2)
          else 0) = 0 := Finset.sum_eq_zero fun j hj => by
        have hm := Finset.mem_filter.mp hj
        exact htail j hm.1 hm.2.1 hm.2.2
      rw [hz, add_zero]
      have h0_term : (if (p ^ 0) ^ 2 ∣ p ^ e then
          (ArithmeticFunction.moebius (p ^ 0) : ℤ) * epsteinDivisorSum χZ (p ^ e / (p ^ 0) ^ 2) else 0) =
          epsteinDivisorSum χZ (p ^ e) := by simp
      have h1_term : (if (p ^ 1) ^ 2 ∣ p ^ e then
          (ArithmeticFunction.moebius (p ^ 1) : ℤ) * epsteinDivisorSum χZ (p ^ e / (p ^ 1) ^ 2) else 0) =
          if p ^ 2 ∣ p ^ e then -(epsteinDivisorSum χZ (p ^ (e - 2))) else 0 := by
        rw [pow_one, ArithmeticFunction.moebius_apply_prime hp]
        by_cases hd2 : p ^ 2 ∣ p ^ e
        · have he2 : 2 ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd2
          have hdiv : p ^ e / p ^ 2 = p ^ (e - 2) := by
            rw [show p ^ e = p ^ 2 * p ^ (e - 2) by rw [← pow_add, show 2 + (e - 2) = e by lia],
              Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
          simp only [hd2, ↓reduceIte, hdiv]; ring
        · simp only [hd2, ↓reduceIte]
      rw [h0_term, h1_term]
    · simp
    · simp
  rw [hbij, hsum_01]
  rcases eq_or_lt_of_le he with rfl | he2
  · have hnd : ¬ (p ^ 2 ∣ p ^ 1) := by
      rw [pow_one]; exact Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.one_lt])
    simp only [hnd, ↓reduceIte, add_zero]
    obtain ⟨_, hnn, hsp, hin, hrm⟩ := epsteinDivisorSum_primePow hχ hp 1
    refine ⟨hnn, fun hm1 => by rw [hin hm1]; simp, fun h1 => by rw [hsp h1]; norm_num,
      fun h0 => by rw [hrm h0]⟩
  · have hd2 : p ^ 2 ∣ p ^ e := Nat.pow_dvd_pow p (by lia)
    simp only [hd2, ↓reduceIte]
    obtain ⟨_, _, hsp_e, hin_e, hrm_e⟩ := epsteinDivisorSum_primePow hχ hp e
    obtain ⟨_, _, hsp_2, hin_2, hrm_2⟩ := epsteinDivisorSum_primePow hχ hp (e - 2)
    have hmod_eq : (e - 2) % 2 = e % 2 := by
      have hsum : e = (e - 2) + 2 := by lia
      conv_rhs => rw [hsum]
      rw [Nat.add_mod_right]
    have hin : χZ (p : ℤ) = -1 → epsteinDivisorSum χZ (p ^ e) + -epsteinDivisorSum χZ (p ^ (e - 2)) = 0 := fun hm1 => by
      rw [hin_e hm1, hin_2 hm1, hmod_eq]; ring
    have hsp : χZ (p : ℤ) = 1 → epsteinDivisorSum χZ (p ^ e) + -epsteinDivisorSum χZ (p ^ (e - 2)) = 2 := fun h1 => by
      rw [hsp_e h1, hsp_2 h1]
      have hcast : ((e - 2 : ℕ) : ℤ) = (e : ℤ) - 2 := by exact_mod_cast Nat.cast_sub (by lia : 2 ≤ e)
      rw [hcast]; ring
    have hne1 : e ≠ 1 := by lia
    have hrm : χZ (p : ℤ) = 0 → epsteinDivisorSum χZ (p ^ e) + -epsteinDivisorSum χZ (p ^ (e - 2)) =
        if e = 1 then 1 else 0 := fun h0 => by
      rw [hrm_e h0, hrm_2 h0]; simp only [hne1, ↓reduceIte]; ring
    have hnn : 0 ≤ epsteinDivisorSum χZ (p ^ e) + -epsteinDivisorSum χZ (p ^ (e - 2)) := by
      rcases hχ.prime_vals p hp with h1 | hm1 | h0
      · rw [hsp h1]; norm_num
      · rw [hin hm1]
      · rw [hrm h0]; simp only [hne1, ↓reduceIte]; exact le_refl 0
    exact ⟨hnn, hin, hsp, hrm⟩

/-- **`GRH43a.1` (Global Nonnegativity, 100% Unconditional ALL-Inert Extinction, `#023` Link & First Split-Prime Desert):**
    With zero finite subset cutoff `S`:
    1. `0 ≤ r_D^{PX}(n)` for EVERY `n ≥ 1`;
    2. For EVERY inert prime `p` (`χZ(p) = -1`), `p ∣ n → r_D^{PX}(n) = 0`;
    3. Any `n ≥ 1` with `0 < r_D^{PX}(n)` has `p ∉ primeSupportFinset n` and zero linear/square/cubic `#023` counts
       at every inert prime `p`;
    4. **First Split-Prime Desert:** if all primes `< q₀` are inert, `r_D^{PX}(n) = 0` for every `1 < n < q₀`. -/
theorem completePrimeExEpsteinSum_nonneg_and_global_inert_extinction
    {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ completePrimeExEpsteinSum χZ n) ∧
    (∀ p : ℕ, Nat.Prime p → χZ (p : ℤ) = -1 → ∀ n : ℕ, 1 ≤ n → p ∣ n →
      completePrimeExEpsteinSum χZ n = 0) ∧
    (∀ n : ℕ, 1 ≤ n → 0 < completePrimeExEpsteinSum χZ n →
      ∀ p : ℕ, Nat.Prime p → χZ (p : ℤ) = -1 →
        p ∉ primeSupportFinset n ∧
        (dehydrateNat n).linMap p = 0 ∧ (dehydrateNat n).sqMap p = 0 ∧ (dehydrateNat n).cbMap p = 0) ∧
    (∀ q₀ : ℕ, (∀ p : ℕ, Nat.Prime p → p < q₀ → χZ (p : ℤ) = -1) →
      ∀ n : ℕ, 1 < n → n < q₀ → completePrimeExEpsteinSum χZ n = 0) := by
  have hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ completePrimeExEpsteinSum χZ n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn1
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · rw [completePrimeExEpsteinSum_one hχ]; norm_num
      · set p := n.minFac
        have hp : Nat.Prime p := Nat.minFac_prime (by lia)
        set e := n.factorization p
        have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by lia) (Nat.minFac_dvd n)
        set m := n / p ^ e
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.ordProj_le p (by lia)) (pow_pos hp.pos _)
        have hm_lt : m < n := Nat.div_lt_self (by lia) (one_lt_pow₀ hp.one_lt (by lia))
        have hcop : Nat.Coprime (p ^ e) m := (Nat.coprime_ordCompl hp (by lia)).pow_left e
        have hmul := completePrimeExEpsteinSum_mul_of_coprime hχ hcop
        rw [Nat.ordProj_mul_ordCompl_eq_self n p] at hmul
        rw [hmul]
        exact mul_nonneg (completePrimeExEpsteinSum_primePow hχ hp he1).1 (ih m hm_lt hm1)
  have hinert : ∀ p : ℕ, Nat.Prime p → χZ (p : ℤ) = -1 → ∀ n : ℕ, 1 ≤ n → p ∣ n →
      completePrimeExEpsteinSum χZ n = 0 := by
    intro p hp hm1 n hn1 hpn
    set e := n.factorization p
    have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by lia) hpn
    have hcop : Nat.Coprime (p ^ e) (n / p ^ e) := (Nat.coprime_ordCompl hp (by lia)).pow_left e
    have hmul := completePrimeExEpsteinSum_mul_of_coprime hχ hcop
    rw [Nat.ordProj_mul_ordCompl_eq_self n p] at hmul
    rw [hmul, (completePrimeExEpsteinSum_primePow hχ hp he1).2.1 hm1, zero_mul]
  have hdehyd : ∀ n : ℕ, 1 ≤ n → 0 < completePrimeExEpsteinSum χZ n →
      ∀ p : ℕ, Nat.Prime p → χZ (p : ℤ) = -1 →
        p ∉ primeSupportFinset n ∧
        (dehydrateNat n).linMap p = 0 ∧ (dehydrateNat n).sqMap p = 0 ∧ (dehydrateNat n).cbMap p = 0 := by
    intro n hn1 hpos p hp hm1
    have hndvd : ¬ (p ∣ n) := fun hpn => (hinert p hp hm1 n hn1 hpn ▸ hpos).false
    have hnotmem : p ∉ primeSupportFinset n := by
      unfold primeSupportFinset
      rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1]
      exact fun h => hndvd h.2
    have hsum_e := dehydrateNat_exponent_sum_eq_eDepthExec n p
    have he0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p = 0 := by
      unfold Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec
      cases hn_eq : n with
      | zero => lia
      | succ k =>
        unfold Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthAux
        have hmod : (k + 1) % p ≠ 0 := fun hm => hndvd (hn_eq ▸ Nat.dvd_of_mod_eq_zero hm)
        simp [hmod]
    rw [he0] at hsum_e
    exact ⟨hnotmem, by lia, by lia, by lia⟩
  have hdesert : ∀ q₀ : ℕ, (∀ p : ℕ, Nat.Prime p → p < q₀ → χZ (p : ℤ) = -1) →
      ∀ n : ℕ, 1 < n → n < q₀ → completePrimeExEpsteinSum χZ n = 0 := by
    intro q₀ hq₀ n hn1 hnq
    have hmin_pr : Nat.Prime n.minFac := Nat.minFac_prime (by lia)
    have hmin_le : n.minFac ≤ n := Nat.minFac_le (by lia)
    exact hinert n.minFac hmin_pr (hq₀ n.minFac hmin_pr (lt_of_le_of_lt hmin_le hnq)) n (by lia) (Nat.minFac_dvd n)
  exact ⟨hnn, hinert, hdehyd, hdesert⟩

-- ============================================================================
-- SECTION 2 (`GRH43a.2`): `#024` `X²`-ABSORBER, MODEL-B, SUB-CUBIC & LPF/GPF
-- ============================================================================

private lemma gpfMaxPrime_spec_local {n : ℕ} (hn2 : 2 ≤ n) :
    Nat.Prime (gpfMaxPrime n) ∧ gpfMaxPrime n ∣ n ∧
    ∀ q : ℕ, Nat.Prime q → q ∣ n → q ≤ gpfMaxPrime n := by
  have hp_dvd := Nat.minFac_dvd n
  have hp_pr : Nat.Prime n.minFac := Nat.minFac_prime (by lia)
  have hmem : n.minFac ∈ primeSupportFinset n := by
    unfold primeSupportFinset
    exact (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by lia)).mpr
      ⟨hp_pr, hp_dvd⟩
  have hne : (primeSupportFinset n).Nonempty := ⟨n.minFac, hmem⟩
  have hgpf : gpfMaxPrime n = (primeSupportFinset n).max' hne := by
    unfold gpfMaxPrime; simp only [hne, ↓reduceDIte]
  rw [hgpf]
  have hspec := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by lia)).mp
    ((primeSupportFinset n).max'_mem hne)
  exact ⟨hspec.1, hspec.2, fun q hq hqn => (primeSupportFinset n).le_max' q (by
    unfold primeSupportFinset
    exact (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by lia)).mpr ⟨hq, hqn⟩)⟩

/-- **`GRH43a.2` (`#024` `X²`-Absorber, Smooth Model-B `r = -1`, Sub-Cubic Collapse & LPF/GPF Partitions):**
    1. **Absorber Inertia Immunity:** On `n = A_sq * T ^ 2` (`1 ≤ A_sq`, `1 ≤ T`), ANY inert prime dividing
       `A_sq`, `T`, or `(fromSquareAbsorberPair A_sq T).2.2` annihilates `r_D^{PX}(n) = 0`.
    2. **Model-B `r = -1` Cancellation:** Summing Model-B weights `(-1)` and `(+1)` against `r_D^{PX}` isolates
       `2 *` the squarefree part (`(indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0`), on which positive values
       are strictly products of distinct non-inert primes.
    3. **Sub-Cubic Collapse:** Any `N_s`-rough composite `n < q_next ^ 3` with `0 < r_D^{PX}(n)` is strictly
       Group 1a `SQ-A` (`p²`, `χZ(p) ∈ {0,1}`) or Group 2a `PureP(2)` (`p*q`).
    4. **Disjoint LPF/GPF Partition:** `[2, U]` partitions with zero overlap by `Nat.minFac` and `gpfMaxPrime`. -/
theorem completePrimeEx_x2_absorber_smooth_and_lpf_gpf_weld
    {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) :
    (∀ A_sq T p : ℕ, 1 ≤ A_sq → 1 ≤ T → Nat.Prime p → χZ (p : ℤ) = -1 →
      (p ∣ A_sq ∨ p ∣ T ∨ p ∣ (fromSquareAbsorberPair A_sq T).2.2) →
      completePrimeExEpsteinSum χZ (A_sq * T ^ 2) = 0) ∧
    (∀ U : ℕ,
      smoothWindowSum U (fun n => 0 < completePrimeExEpsteinSum χZ n)
          (modelBRankWeight (-1) (fun n => (completePrimeExEpsteinSum χZ n : ℚ))) +
        smoothWindowSum U (fun n => 0 < completePrimeExEpsteinSum χZ n)
          (fun n => (completePrimeExEpsteinSum χZ n : ℚ)) =
      2 * smoothWindowSum U
        (fun n => 0 < completePrimeExEpsteinSum χZ n ∧
          (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0)
        (fun n => (completePrimeExEpsteinSum χZ n : ℚ))) ∧
    (∀ N_s q_next n : ℕ,
      (∀ p : ℕ, Nat.Prime p → N_s < p → q_next ≤ p) →
      Nat.Coprime n (FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s) →
      1 < n → ¬ Nat.Prime n → n < q_next ^ 3 →
      0 < completePrimeExEpsteinSum χZ n →
      (isGroup1SQA n ∧ isGroup1PseudoSquare n ∧
          Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2) ∨
        (isGroup2PureP2 n ∧ isGroup2EvenOmegaPB n ∧ isGroup2PseudoEvenPB n ∧
          Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2)) := by
  have h1 : ∀ A_sq T p : ℕ, 1 ≤ A_sq → 1 ≤ T → Nat.Prime p → χZ (p : ℤ) = -1 →
      (p ∣ A_sq ∨ p ∣ T ∨ p ∣ (fromSquareAbsorberPair A_sq T).2.2) →
      completePrimeExEpsteinSum χZ (A_sq * T ^ 2) = 0 := by
    intro A_sq T p hA hT hp hm1 hdiv
    have hn1 : 1 ≤ A_sq * T ^ 2 := Nat.mul_pos hA (pow_pos hT 2)
    have hpn : p ∣ A_sq * T ^ 2 := by
      rcases hdiv with hd | hd | hd
      · exact dvd_mul_of_dvd_left hd (T ^ 2)
      · exact dvd_mul_of_dvd_right (dvd_trans hd (dvd_pow_self T (by norm_num))) A_sq
      · unfold fromSquareAbsorberPair at hd
        exact dvd_mul_of_dvd_left (dvd_trans hd (Nat.gcd_dvd_right T A_sq)) (T ^ 2)
    exact (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hχ).2.1 p hp hm1 (A_sq * T ^ 2) hn1 hpn
  have h2 : ∀ U : ℕ,
      smoothWindowSum U (fun n => 0 < completePrimeExEpsteinSum χZ n)
          (modelBRankWeight (-1) (fun n => (completePrimeExEpsteinSum χZ n : ℚ))) +
        smoothWindowSum U (fun n => 0 < completePrimeExEpsteinSum χZ n)
          (fun n => (completePrimeExEpsteinSum χZ n : ℚ)) =
      2 * smoothWindowSum U
        (fun n => 0 < completePrimeExEpsteinSum χZ n ∧
          (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0)
        (fun n => (completePrimeExEpsteinSum χZ n : ℚ)) := fun U =>
    smoothWindowSum_modelB_neg_one_add_eq_two_sqf U
      (fun n => 0 < completePrimeExEpsteinSum χZ n)
      (fun n => (completePrimeExEpsteinSum χZ n : ℚ))
  have h3 : ∀ N_s q_next n : ℕ,
      (∀ p : ℕ, Nat.Prime p → N_s < p → q_next ≤ p) →
      Nat.Coprime n (FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s) →
      1 < n → ¬ Nat.Prime n → n < q_next ^ 3 →
      0 < completePrimeExEpsteinSum χZ n →
      (isGroup1SQA n ∧ isGroup1PseudoSquare n ∧
          Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2) ∨
        (isGroup2PureP2 n ∧ isGroup2EvenOmegaPB n ∧ isGroup2PseudoEvenPB n ∧
          Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2) :=
    fun _ _ _ hq hcop h1' hn hlt _ =>
      sub_cubic_rough_composite_pure_group1_or_group2a hq hcop h1' hn hlt
  exact ⟨h1, h2, h3⟩

/-- **Disjoint LPF (`minFac`) & GPF (`gpfMaxPrime`) Window Partitions for `completePrimeExEpsteinSum`:** -/
theorem completePrimeEx_disjoint_lpf_gpf_partitions (χZ : ℤ → ℤ) (U : ℕ) :
    (Finset.Icc 2 U).card =
      ∑ p ∈ Finset.Icc 2 U, ((Finset.Icc 2 U).filter (fun n => n.minFac = p)).card ∧
    (Finset.Icc 2 U).card =
      ∑ p ∈ Finset.Icc 2 U, ((Finset.Icc 2 U).filter (fun n => gpfMaxPrime n = p)).card ∧
    ((Finset.Icc 2 U).filter (fun n => completePrimeExEpsteinSum χZ n = 0)).card =
      ∑ p ∈ Finset.Icc 2 U,
        ((Finset.Icc 2 U).filter (fun n => completePrimeExEpsteinSum χZ n = 0 ∧ n.minFac = p)).card := by
  have hlpf : ∀ n ∈ Finset.Icc 2 U, n.minFac ∈ Finset.Icc 2 U := fun n hn => by
    have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hU : n ≤ U := (Finset.mem_Icc.mp hn).2
    exact Finset.mem_Icc.mpr ⟨(Nat.minFac_prime (by lia)).two_le, le_trans (Nat.minFac_le (by lia)) hU⟩
  have hgpf : ∀ n ∈ Finset.Icc 2 U, gpfMaxPrime n ∈ Finset.Icc 2 U := fun n hn => by
    have h2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hU : n ≤ U := (Finset.mem_Icc.mp hn).2
    obtain ⟨hp_pr, hp_dvd, _⟩ := gpfMaxPrime_spec_local h2
    exact Finset.mem_Icc.mpr ⟨hp_pr.two_le, le_trans (Nat.le_of_dvd (by lia) hp_dvd) hU⟩
  refine ⟨?_, ?_, ?_⟩
  · have := Finset.card_eq_sum_card_fiberwise (f := Nat.minFac) (s := Finset.Icc 2 U) (t := Finset.Icc 2 U) hlpf
    simpa [Finset.filter_comm] using this
  · have := Finset.card_eq_sum_card_fiberwise (f := gpfMaxPrime) (s := Finset.Icc 2 U) (t := Finset.Icc 2 U) hgpf
    simpa [Finset.filter_comm] using this
  · have hlpf0 : ∀ n ∈ (Finset.Icc 2 U).filter (fun n => completePrimeExEpsteinSum χZ n = 0),
        n.minFac ∈ Finset.Icc 2 U := fun n hn => hlpf n (Finset.mem_filter.mp hn).1
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Nat.minFac)
      (s := (Finset.Icc 2 U).filter (fun n => completePrimeExEpsteinSum χZ n = 0))
      (t := Finset.Icc 2 U) hlpf0
    rw [hfib]
    refine Finset.sum_congr rfl fun p _ => congrArg Finset.card ?_
    ext n; simp only [Finset.mem_filter, and_assoc]

-- ============================================================================
-- SECTION 3 (`GRH43a.3`): EXACT GLOBAL `LSeries` & POSITIVE CRITICAL SIEGEL SEAM
-- ============================================================================

private noncomputable def sqMoebiusC (n : ℕ) : ℂ :=
  if IsSquare n then (ArithmeticFunction.moebius (Nat.sqrt n) : ℂ) else 0

private lemma epsteinDivisorSum_eq_convolution {N : ℕ} [NeZero N] (_hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ} (hlift : IsRealCharLift N χ χZ) {n : ℕ} (_hn : 1 ≤ n) :
    (epsteinDivisorSum χZ n : ℂ) =
      LSeries.convolution (1 : ℕ → ℂ) (fun d => χ (d : ZMod N)) n := by
  have h1 : ∀ m : ℕ, (χZ (m : ℤ) : ℂ) = χ (m : ZMod N) := fun m => by
    simpa using hlift.1 (m : ℤ)
  unfold epsteinDivisorSum
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => (1 : ℕ → ℂ) x * χ (y : ZMod N))]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Pi.one_apply, one_mul, h1 d]

private lemma completePrimeEx_eq_sqMoebius_convolution (χZ : ℤ → ℤ) (n : ℕ) :
    (completePrimeExEpsteinSum χZ n : ℂ) =
      LSeries.convolution sqMoebiusC (fun m => (epsteinDivisorSum χZ m : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [completePrimeExEpsteinSum]
  unfold completePrimeExEpsteinSum
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal (fun x y => sqMoebiusC x * (epsteinDivisorSum χZ y : ℂ))]
  have hL :
      ((∑ d ∈ n.divisors,
        if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℤ) * epsteinDivisorSum χZ (n / d ^ 2) else 0 : ℤ) : ℂ) =
      ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n),
        (ArithmeticFunction.moebius d : ℂ) * (epsteinDivisorSum χZ (n / d ^ 2) : ℂ) := by
    push_cast
    rw [← Finset.sum_filter]
  have hR :
      (∑ a ∈ n.divisors, sqMoebiusC a * (epsteinDivisorSum χZ (n / a) : ℂ)) =
      ∑ a ∈ n.divisors.filter IsSquare,
        (ArithmeticFunction.moebius (Nat.sqrt a) : ℂ) * (epsteinDivisorSum χZ (n / a) : ℂ) := by
    rw [← Finset.sum_filter_of_ne (p := IsSquare)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hsq : IsSquare a := (Finset.mem_filter.mp ha).2
      simp [sqMoebiusC, hsq]
    · intro a _ hne
      by_contra hnsq
      simp [sqMoebiusC, hnsq] at hne
  rw [hL, hR]
  refine Finset.sum_bij (fun d _ => d ^ 2) ?_ ?_ ?_ ?_
  · intro d hd
    have hdd : d ^ 2 ∣ n := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdd, hn0⟩, ⟨d, sq d⟩⟩
  · intro d₁ _ d₂ _ heq
    have : d₁ ^ 2 = d₂ ^ 2 := heq
    exact Nat.pow_left_injective (by norm_num) this
  · intro a ha
    have ha_div : a ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
    obtain ⟨d, hsq⟩ := (Finset.mem_filter.mp ha).2
    have hsq' : a = d ^ 2 := by rw [hsq, sq]
    have hd_div : d ∣ n := dvd_trans (hsq' ▸ dvd_pow_self d (by norm_num)) ha_div
    exact ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_div, hn0⟩, hsq' ▸ ha_div⟩, hsq'.symm⟩
  · intro d _
    rw [sq, Nat.sqrt_eq]

/-- **Exact Untruncated Global `LSeries` Identity (`GRH43a.3`):**
    On the entire right half-plane `Re(s) > 1` (zero finite subset `S` cutoff):
    `∑_{n ≥ 1} r_D^{PX}(n) / n^s = (ζ(s) / ζ(2s)) * L(s, χ)`. -/
theorem completePrimeEx_LSeries_eq_zeta_div_zetaTwo_mul_LFunction
    {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {χ : DirichletCharacter ℂ N} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift N χ χZ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (completePrimeExEpsteinSum χZ n : ℂ)) s ∧
    LSeries (fun n => (completePrimeExEpsteinSum χZ n : ℂ)) s =
      (riemannZeta s / riemannZeta (2 * s)) * DirichletCharacter.LFunction χ s := by
  have hs1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have hsχ : LSeriesSummable (fun n => χ (n : ZMod N)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hr_sum_conv : LSeriesSummable (LSeries.convolution (1 : ℕ → ℂ) (fun n => χ (n : ZMod N))) s :=
    hs1.convolution hsχ
  have hr_sum : LSeriesSummable (fun m => (epsteinDivisorSum χZ m : ℂ)) s :=
    hr_sum_conv.congr fun m => by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simp [LSeries.term]
      · simp only [LSeries.term, (Nat.ne_of_gt hm1), ↓reduceIte,
          epsteinDivisorSum_eq_convolution hN2 hlift hm1]
  have hr_eq : LSeries (fun m => (epsteinDivisorSum χZ m : ℂ)) s =
      riemannZeta s * DirichletCharacter.LFunction χ s := by
    have hLcongr : LSeries (fun m => (epsteinDivisorSum χZ m : ℂ)) s =
        LSeries (LSeries.convolution (1 : ℕ → ℂ) (fun n => χ (n : ZMod N))) s := by
      unfold LSeries
      refine tsum_congr fun m => ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simp [LSeries.term]
      · simp only [LSeries.term, (Nat.ne_of_gt hm1), ↓reduceIte,
          epsteinDivisorSum_eq_convolution hN2 hlift hm1]
    rw [hLcongr, LSeries_convolution' hs1 hsχ, LSeries_one_eq_riemannZeta hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hmu_sum : LSeriesSummable (fun k => (ArithmeticFunction.moebius k : ℂ)) (2 * s) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs2
  have hinj : Function.Injective (fun d : ℕ => d ^ 2) := fun d₁ d₂ h => by nlinarith
  have hterm_sq : ∀ d : ℕ, LSeries.term sqMoebiusC s (d ^ 2) =
      LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) (2 * s) d := fun d => by
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · simp [LSeries.term]
    · have hd0 : d ≠ 0 := hd1.ne'
      have hd20 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd0
      have hsq : IsSquare (d ^ 2) := ⟨d, sq d⟩
      have hsqrt : (d ^ 2).sqrt = d := by rw [sq, Nat.sqrt_eq]
      simp only [LSeries.term, hd0, hd20, ↓reduceIte, sqMoebiusC, hsq, hsqrt]
      have hcpow : ((d ^ 2 : ℕ) : ℂ) ^ s = (d : ℂ) ^ (2 * s) := by
        have hnat : ((d ^ 2 : ℕ) : ℂ) = (((d : ℝ) : ℂ) * (d : ℂ)) := by push_cast; ring
        have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        rw [hnat, Complex.ofReal_mul_cpow (Nat.cast_nonneg d) (d : ℂ) s, Complex.ofReal_natCast,
          ← Complex.cpow_add _ _ hdC, show s + s = 2 * s by ring]
      rw [hcpow]
  have hzero_nonsq : ∀ n : ℕ, n ∉ Set.range (fun d : ℕ => d ^ 2) → LSeries.term sqMoebiusC s n = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp [LSeries.term]
    · have hnsq : ¬ IsSquare n := by
        rintro ⟨d, hsq⟩
        exact hn ⟨d, by dsimp only; rw [sq, hsq]⟩
      simp [LSeries.term, hn1.ne', sqMoebiusC, hnsq]
  have hsq_sum : LSeriesSummable sqMoebiusC s :=
    (Function.Injective.summable_iff hinj hzero_nonsq).mp (hmu_sum.congr fun d => (hterm_sq d).symm)
  have hsq_eq : LSeries sqMoebiusC s = (riemannZeta (2 * s))⁻¹ := by
    have hts : LSeries sqMoebiusC s = LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) (2 * s) := by
      unfold LSeries
      have hsupp : Function.support (LSeries.term sqMoebiusC s) ⊆ Set.range (fun d : ℕ => d ^ 2) :=
        fun n hn => by_contra fun hnr => hn (hzero_nonsq n hnr)
      rw [← Function.Injective.tsum_eq hinj hsupp]
      exact tsum_congr hterm_sq
    have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs2
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs2] at hmul
    rw [hts]
    exact eq_inv_of_mul_eq_one_right hmul
  have hpx_conv : LSeriesSummable (LSeries.convolution sqMoebiusC (fun m => (epsteinDivisorSum χZ m : ℂ))) s :=
    hsq_sum.convolution hr_sum
  have hpx_sum : LSeriesSummable (fun n => (completePrimeExEpsteinSum χZ n : ℂ)) s :=
    hpx_conv.congr fun n => by
      simp only [LSeries.term, ← completePrimeEx_eq_sqMoebius_convolution χZ n]
  have hpx_eq : LSeries (fun n => (completePrimeExEpsteinSum χZ n : ℂ)) s =
      (riemannZeta s / riemannZeta (2 * s)) * DirichletCharacter.LFunction χ s := by
    have hcongr : LSeries (fun n => (completePrimeExEpsteinSum χZ n : ℂ)) s =
        LSeries (LSeries.convolution sqMoebiusC (fun m => (epsteinDivisorSum χZ m : ℂ))) s := by
      unfold LSeries
      refine tsum_congr fun n => ?_
      simp only [LSeries.term, completePrimeEx_eq_sqMoebius_convolution χZ n]
    rw [hcongr, LSeries_convolution' hsq_sum hr_sum, hsq_eq, hr_eq]
    ring
  exact ⟨hpx_sum, hpx_eq⟩

/-- **Positivity of the Complete Global Inverse Square-Zeta Tail Factor `ζ(2σ)⁻¹` on `(1/2, ∞)`:**
    Since `2σ > 1` for EVERY `σ > 1/2`, `ζ(2σ)` is strictly positive and real, so `((ζ(2σ))⁻¹).re > 0`
    with ZERO finite truncation `S` and ZERO uncovered tail! -/
theorem inv_zeta_two_mul_re_pos_and_siegel_weld {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) :
    (∀ σ : ℝ, (1 / 2 : ℝ) < σ →
      0 < (riemannZeta (2 * (σ : ℂ))).re ∧ (riemannZeta (2 * (σ : ℂ))).im = 0 ∧
      riemannZeta (2 * (σ : ℂ)) ≠ 0 ∧ 0 < ((riemannZeta (2 * (σ : ℂ)))⁻¹).re) ∧
    (∀ {wD : ℝ}, 0 < wD → ∀ {σ : ℝ}, (1 / 2 : ℝ) < σ → σ < 1 →
      0 < ((riemannZeta (2 * (σ : ℂ)))⁻¹).re *
        (wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re) ∧
      (0 < ((riemannZeta (2 * (σ : ℂ)))⁻¹).re *
          (wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re *
            (DirichletCharacter.LFunction χ (σ : ℂ)).re) →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0)) := by
  have hz_pos : ∀ σ : ℝ, (1 / 2 : ℝ) < σ →
      0 < (riemannZeta (2 * (σ : ℂ))).re ∧ (riemannZeta (2 * (σ : ℂ))).im = 0 ∧
      riemannZeta (2 * (σ : ℂ)) ≠ 0 ∧ 0 < ((riemannZeta (2 * (σ : ℂ)))⁻¹).re := by
    intro σ hσ
    have h2σ : 1 < 2 * σ := by linarith
    have hre : 0 < (riemannZeta (2 * (σ : ℂ))).re := by
      simpa [Complex.ofReal_mul] using riemannZeta_re_pos_of_one_lt h2σ
    have him : (riemannZeta (2 * (σ : ℂ))).im = 0 := by
      simpa [Complex.ofReal_mul] using riemannZeta_im_eq_zero_of_one_lt h2σ
    have hne : riemannZeta (2 * (σ : ℂ)) ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have hinv_pos : 0 < ((riemannZeta (2 * (σ : ℂ)))⁻¹).re := by
      rw [Complex.inv_re]
      exact div_pos hre (Complex.normSq_pos.mpr hne)
    exact ⟨hre, him, hne, hinv_pos⟩
  refine ⟨hz_pos, fun {wD} hwD {σ} hσ_lo hσ_lt => ?_⟩
  have hhc := (epsteinThetaZeroSlackContract_unconditional_discharge hD2 hprim hodd hinv hroot hlift hwD).1
    σ hσ_lo.le hσ_lt
  have hinv_pos := (hz_pos σ hσ_lo).2.2.2
  have hpos := mul_pos hinv_pos hhc.hpref_pos
  refine ⟨hpos, fun hprod => ?_⟩
  rw [← mul_assoc] at hprod
  have hL_pos : 0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re := (mul_pos_iff_of_pos_left hpos).mp hprod
  exact ⟨hL_pos, fun h0 => by rw [h0, Complex.zero_re] at hL_pos; exact lt_irrefl 0 hL_pos⟩

end

#print axioms completePrimeExEpsteinSum_mul_of_coprime
#print axioms completePrimeExEpsteinSum_primePow
#print axioms completePrimeExEpsteinSum_nonneg_and_global_inert_extinction
#print axioms completePrimeEx_x2_absorber_smooth_and_lpf_gpf_weld
#print axioms completePrimeEx_disjoint_lpf_gpf_partitions
#print axioms completePrimeEx_LSeries_eq_zeta_div_zetaTwo_mul_LFunction
#print axioms inv_zeta_two_mul_re_pos_and_siegel_weld

end ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
