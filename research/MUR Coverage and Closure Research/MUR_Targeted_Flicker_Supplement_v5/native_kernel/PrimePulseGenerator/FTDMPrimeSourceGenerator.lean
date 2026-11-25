module

public import PrimePulseGenerator.PrimePulseGeneratorSource
public import PrimePulseGenerator.PrimeWavePulseGeneratorSource
public import PrimePulseGenerator.FactorialPrimorialGeneratorSource
public import Topologies.CoordinateGridTopology

set_option autoImplicit false

namespace ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator

@[expose] public section

/-- **Canonical Single-Carrier Prime Set (`GUARD-07`):**
    All downstream Stages 3–9 reference `UnifiedPrimeCarrier` (or `Nat.Prime` welded to it by `rfl`/iff)
    rather than maintaining parallel prime definitions. -/
def UnifiedPrimeCarrier : Set ℕ := {p : ℕ | Nat.Prime p}

/-- Grid-localized FTDM prime source record at anchor `A ≥ 1`, bundling `(t_wave, r_slot)` and all 4 carrier proofs. -/
structure FTDMPrimeSource (A : ℕ) where
  p : ℕ
  coord : Topologies.CoordinateGridTopology.GridCoord A
  h_grid : Topologies.CoordinateGridTopology.ofGridCoord coord = p
  h_prime : p ∈ UnifiedPrimeCarrier

/-- **`Step225` / `Step230` Square-Onset TDM Endpoint Pulse (`tdmEndpointPulse`):**
    Evaluates `∏_{q ∈ derivedGeneratorFinset cut} (1 - [q^2 ≤ n] * [q ∣ n])` over zero-preknowledge derived generators. -/
def tdmSquareOnsetFactor (q n : ℕ) : ℕ :=
  if q * q ≤ n ∧ n % q = 0 then 0 else 1

def tdmEndpointPulse (cut n : ℕ) : ℕ :=
  ∏ q ∈ FactorialPrimorialGeneratorSource.derivedGeneratorFinset cut,
    tdmSquareOnsetFactor q n

theorem arithmeticPulsePrimeSet_eq_unified :
    PrimePulseGeneratorSource.ArithmeticPulsePrimeSet = UnifiedPrimeCarrier := by
  ext n
  change (2 ≤ n ∧ ∀ q : ℕ, 2 ≤ q → q < n → PrimePulseGeneratorSource.bPulse q (n - 1) 1 = 0) ↔
    Nat.Prime n
  constructor
  · rintro ⟨hn2, hno⟩
    have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith)
    by_contra hnp
    have hm_prime : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    have hm_lt : n.minFac < n := by
      by_contra hge
      have h_eq : n.minFac = n :=
        le_antisymm (Nat.minFac_le (by linarith)) (Nat.le_of_not_gt hge)
      exact hnp (h_eq ▸ hm_prime)
    have hbp := hno n.minFac hm_prime.two_le hm_lt
    have hndvd :=
      (PrimePulseGeneratorSource.bPulse_eq_zero_iff_not_dvd hm_prime.pos
        (hn_sub.symm ▸ (by linarith : 1 ≤ n))).mp hbp
    rw [hn_sub] at hndvd
    exact hndvd (Nat.minFac_dvd n)
  · intro hp
    have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hp.pos
    refine ⟨hp.two_le, ?_⟩
    intro q hq2 hqn
    rw [PrimePulseGeneratorSource.bPulse_eq_zero_iff_not_dvd (by linarith)
      (hn_sub.symm ▸ hp.pos), hn_sub]
    intro hdvd
    rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> linarith

theorem relationalFirstOwnerGeneratorSet_eq_unified :
    FactorialPrimorialGeneratorSource.RelationalFirstOwnerGeneratorSet = UnifiedPrimeCarrier := by
  ext d
  exact FactorialPrimorialGeneratorSource.isFirstOwner_self_iff_prime

theorem prefixWaveSurvivorPrimeSet_eq_unified :
    PrimeWavePulseGeneratorSource.PrefixWaveSurvivorPrimeSet = UnifiedPrimeCarrier := by
  ext p
  change (2 ≤ p ∧ ∀ q : ℕ, Nat.Prime q → q * q ≤ p → ¬ (q ∣ p)) ↔ Nat.Prime p
  constructor
  · rintro ⟨hp2, hno⟩
    by_contra hnp
    obtain ⟨_, hmin_sqrt⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec hp2 hnp
    have hmin_prime : Nat.Prime p.minFac := Nat.minFac_prime (by linarith)
    have hmin_sq : p.minFac * p.minFac ≤ p :=
      (Nat.mul_le_mul hmin_sqrt hmin_sqrt).trans
        (Topologies.Domains.NaturalNumbers.isqrtExec_spec p).1
    exact hno p.minFac hmin_prime hmin_sq (Nat.minFac_dvd p)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro q hq hq_sq hdvd
    rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
    · exact hq.ne_one rfl
    · have h2q : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq.two_le
      have hq1 : 1 ≤ q := hq.pos
      linarith

theorem four_way_prime_source_carrier_lock :
    UnifiedPrimeCarrier = PrimePulseGeneratorSource.ArithmeticPulsePrimeSet ∧
    UnifiedPrimeCarrier = FactorialPrimorialGeneratorSource.RelationalFirstOwnerGeneratorSet ∧
    UnifiedPrimeCarrier = PrimeWavePulseGeneratorSource.PrefixWaveSurvivorPrimeSet :=
  ⟨arithmeticPulsePrimeSet_eq_unified.symm,
    relationalFirstOwnerGeneratorSet_eq_unified.symm,
    prefixWaveSurvivorPrimeSet_eq_unified.symm⟩

theorem ftdmPrimeSource_r_slot_coprime_of_wave_ge_one
    {A : ℕ} (S : FTDMPrimeSource A) (ht : 1 ≤ S.coord.t_wave) (hne : S.p ≠ A) :
    Nat.Coprime S.coord.r_slot A := by
  have hp : Nat.Prime S.p := S.h_prime
  have hgrid : A * S.coord.t_wave + S.coord.r_slot = S.p := S.h_grid
  have hA_pos : 1 ≤ A := Nat.zero_lt_of_lt S.coord.h_slot_lt
  by_contra hncop
  set g := Nat.gcd S.coord.r_slot A
  have hg_dvd_r : g ∣ S.coord.r_slot := Nat.gcd_dvd_left _ _
  have hg_dvd_A : g ∣ A := Nat.gcd_dvd_right _ _
  have hg_dvd_p : g ∣ S.p := by
    rw [← hgrid]
    exact dvd_add (dvd_mul_of_dvd_left hg_dvd_A S.coord.t_wave) hg_dvd_r
  rcases hp.eq_one_or_self_of_dvd g hg_dvd_p with hg1 | hgp
  · exact hncop hg1
  · have hp_le_A : S.p ≤ A := hgp ▸ Nat.le_of_dvd hA_pos hg_dvd_A
    have hA_le_p : A ≤ S.p := by
      calc
        A = A * 1 := (mul_one A).symm
        _ ≤ A * S.coord.t_wave := Nat.mul_le_mul_left A ht
        _ ≤ A * S.coord.t_wave + S.coord.r_slot := Nat.le_add_right _ _
        _ = S.p := hgrid
    exact hne (le_antisymm hp_le_A hA_le_p)

open Classical in
theorem tdmEndpointPulse_eq_primeIndicator {cut n : ℕ}
    (hn2 : 2 ≤ n) (h_sq : n < (cut + 1) * (cut + 1)) :
    tdmEndpointPulse cut n = (if n ∈ UnifiedPrimeCarrier then 1 else 0) := by
  unfold tdmEndpointPulse
  by_cases hn_mem : n ∈ UnifiedPrimeCarrier
  · simp only [hn_mem, ↓reduceIte]
    have hn_prime : Nat.Prime n := hn_mem
    apply Finset.prod_eq_one
    intro q hq
    obtain ⟨_, hq_prime⟩ :=
      FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hq
    unfold tdmSquareOnsetFactor
    have hnot : ¬ (q * q ≤ n ∧ n % q = 0) := by
      rintro ⟨hq_sq, hmod0⟩
      have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod0
      rcases hn_prime.eq_one_or_self_of_dvd q hdvd with rfl | rfl
      · exact hq_prime.ne_one rfl
      · have h2q : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq_prime.two_le
        have hq1 : 1 ≤ q := hq_prime.pos
        linarith
    simp [hnot]
  · simp only [hn_mem, ↓reduceIte]
    have hn_prime : ¬ Nat.Prime n := hn_mem
    obtain ⟨_, hmin_sqrt⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec hn2 hn_prime
    set r := n.minFac
    have hr_prime : Nat.Prime r := Nat.minFac_prime (by linarith)
    have hr_sq : r * r ≤ n :=
      (Nat.mul_le_mul hmin_sqrt hmin_sqrt).trans
        (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).1
    have hr_lt : r < cut + 1 := by
      by_contra hge
      have hle_r : cut + 1 ≤ r := Nat.le_of_not_gt hge
      have hsq_ge : (cut + 1) * (cut + 1) ≤ r * r := Nat.mul_le_mul hle_r hle_r
      exact (Nat.not_lt_of_ge (hsq_ge.trans hr_sq)) h_sq
    have hr_mem : r ∈ FactorialPrimorialGeneratorSource.derivedGeneratorFinset cut :=
      FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mpr
        ⟨Nat.lt_succ_iff.mp hr_lt, hr_prime⟩
    apply Finset.prod_eq_zero hr_mem
    unfold tdmSquareOnsetFactor
    have hmod0 : n % r = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    simp only [hr_sq, hmod0, and_self, ↓reduceIte]

end

end ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator
