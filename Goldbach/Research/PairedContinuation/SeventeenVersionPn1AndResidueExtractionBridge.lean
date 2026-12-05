module

public import Goldbach.Research.PairedContinuation.ExactSpeciesKFlexpAndCardanoBandUnificationBridge
public import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource (prefixSurvivors P_poly R_poly Z_poly uniqueStruckCopyMod struckCopyQuotientPerm prefix_wave_next_prime_recurrence struckCopyQuotientPerm_bijOn_and_copy_erasure)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff factorialExec_pos_and_dvd primorialUpTo_pos)
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse (primorialLighthouse factorialLighthouse factorialPrefixPoly primorialLighthouse_dvd_factorialLighthouse factorial_shift_rotates_below_and_locks_from_nextPrime wave_to_prefix_cycle_reconstruction_poly)
open ExactFlickerTheorem.FlickerWaveform.PrimeWavePulseFlickerBridge (positiveStrikePhaseOneToQ positiveWaveSurvivorPoly positiveWaveSurvivorBivariateTrunc positiveWaveSurvivorBivariate_coeff_and_period)
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (uniqueStruckCopyIndex lowerFlickerRoot upperFlickerRoot pn1BilateralClockCoset transported_flicker_roots_and_bilateral_pn1_continuance)
open ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions (fibExec fibExec_cassini_int fib_ranks_of_apparition_and_mod840_return fib_indexed_pnPlusOne_phase_and_temporal_locks)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (coalesceAt localCoalesceEnergyGain repeatStepList coalesceSchedule coalesceScheduleEnergyGain coalesceCyclicHead primorialBurauStage runPrimorialTower listQuadraticEnergy braidWordEnergyDelta burauBraidWord primorialBurauStage_tower_and_cyclic_energy_laws burau_energy_crossing_coalescence_and_derivative_bridge)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard (WaveShearQuotientWitness waveShear_quotient_carry_identity)

/-!
# `25-M2a` — Seventeen-Version `P(n+1)` & Factorial `[y^X]` Residue Extraction Bridge (`V3-GB-01`)
Pure discrete `ℕ / ℤ` bridge (`LAW-4` & `LAW-5` clean: zero continuous imports, zero Classical):
(1) `V5` exact polynomial & finite-sum recurrence `P_{qW}(x) = P_W(x) R_{W,q}(x) - P_W(x^q)`;
(2) `V4` struck-copy bijection `b_q(a)` welded onto `#013` `WaveShearQuotientWitness`;
(3) `V9` opposing transported Flicker root sum `t_-(r) + t_+(r) ≡ -2 M_0 W^{-1} (mod q)` & collision test;
(4) `V14` Burau `+2 d_a d_b` coalescence step & primorial-tower energy weld;
(5) `V17` Fibonacci mutual exclusion (`z(q) ∣ k` vs `z(q) ∣ k - 1`) & small-prime rank locks;
(6) `V8`/`V11` bivariate `[y^X]` wave-slice extraction & residue-class conservation on `Γ_N = N! / N#`.
-/

/-- Composite factorial multiplier `Γ_N = N! / N#`. -/
def factorialAnchorGamma (N : ℕ) : ℕ := factorialLighthouse N / primorialLighthouse N

/-- Transported lower and upper Flicker strike roots `t_-(r)` and `t_+(r)` over `ℤ` (`invW = gcdA W q`). -/
def transportedLowerRootZ (W q : ℕ) (M₀ r : ℤ) : ℤ := (r - M₀) * Nat.gcdA W q
def transportedUpperRootZ (W q : ℕ) (M₀ r : ℤ) : ℤ := (-r - M₀) * Nat.gcdA W q

/-- Bivariate `q`-wave survivor polynomial `W_{N!, N#, q}(x, y) = ∑_{X < q} y^X P_{N!, q}^{(X)}(x)`. -/
noncomputable def factorialWaveBivariatePoly (N q : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ X ∈ Finset.range q,
    Polynomial.monomial X (positiveWaveSurvivorPoly (factorialLighthouse N) (primorialLighthouse N) q X)

/-- Signed Burau excess coalescence energy `∑ d_i^2 - ∑ d_i`. -/
def burauListExcessEnergy (ds : List ℤ) : ℤ := listQuadraticEnergy ds - ds.sum

private theorem eval_sum_X_pow {α : Type*} [DecidableEq α] (S : Finset α) (e : α → ℕ) (x : ℤ) :
    (∑ a ∈ S, (Polynomial.X : Polynomial ℤ) ^ (e a)).eval x = ∑ a ∈ S, x ^ (e a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, ih]

private theorem coeff_factorialWaveBivariatePoly {N q X : ℕ} (hX : X < q) :
    (factorialWaveBivariatePoly N q).coeff X = positiveWaveSurvivorPoly (factorialLighthouse N) (primorialLighthouse N) q X := by
  have hsum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℤ), (∑ j ∈ S, Polynomial.monomial j (f j)).coeff X = ∑ j ∈ S, (Polynomial.monomial j (f j)).coeff X := by
    intro S f; induction S using Finset.induction_on with | empty => simp | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
  unfold factorialWaveBivariatePoly; rw [hsum, Finset.sum_eq_single X (fun k _ hkq => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hkq)])
    (fun hnot => absurd (Finset.mem_range.mpr hX) hnot), Polynomial.coeff_monomial, Finsupp.single_eq_same]

private theorem uniqueStruckCopyMod_spec {W q : ℕ} (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) (a : ℕ) :
    uniqueStruckCopyMod W q a < q ∧ q ∣ (a + uniqueStruckCopyMod W q a * W) ∧
    (∀ j : ℕ, j < q → q ∣ (a + j * W) → j = uniqueStruckCopyMod W q a) := by
  have hcop : Nat.Coprime W q := (hq.coprime_iff_not_dvd.mpr hqW).symm
  have hInv : (W : ℤ) * Nat.gcdA W q ≡ 1 [ZMOD (q : ℤ)] := by simpa [hcop.gcd_eq_one] using Int.gcd_a_modEq W q
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  set target : ℤ := (-(a : ℤ) * Nat.gcdA W q) % (q : ℤ)
  have ht0 : 0 ≤ target := Int.emod_nonneg _ hqZ.ne'
  set j_ex : ℕ := target.toNat
  have hj_cast : (j_ex : ℤ) = target := Int.toNat_of_nonneg ht0
  have hq_lt : target < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  have hj_lt : j_ex < q := by rw [← hj_cast] at hq_lt; exact_mod_cast hq_lt
  have h_target_mod : target ≡ -(a : ℤ) * Nat.gcdA W q [ZMOD (q : ℤ)] := Int.mod_modEq _ _
  have hj_mod0 : (a : ℤ) + (j_ex : ℤ) * (W : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
    rw [hj_cast]; calc (a : ℤ) + target * (W : ℤ) ≡ (a : ℤ) + (-(a : ℤ) * Nat.gcdA W q) * (W : ℤ) [ZMOD (q : ℤ)] :=
          Int.ModEq.add_left _ (h_target_mod.mul_right _)
      _ = (a : ℤ) + (-(a : ℤ)) * ((W : ℤ) * Nat.gcdA W q) := by ring
      _ ≡ (a : ℤ) + (-(a : ℤ)) * 1 [ZMOD (q : ℤ)] := Int.ModEq.add_left _ (hInv.mul_left _)
      _ = 0 := by ring
  have hj_dvd : q ∣ (a + j_ex * W) := by rw [← Int.natCast_dvd_natCast]; push_cast; exact Int.modEq_zero_iff_dvd.mp hj_mod0
  have hj_uniq : ∀ j₁ j₂ : ℕ, j₁ < q → j₂ < q → q ∣ (a + j₁ * W) → q ∣ (a + j₂ * W) → j₁ = j₂ := by
    intro j₁ j₂ hj1 hj2 hd1 hd2; wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this j₂ j₁ hj2 hj1 hd2 hd1 (Nat.le_of_not_ge hle)).symm
    have hsub := Nat.sub_add_cancel hle
    have hdiff : (a + j₁ * W) + (j₂ - j₁) * W = a + j₂ * W := by
      calc (a + j₁ * W) + (j₂ - j₁) * W = a + ((j₂ - j₁) + j₁) * W := by ring
        _ = a + j₂ * W := by rw [hsub]
    have hd_diff : q ∣ (j₂ - j₁) := hcop.symm.dvd_of_dvd_mul_right ((Nat.dvd_add_right hd1).mp (hdiff.symm ▸ hd2))
    have hz : j₂ - j₁ = 0 := by by_contra hpos; exact Nat.not_le_of_gt (lt_of_le_of_lt (Nat.sub_le j₂ j₁) hj2) (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hd_diff)
    linarith [hsub]
  unfold uniqueStruckCopyMod
  cases hopt : (List.range q).find? (fun j => (a + j * W) % q == 0) with
  | none => exfalso; have hnone := List.find?_eq_none.mp hopt j_ex (List.mem_range.mpr hj_lt); simp [Nat.mod_eq_zero_of_dvd hj_dvd] at hnone
  | some j₀ =>
      simp only [Option.getD_some]
      have hj₀_lt : j₀ < q := List.mem_range.mp (List.mem_of_find?_eq_some hopt)
      have hj₀_true := List.find?_some hopt
      have hj₀_dvd : q ∣ (a + j₀ * W) := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hj₀_true)
      exact ⟨hj₀_lt, hj₀_dvd, fun j hj_lt hjd => hj_uniq j j₀ hj_lt hj₀_lt hjd hj₀_dvd⟩

private theorem not_dvd_factorial_of_lt {n q : ℕ} (hq : Nat.Prime q) (hlt : n < q) : ¬ (q ∣ factorialLighthouse n) := by
  induction n with
  | zero => exact hq.not_dvd_one
  | succ n ih =>
      intro hdvd; rcases hq.dvd_mul.mp hdvd with h | h
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos n) h) (not_le_of_gt hlt)
      · exact ih (Nat.lt_of_succ_lt hlt) h

private theorem card_unit_range_mul {W Γ : ℕ} (hW : 0 < W) :
    ((Finset.range (Γ * W)).filter (fun u => Nat.Coprime u W)).card = Γ * Nat.totient W := by
  conv_rhs => rw [← FlickerWaveform.PrefixCoset_Definition.unitResidueFinset_card_eq_totient W,
    ← Finset.card_range Γ, mul_comm, ← Finset.card_product]
  refine Finset.card_bij (fun u _ => (u % W, u / W)) ?_ ?_ ?_
  · intro u hu; obtain ⟨hu_lt, hu_cop⟩ := Finset.mem_filter.mp hu
    rw [Finset.mem_product, Topologies.ModularTopologies.unitResidueFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt u hW, by rw [Nat.Coprime, ← Nat.gcd_rec W u, Nat.gcd_comm]; exact hu_cop⟩,
      (Nat.div_lt_iff_lt_mul hW).mpr (Finset.mem_range.mp hu_lt)⟩
  · intro u₁ _ u₂ _ h
    have h1 : u₁ % W = u₂ % W := congrArg Prod.fst h
    have h2 : u₁ / W = u₂ / W := congrArg Prod.snd h
    rw [← Nat.div_add_mod u₁ W, ← Nat.div_add_mod u₂ W, h1, h2]
  · rintro ⟨a, c⟩ hac
    rw [Finset.mem_product, Topologies.ModularTopologies.unitResidueFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hac
    obtain ⟨⟨ha_lt, ha_cop⟩, hc_lt⟩ := hac
    refine ⟨a + c * W, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      (FlickerWaveform.PrefixCoset_Definition.coprime_add_mul_self a c W).mpr ha_cop⟩, Prod.ext ?_ ?_⟩
    · calc a + c * W < W + c * W := Nat.add_lt_add_right ha_lt _
        _ = (c + 1) * W := by ring
        _ ≤ Γ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hc_lt)
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]
    · rw [Nat.add_mul_div_right a c hW, Nat.div_eq_zero_iff.mpr (Or.inr ha_lt), zero_add]

private theorem coalesceAt_append_cons {R : Type*} [Add R] (pref suff : List R) (d_a d_b : R) :
    coalesceAt pref.length (pref ++ d_a :: d_b :: suff) = pref ++ (d_a + d_b) :: suff := by
  induction pref with | nil => rfl | cons x xs ih => simp only [List.length_cons, List.cons_append, coalesceAt, ih]

private theorem localCoalesceEnergyGain_append_cons {R : Type*} [CommRing R] (pref suff : List R) (d_a d_b : R) :
    localCoalesceEnergyGain pref.length (pref ++ d_a :: d_b :: suff) = 2 * d_a * d_b := by
  induction pref with | nil => rfl | cons x xs ih => simp only [List.length_cons, List.cons_append, localCoalesceEnergyGain, ih]

private theorem coalesceAt_sum_eq {R : Type*} [CommRing R] : ∀ (k : ℕ) (ds : List R), (coalesceAt k ds).sum = ds.sum
  | 0, ds => by rcases ds with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩ <;> [rfl; rfl; (simp only [coalesceAt, List.sum_cons]; ring)]
  | _ + 1, [] => rfl
  | k + 1, d :: rest => by simp only [coalesceAt, List.sum_cons, coalesceAt_sum_eq k rest]

-- SECTION 1: `V5` PREFIX-WAVE RECURRENCE & `V4` STRUCK-COPY BIJECTION

/-- **`P(n+1)` V5 Exact Polynomial & Finite-Sum Prefix Recurrence (`P_{qW}(x) = P_W(x) R_{W,q}(x) - P_W(x^q)`):** -/
theorem pn1_v5_prefix_wave_poly_and_finite_sum_identity {W q : ℕ} (hW : 0 < W) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
    Z_poly W q = (P_poly W).comp ((Polynomial.X : Polynomial ℤ) ^ q) ∧
    P_poly (q * W) = P_poly W * R_poly W q - (P_poly W).comp ((Polynomial.X : Polynomial ℤ) ^ q) ∧
    (∀ x : ℤ, (∑ m ∈ prefixSurvivors (q * W), x ^ m) =
      (∑ a ∈ prefixSurvivors W, x ^ a) * (∑ j ∈ Finset.range q, x ^ (j * W)) - ∑ a ∈ prefixSurvivors W, x ^ (q * a)) ∧
    (prefixSurvivors (q * W)).card = (q - 1) * (prefixSurvivors W).card ∧
    (P_poly (q * W)).eval 1 = ((q : ℤ) - 1) * (Nat.totient W : ℤ) := by
  have hrec := prefix_wave_next_prime_recurrence hW hq hqW
  refine ⟨hrec.1, hrec.1 ▸ hrec.2.1, fun x => ?_, FlickerWaveform.PrefixCoset_Definition.card_prefixSurvivors_mul_prime hW hq hqW,
    by rw [hrec.2.2.1, hrec.2.2.2]⟩
  have heval := congrArg (Polynomial.eval x) hrec.2.1
  rw [Polynomial.eval_sub, Polynomial.eval_mul] at heval; unfold P_poly R_poly Z_poly at heval
  rwa [eval_sum_X_pow, eval_sum_X_pow, eval_sum_X_pow, eval_sum_X_pow] at heval

/-- **`P(n+1)` V4 Struck-Copy Bijection `b_q(a)` Welded onto `#013` `WaveShearQuotientWitness`:** -/
theorem pn1_v4_struck_copy_bijection_and_shear_witness {W q : ℕ}
    (hW : 2 ≤ W) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
    Set.BijOn (struckCopyQuotientPerm W q) (↑(prefixSurvivors W) : Set ℕ) (↑(prefixSurvivors W) : Set ℕ) ∧
    P_poly (q * W) = ∑ a ∈ prefixSurvivors W,
      ∑ j ∈ (Finset.range q).erase (uniqueStruckCopyMod W q a), (Polynomial.X : Polynomial ℤ) ^ (a + j * W) ∧
    (∀ a ∈ prefixSurvivors W, uniqueStruckCopyMod W q a < q ∧
      q * struckCopyQuotientPerm W q a = a + uniqueStruckCopyMod W q a * W ∧
      uniqueStruckCopyMod W q a = uniqueStruckCopyIndex W q a ∧
      ∃ w : WaveShearQuotientWitness, w.A = W ∧ w.d = q ∧ w.t_wave = uniqueStruckCopyMod W q a ∧
        w.r_slot = a ∧ w.u_cof = struckCopyQuotientPerm W q a ∧ w.isZeroFiberHit) ∧
    uniqueStruckCopyMod 30 7 1 = 3 ∧ struckCopyQuotientPerm 30 7 1 = 13 := by
  have h4 := struckCopyQuotientPerm_bijOn_and_copy_erasure hW hq hqW
  have hcop : Nat.Coprime W q := (hq.coprime_iff_not_dvd.mpr hqW).symm
  have hT : FlickerWaveform.PrimeFlicker_Definitions.clockPeriod W q = q := by
    unfold FlickerWaveform.PrimeFlicker_Definitions.clockPeriod; rw [hcop.gcd_eq_one, Nat.div_one]
  refine ⟨h4.1, h4.2.1, ?_, h4.2.2.1, h4.2.2.2⟩
  intro a ha; obtain ⟨hj_lt, hj_dvd, hj_uniq⟩ := uniqueStruckCopyMod_spec hq hqW a
  set j := uniqueStruckCopyMod W q a; set b := struckCopyQuotientPerm W q a; set k := uniqueStruckCopyIndex W q a
  have hqb : q * b = a + j * W := Nat.mul_div_cancel' hj_dvd
  have hk_lt : k < q := hT ▸ FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat_lt_period (a : ℤ) hq.pos
  have hk_dvd : q ∣ (a + k * W) := by
    have hk_cast : (k : ℤ) = FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt W q (a : ℤ) :=
      Int.toNat_of_nonneg (FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt_bounds (A := W) (a : ℤ) hq.pos).1
    have hk_Z : (q : ℤ) ∣ (W : ℤ) * (k : ℤ) + (a : ℤ) := by
      rw [FlickerWaveform.PrimeFlicker_Definitions.dvd_wave_iff_clock (k : ℤ) (a : ℤ) hq.pos, hcop.gcd_eq_one, hT]
      exact ⟨one_dvd _, by rw [hk_cast]⟩
    rw [← Int.natCast_dvd_natCast]; exact (show ((a + k * W : ℕ) : ℤ) = (W : ℤ) * (k : ℤ) + (a : ℤ) by push_cast; ring) ▸ hk_Z
  let w : WaveShearQuotientWitness :=
    { A := W, t_wave := j, r_slot := a, d := q, u_cof := b, rem := 0,
      hA := le_trans (Nat.le_succ 1) hW, hd := hq.pos, hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1,
      hrem_lt := hq.pos, h_grid_eq := by rw [mul_comm W j, add_zero, hqb, add_comm] }
  exact ⟨hj_lt, hqb, (hj_uniq k hk_lt hk_dvd).symm, w, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, by dsimp only [w, WaveShearQuotientWitness.cardinal]; rw [mul_comm W j, hqb, add_comm]⟩⟩

-- SECTION 2: `V9` OPPOSING TRANSPORTED FLICKER ROOTS & SEPARATION LAW

/-- **`P(n+1)` V9 Opposing Transported Flicker Root Sum `t_-(r) + t_+(r) ≡ -2 M_0 W^{-1} (mod q)`:** -/
theorem pn1_v9_opposing_flicker_roots_mod_sum_and_bilateral_coset
    {W q E : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime W q) (M₀ r : ℤ)
    (C : Finset ℕ) (hW : 0 < W) (hq3 : 3 ≤ q) (hC : C ⊆ Finset.range W) :
    ((M₀ + (W : ℤ) * transportedLowerRootZ W q M₀ r) - r) ≡ 0 [ZMOD (q : ℤ)] ∧
    ((M₀ + (W : ℤ) * transportedUpperRootZ W q M₀ r) + r) ≡ 0 [ZMOD (q : ℤ)] ∧
    transportedLowerRootZ W q M₀ r + transportedUpperRootZ W q M₀ r ≡ (-2 * M₀) * Nat.gcdA W q [ZMOD (q : ℤ)] ∧
    (W : ℤ) * (transportedLowerRootZ W q M₀ r + transportedUpperRootZ W q M₀ r) ≡ -2 * M₀ [ZMOD (q : ℤ)] ∧
    lowerFlickerRoot M₀ r (Nat.gcdA W q : ℤ) + upperFlickerRoot M₀ r (Nat.gcdA W q : ℤ) = -2 * M₀ * (Nat.gcdA W q : ℤ) ∧
    ((q : ℤ) ∣ 2 * M₀ → transportedLowerRootZ W q M₀ r + transportedUpperRootZ W q M₀ r ≡ 0 [ZMOD (q : ℤ)]) ∧
    (pn1BilateralClockCoset C W E q).card = C.card * (q - if q ∣ E then 1 else 2) := by
  have _ := hq; have hInv : (W : ℤ) * Nat.gcdA W q ≡ 1 [ZMOD (q : ℤ)] := by simpa [hcop.gcd_eq_one] using Int.gcd_a_modEq W q
  have hLow : ((M₀ + (W : ℤ) * transportedLowerRootZ W q M₀ r) - r) ≡ 0 [ZMOD (q : ℤ)] := by
    have hm := (hInv.mul_left (r - M₀)).add_right (M₀ - r); convert hm using 1 <;> [ (unfold transportedLowerRootZ; ring) ; ring ]
  have hUpp : ((M₀ + (W : ℤ) * transportedUpperRootZ W q M₀ r) + r) ≡ 0 [ZMOD (q : ℤ)] := by
    have hm := (hInv.mul_left (-r - M₀)).add_right (M₀ + r); convert hm using 1 <;> [ (unfold transportedUpperRootZ; ring) ; ring ]
  have hSumEq : transportedLowerRootZ W q M₀ r + transportedUpperRootZ W q M₀ r = (-2 * M₀) * Nat.gcdA W q := by
    unfold transportedLowerRootZ transportedUpperRootZ; ring
  have hWSum : (W : ℤ) * (transportedLowerRootZ W q M₀ r + transportedUpperRootZ W q M₀ r) ≡ -2 * M₀ [ZMOD (q : ℤ)] := by
    rw [hSumEq]; have hm := hInv.mul_left (-2 * M₀); convert hm using 1 <;> ring
  have hCard := transported_flicker_roots_and_bilateral_pn1_continuance (R := ℤ) (a := 0) (M₀ := M₀) (r := r)
    (Δr := 0) (invW := (Nat.gcdA W q : ℤ)) (E := E) (t_0 := 0) (J := 0) hW hq3 hcop hC
  exact ⟨hLow, hUpp, hSumEq ▸ Int.ModEq.refl _, hWSum, hCard.2.2.1,
    fun hqM => hSumEq ▸ Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by simpa only [neg_mul] using dvd_neg.mpr hqM) _),
    hCard.2.2.2.1⟩

/-- **`P(n+1)` V9 Opposing Root Collision Dichotomy (`t_-(r) ≡ t_+(r) [ZMOD q] ↔ q ∣ r` for odd prime `q`):** -/
theorem pn1_v9_opposing_roots_separation_of_not_dvd
    {W q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hcop : Nat.Coprime W q) (M₀ r : ℤ) :
    transportedLowerRootZ W q M₀ r - transportedUpperRootZ W q M₀ r = (2 * r) * Nat.gcdA W q ∧
    (W : ℤ) * (transportedLowerRootZ W q M₀ r - transportedUpperRootZ W q M₀ r) ≡ 2 * r [ZMOD (q : ℤ)] ∧
    (transportedLowerRootZ W q M₀ r ≡ transportedUpperRootZ W q M₀ r [ZMOD (q : ℤ)] ↔ (q : ℤ) ∣ r) := by
  have hInv : (W : ℤ) * Nat.gcdA W q ≡ 1 [ZMOD (q : ℤ)] := by simpa [hcop.gcd_eq_one] using Int.gcd_a_modEq W q
  have h_diff : transportedLowerRootZ W q M₀ r - transportedUpperRootZ W q M₀ r = (2 * r) * Nat.gcdA W q := by
    unfold transportedLowerRootZ transportedUpperRootZ; ring
  have hW : (W : ℤ) * (transportedLowerRootZ W q M₀ r - transportedUpperRootZ W q M₀ r) ≡ 2 * r [ZMOD (q : ℤ)] := by
    rw [h_diff]; have hm := hInv.mul_left (2 * r); convert hm using 1 <;> ring
  have hq2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr fun hd => by linarith [hq3, Nat.le_of_dvd (by norm_num : 0 < 2) hd]
  refine ⟨h_diff, hW, ⟨fun hmod => ?_, fun hqr => ?_⟩⟩
  · have h0 : (W : ℤ) * (transportedLowerRootZ W q M₀ r - transportedUpperRootZ W q M₀ r) ≡ 0 [ZMOD (q : ℤ)] := by
      have hm := (hmod.add_right (-transportedUpperRootZ W q M₀ r)).mul_left (W : ℤ); convert hm using 1 <;> ring
    have h2r : q ∣ (2 * r).natAbs := Int.natCast_dvd.mp (Int.modEq_zero_iff_dvd.mp (hW.symm.trans h0))
    rw [Int.natAbs_mul] at h2r; exact Int.natCast_dvd.mpr (hq2.dvd_of_dvd_mul_left h2r)
  · have hadd := (h_diff ▸ Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqr 2) _)).add_right
      (transportedUpperRootZ W q M₀ r); convert hadd using 1 <;> ring

-- SECTION 3: `V14` BURAU `+2 d_a d_b` COALESCENCE & PRIMORIAL-TOWER WELD

/-- **`P(n+1)` V14 Burau `+2 d_a d_b` Coalescence Step (Welding `BurauGapRepresentation`):** -/
theorem pn1_v14_burau_coalesce_two_da_db_step (pref suff : List ℤ) (d_a d_b : ℤ) (k : ℕ) (ds : List ℤ) :
    coalesceAt pref.length (pref ++ d_a :: d_b :: suff) = pref ++ (d_a + d_b) :: suff ∧
    localCoalesceEnergyGain pref.length (pref ++ d_a :: d_b :: suff) = 2 * d_a * d_b ∧
    (coalesceAt k ds).sum = ds.sum ∧
    listQuadraticEnergy (coalesceAt pref.length (pref ++ d_a :: d_b :: suff)) =
      listQuadraticEnergy (pref ++ d_a :: d_b :: suff) + 2 * d_a * d_b ∧
    burauListExcessEnergy (coalesceAt pref.length (pref ++ d_a :: d_b :: suff)) =
      burauListExcessEnergy (pref ++ d_a :: d_b :: suff) + 2 * d_a * d_b ∧
    (coalesceCyclicHead (d_a :: d_b :: suff)).sum = (d_a :: d_b :: suff).sum ∧
    listQuadraticEnergy (coalesceCyclicHead (d_a :: d_b :: suff)) = listQuadraticEnergy (d_a :: d_b :: suff) + 2 * d_a * d_b := by
  have hgain := localCoalesceEnergyGain_append_cons pref suff d_a d_b
  have hquad := (burau_energy_crossing_coalescence_and_derivative_bridge [] pref.length (pref ++ d_a :: d_b :: suff) []).2.1
  rw [hgain] at hquad
  have hcyc := primorialBurauStage_tower_and_cyclic_energy_laws 1 1 [] [] [] d_a d_b 0 ds suff
  exact ⟨coalesceAt_append_cons pref suff d_a d_b, hgain, coalesceAt_sum_eq k ds, hquad,
    by unfold burauListExcessEnergy; rw [hquad, coalesceAt_sum_eq]; ring, hcyc.2.2.1, hcyc.2.2.2.1⟩

/-- **`P(n+1)` V14 Primorial-Burau Stage, Tower Span & Excess Energy Conservation:** -/
theorem pn1_v14_primorial_burau_stage_and_tower_weld
    (t : ℤ) (q : ℕ) (braidWord strikeIndices : List ℕ)
    (stages : List FTDM_Orthogonal_WaveModulator.BurauGapRepresentation.PrimorialStageSpec) (ds : List ℤ) :
    (primorialBurauStage t q braidWord strikeIndices ds).sum = (q : ℤ) * ds.sum ∧
    listQuadraticEnergy (primorialBurauStage 1 q braidWord strikeIndices ds) =
      (q : ℤ) * listQuadraticEnergy ds + braidWordEnergyDelta braidWord (repeatStepList q ds) +
      coalesceScheduleEnergyGain strikeIndices (burauBraidWord 1 braidWord (repeatStepList q ds)) ∧
    burauListExcessEnergy (primorialBurauStage 1 q braidWord strikeIndices ds) =
      (q : ℤ) * burauListExcessEnergy ds + braidWordEnergyDelta braidWord (repeatStepList q ds) +
      coalesceScheduleEnergyGain strikeIndices (burauBraidWord 1 braidWord (repeatStepList q ds)) ∧
    (runPrimorialTower t stages ds).sum = (stages.map (fun s => (s.q : ℤ))).prod * ds.sum := by
  have h1 := primorialBurauStage_tower_and_cyclic_energy_laws t q braidWord strikeIndices stages 0 0 0 ds []
  have h1_one := primorialBurauStage_tower_and_cyclic_energy_laws 1 q braidWord strikeIndices stages 0 0 0 ds []
  exact ⟨h1.1, h1.2.1, by unfold burauListExcessEnergy; rw [h1_one.2.1, h1_one.1]; ring, h1.2.2.2.2.1⟩

-- SECTION 4: `V17` FIBONACCI MUTUAL EXCLUSION (`z(q) ∣ k` vs `z(q) ∣ k - 1`)

/-- **`P(n+1)` V17 Fibonacci Mutual Exclusion (`z(q) ∣ k` vs `z(q) ∣ k - 1`) & Phase/Persistence Locks:** -/
theorem pn1_v17_fibonacci_mutual_exclusion_and_pn1_locks {q z_q k a : ℕ}
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hz3 : 3 ≤ z_q)
    (h_app : ∀ m : ℕ, q ∣ fibExec m ↔ z_q ∣ m) (hk2 : 2 ≤ k) (ha : a ≤ 2 * fibExec k) :
    ¬ (z_q ∣ k ∧ z_q ∣ (k - 1)) ∧ ¬ (q ∣ fibExec k ∧ q ∣ fibExec (k - 1)) ∧
    FlickerWaveform.ExactSpeciesBridge.bilateralOddMURPhaseCount (2 * fibExec k) q 1 = (if z_q ∣ k then 1 else 2) ∧
    ((q ∣ (2 * fibExec k - a) ∧ q ∣ (2 * fibExec (k + 1) - a)) ↔ (q ∣ (2 * fibExec k - a) ∧ z_q ∣ (k - 1))) ∧
    (z_q ∣ k → ¬ (q ∣ (2 * fibExec k - a) ∧ q ∣ (2 * fibExec (k + 1) - a))) ∧
    ((q ∣ (2 * fibExec k - a) ∧ q ∣ (2 * fibExec (k + 1) - a)) →
      FlickerWaveform.ExactSpeciesBridge.bilateralOddMURPhaseCount (2 * fibExec k) q 1 = 2) ∧
    (fibExec (k + 1) : ℤ) * (fibExec (k - 1) : ℤ) - (fibExec k : ℤ) ^ 2 = (-1 : ℤ) ^ k := by
  have h17 := fib_indexed_pnPlusOne_phase_and_temporal_locks hq hq3 hz3 h_app hk2 ha
  have hno_pers : z_q ∣ k → ¬ (q ∣ (2 * fibExec k - a) ∧ q ∣ (2 * fibExec (k + 1) - a)) := fun hzk hp => h17.2.2 ⟨hzk, (h17.2.1.mp hp).2⟩
  have hcass : (fibExec (k + 1) : ℤ) * (fibExec (k - 1) : ℤ) - (fibExec k : ℤ) ^ 2 = (-1 : ℤ) ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by linarith)).symm⟩
    simpa [Nat.add_sub_cancel] using fibExec_cassini_int m
  exact ⟨h17.2.2, fun ⟨hfk, hfk1⟩ => h17.2.2 ⟨(h_app k).mp hfk, (h_app (k - 1)).mp hfk1⟩,
    h17.1, h17.2.1, hno_pers, fun hp => by rw [h17.1]; exact ite_eq_right_iff.mpr (fun hzk => absurd hp (hno_pers hzk)), hcass⟩

/-- **`P(n+1)` V17 Small-Prime Ranks (`z(3)=4, z(5)=5, z(7)=8`), Mutual Exclusion & Mod-840 Period 240:** -/
theorem pn1_v17_small_prime_ranks_and_period240_exclusion (n k m : ℕ) (hk2 : 2 ≤ k) :
    (3 ∣ fibExec n ↔ 4 ∣ n) ∧ (5 ∣ fibExec n ↔ 5 ∣ n) ∧ (7 ∣ fibExec n ↔ 8 ∣ n) ∧
    ¬ (4 ∣ k ∧ 4 ∣ (k - 1)) ∧ ¬ (5 ∣ k ∧ 5 ∣ (k - 1)) ∧ ¬ (8 ∣ k ∧ 8 ∣ (k - 1)) ∧
    840 ∣ fibExec (120 * m) ∧ fibExec (n + 240) % 840 = fibExec n % 840 := by
  have hr := fib_ranks_of_apparition_and_mod840_return n m
  have hexcl : ∀ z : ℕ, 2 ≤ z → ¬ (z ∣ k ∧ z ∣ (k - 1)) := fun z hz ⟨hzk, hzk1⟩ => by
    have hd1 : z ∣ 1 := (Nat.dvd_add_right hzk1).mp ((Nat.sub_add_cancel (by linarith : 1 ≤ k)) ▸ hzk)
    linarith [Nat.le_of_dvd (by norm_num : 0 < 1) hd1]
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hexcl 4 (by norm_num), hexcl 5 (by norm_num),
    hexcl 8 (by norm_num), hr.2.2.2.1, hr.2.2.2.2⟩

-- SECTION 5: FACTORIAL ANCHORS `Γ_N = N! / N#` & `[y^X]` RESIDUE CONSERVATION

/-- **Factorial Anchor `Γ_N = N! / N#` & Bivariate `[y^X]` Wave-Slice Coefficient Extraction (`V8`/`V11`):** -/
theorem pn1_gamma_factorial_anchor_and_bivariate_coeff_extraction
    {N q X j J : ℕ} (hq_next : IsNextPrimeAboveCutoff N q) (hX : X < q) (hj1 : 1 ≤ j) (hjJ : j ≤ J) :
    let A := factorialLighthouse N; let W := primorialLighthouse N; let Γ := factorialAnchorGamma N
    Γ * W = A ∧ 1 ≤ Γ ∧ ((Finset.range A).filter (fun u => Nat.Coprime u W)).card = Γ * Nat.totient W ∧
    (factorialWaveBivariatePoly N q).coeff X = positiveWaveSurvivorPoly A W q X ∧
    ((factorialWaveBivariatePoly N q).coeff X).eval 1 =
      (((Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u))).card : ℤ) ∧
    (positiveWaveSurvivorBivariateTrunc A W q J).coeff j =
      ∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W),
        (if (j - positiveStrikePhaseOneToQ A q u) % q == 0 ∧ positiveStrikePhaseOneToQ A q u ≤ j
         then 0 else (Polynomial.X : Polynomial ℤ) ^ u) := by
  dsimp only; set A := factorialLighthouse N; set W := primorialLighthouse N; set Γ := factorialAnchorGamma N
  have hmul : Γ * W = A := Nat.div_mul_cancel (primorialLighthouse_dvd_factorialLighthouse N)
  have hA1 : 1 ≤ A := (factorialExec_pos_and_dvd N).1
  have hΓ : 1 ≤ Γ := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmul; linarith [hA1, hmul]
  have hc : (factorialWaveBivariatePoly N q).coeff X = positiveWaveSurvivorPoly A W q X := coeff_factorialWaveBivariatePoly (N := N) hX
  have he : ((factorialWaveBivariatePoly N q).coeff X).eval 1 = (((Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u))).card : ℤ) := by
    rw [hc]; unfold positiveWaveSurvivorPoly; rw [eval_sum_X_pow]; simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ⟨hmul, hΓ, hmul ▸ card_unit_range_mul (primorialUpTo_pos N), hc, he,
    (positiveWaveSurvivorBivariate_coeff_and_period (W := W) (J := J) hq_next.1.pos
      (hq_next.1.coprime_iff_not_dvd.mpr (not_dvd_factorial_of_lt hq_next.1 hq_next.2.1)).symm hj1 hjJ).1⟩

/-- **Residue-Class `[y^X]` Conservation Across `q` Factorial Waves (`Γ_N = N! / N#`, `V8`/`V11`):** -/
theorem pn1_gamma_residue_class_wave_slice_conservation
    {N q : ℕ} (hN : 2 ≤ N) (hq_next : IsNextPrimeAboveCutoff N q) :
    let A := factorialLighthouse N; let W := primorialLighthouse N; let Γ := factorialAnchorGamma N
    (∀ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W),
      ((Finset.range q).filter (fun X => ¬ (q ∣ X * A + u))).card = q - 1 ∧
      ((Finset.range q).filter (fun X => q ∣ X * A + u)).card = 1) ∧
    (∑ X ∈ Finset.range q, ((factorialWaveBivariatePoly N q).coeff X).eval 1) =
      ((q : ℤ) - 1) * (Γ : ℤ) * (Nat.totient W : ℤ) ∧
    (∑ X ∈ Finset.range q, ((Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u))).card) =
      Γ * Nat.totient (q * W) ∧
    (∑ X ∈ Finset.range q, (Polynomial.X : Polynomial ℤ) ^ (X * A) * (factorialWaveBivariatePoly N q).coeff X) =
      P_poly (q * W) * R_poly (q * W) Γ ∧
    factorialPrefixPoly N = P_poly W * R_poly W Γ := by
  dsimp only; set A := factorialLighthouse N; set W := primorialLighthouse N; set Γ := factorialAnchorGamma N
  have hq_pr := hq_next.1; have hnot_qA := not_dvd_factorial_of_lt hq_pr hq_next.2.1
  have hdvd_WA := primorialLighthouse_dvd_factorialLighthouse N
  have hnot_qW : ¬ (q ∣ W) := fun hd => hnot_qA (dvd_trans hd hdvd_WA)
  have hslot : ∀ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W),
      ((Finset.range q).filter (fun X => ¬ (q ∣ X * A + u))).card = q - 1 ∧ ((Finset.range q).filter (fun X => q ∣ X * A + u)).card = 1 := by
    intro u _; obtain ⟨hX₀_lt, hX₀_dvd, hX₀_uniq⟩ := uniqueStruckCopyMod_spec hq_pr hnot_qA u
    set X₀ := uniqueStruckCopyMod A q u
    have hnot_eq : (Finset.range q).filter (fun X => ¬ (q ∣ X * A + u)) = (Finset.range q).erase X₀ := by
      ext X; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      exact ⟨fun ⟨hX, hnd⟩ => ⟨fun h => hnd (h ▸ Nat.add_comm u (X₀ * A) ▸ hX₀_dvd), hX⟩,
        fun ⟨hne, hX⟩ => ⟨hX, fun hd => hne (hX₀_uniq X hX (Nat.add_comm (X * A) u ▸ hd))⟩⟩
    have hhit_eq : (Finset.range q).filter (fun X => q ∣ X * A + u) = {X₀} := by
      ext X; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range]
      exact ⟨fun ⟨hX, hd⟩ => hX₀_uniq X hX (Nat.add_comm (X * A) u ▸ hd), fun h => h ▸ ⟨hX₀_lt, Nat.add_comm u (X₀ * A) ▸ hX₀_dvd⟩⟩
    rw [hnot_eq, hhit_eq, Finset.card_erase_of_mem (Finset.mem_range.mpr hX₀_lt), Finset.card_range, Finset.card_singleton]; exact ⟨rfl, rfl⟩
  set U_A := (Finset.range A).filter (fun u => Nat.Coprime u W)
  have hsum_nat : (∑ X ∈ Finset.range q, ((Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u))).card) = Γ * Nat.totient (q * W) := by
    simp_rw [fun X : ℕ => show ((Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u))).card =
        ∑ u ∈ U_A, if ¬ (q ∣ X * A + u) then 1 else 0 by rw [← Finset.filter_filter, Finset.card_filter]]
    have hinner : (∑ u ∈ U_A, ∑ X ∈ Finset.range q, if ¬ (q ∣ X * A + u) then 1 else 0) = ∑ _u ∈ U_A, (q - 1) :=
      Finset.sum_congr rfl (fun u hu => by rw [← Finset.card_filter]; exact (hslot u hu).1)
    rw [Finset.sum_comm, hinner, Finset.sum_const, smul_eq_mul]
    have hU : U_A.card = Γ * Nat.totient W := by
      change ((Finset.range A).filter (fun u => Nat.Coprime u W)).card = Γ * Nat.totient W
      have hΓW : Γ * W = A := Nat.div_mul_cancel hdvd_WA
      rw [← hΓW]; exact card_unit_range_mul (primorialUpTo_pos N)
    rw [hU, Nat.totient_mul (hq_pr.coprime_iff_not_dvd.mpr hnot_qW), Nat.totient_prime hq_pr]; ring
  have hsum_int : (∑ X ∈ Finset.range q, ((factorialWaveBivariatePoly N q).coeff X).eval 1) = ((q : ℤ) - 1) * (Γ : ℤ) * (Nat.totient W : ℤ) := by
    have hc : ∀ X ∈ Finset.range q, ((factorialWaveBivariatePoly N q).coeff X).eval 1 =
        (((Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u))).card : ℤ) := fun X hX => by
      have hcf : (factorialWaveBivariatePoly N q).coeff X = positiveWaveSurvivorPoly A W q X :=
        coeff_factorialWaveBivariatePoly (Finset.mem_range.mp hX)
      rw [hcf]; unfold positiveWaveSurvivorPoly; rw [eval_sum_X_pow]; simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hc, ← Nat.cast_sum, hsum_nat, Nat.totient_mul (hq_pr.coprime_iff_not_dvd.mpr hnot_qW),
      Nat.totient_prime hq_pr]; push_cast; rw [Nat.cast_sub hq_pr.pos, Nat.cast_one]; ring
  exact ⟨hslot, hsum_int, hsum_nat, by
    rw [Finset.sum_congr rfl (fun X hX => by rw [coeff_factorialWaveBivariatePoly (Finset.mem_range.mp hX)])]
    exact wave_to_prefix_cycle_reconstruction_poly hN hq_next, rfl⟩

/-- **`P(n+1)` `Γ_N` Phase-Lock, `L1` Zero-Oracle Wave-0 Builder & `#013` Carry-Cocycle Bridge:** -/
theorem pn1_gamma_phase_lock_zero_oracle_and_013_carry_bridge
    {p q m N t_d u_d t_u u_Q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h_next : IsNextPrimeAboveCutoff p q) :
    (p ≤ m → m < q → primorialLighthouse p ∣ factorialLighthouse m ∧ ¬ (q ∣ factorialLighthouse m)) ∧
    (q ≤ m → q * primorialLighthouse p ∣ factorialLighthouse m) ∧
    (∀ x : ℕ, 2 ≤ x → ∃ M : ℕ, 2 ≤ M ∧ x ∈ Finset.Ico 2 (factorialLighthouse M * factorialLighthouse M) ∧
      (x ∈ ZeroOracleShadowWeaveAndKorialCalculusBridge.wave0ZeroOraclePulsePrimes
          (factorialLighthouse M) ↔ Nat.Prime x)) ∧
    Topologies.ModularTopologies.qrEncode
        ((factorialLighthouse N * t_d + u_d) * (factorialLighthouse N * t_u + u_Q)) (factorialLighthouse N) =
      (factorialLighthouse N * t_d * t_u + t_d * u_Q + u_d * t_u + (u_d * u_Q) / factorialLighthouse N,
       (u_d * u_Q) % factorialLighthouse N) ∧
    (u_d + u_Q) / factorialLighthouse N = u_d / factorialLighthouse N + u_Q / factorialLighthouse N +
      ExactSpeciesKFlexpAndCardanoBandUnificationBridge.carryW (factorialLighthouse N) u_d u_Q := by
  have hshift := factorial_shift_rotates_below_and_locks_from_nextPrime (m := m) hp hq h_next
  have hA1 : 1 ≤ factorialLighthouse N := (factorialExec_pos_and_dvd N).1
  exact ⟨hshift.1, hshift.2.1, fun x hx =>
      let ⟨M, hM2, hx_ico, hp_iff, _⟩ := ZeroOracleShadowWeaveAndKorialCalculusBridge.zeroOraclePulseBuilder_closed_to_infinity hx
      ⟨M, hM2, hx_ico, hp_iff⟩,
    waveShear_quotient_carry_identity hA1,
    (ExactSpeciesKFlexpAndCardanoBandUnificationBridge.grid013_carry_two_cocycle_identity hA1 u_d u_Q 0).1⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge
