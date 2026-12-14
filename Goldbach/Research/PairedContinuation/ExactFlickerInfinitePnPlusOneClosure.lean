module

public import FlickerWaveform.ExactFlicker
public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
public import FlickerWaveform.WaveSegmentDefinition
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import ExactSpecies.ExactSpecies_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExactFlickerInfinitePnPlusOneClosure

@[expose] public section

open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec primorialUpTo factorialExec_pos_and_dvd primorialUpTo_pos
   prime_dvd_primorialUpTo_iff factorial_unitCoset_eq_primorial_unitCoset)
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
  (primorialLighthouse factorialLighthouse primorialLighthouse_dvd_factorialLighthouse)
open ExactFlickerTheorem.Topologies.CoordinateGridTopology (waveGridFinset)
open ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition
  (waveSurvivorSegment mem_waveSurvivorSegment_iff)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions
  (legendreFactorialDepth primeEX_visibleDepth_legendre_and_qrPower_laws)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec eDepthExec_spec)
open ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge
  (exactSpeciesOf_eq_PA_iff_prime)

/-!
# Exact Flicker Infinite `P_{n+1}` Closure (`R2` Capstone)

Pure-discrete Lean 4.36 unconditional closure of the Exact Flicker `P_{n+1}` anchor-evolution
chain to infinity:
1. Group 1 (`exists_nextPrime_from_zeroShearPrefix`): Zero-Shear Wave-0 prefix and constructive
   next-prime generation inside `(1, W + 1]`.
2. Group 2 (`wave_causal_*`, `wave0_causal_lpf_closure_below_sq`): Three-tier causal wave-horizon
   laws (`× m`, `U_W × p_next`, `#067` LPF first-ownership) and Wave-0 closure below `W^2`.
3. Group 3 (`factorial_wave_tiling_partition`, `factorial_legendre_padic_lock`,
   `factorialLighthouse_sq_unbounded`, `primorialLighthouse_sq_unbounded`): `N! → (N+1)!`
   wave-tiling, Legendre `p`-adic compatibility, and constructive unbounded growth.
4. Group 4 (`exactFlicker_closed_to_infinity`): Master unconditional capstone closing
   `exactSpeciesOf x = .P_A ↔ Nat.Prime x` and bounded prime trial closure below `W^2`.
-/

/-! ## Group 1: Pure-Existence Zero-Shear Anchor Chain -/

def zeroShearPrefix (W : ℕ) : Finset ℕ :=
  (Finset.Ico 1 W).filter (fun r => Nat.Coprime r W)

def zeroShearNonUnitCandidates (W : ℕ) : Finset ℕ :=
  (Finset.Ioc 1 (W + 1)).filter (fun r => Nat.Coprime r W)

private theorem nat_two_le_primorialUpTo {N : ℕ} (hN : 2 ≤ N) :
    2 ≤ primorialUpTo N := by
  have hdvd : 2 ∣ primorialUpTo N := (prime_dvd_primorialUpTo_iff Nat.prime_two).mpr hN
  exact Nat.le_of_dvd (primorialUpTo_pos N) hdvd

private theorem nat_coprime_succ_self (W : ℕ) : Nat.Coprime (W + 1) W :=
  Nat.coprime_self_add_left.mpr (Nat.coprime_one_left W)

private theorem zeroShearNonUnitCandidates_nonempty {W : ℕ} (hW : 2 ≤ W) :
    (zeroShearNonUnitCandidates W).Nonempty := by
  refine ⟨W + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, le_rfl⟩, nat_coprime_succ_self W⟩⟩
  exact Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_trans hW (Nat.le_succ W))

private theorem nat_coprime_sub_one_self {W : ℕ} (hW : 2 ≤ W) :
    Nat.Coprime (W - 1) W := by
  have h1 : (W - 1) + 1 = W := Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hW)
  have hcop : Nat.Coprime (W - 1) ((W - 1) + 1) := (nat_coprime_succ_self (W - 1)).symm
  rwa [h1] at hcop

theorem primorialLighthouse_ge_two {N : ℕ} (hN : 2 ≤ N) :
    2 ≤ primorialLighthouse N :=
  nat_two_le_primorialUpTo hN

theorem coprime_succ_self (W : ℕ) : Nat.Coprime (W + 1) W :=
  nat_coprime_succ_self W

theorem one_mem_zeroShearPrefix {W : ℕ} (hW : 2 ≤ W) :
    1 ∈ zeroShearPrefix W :=
  Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_of_lt_of_le Nat.one_lt_two hW⟩,
    Nat.coprime_one_left W⟩

theorem mem_zeroShearPrefix_iff_factorial_coprime {N r : ℕ} :
    r ∈ zeroShearPrefix (primorialLighthouse N) ↔
      r ∈ Finset.Ico 1 (primorialLighthouse N) ∧ Nat.Coprime r (factorialLighthouse N) := by
  unfold zeroShearPrefix primorialLighthouse factorialLighthouse
  simp only [Finset.mem_filter, factorial_unitCoset_eq_primorial_unitCoset]

theorem exists_nextPrime_from_zeroShearPrefix {N : ℕ} (hN : 2 ≤ N) :
    let W := primorialLighthouse N
    let A := factorialLighthouse N
    W ∣ A ∧
    2 ≤ W ∧
    Nat.Coprime (W + 1) W ∧
    1 ∈ zeroShearPrefix W ∧
    ∃ q : ℕ,
      q ∈ Finset.Ioc 1 (W + 1) ∧
      Nat.Coprime q W ∧
      (∀ r ∈ Finset.Ioc 1 (W + 1), Nat.Coprime r W → q ≤ r) ∧
      N < q ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ N → p < q) ∧
      Nat.Prime q ∧
      (6 ≤ W → q ∈ zeroShearPrefix W) := by
  dsimp only
  set W := primorialLighthouse N
  have hWA : W ∣ factorialLighthouse N := primorialLighthouse_dvd_factorialLighthouse N
  have hW2 : 2 ≤ W := primorialLighthouse_ge_two hN
  have hne : (zeroShearNonUnitCandidates W).Nonempty := zeroShearNonUnitCandidates_nonempty hW2
  set q := (zeroShearNonUnitCandidates W).min' hne
  have hq_mem : q ∈ zeroShearNonUnitCandidates W := Finset.min'_mem _ hne
  obtain ⟨hq_ioc, hq_cop⟩ := Finset.mem_filter.mp hq_mem
  obtain ⟨hq_gt1, hq_le_W1⟩ := Finset.mem_Ioc.mp hq_ioc
  have hq_min : ∀ r ∈ Finset.Ioc 1 (W + 1), Nat.Coprime r W → q ≤ r := fun r hr_ioc hr_cop =>
    Finset.min'_le _ r (Finset.mem_filter.mpr ⟨hr_ioc, hr_cop⟩)
  have hq_prime : Nat.Prime q := by
    have hq_ne1 : q ≠ 1 := Nat.ne_of_gt hq_gt1
    set m := q.minFac
    have hm_pr : Nat.Prime m := Nat.minFac_prime hq_ne1
    have hm_dvd : m ∣ q := Nat.minFac_dvd q
    have hm_le_q : m ≤ q := Nat.minFac_le (Nat.zero_lt_of_lt hq_gt1)
    have hm_gt1 : 1 < m := hm_pr.one_lt
    have hm_le_W1 : m ≤ W + 1 := Nat.le_trans hm_le_q hq_le_W1
    have hm_cop : Nat.Coprime m W := hq_cop.coprime_dvd_left hm_dvd
    have hq_le_m : q ≤ m := hq_min m (Finset.mem_Ioc.mpr ⟨hm_gt1, hm_le_W1⟩) hm_cop
    exact (Nat.le_antisymm hm_le_q hq_le_m) ▸ hm_pr
  have hq_gt_N : N < q := by
    by_cases hq_le_N : q ≤ N
    · have hq_dvd_W : q ∣ W := (prime_dvd_primorialUpTo_iff hq_prime).mpr hq_le_N
      have hq_dvd_one : q ∣ 1 := hq_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hq_dvd_W
      exact False.elim (hq_prime.not_dvd_one hq_dvd_one)
    · exact Nat.lt_of_not_le hq_le_N
  have hq_gt_primes : ∀ p : ℕ, Nat.Prime p → p ≤ N → p < q := fun p _ hpN =>
    Nat.lt_of_le_of_lt hpN hq_gt_N
  have hq_in_prefix : 6 ≤ W → q ∈ zeroShearPrefix W := by
    intro hW6
    have h2_le_Wm1 : 2 ≤ W - 1 :=
      Nat.le_sub_of_add_le (Nat.le_trans (Nat.le_add_left 3 3) hW6)
    have hWm1_gt1 : 1 < W - 1 := Nat.lt_of_lt_of_le Nat.one_lt_two h2_le_Wm1
    have hWm1_lt_W : W - 1 < W :=
      Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hW2) Nat.zero_lt_one
    have hWm1_le_W1 : W - 1 ≤ W + 1 :=
      Nat.le_trans (Nat.le_of_lt hWm1_lt_W) (Nat.le_succ W)
    have hq_le_Wm1 : q ≤ W - 1 :=
      hq_min (W - 1) (Finset.mem_Ioc.mpr ⟨hWm1_gt1, hWm1_le_W1⟩) (nat_coprime_sub_one_self hW2)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.le_of_lt hq_gt1, Nat.lt_of_le_of_lt hq_le_Wm1 hWm1_lt_W⟩, hq_cop⟩
  exact ⟨hWA, hW2, nat_coprime_succ_self W, one_mem_zeroShearPrefix hW2,
    q, hq_ioc, hq_cop, hq_min, hq_gt_N, hq_gt_primes, hq_prime, hq_in_prefix⟩

/-! ## Group 2: Three-Tier Causal Wave-Horizon Theorem -/

private theorem minFac_mul_minFac_le_self {y : ℕ} (hy2 : 2 ≤ y) (hnp : ¬ Nat.Prime y) :
    y.minFac * y.minFac ≤ y := by
  have hy0 : 0 < y := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hy2
  simpa [sq] using Nat.minFac_sq_le_self hy0 hnp

private theorem mul_wave_div_horizon {W t x m : ℕ} (hW : 2 ≤ W)
    (hx : x ∈ waveGridFinset W t) :
    m * t ≤ (m * x) / W := by
  have hW_pos : 0 < W := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hW
  have htx : t * W ≤ x := (Finset.mem_Ico.mp hx).1
  have hmul_le : (m * t) * W ≤ m * x := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left m htx
  exact (Nat.le_div_iff_mul_le hW_pos).mpr hmul_le

private theorem mk_zeroFiber_mul_witness {W x m : ℕ} (hW : 2 ≤ W) (hm : 2 ≤ m) :
    ∃ w : WaveShearQuotientWitness,
      w.A = W ∧ w.d = m ∧ w.cardinal = m * x ∧ w.isZeroFiberHit ∧ w.t_wave = (m * x) / W := by
  have hW_pos : 0 < W := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hW
  have hW1 : 1 ≤ W := Nat.le_trans (Nat.le_succ 1) hW
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
  have hm1 : 1 ≤ m := Nat.le_trans (Nat.le_succ 1) hm
  let w : WaveShearQuotientWitness :=
    { A := W
      t_wave := (m * x) / W
      r_slot := (m * x) % W
      d := m
      u_cof := x
      rem := 0
      hA := hW1
      hd := hm1
      hr_lt := Nat.mod_lt (m * x) hW_pos
      hrem_lt := hm_pos
      h_grid_eq := by rw [Nat.div_add_mod (m * x) W, Nat.add_zero] }
  exact ⟨w, rfl, rfl, Nat.div_add_mod (m * x) W, ⟨rfl, Nat.div_add_mod (m * x) W⟩, rfl⟩

theorem wave_causal_raw_mul_horizon {W t x m : ℕ} (hW : 2 ≤ W) (_ht : 1 ≤ t)
    (hx : x ∈ waveGridFinset W t) (hm : 2 ≤ m) :
    m * t ≤ (m * x) / W ∧
    2 * t ≤ (m * x) / W ∧
    ∃ w : WaveShearQuotientWitness,
      w.A = W ∧ w.d = m ∧ w.cardinal = m * x ∧ w.isZeroFiberHit ∧ 2 * t ≤ w.t_wave := by
  have hmt : m * t ≤ (m * x) / W := mul_wave_div_horizon hW hx
  have h2t : 2 * t ≤ (m * x) / W := Nat.le_trans (Nat.mul_le_mul_right t hm) hmt
  obtain ⟨w, hwA, hwd, hwcard, hwzero, hwt⟩ := mk_zeroFiber_mul_witness (x := x) hW hm
  exact ⟨hmt, h2t, w, hwA, hwd, hwcard, hwzero, hwt ▸ h2t⟩

theorem wave_causal_conditionalBitmap_horizon {W t x p_next : ℕ} (hW : 2 ≤ W) (ht : 1 ≤ t)
    (hx : x ∈ waveGridFinset W t) (hx_cop : Nat.Coprime x W)
    (hp : Nat.Prime p_next) (hp_cop : Nat.Coprime p_next W) :
    x ∈ waveSurvivorSegment W t ∧
    Nat.Coprime (p_next * x) W ∧
    p_next * t ≤ (p_next * x) / W ∧
    ∃ w : WaveShearQuotientWitness,
      w.A = W ∧ w.d = p_next ∧ w.cardinal = p_next * x ∧ w.isZeroFiberHit ∧
      p_next * t ≤ w.t_wave := by
  have hmem : x ∈ waveSurvivorSegment W t :=
    (mem_waveSurvivorSegment_iff hW ht).mpr ⟨hx, hx_cop⟩
  have hcop : Nat.Coprime (p_next * x) W := hp_cop.mul_left hx_cop
  have hpt : p_next * t ≤ (p_next * x) / W := mul_wave_div_horizon hW hx
  obtain ⟨w, hwA, hwd, hwcard, hwzero, hwt⟩ := mk_zeroFiber_mul_witness (x := x) hW hp.two_le
  exact ⟨hmem, hcop, hpt, w, hwA, hwd, hwcard, hwzero, hwt ▸ hpt⟩

theorem wave_causal_exactFlicker_lpf_horizon {W t x y : ℕ} (hW : 2 ≤ W) (_ht : 1 ≤ t)
    (hx : x ∈ waveGridFinset W t) (hy2 : 2 ≤ y) (hy_comp : ¬ Nat.Prime y)
    (hmin : y.minFac = x) :
    t * t * (W * W) ≤ y ∧ t * t * W ≤ y / W ∧ t ^ 2 * W ≤ y / W := by
  have hW_pos : 0 < W := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hW
  have htx : t * W ≤ y.minFac := hmin ▸ (Finset.mem_Ico.mp hx).1
  have hsq_le : (t * W) * (t * W) ≤ y.minFac * y.minFac := Nat.mul_le_mul htx htx
  have hmin_sq : y.minFac * y.minFac ≤ y := minFac_mul_minFac_le_self hy2 hy_comp
  have h_ww : (t * t * W) * W ≤ y := by
    calc
      (t * t * W) * W = (t * W) * (t * W) := by ring
      _ ≤ y.minFac * y.minFac := hsq_le
      _ ≤ y := hmin_sq
  have h1 : t * t * (W * W) ≤ y := by
    calc
      t * t * (W * W) = (t * t * W) * W := by ring
      _ ≤ y := h_ww
  have h2 : t * t * W ≤ y / W := (Nat.le_div_iff_mul_le hW_pos).mpr h_ww
  have h3 : t ^ 2 * W ≤ y / W := by simpa [sq] using h2
  exact ⟨h1, h2, h3⟩

theorem wave0_causal_lpf_closure_below_sq {W y : ℕ} (hy2 : 2 ≤ y) (hy_lt : y < W * W)
    (hy_comp : ¬ Nat.Prime y) : y.minFac < W := by
  have hmin_sq : y.minFac * y.minFac ≤ y := minFac_mul_minFac_le_self hy2 hy_comp
  by_cases hW : W ≤ y.minFac
  · have hww : W * W ≤ y.minFac * y.minFac := Nat.mul_le_mul hW hW
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hww hmin_sq) hy_lt)
  · exact Nat.lt_of_not_le hW

/-! ## Group 3: `Flog` / `Plog` Promotion Handoff & Unbounded Growth -/

theorem factorialLighthouse_eq_natFactorial (N : ℕ) :
    factorialLighthouse N = Nat.factorial N := by
  unfold factorialLighthouse
  induction N with
  | zero => rfl
  | succ n ih => rw [factorialExec, ih, Nat.factorial_succ]

theorem factorial_wave_tiling_partition (N : ℕ) :
    let A := factorialLighthouse N
    (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint (waveGridFinset A) ∧
    (Finset.range (N + 1)).biUnion (waveGridFinset A) =
      Finset.Ico 0 (factorialLighthouse (N + 1)) ∧
    ((Finset.range (N + 1)).biUnion (waveGridFinset A)).card = factorialLighthouse (N + 1) := by
  dsimp only
  set A := factorialLighthouse N
  have hA_pos : 0 < A := (factorialExec_pos_and_dvd N).1
  have h_succ : factorialLighthouse (N + 1) = (N + 1) * A := rfl
  have hdisj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint (waveGridFinset A) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
    obtain ⟨h1_lo, h1_hi⟩ := Finset.mem_Ico.mp hn1
    obtain ⟨h2_lo, h2_hi⟩ := Finset.mem_Ico.mp hn2
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · have hle : (k₁ + 1) * A ≤ k₂ * A := Nat.mul_le_mul_right A hlt
      exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le h1_hi (Nat.le_trans hle h2_lo))
    · exact hne heq
    · have hle : (k₂ + 1) * A ≤ k₁ * A := Nat.mul_le_mul_right A hgt
      exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le h2_hi (Nat.le_trans hle h1_lo))
  have hbi : (Finset.range (N + 1)).biUnion (waveGridFinset A) =
      Finset.Ico 0 (factorialLighthouse (N + 1)) := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, waveGridFinset, Finset.mem_Ico, h_succ]
    constructor
    · rintro ⟨k, hk, _, hn_hi⟩
      exact ⟨Nat.zero_le n, Nat.lt_of_lt_of_le hn_hi (Nat.mul_le_mul_right A hk)⟩
    · rintro ⟨_, hn_lt⟩
      refine ⟨n / A, (Nat.div_lt_iff_lt_mul hA_pos).mpr hn_lt, Nat.div_mul_le_self n A, ?_⟩
      have hdm : A * (n / A) + n % A = n := Nat.div_add_mod n A
      have hmod : n % A < A := Nat.mod_lt n hA_pos
      have hexp : (n / A + 1) * A = A * (n / A) + A := by ring
      rw [hexp]
      conv_lhs => rw [← hdm]
      exact Nat.add_lt_add_left hmod (A * (n / A))
  have hcard : ((Finset.range (N + 1)).biUnion (waveGridFinset A)).card =
      factorialLighthouse (N + 1) := by
    rw [hbi, Nat.card_Ico, Nat.sub_zero]
  exact ⟨hdisj, hbi, hcard⟩

theorem factorial_legendre_padic_lock {N p e : ℕ} (hN : 1 ≤ N) (hp : Nat.Prime p)
    (he : e ≤ legendreFactorialDepth N p) :
    eDepthExec (factorialLighthouse N) p = legendreFactorialDepth N p ∧
    p ^ e ∣ factorialLighthouse N := by
  have hfact : factorialLighthouse N = Nat.factorial N := factorialLighthouse_eq_natFactorial N
  have hB : 1 ≤ Nat.factorial N := Nat.factorial_pos N
  have h_laws := primeEX_visibleDepth_legendre_and_qrPower_laws
    (n := N) (p := p) (B := Nat.factorial N) (a := 0) (x := 2) (m := 1)
    hN hB hp (Nat.zero_le _) (le_refl 2) (le_refl 1)
  have h_ed : eDepthExec (factorialLighthouse N) p = legendreFactorialDepth N p :=
    hfact ▸ h_laws.2.2.1
  have h_pos : 1 ≤ factorialLighthouse N := (factorialExec_pos_and_dvd N).1
  have h_dvd_max : p ^ eDepthExec (factorialLighthouse N) p ∣ factorialLighthouse N :=
    (eDepthExec_spec h_pos hp.two_le).1
  have he_ed : e ≤ eDepthExec (factorialLighthouse N) p := h_ed ▸ he
  exact ⟨h_ed, dvd_trans (pow_dvd_pow p he_ed) h_dvd_max⟩

theorem factorialLighthouse_sq_unbounded (x : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ x < (factorialLighthouse N) ^ 2 := by
  refine ⟨x + 2, Nat.le_add_left 2 x, ?_⟩
  have hpos : 1 ≤ factorialLighthouse (x + 2) := (factorialExec_pos_and_dvd (x + 2)).1
  have hdvd : x + 2 ∣ factorialLighthouse (x + 2) :=
    (factorialExec_pos_and_dvd (x + 2)).2 (x + 2) (Nat.le_add_left 1 (x + 1)) le_rfl
  have hle : x + 2 ≤ factorialLighthouse (x + 2) := Nat.le_of_dvd hpos hdvd
  have hlt : x < factorialLighthouse (x + 2) :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_succ (x + 1))) hle
  have hsq : factorialLighthouse (x + 2) ≤ (factorialLighthouse (x + 2)) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ hpos
  exact Nat.lt_of_lt_of_le hlt hsq

theorem primorialLighthouse_sq_unbounded (x : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ x < (primorialLighthouse N) ^ 2 := by
  set M := x + 2
  set q := (factorialLighthouse M + 1).minFac
  have hf_pos : 1 ≤ factorialLighthouse M := (factorialExec_pos_and_dvd M).1
  have hs_ge2 : 2 ≤ factorialLighthouse M + 1 := Nat.succ_le_succ hf_pos
  have hq_pr : Nat.Prime q := Nat.minFac_prime (Nat.ne_of_gt hs_ge2)
  have hq_gt_M : M < q := by
    by_cases hle : q ≤ M
    · have h1 : q ∣ factorialLighthouse M := (factorialExec_pos_and_dvd M).2 q hq_pr.pos hle
      have h2 : q ∣ factorialLighthouse M + 1 := Nat.minFac_dvd (factorialLighthouse M + 1)
      have h3 : q ∣ (factorialLighthouse M + 1) - factorialLighthouse M := Nat.dvd_sub h2 h1
      rw [Nat.add_sub_cancel_left] at h3
      exact False.elim (hq_pr.not_dvd_one h3)
    · exact Nat.lt_of_not_le hle
  have hq_ge2 : 2 ≤ q := Nat.le_trans (Nat.le_add_left 2 x) (Nat.le_of_lt hq_gt_M)
  have hq_dvd : q ∣ primorialLighthouse q := (prime_dvd_primorialUpTo_iff hq_pr).mpr le_rfl
  have hp_pos : 1 ≤ primorialLighthouse q := primorialUpTo_pos q
  have hq_le_W : q ≤ primorialLighthouse q := Nat.le_of_dvd hp_pos hq_dvd
  have hx_lt_M : x < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_succ (x + 1))
  have hx_lt_W : x < primorialLighthouse q :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hx_lt_M hq_gt_M) hq_le_W
  have hsq : primorialLighthouse q ≤ (primorialLighthouse q) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ hp_pos
  exact ⟨q, hq_ge2, Nat.lt_of_lt_of_le hx_lt_W hsq⟩

/-! ## Group 4: Master Unconditional Capstone -/

theorem exactFlicker_closed_to_infinity {x : ℕ} (hx : 2 ≤ x) :
    ∃ N : ℕ,
      2 ≤ N ∧
      let W := factorialLighthouse N
      x ∈ Finset.Ico 2 (W * W) ∧
      (ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf x = .P_A ↔ Nat.Prime x) ∧
      (Nat.Prime x ↔ ∀ q : ℕ, Nat.Prime q → q < W → q < x → ¬ (q ∣ x)) := by
  obtain ⟨N, hN2, hx_sq⟩ := factorialLighthouse_sq_unbounded x
  refine ⟨N, hN2, ?_⟩
  dsimp only
  set W := factorialLighthouse N
  have hx_ww : x < W * W := by simpa [sq] using hx_sq
  refine ⟨Finset.mem_Ico.mpr ⟨hx, hx_ww⟩, exactSpeciesOf_eq_PA_iff_prime hx, ?_⟩
  constructor
  · intro hx_pr q hq _hqW hqx hdvd
    rcases hx_pr.eq_one_or_self_of_dvd q hdvd with hq1 | hqx_eq
    · exact Nat.ne_of_gt hq.one_lt hq1
    · exact Nat.ne_of_lt hqx hqx_eq
  · intro hno
    by_cases hx_pr : Nat.Prime x
    · exact hx_pr
    · have hx_pos : 0 < x := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hx
      have hm_pr : Nat.Prime x.minFac := Nat.minFac_prime (Nat.ne_of_gt hx)
      have hm_lt_W : x.minFac < W := wave0_causal_lpf_closure_below_sq hx hx_ww hx_pr
      have hm_le_x : x.minFac ≤ x := Nat.minFac_le hx_pos
      have hm_lt_x : x.minFac < x := lt_of_le_of_ne hm_le_x (fun heq => hx_pr (heq ▸ hm_pr))
      exact False.elim (hno x.minFac hm_pr hm_lt_W hm_lt_x (Nat.minFac_dvd x))

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExactFlickerInfinitePnPlusOneClosure
