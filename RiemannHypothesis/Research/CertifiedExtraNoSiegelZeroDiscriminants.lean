module

public import RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants

set_option autoImplicit false
set_option maxRecDepth 8192

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.SiegelCrossoverPositivityEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants

@[expose] public section

-- ============================================================================
-- SECTION 1 (`GRH3d.1`): TIER-A+ ABEL PARTIAL-SUM POSITIVITY ENGINE &
--                        EVEN NEGATIVE-AT-1 EDGE-CASE CERTIFIER (`RH-GUARD-10b`)
-- ============================================================================

/-- Strictly linear `O(M)` kernel `rfl` checker for partial sums `bLos` against `f`, lower bound `bound`, and final sum `lastSum`. -/
def checkPartialList (f : ℕ → ℤ) (bound lastSum : ℤ) : ℕ → ℤ → List ℤ → Bool
  | _, prev, [] => prev == lastSum
  | i, prev, s :: rest =>
    (prev + f i == s) && (((s - bound).toNat : ℤ) == s - bound) &&
      checkPartialList f bound lastSum (i + 1) s rest

private theorem checkPartialList_spec (f : ℕ → ℤ) (bound lastSum : ℤ) :
    ∀ (l : List ℤ) (i : ℕ) (prev : ℤ),
      checkPartialList f bound lastSum i prev l = true →
      (prev : ℝ) = ∑ j ∈ Finset.range i, (f j : ℝ) →
      (lastSum : ℝ) = ∑ j ∈ Finset.range (i + l.length), (f j : ℝ) ∧
      ∀ k : ℕ, k < l.length → (bound : ℝ) ≤ ∑ j ∈ Finset.range (i + k + 1), (f j : ℝ)
  | [], i, prev, h, hprev => by
    have heq : prev = lastSum := beq_iff_eq.mp h
    exact ⟨by simpa [heq] using hprev, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | s :: rest, i, prev, h, hprev => by
    unfold checkPartialList at h
    have h12 := Bool.and_eq_true_iff.mp h
    have h1 := Bool.and_eq_true_iff.mp h12.1
    have hs : prev + f i = s := beq_iff_eq.mp h1.1
    have hgeZ : bound ≤ s := by
      have hnn : (0 : ℤ) ≤ s - bound := by rw [← beq_iff_eq.mp h1.2]; exact Int.natCast_nonneg _
      linarith
    have hs_sum : (s : ℝ) = ∑ j ∈ Finset.range (i + 1), (f j : ℝ) := by
      rw [← hs, Int.cast_add, hprev, Finset.sum_range_succ]
    obtain ⟨hlast, hmin⟩ := checkPartialList_spec f bound lastSum rest (i + 1) s h12.2 hs_sum
    refine ⟨by simpa [add_assoc, add_comm, add_left_comm] using hlast, fun k hk => ?_⟩
    cases k with
    | zero => simpa [← hs_sum] using (show (bound : ℝ) ≤ (s : ℝ) by exact_mod_cast hgeZ)
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      simpa [add_assoc, add_comm, add_left_comm] using hmin k' hk'

private theorem sumIntLoop_eq_real (f : ℕ → ℤ) (M : ℕ) :
    (sumIntLoop f M : ℝ) = ∑ k ∈ Finset.range M, (f k : ℝ) := by
  induction M with
  | zero => simp [sumIntLoop]
  | succ k ih => simp [sumIntLoop, Finset.sum_range_succ, ih]

private theorem loMul_le_real (a b : ℕ) :
    (loMul a b : ℝ) / 100000 ≤ ((a : ℝ) / 100000) * ((b : ℝ) / 100000) := by
  have hR : (loMul a b : ℝ) * 100000 ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast Nat.div_mul_le_self (a * b) 100000
  linarith

private theorem le_hiMul_real (a b : ℕ) :
    ((a : ℝ) / 100000) * ((b : ℝ) / 100000) ≤ (hiMul a b : ℝ) / 100000 := by
  have hmod := Nat.div_add_mod (a * b + 99999) 100000
  have hlt : (a * b + 99999) % 100000 ≤ 99999 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
  have hR : (a : ℝ) * (b : ℝ) ≤ (hiMul a b : ℝ) * 100000 := by exact_mod_cast (by unfold hiMul; linarith : a * b ≤ hiMul a b * 100000)
  linarith

private theorem nat_mod_two_eq_zero_of_ne_one {n : ℕ} (h : n % 2 ≠ 1) : n % 2 = 0 := by
  rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp (Nat.mod_lt n (by norm_num : 0 < 2))) with hlt | heq
  · exact Nat.lt_one_iff.mp hlt
  · exact False.elim (h heq)

private theorem loPowAux_le_real (fuel a k : ℕ) {e : ℝ} (hk : k < 2 ^ fuel)
    (hle : (a : ℝ) / 100000 ≤ e) : (loPowAux fuel a k : ℝ) / 100000 ≤ e ^ k := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; norm_num [loPowAux]
  | succ fuel ih =>
    cases k with
    | zero => norm_num [loPowAux]
    | succ m =>
      have hk_half : (m + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ] at hk; exact Nat.div_lt_of_lt_mul (by linarith)
      have hih := ih ((m + 1) / 2) hk_half
      have he0 : 0 ≤ e := le_trans (by positivity) hle
      have hsq : (loMul (loPowAux fuel a ((m + 1) / 2)) (loPowAux fuel a ((m + 1) / 2)) : ℝ) / 100000 ≤ e ^ (2 * ((m + 1) / 2)) :=
        (loMul_le_real _ _).trans ((mul_le_mul hih hih (by positivity) (pow_nonneg he0 _)).trans (by rw [← pow_add, two_mul]))
      have hdm := Nat.div_add_mod (m + 1) 2
      unfold loPowAux; dsimp only
      by_cases hodd : (m + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) * e := by rw [← pow_succ, show 2 * ((m + 1) / 2) + 1 = m + 1 by linarith]
        rw [hpow_eq]; exact (loMul_le_real _ _).trans (mul_le_mul hsq hle (by positivity) (pow_nonneg he0 _))
      · simp only [hodd, ↓reduceIte]
        have h0 := nat_mod_two_eq_zero_of_ne_one hodd
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) := by rw [show 2 * ((m + 1) / 2) = m + 1 by linarith]
        rw [hpow_eq]; exact hsq

private theorem hiPowAux_ge_real (fuel b k : ℕ) {e : ℝ} (hk : k < 2 ^ fuel)
    (he0 : 0 ≤ e) (hle : e ≤ (b : ℝ) / 100000) : e ^ k ≤ (hiPowAux fuel b k : ℝ) / 100000 := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; norm_num [hiPowAux]
  | succ fuel ih =>
    cases k with
    | zero => norm_num [hiPowAux]
    | succ m =>
      have hk_half : (m + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ] at hk; exact Nat.div_lt_of_lt_mul (by linarith)
      have hih := ih ((m + 1) / 2) hk_half
      have hsq : e ^ (2 * ((m + 1) / 2)) ≤ (hiMul (hiPowAux fuel b ((m + 1) / 2)) (hiPowAux fuel b ((m + 1) / 2)) : ℝ) / 100000 :=
        ((show e ^ (2 * ((m + 1) / 2)) = e ^ ((m + 1) / 2) * e ^ ((m + 1) / 2) by rw [two_mul, pow_add]).le.trans
          (mul_le_mul hih hih (pow_nonneg he0 _) (by positivity))).trans (le_hiMul_real _ _)
      have hdm := Nat.div_add_mod (m + 1) 2
      unfold hiPowAux; dsimp only
      by_cases hodd : (m + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) * e := by rw [← pow_succ, show 2 * ((m + 1) / 2) + 1 = m + 1 by linarith]
        rw [hpow_eq]; exact (mul_le_mul hsq hle he0 (by positivity)).trans (le_hiMul_real _ _)
      · simp only [hodd, ↓reduceIte]
        have h0 := nat_mod_two_eq_zero_of_ne_one hodd
        have hpow_eq : e ^ (m + 1) = e ^ (2 * ((m + 1) / 2)) := by rw [show 2 * ((m + 1) / 2) = m + 1 by linarith]
        rw [hpow_eq]; exact hsq

private theorem abel_summation_by_parts (b x : ℕ → ℝ) (K : ℕ) :
    let B : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), b i
    (∑ i ∈ Finset.range (K + 1), b i * x i) =
      B K * x K + ∑ i ∈ Finset.range K, B i * (x i - x (i + 1)) := by
  dsimp only
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range (i + 1), b j) * (x i - x (i + 1)))]
    have hstep : b (K + 1) = (∑ j ∈ Finset.range (K + 2), b j) - (∑ j ∈ Finset.range (K + 1), b j) := by
      rw [Finset.sum_range_succ]; ring
    rw [hstep]
    ring

private theorem telescope_tail_add_diff (x : ℕ → ℝ) (K : ℕ) :
    x K + ∑ i ∈ Finset.range K, (x i - x (i + 1)) = x 0 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ]; linarith

private theorem exp_neg_mul_one_eq_pow (D m : ℕ) :
    Real.exp (-Real.pi * (m : ℝ) * 1 / (D : ℝ)) = (Real.exp (-Real.pi * 1 / (D : ℝ))) ^ m := by
  rw [← Real.exp_natCast_mul]; congr 1; ring

private theorem two_mul_add_one_le_sq_of_ge3 {n : ℕ} (h3 : 3 ≤ n) : 2 * n + 1 ≤ n ^ 2 := by
  rw [sq]; nlinarith

/-- **`GRH3d.1` (Tier-A+ Abel Partial-Sum Positivity Theorem — Strictly Stronger than Tier A):**
    If at `t = 1` every partial sum `B_N = ∑_{n=1}^{N} χ(n) w(n) exp(-π n^2 / D)` satisfies
    `c ≤ B_N` for some `c > 0`, then by Abel summation by parts,
    `2 * c * exp(-π (t - 1) / D) ≤ realParityTheta D χZ ε t` (strictly positive!) for ALL `t ≥ 1`,
    unconditionally discharging `NoSiegelZeroPositivityContract` even when naive Tier-A `dom > 1`! -/
theorem tierA_abel_partialSum_positivity {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    {c : ℝ} (hc : 0 < c) :
    let ε : CharParity := if χ.Even then .even0 else .odd1
    let w : ℕ → ℝ := fun n => match ε with | .even0 => 1 | .odd1 => (n : ℝ)
    let b : ℕ → ℝ := fun i => (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
      Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * 1 / (D : ℝ))
    (∀ k : ℕ, c ≤ ∑ i ∈ Finset.range (k + 1), b i) →
    (∀ t : ℝ, 1 ≤ t → 2 * c * Real.exp (-Real.pi * (t - 1) / (D : ℝ)) ≤ realParityTheta D χZ ε t) ∧
    NoSiegelZeroPositivityContract (completedCharAbsorber D χZ ε) := by
  dsimp only
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  obtain ⟨_, _, habs, _, _, _⟩ := isRealCharLift_props hD2 hlift
  set ε : CharParity := if χ.Even then .even0 else .odd1
  set w : ℕ → ℝ := fun n => match ε with | .even0 => 1 | .odd1 => (n : ℝ)
  set b : ℕ → ℝ := fun i => (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
    Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * 1 / (D : ℝ))
  have hw_le_self : ∀ n : ℕ, 1 ≤ n → w n ≤ (n : ℝ) := fun n hn => by
    by_cases he : χ.Even <;> simp only [w, ε, he, ↓reduceIte]
    · exact_mod_cast hn
    · exact le_rfl
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n => by
    by_cases he : χ.Even <;> simp only [w, ε, he, ↓reduceIte]
    · norm_num
    · exact Nat.cast_nonneg n
  intro hB_ge
  have hlow_all : ∀ t : ℝ, 1 ≤ t →
      2 * c * Real.exp (-Real.pi * (t - 1) / (D : ℝ)) ≤ realParityTheta D χZ ε t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hτ_nn : 0 ≤ t - 1 := by linarith
    have hmatch : realParityTheta D χZ ε t = 2 * ∑' i : ℕ, (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
        Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) := by
      by_cases he : χ.Even <;> simp only [realParityTheta, w, ε, he, ↓reduceIte, mul_one]
    rw [hmatch]
    set x : ℕ → ℝ := fun i => Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * (t - 1) / (D : ℝ))
    have hbx : ∀ i : ℕ, (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
        Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) = b i * x i := fun i => by
      dsimp only [b, x]
      rw [mul_assoc ((χZ (i + 1 : ℕ) : ℝ) * w (i + 1)), ← Real.exp_add]
      congr 2; ring
    have hsum : Summable (fun i : ℕ => b i * x i) := by
      refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht_pos) hD_pos) 1) fun i => ?_
      rw [← hbx i, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hw_nn _), pow_one,
        show -Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * t / (D : ℝ)) * ((i + 1 : ℕ) : ℝ) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (habs _) (hw_le_self _ (Nat.succ_pos i)) (hw_nn _) zero_le_one).trans (by rw [one_mul]))
        (Real.exp_pos _).le
    have hx_anti : ∀ i : ℕ, x (i + 1) ≤ x i := fun i => by
      dsimp only [x]
      refine Real.exp_le_exp.mpr ?_
      have hsq_le : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ ((i + 2 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((i + 1 : ℕ) : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by exact_mod_cast (by linarith : i + 1 ≤ i + 2)
        nlinarith [Nat.cast_nonneg (α := ℝ) (i + 1)]
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le Real.pi_pos.le) hτ_nn) hD_pos.le
      linarith [show -Real.pi * ((i + 1 + 1 : ℕ) : ℝ) ^ 2 * (t - 1) / (D : ℝ) =
          -(Real.pi * ((i + 2 : ℕ) : ℝ) ^ 2 * (t - 1) / (D : ℝ)) by push_cast; ring,
        show -Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * (t - 1) / (D : ℝ) =
          -(Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * (t - 1) / (D : ℝ)) by ring]
    have hpart_ge : ∀ K : ℕ, c * x 0 ≤ ∑ i ∈ Finset.range (K + 1), b i * x i := fun K => by
      rw [abel_summation_by_parts b x K]
      have h1 : c * x K ≤ (∑ i ∈ Finset.range (K + 1), b i) * x K :=
        mul_le_mul_of_nonneg_right (hB_ge K) (Real.exp_pos _).le
      have h2 : ∑ i ∈ Finset.range K, c * (x i - x (i + 1)) ≤
          ∑ i ∈ Finset.range K, (∑ j ∈ Finset.range (i + 1), b j) * (x i - x (i + 1)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hB_ge i) (by linarith [hx_anti i])
      rw [← Finset.mul_sum] at h2
      have htel := telescope_tail_add_diff x K
      nlinarith
    have htend : Tendsto (fun K : ℕ => ∑ i ∈ Finset.range (K + 1), b i * x i) atTop (𝓝 (∑' i : ℕ, b i * x i)) :=
      (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hts_ge : c * x 0 ≤ ∑' i : ℕ, b i * x i :=
      ge_of_tendsto htend (Eventually.of_forall hpart_ge)
    have hx0 : x 0 = Real.exp (-Real.pi * (t - 1) / (D : ℝ)) := by
      dsimp only [x]; simp
    simp_rw [hbx]
    rw [hx0] at hts_ge
    linarith
  have hpos_all : ∀ t : ℝ, 1 ≤ t → 0 < realParityTheta D χZ ε t := fun t ht =>
    lt_of_lt_of_le (mul_pos (mul_pos two_pos hc) (Real.exp_pos _)) (hlow_all t ht)
  refine ⟨hlow_all, fun A hA0 hA14 => ?_⟩
  have ⟨hintR, hre_eq⟩ := (realParityTheta_bridge_and_oddThetaAntideriv_ftc hD2 hlift).2.1 hA0 hA14
  rw [hre_eq]
  set f : ℝ → ℝ := fun t => realParityTheta D χZ ε t * t ^ (match ε with | .even0 => -(3 / 4 : ℝ) | .odd1 => -(1 / 4 : ℝ)) *
    Real.cosh (Real.sqrt (1 / 4 - A) * ((1 / 2 : ℝ) * Real.log t))
  have hf_pos : ∀ t : ℝ, 1 ≤ t → 0 < f t := fun t ht =>
    mul_pos (mul_pos (hpos_all t ht) (Real.rpow_pos_of_pos (by linarith) _)) (Real.cosh_pos _)
  have hcont_f : ContinuousOn f (Set.Icc (1 : ℝ) 2) := by
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun t ht => Set.mem_Ioi.mpr (by linarith [ht.1])
    exact (((realParityTheta_continuousOn_and_exp_bound hD1 habs ε).1.mono hsub).mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1] : (0 : ℝ) < t).ne')).mul
      (Real.continuous_cosh.comp_continuousOn (continuousOn_const.mul (continuousOn_const.mul
        (Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne'))))
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hcont_f
  have hc_pos : 0 < f t_min := hf_pos t_min ht_min_mem.1
  have hle_Ioc : f t_min ≤ ∫ t in Set.Ioc (1 : ℝ) 2, f t := by
    have hconst : (∫ _ in Set.Ioc (1 : ℝ) 2, f t_min) = f t_min := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hintR.mono_set (fun t ht => Set.mem_Ioi.mpr ht.1)) measurableSet_Ioc fun t ht => ht_min ⟨ht.1.le, ht.2⟩
  have hle_Ioi : (∫ t in Set.Ioc (1 : ℝ) 2, f t) ≤ ∫ t in Set.Ioi (1 : ℝ), f t :=
    setIntegral_mono_set hintR
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (hf_pos t (Set.mem_Ioi.mp ht).le).le)
      (Eventually.of_forall fun t ht => Set.mem_Ioi.mpr ht.1)
  change 0 < ∫ t in Set.Ioi (1 : ℝ), f t
  linarith

/-- One-shot `10^5` fixed-point Tier-A+ Abel certifier discharging `CertifiedNoSiegelZero D χ χZ`
    from a single `t₀ = 1` linear `checkPartialList` certificate (zero boxes!). -/
theorem cert_of_tierA_abel {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hlift : IsRealCharLift D χ χZ)
    (isEven : Bool) (hpar : χ.Even ↔ isEven = true)
    (M k e0l e0h lo hi el_sq eh_sq : ℕ) (bLoLast minBLo : ℤ) (e0N qN : ℕ)
    (hk3 : k ≤ 3) (hM2 : 2 ≤ M) (hM_lt : (M + 1) ^ 2 < 1024)
    (helo_eq : loPowAux 4 e0l (2 ^ k) = el_sq) (hehi_eq : hiPowAux 4 e0h (2 ^ k) = eh_sq) (hel_pos : 0 < el_sq)
    (hw_le : (31416 / 10000 : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 / ((D : ℝ) * (2 : ℝ) ^ k) ≤ 1)
    (h_tlo : let w := (31415 / 10000 : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 / ((D : ℝ) * (2 : ℝ) ^ k)
      (e0l : ℝ) / 100000 ≤ 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120)
    (h_thi : let w := (31416 / 10000 : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 / ((D : ℝ) * (2 : ℝ) ^ k)
      1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120 + w ^ 6 * (7 / 4320) ≤ (e0h : ℝ) / 100000)
    (h_lo_inv : lo * eh_sq ≤ 10000000000) (h_hi_inv : 10000000000 ≤ hi * el_sq)
    (vals bLos : List ℤ) (hblen : bLos.length = M) (hvals : ∀ i : ℕ, i < M → χZ (i + 1 : ℕ) = vals.getD i 0)
    (habel : checkPartialList (fun i =>
      let v := vals.getD i 0
      let wN := if isEven then 1 else i + 1
      if v = 1 then ((wN * loPowAux 10 lo ((i + 1) ^ 2) : ℕ) : ℤ)
      else if v = -1 then -((wN * hiPowAux 10 hi ((i + 1) ^ 2) : ℕ) : ℤ)
      else 0) minBLo bLoLast 0 0 bLos = true)
    (he0 : hiPowAux 10 hi ((M + 1) ^ 2) = e0N)
    (hq : hiPowAux 10 hi (2 * (M + 1) + 1) = qN)
    (hq_lt : (qN : ℝ) < 100000)
    (hmin_pos : (0 : ℝ) < (minBLo : ℝ) / 100000)
    (hend_pos : (0 : ℝ) < (bLoLast : ℝ) / 100000 - ((e0N : ℝ) / 100000) *
      (if isEven then 1 / (1 - (qN : ℝ) / 100000)
       else ((M + 1 : ℕ) : ℝ) / (1 - (qN : ℝ) / 100000) + ((qN : ℝ) / 100000) / (1 - (qN : ℝ) / 100000) ^ 2)) :
    CertifiedNoSiegelZero D χ χZ := by
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hbr := exp_neg_bracket_of_taylor D k 1 1 e0l e0h lo hi el_sq eh_sq hD1 le_rfl hk3
    helo_eq hehi_eq hel_pos hw_le h_tlo h_thi h_lo_inv h_hi_inv
  have hlo1 : (lo : ℝ) / 100000 ≤ Real.exp (-Real.pi * 1 / (D : ℝ)) := by simpa using hbr.1
  have hhi1 : Real.exp (-Real.pi * 1 / (D : ℝ)) ≤ (hi : ℝ) / 100000 := by simpa using hbr.2
  have he0_nn : 0 ≤ Real.exp (-Real.pi * 1 / (D : ℝ)) := (Real.exp_pos _).le
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  set ε : CharParity := if χ.Even then .even0 else .odd1
  set w : ℕ → ℝ := fun n => match ε with | .even0 => 1 | .odd1 => (n : ℝ)
  set b : ℕ → ℝ := fun i => (χZ (i + 1 : ℕ) : ℝ) * w (i + 1) *
    Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * 1 / (D : ℝ))
  let fInt : ℕ → ℤ := fun i =>
    let v := vals.getD i 0
    let wN := if isEven then 1 else i + 1
    if v = 1 then ((wN * loPowAux 10 lo ((i + 1) ^ 2) : ℕ) : ℤ)
    else if v = -1 then -((wN * hiPowAux 10 hi ((i + 1) ^ 2) : ℕ) : ℤ)
    else 0
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n => by
    by_cases he : χ.Even <;> simp only [w, ε, he, ↓reduceIte]
    · norm_num
    · exact Nat.cast_nonneg n
  have hw_eq : ∀ i : ℕ, w (i + 1) = ((if isEven then 1 else i + 1 : ℕ) : ℝ) := fun i => by
    cases isEven
    · have hne : ¬ χ.Even := fun h => Bool.false_ne_true (hpar.mp h)
      simp [w, ε, hne]
    · have he : χ.Even := hpar.mpr rfl
      simp [w, ε, he]
  have hf_le_b : ∀ i : ℕ, i < M → (fInt i : ℝ) / 100000 ≤ b i := fun i hiM => by
    dsimp only [fInt, b]
    have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
      rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
    have hexp : Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * 1 / (D : ℝ)) =
        (Real.exp (-Real.pi * 1 / (D : ℝ))) ^ ((i + 1) ^ 2) := by
      rw [show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_one_eq_pow]
    rw [hvals i hiM, hw_eq i, hexp]
    by_cases hv1 : vals.getD i 0 = 1
    · rw [hv1]; simp only [↓reduceIte, Int.cast_one, one_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      rw [show (((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * (loPowAux 10 lo ((i + 1) ^ 2) : ℝ)) / 100000 =
          ((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * ((loPowAux 10 lo ((i + 1) ^ 2) : ℝ) / 100000) by ring]
      exact mul_le_mul_of_nonneg_left (loPowAux_le_real 10 lo _ hlt10 hlo1) (Nat.cast_nonneg _)
    · by_cases hvm1 : vals.getD i 0 = -1
      · rw [hvm1]; simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, Int.cast_neg, Int.cast_one,
          Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [show -(((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * (hiPowAux 10 hi ((i + 1) ^ 2) : ℝ)) / 100000 =
            -(((if isEven = true then 1 else i + 1 : ℕ) : ℝ) * ((hiPowAux 10 hi ((i + 1) ^ 2) : ℝ) / 100000)) by ring,
          neg_one_mul, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (hiPowAux_ge_real 10 hi _ hlt10 he0_nn hhi1) (Nat.cast_nonneg _))
      · have hv0 : vals.getD i 0 = 0 := by
          rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
          · rw [hvals i hiM] at h; exact h
          · rw [hvals i hiM] at h; exact False.elim (hv1 h)
          · rw [hvals i hiM] at h; exact False.elim (hvm1 h)
        rw [hv0]; simp
  obtain ⟨hlast_eq, hmin_le⟩ := checkPartialList_spec fInt minBLo bLoLast bLos 0 0 habel (by simp)
  rw [zero_add, hblen] at hlast_eq
  set tailUp : ℝ := ((e0N : ℝ) / 100000) *
    (if isEven then 1 / (1 - (qN : ℝ) / 100000)
     else ((M + 1 : ℕ) : ℝ) / (1 - (qN : ℝ) / 100000) + ((qN : ℝ) / 100000) / (1 - (qN : ℝ) / 100000) ^ 2)
  set c : ℝ := min ((minBLo : ℝ) / 100000) ((bLoLast : ℝ) / 100000 - tailUp)
  have hc_pos : 0 < c := lt_min hmin_pos hend_pos
  have hwt := weighted_gaussian_tail_bound hD1 (M + 1) 0 1 (by linarith) zero_lt_one
  have he0_le : Real.exp (-Real.pi * (((M + 1 : ℕ) : ℝ) ^ 2 - 0) * 1 / (D : ℝ)) ≤ (e0N : ℝ) / 100000 := by
    rw [sub_zero, show ((M + 1 : ℕ) : ℝ) ^ 2 = (((M + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_one_eq_pow, ← he0]
    exact hiPowAux_ge_real 10 hi _ (by rw [h1024]; exact hM_lt) he0_nn hhi1
  have hq_le : Real.exp (-Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * 1 / (D : ℝ)) ≤ (qN : ℝ) / 100000 := by
    rw [exp_neg_mul_one_eq_pow, ← hq]
    exact hiPowAux_ge_real 10 hi _ (by rw [h1024]; exact lt_of_le_of_lt (two_mul_add_one_le_sq_of_ge3 (by linarith)) hM_lt) he0_nn hhi1
  set qR : ℝ := Real.exp (-Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * 1 / (D : ℝ))
  have hqR_pos : 0 < qR := Real.exp_pos _
  have hden_pos : 0 < 1 - (qN : ℝ) / 100000 := by linarith
  have hden_le : 1 - (qN : ℝ) / 100000 ≤ 1 - qR := by linarith
  have h1qR_pos : 0 < 1 - qR := lt_of_lt_of_le hden_pos hden_le
  have htail_bound : ∀ k : ℕ, M ≤ k →
      (∑ i ∈ Finset.Ico M (k + 1), |b i|) ≤ tailUp := fun k _ => by
    have hsum_abs : Summable (fun j : ℕ => w (M + 1 + j) *
        Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 0) * 1 / (D : ℝ))) := by
      have h1 : ∀ j : ℕ, w (M + 1 + j) ≤ ((M + 1 + j : ℕ) : ℝ) := fun j => by
        by_cases he : χ.Even <;> simp only [w, ε, he, ↓reduceIte]
        · exact_mod_cast (by linarith : 1 ≤ M + 1 + j)
        · exact le_rfl
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hw_nn _) (Real.exp_pos _).le)
        (fun j => ?_) ((summable_nat_pow_exp_neg_sq (div_pos Real.pi_pos hD_pos) 1).comp_injective (add_left_injective M))
      dsimp only [Function.comp_apply]
      rw [sub_zero, pow_one, mul_one, show -Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 / (D : ℝ) =
          -(Real.pi / (D : ℝ)) * ((j + M + 1 : ℕ) : ℝ) ^ 2 by push_cast; ring]
      exact mul_le_mul_of_nonneg_right ((h1 j).trans (by push_cast; linarith)) (Real.exp_pos _).le
    have hfin_le : (∑ i ∈ Finset.Ico M (k + 1), |b i|) ≤
        ∑' j : ℕ, w (M + 1 + j) * Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 0) * 1 / (D : ℝ)) := by
      have hbij : (∑ i ∈ Finset.Ico M (k + 1), |b i|) = ∑ j ∈ Finset.range (k + 1 - M), |b (M + j)| := by
        refine (Finset.sum_bij (fun j _ => M + j) (fun j hj => Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
            have := Finset.mem_range.mp hj; have := Nat.add_sub_of_le (by linarith : M ≤ k + 1); linarith⟩)
          (fun _ _ _ _ h => by linarith) (fun i hi => ⟨i - M, Finset.mem_range.mpr (by
            have h1 := (Finset.mem_Ico.mp hi).1; have h2 := (Finset.mem_Ico.mp hi).2
            have := Nat.add_sub_of_le h1; have := Nat.add_sub_of_le (by linarith : M ≤ k + 1); linarith),
            Nat.add_sub_of_le (Finset.mem_Ico.mp hi).1⟩) (fun _ _ => rfl)).symm
      rw [hbij]
      refine (Finset.sum_le_sum fun j _ => ?_).trans (hsum_abs.sum_le_tsum (Finset.range (k + 1 - M))
        fun j _ => mul_nonneg (hw_nn _) (Real.exp_pos _).le)
      dsimp only [b]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hw_nn _),
        sub_zero, show M + j + 1 = M + 1 + j by ring]
      have habs := (isRealCharLift_props hD2 hlift).2.2.1 ((M + 1 + j : ℕ) : ℤ)
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right habs (hw_nn _)).trans (by rw [one_mul]))
        (Real.exp_pos _).le
    refine hfin_le.trans ?_
    cases hEv : isEven
    · have hne : ¬ χ.Even := fun h => Bool.false_ne_true (hEv ▸ hpar.mp h)
      have hts_le : (∑' j : ℕ, w (M + 1 + j) * Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 0) * 1 / (D : ℝ))) ≤
          Real.exp (-Real.pi * (((M + 1 : ℕ) : ℝ) ^ 2 - 0) * 1 / (D : ℝ)) *
            (((M + 1 : ℕ) : ℝ) / (1 - qR) + qR / (1 - qR) ^ 2) := by
        simpa only [w, ε, hne, ↓reduceIte] using hwt.2
      refine hts_le.trans ?_
      dsimp only [tailUp]; rw [hEv]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact mul_le_mul he0_le (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le)
        (div_le_div₀ (by positivity) hq_le (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2)))
        (by positivity) (by positivity)
    · have he : χ.Even := hpar.mpr hEv
      have hts_le : (∑' j : ℕ, w (M + 1 + j) * Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 0) * 1 / (D : ℝ))) ≤
          Real.exp (-Real.pi * (((M + 1 : ℕ) : ℝ) ^ 2 - 0) * 1 / (D : ℝ)) / (1 - qR) := by
        simpa only [w, ε, he, ↓reduceIte, one_mul] using hwt.1
      refine hts_le.trans ?_
      dsimp only [tailUp]; rw [hEv]; simp only [↓reduceIte, mul_one_div]
      exact div_le_div₀ (by positivity) he0_le hden_pos hden_le
  have hB_ge : ∀ k : ℕ, c ≤ ∑ i ∈ Finset.range (k + 1), b i := fun k => by
    by_cases hk : k < M
    · have hle_k : (minBLo : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (fInt i : ℝ) := by
        simpa using hmin_le k (by rw [hblen]; exact hk)
      have hsum_le : (∑ i ∈ Finset.range (k + 1), (fInt i : ℝ)) / 100000 ≤ ∑ i ∈ Finset.range (k + 1), b i := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum fun i hi => hf_le_b i (by linarith [Finset.mem_range.mp hi])
      have hmin_div : (minBLo : ℝ) / 100000 ≤ (∑ i ∈ Finset.range (k + 1), (fInt i : ℝ)) / 100000 :=
        div_le_div_of_nonneg_right hle_k (by norm_num)
      exact (min_le_left _ _).trans (hmin_div.trans hsum_le)
    · have hMk : M ≤ k := le_of_not_gt hk
      have hsplit : (∑ i ∈ Finset.range (k + 1), b i) =
          (∑ i ∈ Finset.range M, b i) + ∑ i ∈ Finset.Ico M (k + 1), b i := by
        rw [← Finset.sum_range_add_sum_Ico b (by linarith : M ≤ k + 1)]
      have hhead : (bLoLast : ℝ) / 100000 ≤ ∑ i ∈ Finset.range M, b i := by
        rw [hlast_eq, Finset.sum_div]
        exact Finset.sum_le_sum fun i hi => hf_le_b i (Finset.mem_range.mp hi)
      have htail_neg : -tailUp ≤ ∑ i ∈ Finset.Ico M (k + 1), b i := by
        have h1 : -(∑ i ∈ Finset.Ico M (k + 1), |b i|) ≤ ∑ i ∈ Finset.Ico M (k + 1), b i := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun i _ => neg_abs_le (b i)
        linarith [htail_bound k hMk]
      rw [hsplit]
      exact (min_le_right _ _).trans (by linarith)
  have hth := tierA_abel_partialSum_positivity hD2 hlift hc_pos hB_ge
  have h1pos : 0 < realParityTheta D χZ ε 1 :=
    lt_of_lt_of_le (by simp [hc_pos]) (hth.1 1 le_rfl)
  have hd := unconditional_noSiegelZero_of_realTheta_cert hD2 hprim hinv hlift h1pos.ne' hth.2
  exact ⟨hprim, hinv, hd.1, hlift, hd.2.1, hd.2.2.1, hd.2.2.2⟩

/-- Formal `RH-GUARD-10b` Fixed-Point Certifier proving `realParityTheta D χZ .even0 1 < 0`
    for an even inert champion (e.g. `d = +53`, smallest positive discriminant with `Θ_χ(1) < 0`!). -/
theorem even_theta_neg_at_one_of_fp_cert {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (M k e0l e0h lo hi el_sq eh_sq : ℕ) (hiSum : ℤ) (e0N qN : ℕ)
    (hk3 : k ≤ 3) (hM2 : 2 ≤ M) (hM_lt : (M + 1) ^ 2 < 1024)
    (helo_eq : loPowAux 4 e0l (2 ^ k) = el_sq) (hehi_eq : hiPowAux 4 e0h (2 ^ k) = eh_sq) (hel_pos : 0 < el_sq)
    (hw_le : (31416 / 10000 : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 / ((D : ℝ) * (2 : ℝ) ^ k) ≤ 1)
    (h_tlo : let w := (31415 / 10000 : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 / ((D : ℝ) * (2 : ℝ) ^ k)
      (e0l : ℝ) / 100000 ≤ 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120)
    (h_thi : let w := (31416 / 10000 : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 / ((D : ℝ) * (2 : ℝ) ^ k)
      1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120 + w ^ 6 * (7 / 4320) ≤ (e0h : ℝ) / 100000)
    (h_lo_inv : lo * eh_sq ≤ 10000000000) (h_hi_inv : 10000000000 ≤ hi * el_sq)
    (vals : List ℤ) (hvals : ∀ i : ℕ, i < M → χZ (i + 1 : ℕ) = vals.getD i 0)
    (hsum_eq : sumIntLoop (fun i =>
      let v := vals.getD i 0
      if v = 1 then ((hiPowAux 10 hi ((i + 1) ^ 2) : ℕ) : ℤ)
      else if v = -1 then -((loPowAux 10 lo ((i + 1) ^ 2) : ℕ) : ℤ)
      else 0) M = hiSum)
    (he0 : hiPowAux 10 hi ((M + 1) ^ 2) = e0N)
    (hq : hiPowAux 10 hi (2 * (M + 1) + 1) = qN)
    (hq_lt : (qN : ℝ) < 100000)
    (hneg : (hiSum : ℝ) / 100000 + ((e0N : ℝ) / 100000) / (1 - (qN : ℝ) / 100000) < 0) :
    realParityTheta D χZ .even0 1 < 0 := by
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hbr := exp_neg_bracket_of_taylor D k 1 1 e0l e0h lo hi el_sq eh_sq hD1 le_rfl hk3
    helo_eq hehi_eq hel_pos hw_le h_tlo h_thi h_lo_inv h_hi_inv
  have hlo1 : (lo : ℝ) / 100000 ≤ Real.exp (-Real.pi * 1 / (D : ℝ)) := by simpa using hbr.1
  have hhi1 : Real.exp (-Real.pi * 1 / (D : ℝ)) ≤ (hi : ℝ) / 100000 := by simpa using hbr.2
  have he0_nn : 0 ≤ Real.exp (-Real.pi * 1 / (D : ℝ)) := (Real.exp_pos _).le
  have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
  have habs := (isRealCharLift_props hD2 hlift).2.2.1
  set b : ℕ → ℝ := fun i => (χZ (i + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * 1 / (D : ℝ))
  have hsum_b : Summable b := by
    refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos Real.pi_pos hD_pos) 0) fun i => ?_
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, one_mul, mul_one,
      show -Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 / (D : ℝ) = -(Real.pi / (D : ℝ)) * ((i + 1 : ℕ) : ℝ) ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_right (habs _) (Real.exp_pos _).le).trans (by rw [one_mul])
  unfold realParityTheta
  change 2 * ∑' i : ℕ, b i < 0
  rw [← hsum_b.sum_add_tsum_nat_add M]
  have hhead_le : (∑ i ∈ Finset.range M, b i) ≤ (hiSum : ℝ) / 100000 := by
    rw [← hsum_eq, sumIntLoop_eq_real, Finset.sum_div]
    refine Finset.sum_le_sum fun i hiM => ?_
    have hiM' := Finset.mem_range.mp hiM
    have hlt10 : (i + 1) ^ 2 < 2 ^ 10 := by
      rw [h1024]; exact lt_of_le_of_lt (Nat.pow_le_pow_left (by linarith) 2) hM_lt
    have hexp : Real.exp (-Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 * 1 / (D : ℝ)) =
        (Real.exp (-Real.pi * 1 / (D : ℝ))) ^ ((i + 1) ^ 2) := by
      rw [show ((i + 1 : ℕ) : ℝ) ^ 2 = (((i + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_one_eq_pow]
    dsimp only [b]; rw [hvals i hiM', hexp]
    by_cases hv1 : vals.getD i 0 = 1
    · rw [hv1]; simp only [↓reduceIte, Int.cast_one, one_mul, Int.cast_natCast]
      exact hiPowAux_ge_real 10 hi _ hlt10 he0_nn hhi1
    · by_cases hvm1 : vals.getD i 0 = -1
      · rw [hvm1]; simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, Int.cast_neg, Int.cast_one,
          Int.cast_natCast, neg_div]
        rw [neg_one_mul]
        exact neg_le_neg (loPowAux_le_real 10 lo _ hlt10 hlo1)
      · have hv0 : vals.getD i 0 = 0 := by
          rcases hlift.2 ((i + 1 : ℕ) : ℤ) with h | h | h
          · rw [hvals i hiM'] at h; exact h
          · rw [hvals i hiM'] at h; exact False.elim (hv1 h)
          · rw [hvals i hiM'] at h; exact False.elim (hvm1 h)
        rw [hv0]; simp
  have hwt := (weighted_gaussian_tail_bound hD1 (M + 1) 0 1 (by linarith) zero_lt_one).1
  have he0_le : Real.exp (-Real.pi * (((M + 1 : ℕ) : ℝ) ^ 2 - 0) * 1 / (D : ℝ)) ≤ (e0N : ℝ) / 100000 := by
    rw [sub_zero, show ((M + 1 : ℕ) : ℝ) ^ 2 = (((M + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl, exp_neg_mul_one_eq_pow, ← he0]
    exact hiPowAux_ge_real 10 hi _ (by rw [h1024]; exact hM_lt) he0_nn hhi1
  have hq_le : Real.exp (-Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * 1 / (D : ℝ)) ≤ (qN : ℝ) / 100000 := by
    rw [exp_neg_mul_one_eq_pow, ← hq]
    exact hiPowAux_ge_real 10 hi _ (by rw [h1024]; exact lt_of_le_of_lt (two_mul_add_one_le_sq_of_ge3 (by linarith)) hM_lt) he0_nn hhi1
  have hsum_maj : Summable (fun j : ℕ => Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 0) * 1 / (D : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun j => ?_)
      ((summable_nat_pow_exp_neg_sq (div_pos Real.pi_pos hD_pos) 0).comp_injective (add_left_injective M))
    dsimp only [Function.comp_apply]
    rw [sub_zero, pow_zero, one_mul, mul_one, show -Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 / (D : ℝ) =
        -(Real.pi / (D : ℝ)) * ((j + M + 1 : ℕ) : ℝ) ^ 2 by push_cast; ring]
  have htail_le : (∑' j : ℕ, b (j + M)) ≤ ((e0N : ℝ) / 100000) / (1 - (qN : ℝ) / 100000) := by
    have h1 : (∑' j : ℕ, b (j + M)) ≤ ∑' j : ℕ, Real.exp (-Real.pi * (((M + 1 + j : ℕ) : ℝ) ^ 2 - 0) * 1 / (D : ℝ)) := by
      refine Summable.tsum_le_tsum (fun j => ?_) (hsum_b.comp_injective (add_left_injective M)) hsum_maj
      dsimp only [b]; rw [sub_zero, show j + M + 1 = M + 1 + j by ring]
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_right (habs _) (Real.exp_pos _).le).trans (by rw [one_mul]))
    refine h1.trans (hwt.trans ?_)
    exact div_le_div₀ (by positivity) he0_le (by linarith) (by linarith)
  linarith

-- ============================================================================
-- SECTION 2 (`GRH3d.2`): 8 NEW TIER-A PRIME FUNDAMENTAL DISCRIMINANTS
--                        (`d = +13, +17, -23, +37, +41, -71, +73, +97`)
-- ============================================================================

/-- Primality witnesses for all 13 new prime fundamental discriminants in `GRH3d`. -/
theorem fact_prime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
theorem fact_prime17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
theorem fact_prime23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
theorem fact_prime31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩
theorem fact_prime37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩
theorem fact_prime41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩
theorem fact_prime47 : Fact (Nat.Prime 47) := ⟨by norm_num⟩
theorem fact_prime53 : Fact (Nat.Prime 53) := ⟨by norm_num⟩
theorem fact_prime61 : Fact (Nat.Prime 61) := ⟨by norm_num⟩
theorem fact_prime71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩
theorem fact_prime73 : Fact (Nat.Prime 73) := ⟨by norm_num⟩
theorem fact_prime89 : Fact (Nat.Prime 89) := ⟨by norm_num⟩
theorem fact_prime97 : Fact (Nat.Prime 97) := ⟨by norm_num⟩

/-- **`GRH3d.2` (8 Additional Tier-A Unconditional Certificates: `d = +13, +17, -23, +37, +41, -71, +73, +97`):** -/
theorem certified_extra_tierA_eight_fundamental_discriminants :
    letI := fact_prime13; letI := fact_prime17; letI := fact_prime23; letI := fact_prime37
    letI := fact_prime41; letI := fact_prime71; letI := fact_prime73; letI := fact_prime97
    CertifiedNoSiegelZero 13 (oddPrimeQuadCharC 13) (fun n => quadraticChar (ZMod 13) (n : ZMod 13)) ∧
    CertifiedNoSiegelZero 17 (oddPrimeQuadCharC 17) (fun n => quadraticChar (ZMod 17) (n : ZMod 17)) ∧
    CertifiedNoSiegelZero 23 (oddPrimeQuadCharC 23) (fun n => quadraticChar (ZMod 23) (n : ZMod 23)) ∧
    CertifiedNoSiegelZero 37 (oddPrimeQuadCharC 37) (fun n => quadraticChar (ZMod 37) (n : ZMod 37)) ∧
    CertifiedNoSiegelZero 41 (oddPrimeQuadCharC 41) (fun n => quadraticChar (ZMod 41) (n : ZMod 41)) ∧
    CertifiedNoSiegelZero 71 (oddPrimeQuadCharC 71) (fun n => quadraticChar (ZMod 71) (n : ZMod 71)) ∧
    CertifiedNoSiegelZero 73 (oddPrimeQuadCharC 73) (fun n => quadraticChar (ZMod 73) (n : ZMod 73)) ∧
    CertifiedNoSiegelZero 97 (oddPrimeQuadCharC 97) (fun n => quadraticChar (ZMod 97) (n : ZMod 97)) := by
  have := fact_prime13; have := fact_prime17; have := fact_prime23; have := fact_prime37
  have := fact_prime41; have := fact_prime71; have := fact_prime73; have := fact_prime97
  have h13 := oddPrimeQuadCharC_primitive_and_lift 13 (by norm_num)
  have h17 := oddPrimeQuadCharC_primitive_and_lift 17 (by norm_num)
  have h23 := oddPrimeQuadCharC_primitive_and_lift 23 (by norm_num)
  have h37 := oddPrimeQuadCharC_primitive_and_lift 37 (by norm_num)
  have h41 := oddPrimeQuadCharC_primitive_and_lift 41 (by norm_num)
  have h71 := oddPrimeQuadCharC_primitive_and_lift 71 (by norm_num)
  have h73 := oddPrimeQuadCharC_primitive_and_lift 73 (by norm_num)
  have h97 := oddPrimeQuadCharC_primitive_and_lift 97 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- d = +13 (even, dom_up = 0.48764)
    have c2 : quadraticChar (ZMod 13) (2 : ZMod 13) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 13) (3 : ZMod 13) = 1 := qchar_sq (a := 3) (x := 4) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 13) (4 : ZMod 13) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h13.1 h13.2.1 h13.2.2.2.2 true
      ⟨fun _ => rfl, fun _ => h13.2.2.1 (by norm_num)⟩
      3 0 127335 127337 78531 78534 127335 127337 48437 304 7010
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [-1, 1, 1] (fun j hj => by
        rcases j with _ | _ | _ | j; exact c2; exact c3; exact c4; linarith) rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = +17 (even, dom_up = 0.24169)
    have c2 : quadraticChar (ZMod 17) (2 : ZMod 17) = 1 := qchar_sq (a := 2) (x := 6) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 17) (3 : ZMod 17) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 17) (4 : ZMod 17) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h17.1 h17.2.1 h17.2.2.2.2 true
      ⟨fun _ => rfl, fun _ => h17.2.2.1 (by norm_num)⟩
      3 0 120297 120298 83126 83128 120297 120298 22804 1186 13101
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [1, -1, 1] (fun j hj => by
        rcases j with _ | _ | _ | j; exact c2; exact c3; exact c4; linarith) rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = -23 (odd, dom_up = 0.20033)
    have c2 : quadraticChar (ZMod 23) (2 : ZMod 23) = 1 := qchar_sq (a := 2) (x := 5) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 23) (3 : ZMod 23) = 1 := qchar_sq (a := 3) (x := 7) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 23) (4 : ZMod 23) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 23) (5 : ZMod 23) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 23) (6 : ZMod 23) = 1 := qchar_sq (a := 6) (x := 11) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h23.1 h23.2.1 h23.2.2.2.2 false
      ⟨fun he => False.elim ((oddPrimeQuadCharC 23).not_even_and_odd ⟨he, h23.2.2.2.1 (by norm_num)⟩), by simp⟩
      5 0 114635 114636 87232 87234 114635 114636 18860 143 12894
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [1, 1, 1, -1, 1] (fun j hj => by
        rcases j with _ | _ | _ | _ | _ | j; exact c2; exact c3; exact c4; exact c5; exact c6; linarith)
      rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = +37 (even, dom_up = 0.96306)
    have c2 : quadraticChar (ZMod 37) (2 : ZMod 37) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 37) (3 : ZMod 37) = 1 := qchar_sq (a := 3) (x := 15) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 37) (4 : ZMod 37) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 37) (5 : ZMod 37) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 37) (6 : ZMod 37) = -1 := by
      rw [show (6 : ZMod 37) = ((2 * 3 : ℕ) : ZMod 37) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c3]; norm_num
    have c7 : quadraticChar (ZMod 37) (7 : ZMod 37) = 1 := qchar_sq (a := 7) (x := 9) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h37.1 h37.2.1 h37.2.2.2.2 true
      ⟨fun _ => rfl, fun _ => h37.2.2.1 (by norm_num)⟩
      6 0 108861 108862 91859 91861 108861 108862 95681 477 23622
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [-1, 1, 1, -1, -1, 1] (fun j hj => by
        rcases j with _ | _ | _ | _ | _ | _ | j; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; linarith)
      rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = +41 (even, dom_up = 0.64662)
    have c2 : quadraticChar (ZMod 41) (2 : ZMod 41) = 1 := qchar_sq (a := 2) (x := 17) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 41) (3 : ZMod 41) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 41) (4 : ZMod 41) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 41) (5 : ZMod 41) = 1 := qchar_sq (a := 5) (x := 13) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 41) (6 : ZMod 41) = -1 := by
      rw [show (6 : ZMod 41) = ((2 * 3 : ℕ) : ZMod 41) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c3]; norm_num
    have c7 : quadraticChar (ZMod 41) (7 : ZMod 41) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h41.1 h41.2.1 h41.2.2.2.2 true
      ⟨fun _ => rfl, fun _ => h41.2.2.1 (by norm_num)⟩
      6 0 107963 107964 92623 92625 107963 107964 63559 803 27191
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [1, -1, 1, 1, -1, -1] (fun j hj => by
        rcases j with _ | _ | _ | _ | _ | _ | j; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; linarith)
      rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = -71 (odd, dom_up = 0.90402)
    have c2 : quadraticChar (ZMod 71) (2 : ZMod 71) = 1 := qchar_sq (a := 2) (x := 12) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 71) (3 : ZMod 71) = 1 := qchar_sq (a := 3) (x := 28) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 71) (4 : ZMod 71) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 71) (5 : ZMod 71) = 1 := qchar_sq (a := 5) (x := 17) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 71) (6 : ZMod 71) = 1 := qchar_sq (a := 6) (x := 19) (by norm_num) (by norm_num)
    have c7 : quadraticChar (ZMod 71) (7 : ZMod 71) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c8 : quadraticChar (ZMod 71) (8 : ZMod 71) = 1 := qchar_sq (a := 8) (x := 24) (by norm_num) (by norm_num)
    have c9 : quadraticChar (ZMod 71) (9 : ZMod 71) = 1 := qchar_sq (a := 9) (x := 3) (by norm_num) (by norm_num)
    have c10 : quadraticChar (ZMod 71) (10 : ZMod 71) = 1 := qchar_sq (a := 10) (x := 9) (by norm_num) (by norm_num)
    have c11 : quadraticChar (ZMod 71) (11 : ZMod 71) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c12 : quadraticChar (ZMod 71) (12 : ZMod 71) = 1 := qchar_sq (a := 12) (x := 15) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h71.1 h71.2.1 h71.2.2.2.2 false
      ⟨fun he => False.elim ((oddPrimeQuadCharC 71).not_even_and_odd ⟨he, h71.2.2.2.1 (by norm_num)⟩), by simp⟩
      11 0 104523 104525 95670 95673 104523 104525 89246 60 30298
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1] (fun j hj => by
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; exact c8; exact c9; exact c10; exact c11; exact c12; linarith)
      rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = +73 (even, dom_up = 0.50630)
    have c2 : quadraticChar (ZMod 73) (2 : ZMod 73) = 1 := qchar_sq (a := 2) (x := 32) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 73) (3 : ZMod 73) = 1 := qchar_sq (a := 3) (x := 21) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 73) (4 : ZMod 73) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 73) (5 : ZMod 73) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 73) (6 : ZMod 73) = 1 := qchar_sq (a := 6) (x := 15) (by norm_num) (by norm_num)
    have c7 : quadraticChar (ZMod 73) (7 : ZMod 73) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c8 : quadraticChar (ZMod 73) (8 : ZMod 73) = 1 := qchar_sq (a := 8) (x := 9) (by norm_num) (by norm_num)
    have c9 : quadraticChar (ZMod 73) (9 : ZMod 73) = 1 := qchar_sq (a := 9) (x := 3) (by norm_num) (by norm_num)
    have c10 : quadraticChar (ZMod 73) (10 : ZMod 73) = -1 := by
      rw [show (10 : ZMod 73) = ((2 * 5 : ℕ) : ZMod 73) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c5]; norm_num
    refine cert_of_tierA (by norm_num) h73.1 h73.2.1 h73.2.2.2.2 true
      ⟨fun _ => rfl, fun _ => h73.2.2.1 (by norm_num)⟩
      9 0 104397 104398 95787 95789 104397 104398 49716 574 37182
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [1, 1, 1, -1, 1, -1, 1, 1, -1] (fun j hj => by
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; exact c8; exact c9; exact c10; linarith)
      rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = +97 (even, dom_up = 0.72935)
    have c2 : quadraticChar (ZMod 97) (2 : ZMod 97) = 1 := qchar_sq (a := 2) (x := 14) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 97) (3 : ZMod 97) = 1 := qchar_sq (a := 3) (x := 10) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 97) (4 : ZMod 97) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 97) (5 : ZMod 97) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 97) (6 : ZMod 97) = 1 := qchar_sq (a := 6) (x := 43) (by norm_num) (by norm_num)
    have c7 : quadraticChar (ZMod 97) (7 : ZMod 97) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c8 : quadraticChar (ZMod 97) (8 : ZMod 97) = 1 := qchar_sq (a := 8) (x := 28) (by norm_num) (by norm_num)
    have c9 : quadraticChar (ZMod 97) (9 : ZMod 97) = 1 := qchar_sq (a := 9) (x := 3) (by norm_num) (by norm_num)
    have c10 : quadraticChar (ZMod 97) (10 : ZMod 97) = -1 := by
      rw [show (10 : ZMod 97) = ((2 * 5 : ℕ) : ZMod 97) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c5]; norm_num
    have c11 : quadraticChar (ZMod 97) (11 : ZMod 97) = 1 := qchar_sq (a := 11) (x := 37) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h97.1 h97.2.1 h97.2.2.2.2 true
      ⟨fun _ => rfl, fun _ => h97.2.2.1 (by norm_num)⟩
      10 0 103291 103292 96812 96814 103291 103292 71174 977 44514
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [1, 1, 1, -1, 1, -1, 1, 1, -1, 1] (fun j hj => by
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; exact c8; exact c9; exact c10; exact c11; linarith)
      rfl rfl rfl (by norm_num) (by norm_num)

-- ============================================================================
-- SECTION 3 (`GRH3d.3`): 4 TIER-A+ ABEL-CERTIFIED DISCRIMINANTS (`-31, -47, +61, +89`)
--                        & FORMAL `RH-GUARD-10b` EVEN EDGE CASE (`d = +53`)
-- ============================================================================

/-- **`GRH3d.3` (4 Tier-A+ Abel-Certified Fundamental Discriminants + Formal `RH-GUARD-10b` Witness on `d = +53`):**
    Certifies `d = -31` (naive `dom = 1.507`), `d = -47` (`dom = 1.022`), `d = +61` (`dom = 1.153`),
    and `d = +89` (`dom = 1.239`) unconditionally via Abel partial-sum dominance (`0` boxes!),
    AND proves `realParityTheta 53 χ_{53} .even0 1 < 0` (`d = +53`, smallest positive/even inert champion!). -/
theorem certified_tierA_abel_four_and_even_guard10b_53 :
    letI := fact_prime31; letI := fact_prime47; letI := fact_prime61; letI := fact_prime89; letI := fact_prime53
    CertifiedNoSiegelZero 31 (oddPrimeQuadCharC 31) (fun n => quadraticChar (ZMod 31) (n : ZMod 31)) ∧
    CertifiedNoSiegelZero 47 (oddPrimeQuadCharC 47) (fun n => quadraticChar (ZMod 47) (n : ZMod 47)) ∧
    CertifiedNoSiegelZero 61 (oddPrimeQuadCharC 61) (fun n => quadraticChar (ZMod 61) (n : ZMod 61)) ∧
    CertifiedNoSiegelZero 89 (oddPrimeQuadCharC 89) (fun n => quadraticChar (ZMod 89) (n : ZMod 89)) ∧
    realParityTheta 53 (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) .even0 1 < 0 := by
  have := fact_prime31; have := fact_prime47; have := fact_prime61; have := fact_prime89; have := fact_prime53
  have h31 := oddPrimeQuadCharC_primitive_and_lift 31 (by norm_num)
  have h47 := oddPrimeQuadCharC_primitive_and_lift 47 (by norm_num)
  have h61 := oddPrimeQuadCharC_primitive_and_lift 61 (by norm_num)
  have h89 := oddPrimeQuadCharC_primitive_and_lift 89 (by norm_num)
  have h53 := oddPrimeQuadCharC_primitive_and_lift 53 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- d = -31 (Tier-A+ Abel, defeats naive dom = 1.507, c_lo = +0.90361)
    have c1 : quadraticChar (ZMod 31) (1 : ZMod 31) = 1 := by simp
    have c2 : quadraticChar (ZMod 31) (2 : ZMod 31) = 1 := qchar_sq (a := 2) (x := 8) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 31) (3 : ZMod 31) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 31) (4 : ZMod 31) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 31) (5 : ZMod 31) = 1 := qchar_sq (a := 5) (x := 6) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 31) (6 : ZMod 31) = -1 := by
      rw [show (6 : ZMod 31) = ((2 * 3 : ℕ) : ZMod 31) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c3]; norm_num
    have c7 : quadraticChar (ZMod 31) (7 : ZMod 31) = 1 := qchar_sq (a := 7) (x := 10) (by norm_num) (by norm_num)
    refine cert_of_tierA_abel (by norm_num) h31.1 h31.2.1 h31.2.2.2.2 false
      ⟨fun he => False.elim ((oddPrimeQuadCharC 31).not_even_and_odd ⟨he, h31.2.2.2.1 (by norm_num)⟩), by simp⟩
      7 0 110665 110666 90361 90363 110665 110666 211089 90361 153 17861
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      [1, 1, -1, 1, 1, -1, 1] [90361, 223697, 103178, 182194, 221854, 206224, 211089] rfl (fun i hi => by
        rcases i with _ | _ | _ | _ | _ | _ | _ | i; exact c1; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; linarith)
      rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  · -- d = -47 (Tier-A+ Abel, defeats naive dom = 1.022, c_lo = +0.93533)
    have c1 : quadraticChar (ZMod 47) (1 : ZMod 47) = 1 := by simp
    have c2 : quadraticChar (ZMod 47) (2 : ZMod 47) = 1 := qchar_sq (a := 2) (x := 7) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 47) (3 : ZMod 47) = 1 := qchar_sq (a := 3) (x := 12) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 47) (4 : ZMod 47) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 47) (5 : ZMod 47) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 47) (6 : ZMod 47) = 1 := qchar_sq (a := 6) (x := 10) (by norm_num) (by norm_num)
    have c7 : quadraticChar (ZMod 47) (7 : ZMod 47) = 1 := qchar_sq (a := 7) (x := 17) (by norm_num) (by norm_num)
    have c8 : quadraticChar (ZMod 47) (8 : ZMod 47) = 1 := qchar_sq (a := 8) (x := 14) (by norm_num) (by norm_num)
    have c9 : quadraticChar (ZMod 47) (9 : ZMod 47) = 1 := qchar_sq (a := 9) (x := 3) (by norm_num) (by norm_num)
    refine cert_of_tierA_abel (by norm_num) h47.1 h47.2.1 h47.2.2.2.2 false
      ⟨fun he => False.elim ((oddPrimeQuadCharC 47).not_even_and_odd ⟨he, h47.2.2.2.1 (by norm_num)⟩), by simp⟩
      9 0 106912 106913 93533 93535 106912 106913 549707 93533 126 24576
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      [1, 1, 1, 1, -1, 1, 1, 1, 1] [93533, 246601, 410959, 548195, 454145, 508199, 534631, 545711, 549707] rfl (fun i hi => by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i; exact c1; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; exact c8; exact c9; linarith)
      rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  · -- d = +61 (Tier-A+ Abel, defeats naive dom = 1.153, c_lo = +0.13589)
    have c1 : quadraticChar (ZMod 61) (1 : ZMod 61) = 1 := by simp
    have c2 : quadraticChar (ZMod 61) (2 : ZMod 61) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 61) (3 : ZMod 61) = 1 := qchar_sq (a := 3) (x := 8) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 61) (4 : ZMod 61) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 61) (5 : ZMod 61) = 1 := qchar_sq (a := 5) (x := 26) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 61) (6 : ZMod 61) = -1 := by
      rw [show (6 : ZMod 61) = ((2 * 3 : ℕ) : ZMod 61) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c3]; norm_num
    have c7 : quadraticChar (ZMod 61) (7 : ZMod 61) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c8 : quadraticChar (ZMod 61) (8 : ZMod 61) = -1 := by
      rw [show (8 : ZMod 61) = ((2 * 4 : ℕ) : ZMod 61) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c4]; norm_num
    refine cert_of_tierA_abel (by norm_num) h61.1 h61.2.1 h61.2.2.2.2 true
      ⟨fun _ => rfl, fun _ => h61.2.2.1 (by norm_num)⟩
      8 0 105284 105286 94979 94982 105284 105286 120512 13589 1547 37604
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      [1, -1, 1, 1, 1, -1, -1, -1] [94979, 13589, 76486, 120340, 147922, 132248, 124221, 120512] rfl (fun i hi => by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i; exact c1; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; exact c8; linarith)
      rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  · -- d = +89 (Tier-A+ Abel, defeats naive dom = 1.239, c_lo = +0.96531)
    have c1 : quadraticChar (ZMod 89) (1 : ZMod 89) = 1 := by simp
    have c2 : quadraticChar (ZMod 89) (2 : ZMod 89) = 1 := qchar_sq (a := 2) (x := 25) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 89) (3 : ZMod 89) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 89) (4 : ZMod 89) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 89) (5 : ZMod 89) = 1 := qchar_sq (a := 5) (x := 19) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 89) (6 : ZMod 89) = -1 := by
      rw [show (6 : ZMod 89) = ((2 * 3 : ℕ) : ZMod 89) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c3]; norm_num
    have c7 : quadraticChar (ZMod 89) (7 : ZMod 89) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c8 : quadraticChar (ZMod 89) (8 : ZMod 89) = 1 := qchar_sq (a := 8) (x := 39) (by norm_num) (by norm_num)
    have c9 : quadraticChar (ZMod 89) (9 : ZMod 89) = 1 := qchar_sq (a := 9) (x := 3) (by norm_num) (by norm_num)
    have c10 : quadraticChar (ZMod 89) (10 : ZMod 89) = 1 := qchar_sq (a := 10) (x := 30) (by norm_num) (by norm_num)
    refine cert_of_tierA_abel (by norm_num) h89.1 h89.2.1 h89.2.2.2.2 true
      ⟨fun _ => rfl, fun _ => h89.2.2.1 (by norm_num)⟩
      10 0 103592 103593 96531 96533 103592 103593 182011 96531 1401 44425
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      [1, 1, -1, 1, 1, -1, -1, 1, 1, 1] [96531, 183359, 110562, 167400, 208764, 180679, 162924, 173360, 179084, 182011] rfl (fun i hi => by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i; exact c1; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; exact c8; exact c9; exact c10; linarith)
      rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  · -- d = +53: Formal RH-GUARD-10b witness (smallest even/positive fundamental discriminant with Θ_χ(1) < 0!)
    have c1 : quadraticChar (ZMod 53) (1 : ZMod 53) = 1 := by simp
    have c2 : quadraticChar (ZMod 53) (2 : ZMod 53) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c3 : quadraticChar (ZMod 53) (3 : ZMod 53) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c4 : quadraticChar (ZMod 53) (4 : ZMod 53) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have c5 : quadraticChar (ZMod 53) (5 : ZMod 53) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have c6 : quadraticChar (ZMod 53) (6 : ZMod 53) = 1 := qchar_sq (a := 6) (x := 18) (by norm_num) (by norm_num)
    have c7 : quadraticChar (ZMod 53) (7 : ZMod 53) = 1 := qchar_sq (a := 7) (x := 22) (by norm_num) (by norm_num)
    have c8 : quadraticChar (ZMod 53) (8 : ZMod 53) = -1 := by
      rw [show (8 : ZMod 53) = ((2 * 4 : ℕ) : ZMod 53) by norm_num, qchar_mul]; simp only [Nat.cast_ofNat]; rw [c2, c4]; norm_num
    refine even_theta_neg_at_one_of_fp_cert (by norm_num) h53.2.2.2.2
      8 0 106106 106107 94244 94246 106106 106107 (-12170) 824 32440
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [1, -1, -1, 1, -1, 1, 1, -1] (fun i hi => by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i; exact c1; exact c2; exact c3; exact c4; exact c5; exact c6; exact c7; exact c8; linarith)
      rfl rfl rfl (by norm_num) (by norm_num)

-- ============================================================================
-- SECTION 4 (`GRH3d.4`): MASTER 22-DISCRIMINANT UNCONDITIONAL CAPSTONE
-- ============================================================================

/-- **`GRH3d.4` (22 Unconditionally Certified Siegel-Zero-Free Fundamental Discriminants + `RH-GUARD-10b`):**
    Combines all 10 prior discriminants (`-3, -4, -7, -8, -11, +5, +8, -19, -43, -67`) with
    8 new Tier-A (`+13, +17, -23, +37, +41, -71, +73, +97`) and 4 new Tier-A+ Abel (`-31, -47, +61, +89`)
    discriminants (22 total: 10 even + 12 odd), together with formal negative-at-1 witnesses for
    both odd (`-19, -43, -67`) and even (`+53`, `RH-GUARD-10b`) inert champions! -/
theorem certified_unconditional_noSiegelZero_twentyTwo_fundamental_discriminants :
    letI := fact_prime3; letI := fact_prime5; letI := fact_prime7; letI := fact_prime11
    letI := fact_prime13; letI := fact_prime17; letI := fact_prime19; letI := fact_prime23
    letI := fact_prime31; letI := fact_prime37; letI := fact_prime41; letI := fact_prime43
    letI := fact_prime47; letI := fact_prime53; letI := fact_prime61; letI := fact_prime67
    letI := fact_prime71; letI := fact_prime73; letI := fact_prime89; letI := fact_prime97
    -- Prior 10 (7 Tier-A + 3 Tier-B Heegner inert champions):
    ((CertifiedNoSiegelZero 3 (oddPrimeQuadCharC 3) (fun n => quadraticChar (ZMod 3) (n : ZMod 3)) ∧
      CertifiedNoSiegelZero 4 char4C (fun n => ZMod.χ₄ (n : ZMod 4)) ∧
      CertifiedNoSiegelZero 7 (oddPrimeQuadCharC 7) (fun n => quadraticChar (ZMod 7) (n : ZMod 7)) ∧
      CertifiedNoSiegelZero 8 char8OddC (fun n => ZMod.χ₈' (n : ZMod 8)) ∧
      CertifiedNoSiegelZero 11 (oddPrimeQuadCharC 11) (fun n => quadraticChar (ZMod 11) (n : ZMod 11)) ∧
      CertifiedNoSiegelZero 5 (oddPrimeQuadCharC 5) (fun n => quadraticChar (ZMod 5) (n : ZMod 5)) ∧
      CertifiedNoSiegelZero 8 char8EvenC (fun n => ZMod.χ₈ (n : ZMod 8))) ∧
     (realParityTheta 19 (fun n => quadraticChar (ZMod 19) (n : ZMod 19)) .odd1 1 < 0 ∧
      realParityTheta 43 (fun n => quadraticChar (ZMod 43) (n : ZMod 43)) .odd1 1 < 0 ∧
      realParityTheta 67 (fun n => quadraticChar (ZMod 67) (n : ZMod 67)) .odd1 1 < 0) ∧
     (CertifiedNoSiegelZero 19 (oddPrimeQuadCharC 19) (fun n => quadraticChar (ZMod 19) (n : ZMod 19)) ∧
      CertifiedNoSiegelZero 43 (oddPrimeQuadCharC 43) (fun n => quadraticChar (ZMod 43) (n : ZMod 43)) ∧
      CertifiedNoSiegelZero 67 (oddPrimeQuadCharC 67) (fun n => quadraticChar (ZMod 67) (n : ZMod 67)))) ∧
    -- 8 New Tier-A (`+13, +17, -23, +37, +41, -71, +73, +97`):
    (CertifiedNoSiegelZero 13 (oddPrimeQuadCharC 13) (fun n => quadraticChar (ZMod 13) (n : ZMod 13)) ∧
     CertifiedNoSiegelZero 17 (oddPrimeQuadCharC 17) (fun n => quadraticChar (ZMod 17) (n : ZMod 17)) ∧
     CertifiedNoSiegelZero 23 (oddPrimeQuadCharC 23) (fun n => quadraticChar (ZMod 23) (n : ZMod 23)) ∧
     CertifiedNoSiegelZero 37 (oddPrimeQuadCharC 37) (fun n => quadraticChar (ZMod 37) (n : ZMod 37)) ∧
     CertifiedNoSiegelZero 41 (oddPrimeQuadCharC 41) (fun n => quadraticChar (ZMod 41) (n : ZMod 41)) ∧
     CertifiedNoSiegelZero 71 (oddPrimeQuadCharC 71) (fun n => quadraticChar (ZMod 71) (n : ZMod 71)) ∧
     CertifiedNoSiegelZero 73 (oddPrimeQuadCharC 73) (fun n => quadraticChar (ZMod 73) (n : ZMod 73)) ∧
     CertifiedNoSiegelZero 97 (oddPrimeQuadCharC 97) (fun n => quadraticChar (ZMod 97) (n : ZMod 97))) ∧
    -- 4 New Tier-A+ Abel (`-31, -47, +61, +89`) + Formal `RH-GUARD-10b` even negative-at-1 witness (`+53`):
    (CertifiedNoSiegelZero 31 (oddPrimeQuadCharC 31) (fun n => quadraticChar (ZMod 31) (n : ZMod 31)) ∧
     CertifiedNoSiegelZero 47 (oddPrimeQuadCharC 47) (fun n => quadraticChar (ZMod 47) (n : ZMod 47)) ∧
     CertifiedNoSiegelZero 61 (oddPrimeQuadCharC 61) (fun n => quadraticChar (ZMod 61) (n : ZMod 61)) ∧
     CertifiedNoSiegelZero 89 (oddPrimeQuadCharC 89) (fun n => quadraticChar (ZMod 89) (n : ZMod 89)) ∧
     realParityTheta 53 (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) .even0 1 < 0) :=
  ⟨certified_unconditional_noSiegelZero_ten_fundamental_discriminants,
   certified_extra_tierA_eight_fundamental_discriminants,
   certified_tierA_abel_four_and_even_guard10b_53⟩

end

#print axioms tierA_abel_partialSum_positivity
#print axioms cert_of_tierA_abel
#print axioms even_theta_neg_at_one_of_fp_cert
#print axioms certified_extra_tierA_eight_fundamental_discriminants
#print axioms certified_tierA_abel_four_and_even_guard10b_53
#print axioms certified_unconditional_noSiegelZero_twentyTwo_fundamental_discriminants

end ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants
