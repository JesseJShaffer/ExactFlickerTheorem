module

public import RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
public import RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
public import RiemannHypothesis.Research.DirichletMultiCharTuranTheorems

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerAndPolyaCurvatureTuranBridge

open Complex Real MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems

@[expose] public section

/-!
# `GRH55c` Part 2 — All-Order SmoothFlicker Power Dilation (`χ_{-4} = Φ_{12}^3/16`),
  Pólya Curvature–Turán Covariance Bound & `RH-GUARD-38`
-/

private lemma isKPowerFree_of_lt_prime_pow {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n)
    (hlt : ∀ p : ℕ, Nat.Prime p → p ∣ n → n < p ^ k) : isKPowerFree k n := by
  refine ⟨hn1, fun p hp hdvd => ?_⟩
  have hpd : p ∣ n := dvd_trans (dvd_pow_self p (by lia : k ≠ 0)) hdvd
  exact absurd (Nat.le_of_dvd (by lia) hdvd) (not_le_of_gt (hlt p hp hpd))

/-- **Theorem 2 (`GRH55c.2`): All-Order `SmoothFlicker` `k`-Power Dilation & `χ_{-4} = Φ_{12}^3/16`:** -/
theorem smoothFlicker_allOrder_powerDilation_and_chi4_chi12_cubeLaw :
    (∀ (k N : ℕ) (_hk : 1 ≤ k) (w : ℕ → ℝ) (_hw_mul : ∀ a b : ℕ, w (a * b) = w a * w b)
      (g : ℝ → ℝ) (u : ℝ),
      ∑ m ∈ Finset.Icc 1 N, w m * g ((m : ℝ) * Real.exp u) =
        ∑ d ∈ Finset.Icc 1 N, w (d ^ k) *
          ∑ a ∈ (Finset.Icc 1 (N / d ^ k)).filter (fun a => isKPowerFree k a),
            w a * g ((a : ℝ) * Real.exp (u + (k : ℝ) * Real.log (d : ℝ)))) ∧
    (∀ (k N : ℕ) (_hk : 1 ≤ k) (w : ℕ → ℝ) (_hw1 : w 1 = 1) (_hw_mul : ∀ a b : ℕ, w (a * b) = w a * w b)
      (g : ℝ → ℝ) (u : ℝ),
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => isKPowerFree k a), w a * g ((a : ℝ) * Real.exp u) =
        ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * w (d ^ k) *
          ∑ m ∈ Finset.Icc 1 (N / d ^ k), w m * g ((m : ℝ) * Real.exp (u + (k : ℝ) * Real.log (d : ℝ)))) ∧
    (∀ k : ℕ, 1 ≤ k →
      ¬ isKPowerFree k (2 ^ k) ∧ ¬ isKPowerFree k (3 ^ k) ∧ ¬ isKPowerFree k (5 ^ k) ∧
      (∀ n : ℕ, 1 ≤ n → n < 2 ^ k → isKPowerFree k n) ∧
      (∀ n : ℕ, 1 ≤ n → n % 2 = 1 → n < 3 ^ k → isKPowerFree k n) ∧
      (∀ n : ℕ, 1 ≤ n → Nat.Coprime n 6 → n < 5 ^ k → isKPowerFree k n)) ∧
    (∀ ℓ Φ_4 Φ_12 : ℝ,
      Φ_12 = 4 * Real.exp ℓ → Φ_4 = 4 * Real.exp (3 * ℓ) → Φ_4 = Φ_12 ^ 3 / 16) ∧
    (∀ v : ℝ, 2 * Real.pi ≤ v → 0 < v ^ 4 - 6 * v ^ 3 + 7 * v ^ 2 - v) ∧
    (∀ q : ℝ,
      (1 - q - q ^ 2 + q ^ 5 + q ^ 7 - q ^ 12 - q ^ 15 + q ^ 22) ^ 3 =
        (1 - 3 * q + 5 * q ^ 3 - 7 * q ^ 6 + 9 * q ^ 10 - 11 * q ^ 15 + 13 * q ^ 21) +
        q ^ 26 * (-3 + 6 * q - 12 * q ^ 2 - 6 * q ^ 3 - 3 * q ^ 4 - 6 * q ^ 5 + 6 * q ^ 6 +
          6 * q ^ 8 + 9 * q ^ 9 + 8 * q ^ 10 - 3 * q ^ 11 + 6 * q ^ 12 - 3 * q ^ 13 - 6 * q ^ 15 -
          9 * q ^ 16 - 3 * q ^ 18 - 4 * q ^ 19 + 9 * q ^ 23 + 3 * q ^ 25 + 3 * q ^ 26 - 3 * q ^ 30 -
          3 * q ^ 33 + q ^ 40)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q => by ring⟩
  · intro k N hk w hw_mul g u
    let S : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 N).biUnion fun d =>
        ((Finset.Icc 1 (N / d ^ k)).filter (fun a => isKPowerFree k a)).image (fun a => (d, a))
    have hbij : ∑ m ∈ Finset.Icc 1 N, w m * g ((m : ℝ) * Real.exp u) =
        ∑ p ∈ S, w (p.2 * p.1 ^ k) * g (((p.2 * p.1 ^ k : ℕ) : ℝ) * Real.exp u) := by
      refine Finset.sum_nbij' (fun m => (kRootPart k m, kFreePart k m)) (fun p => p.2 * p.1 ^ k)
        ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
        have hfac := allK_powerAbsorber_unique_factorization hk hm1
        have hdk_pos : 0 < (kRootPart k m) ^ k := pow_pos hfac.2.2.1 k
        have hle_dk : kRootPart k m ≤ N := by
          have hpow1 : kRootPart k m ≤ (kRootPart k m) ^ k :=
            Nat.le_self_pow (by lia) (kRootPart k m)
          have hdk_le : (kRootPart k m) ^ k ≤ kFreePart k m * (kRootPart k m) ^ k :=
            Nat.le_mul_of_pos_left _ hfac.2.1.1
          linarith [hfac.1]
        have ha_le : kFreePart k m ≤ N / (kRootPart k m) ^ k :=
          (Nat.le_div_iff_mul_le hdk_pos).mpr (by rw [hfac.1]; exact hmN)
        refine Finset.mem_biUnion.mpr ⟨kRootPart k m, Finset.mem_Icc.mpr ⟨hfac.2.2.1, hle_dk⟩,
          Finset.mem_image.mpr ⟨kFreePart k m, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hfac.2.1.1, ha_le⟩, hfac.2.1⟩, rfl⟩⟩
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨d, hd, ha_img⟩
        rcases Finset.mem_image.mp ha_img with ⟨a, ha_fil, rfl⟩
        rcases Finset.mem_filter.mp ha_fil with ⟨ha_icc, ha_free⟩
        rcases Finset.mem_Icc.mp hd with ⟨hd1, hdN⟩
        rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, haN⟩
        have hdk_pos : 0 < d ^ k := pow_pos hd1 k
        have hle : a * d ^ k ≤ N := by
          calc a * d ^ k ≤ (N / d ^ k) * d ^ k := Nat.mul_le_mul_right _ haN
            _ ≤ N := Nat.div_mul_le_self N (d ^ k)
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hdk_pos, hle⟩
      · intro m hm
        exact (allK_powerAbsorber_unique_factorization hk (Finset.mem_Icc.mp hm).1).1
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨d, hd, ha_img⟩
        rcases Finset.mem_image.mp ha_img with ⟨a, ha_fil, rfl⟩
        rcases Finset.mem_filter.mp ha_fil with ⟨ha_icc, ha_free⟩
        have hm1 : 1 ≤ a * d ^ k :=
          Nat.mul_pos (Finset.mem_Icc.mp ha_icc).1 (pow_pos (Finset.mem_Icc.mp hd).1 k)
        have hu := (allK_powerAbsorber_unique_factorization hk hm1).2.2.2.1 a d ha_free rfl
        exact Prod.ext hu.2.symm hu.1.symm
      · intro m hm
        have hfac := allK_powerAbsorber_unique_factorization hk (Finset.mem_Icc.mp hm).1
        rw [hfac.1]
    rw [hbij]
    dsimp only [S]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
      rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.mp h).2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have harg : ((a * d ^ k : ℕ) : ℝ) * Real.exp u = (a : ℝ) * Real.exp (u + (k : ℝ) * Real.log (d : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_pow, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hd_pos]
        ring
      rw [hw_mul, mul_comm (w a) (w (d ^ k)), harg, mul_assoc]
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨a₂, _, h2'⟩
      exact hne (Prod.ext_iff.mp h2').1.symm
  · intro k N hk w _hw1 hw_mul g u
    have hpow_dvd_iff : ∀ d n : ℕ, 1 ≤ d → 1 ≤ n →
        (d ^ k ∣ n ↔ d ∣ kRootPart k n) := fun d n hd1 hn1 => by
      have hfac := allK_powerAbsorber_unique_factorization hk hn1
      have ha1 : 1 ≤ kFreePart k n := hfac.2.1.1
      have hr1 : 1 ≤ kRootPart k n := hfac.2.2.1
      have hne_d : d ≠ 0 := by lia
      have hne_n : n ≠ 0 := by lia
      have hne_dk : d ^ k ≠ 0 := pow_ne_zero k hne_d
      have hne_r : kRootPart k n ≠ 0 := by lia
      have ha_lt : ∀ p : ℕ, Nat.Prime p → (kFreePart k n).factorization p < k := fun p hp => by
        by_contra hge
        have hle : k ≤ (kFreePart k n).factorization p := not_lt.mp hge
        have hdvd_p : p ^ k ∣ kFreePart k n := by
          rw [← Nat.factorization_le_iff_dvd (pow_ne_zero k hp.ne_zero) (by lia)]
          intro q
          rw [hp.factorization_pow]
          by_cases hqp : q = p
          · subst hqp; simp [hle]
          · simp [Finsupp.single_eq_of_ne hqp]
        exact hfac.2.1.2 p hp hdvd_p
      constructor
      · intro hdvd
        rw [← Nat.factorization_le_iff_dvd hne_d hne_r]
        intro p
        by_cases hp : Nat.Prime p
        · have hle_n := (Nat.factorization_le_iff_dvd hne_dk hne_n).mpr hdvd p
          have hfn : n.factorization p = (kFreePart k n).factorization p + k * (kRootPart k n).factorization p := by
            nth_rw 1 [← hfac.1]
            rw [Nat.factorization_mul (by lia) (pow_ne_zero k hne_r), Nat.factorization_pow]
            simp
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hfn] at hle_n
          have hlt := ha_lt p hp
          nlinarith
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      · intro hdvd
        rw [← Nat.factorization_le_iff_dvd hne_dk hne_n]
        intro p
        have hle_r := (Nat.factorization_le_iff_dvd hne_d hne_r).mpr hdvd p
        have hfn : n.factorization p = (kFreePart k n).factorization p + k * (kRootPart k n).factorization p := by
          nth_rw 1 [← hfac.1]
          rw [Nat.factorization_mul (by lia) (pow_ne_zero k hne_r), Nat.factorization_pow]
          simp
        rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hfn]
        nlinarith
    have hfree_iff : ∀ n : ℕ, 1 ≤ n → (isKPowerFree k n ↔ kRootPart k n = 1) := fun n hn1 => by
      have hfac := allK_powerAbsorber_unique_factorization hk hn1
      constructor
      · intro hfree
        have h1 : n * 1 ^ k = n := by simp
        exact ((hfac.2.2.2.1 n 1 hfree h1).2).symm
      · intro hr1
        have heq : kFreePart k n = n := by
          have h := hfac.1
          rw [hr1, one_pow, mul_one] at h
          exact h
        rw [← heq]
        exact hfac.2.1
    let S_pair : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 N).biUnion fun d =>
        (Finset.Icc 1 (N / d ^ k)).image fun m => (d, m)
    let T_pair : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 N).biUnion fun n =>
        ((kRootPart k n).divisors).image fun d => (n, d)
    have hsum_rhs : ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * w (d ^ k) *
          ∑ m ∈ Finset.Icc 1 (N / d ^ k), w m * g ((m : ℝ) * Real.exp (u + (k : ℝ) * Real.log (d : ℝ))) =
        ∑ p ∈ S_pair, (ArithmeticFunction.moebius p.1 : ℝ) * w (p.2 * p.1 ^ k) *
          g (((p.2 * p.1 ^ k : ℕ) : ℝ) * Real.exp u) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
        rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.mp h).2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have harg : ((m * d ^ k : ℕ) : ℝ) * Real.exp u =
            (m : ℝ) * Real.exp (u + (k : ℝ) * Real.log (d : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_pow, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hd_pos]
          ring
        rw [hw_mul, harg]; ring
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h₁ h₂
        rcases Finset.mem_image.mp h₁ with ⟨m₁, _, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨m₂, _, h2'⟩
        exact hne (Prod.ext_iff.mp h2').1.symm
    have hpair_eq : ∑ p ∈ S_pair, (ArithmeticFunction.moebius p.1 : ℝ) * w (p.2 * p.1 ^ k) *
          g (((p.2 * p.1 ^ k : ℕ) : ℝ) * Real.exp u) =
        ∑ q ∈ T_pair, (ArithmeticFunction.moebius q.2 : ℝ) * w q.1 * g ((q.1 : ℝ) * Real.exp u) := by
      refine Finset.sum_nbij' (fun p => (p.2 * p.1 ^ k, p.1)) (fun q => (q.2, q.1 / q.2 ^ k))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨d, hd, hm_img⟩
        rcases Finset.mem_image.mp hm_img with ⟨m, hm, rfl⟩
        rcases Finset.mem_Icc.mp hd with ⟨hd1, hdN⟩
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
        have hdk_pos : 0 < d ^ k := pow_pos hd1 k
        have hn1 : 1 ≤ m * d ^ k := Nat.mul_pos hm1 hdk_pos
        have hnN : m * d ^ k ≤ N := (Nat.mul_le_mul_right _ hmN).trans (Nat.div_mul_le_self N (d ^ k))
        have hdd : d ∣ kRootPart k (m * d ^ k) :=
          (hpow_dvd_iff d (m * d ^ k) hd1 hn1).mp ⟨m, mul_comm m (d ^ k)⟩
        have hr_ne : kRootPart k (m * d ^ k) ≠ 0 := by
          have := (allK_powerAbsorber_unique_factorization hk hn1).2.2.1; lia
        refine Finset.mem_biUnion.mpr ⟨m * d ^ k, Finset.mem_Icc.mpr ⟨hn1, hnN⟩,
          Finset.mem_image.mpr ⟨d, Nat.mem_divisors.mpr ⟨hdd, hr_ne⟩, rfl⟩⟩
      · intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨n, hn, hd_img⟩
        rcases Finset.mem_image.mp hd_img with ⟨d, hd_div, rfl⟩
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
        have hdd : d ∣ kRootPart k n := (Nat.mem_divisors.mp hd_div).1
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdd (allK_powerAbsorber_unique_factorization hk hn1).2.2.1
        have hdk_dvd : d ^ k ∣ n := (hpow_dvd_iff d n hd1 hn1).mpr hdd
        have hdk_le_n : d ^ k ≤ n := Nat.le_of_dvd hn1 hdk_dvd
        have hdN : d ≤ N := (Nat.le_self_pow (by lia) d).trans (hdk_le_n.trans hnN)
        have hdk_pos : 0 < d ^ k := pow_pos hd1 k
        have hm1 : 1 ≤ n / d ^ k := Nat.div_pos hdk_le_n hdk_pos
        have hmN : n / d ^ k ≤ N / d ^ k := Nat.div_le_div_right hnN
        refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdN⟩,
          Finset.mem_image.mpr ⟨n / d ^ k, Finset.mem_Icc.mpr ⟨hm1, hmN⟩, rfl⟩⟩
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨d, hd, hm_img⟩
        rcases Finset.mem_image.mp hm_img with ⟨m, _, rfl⟩
        have hdk_pos : 0 < d ^ k := pow_pos (Finset.mem_Icc.mp hd).1 k
        exact Prod.ext rfl (Nat.mul_div_cancel m hdk_pos)
      · intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨n, hn, hd_img⟩
        rcases Finset.mem_image.mp hd_img with ⟨d, hd_div, rfl⟩
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hdd := (Nat.mem_divisors.mp hd_div).1
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdd (allK_powerAbsorber_unique_factorization hk hn1).2.2.1
        have hdk_dvd : d ^ k ∣ n := (hpow_dvd_iff d n hd1 hn1).mpr hdd
        exact Prod.ext (Nat.div_mul_cancel hdk_dvd) rfl
      · intro p _; rfl
    have hsum_T : ∑ q ∈ T_pair, (ArithmeticFunction.moebius q.2 : ℝ) * w q.1 * g ((q.1 : ℝ) * Real.exp u) =
        ∑ n ∈ Finset.Icc 1 N, (if kRootPart k n = 1 then (1 : ℝ) else 0) * w n * g ((n : ℝ) * Real.exp u) := by
      dsimp only [T_pair]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.mp h).2)]
        have hmob : (∑ d ∈ (kRootPart k n).divisors, (ArithmeticFunction.moebius d : ℝ)) =
            if kRootPart k n = 1 then 1 else 0 := by
          have hZ : (∑ d ∈ (kRootPart k n).divisors, (ArithmeticFunction.moebius d : ℤ)) =
              if kRootPart k n = 1 then 1 else 0 := by
            have h := congrArg (fun f : ArithmeticFunction ℤ => f (kRootPart k n))
              ArithmeticFunction.moebius_mul_coe_zeta
            rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
            exact h
          exact_mod_cast hZ
        calc ∑ d ∈ (kRootPart k n).divisors, (ArithmeticFunction.moebius d : ℝ) * w n * g ((n : ℝ) * Real.exp u)
            = (∑ d ∈ (kRootPart k n).divisors, (ArithmeticFunction.moebius d : ℝ)) * w n * g ((n : ℝ) * Real.exp u) := by
                simp only [Finset.sum_mul]
          _ = (if kRootPart k n = 1 then (1 : ℝ) else 0) * w n * g ((n : ℝ) * Real.exp u) := by rw [hmob]
      · intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q h₁ h₂
        rcases Finset.mem_image.mp h₁ with ⟨d₁, _, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨d₂, _, h2'⟩
        exact hne (Prod.ext_iff.mp h2').1.symm
    rw [hsum_rhs, hpair_eq, hsum_T, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hfree_iff n (Finset.mem_Icc.mp hn).1]
    split_ifs <;> simp
  · intro k hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨_, h2⟩; exact h2 2 Nat.prime_two dvd_rfl
    · rintro ⟨_, h3⟩; exact h3 3 Nat.prime_three dvd_rfl
    · rintro ⟨_, h5⟩; exact h5 5 (by norm_num) dvd_rfl
    · intro n hn1 hlt
      exact isKPowerFree_of_lt_prime_pow hk hn1 fun p hp _ =>
        hlt.trans_le (Nat.pow_le_pow_left hp.two_le k)
    · intro n hn1 hodd hlt
      refine isKPowerFree_of_lt_prime_pow hk hn1 fun p hp hpd => ?_
      have hp3 : 3 ≤ p := by
        rcases eq_or_lt_of_le hp.two_le with rfl | hgt
        · exfalso
          have h2d : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hpd
          lia
        · exact hgt
      exact hlt.trans_le (Nat.pow_le_pow_left hp3 k)
    · intro n hn1 hcop hlt
      refine isKPowerFree_of_lt_prime_pow hk hn1 fun p hp hpd => ?_
      have hp5 : 5 ≤ p := by
        have hnd2 : ¬ (p = 2) := fun h => by
          subst h; exact hp.not_dvd_one (Nat.dvd_gcd hpd (by norm_num : 2 ∣ 6) |> fun h => hcop ▸ h)
        have hnd3 : ¬ (p = 3) := fun h => by
          subst h; exact hp.not_dvd_one (Nat.dvd_gcd hpd (by norm_num : 3 ∣ 6) |> fun h => hcop ▸ h)
        have h2 := hp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; exact Nat.not_prime_mul (a := 2) (b := 2) (by norm_num) (by norm_num) hp
        lia
      exact hlt.trans_le (Nat.pow_le_pow_left hp5 k)
  · intro ℓ Φ_4 Φ_12 h12 h4
    rw [h12, h4, mul_pow, ← Real.exp_natCast_mul]
    norm_num
    ring_nf
  · intro v hv
    have hpi : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hv6 : 6 ≤ v := by linarith
    have hfac : v ^ 4 - 6 * v ^ 3 + 7 * v ^ 2 - v = v * ((v - 6) * v ^ 2 + (7 * v - 1)) := by ring
    rw [hfac]
    exact mul_pos (by linarith)
      (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg v)) (by linarith))

-- ============================================================================
-- SECTION 3: PÓLYA CURVATURE–TURÁN COVARIANCE BOUND & `RH-GUARD-38`
-- ============================================================================

/-- **Theorem 3 (`GRH55c.3`): Pólya Curvature–Turán Covariance–Variance Bound & `RH-GUARD-38`:**
    1. All-shift 1D integration-by-parts identity `∫_{Ioi 0} x^b V'(x) e^{-V x} = b ∫_{Ioi 0} x^{b-1} e^{-V x}`;
    2. Exact Chebyshev covariance-variance lower bound: for any probability weight `ρ ≥ 0` (`∫ ρ = 1`,
       mean `μ = Z_2 / Z_1`) with `E[V'] = b Z_0 / Z_1`, `E[x V'] = b + 1`, and monotonicity-curvature
       `h (x - μ)^2 ≤ (x - μ)(V' x - V' μ)`,
       `1 - (b / (b + 1)) (Z_0 Z_2 / Z_1^2) = Cov / (b + 1) ≥ (h / (b + 1)) Var(x)`;
    3. `RH-GUARD-38`: Two-IBP cosine-transform identity yielding eventual positivity when `A'(0) < 0`. -/
theorem polya_curvature_turan_covariance_variance_bound_and_rhGuard38 :
    (∀ {V V' : ℝ → ℝ} {b : ℝ}, 0 < b →
      (∀ x : ℝ, 0 < x → HasDerivAt V (V' x) x) →
      ContinuousOn V' (Set.Ioi 0) →
      IntegrableOn (fun x : ℝ => x ^ b * V' x * Real.exp (-V x)) (Set.Ioi 0) →
      IntegrableOn (fun x : ℝ => x ^ (b - 1) * Real.exp (-V x)) (Set.Ioi 0) →
      Tendsto (fun x : ℝ => x ^ b * Real.exp (-V x)) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun x : ℝ => x ^ b * Real.exp (-V x)) atTop (𝓝 0) →
      ∫ x in Set.Ioi (0 : ℝ), x ^ b * V' x * Real.exp (-V x) =
        b * ∫ x in Set.Ioi (0 : ℝ), x ^ (b - 1) * Real.exp (-V x)) ∧
    (∀ {ρ V' : ℝ → ℝ} {b h Z₀ Z₁ Z₂ : ℝ},
      0 < b → 0 < h → 0 < Z₁ →
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ρ x) →
      IntegrableOn ρ (Set.Ioi 0) →
      IntegrableOn (fun x => x * ρ x) (Set.Ioi 0) →
      IntegrableOn (fun x => x ^ 2 * ρ x) (Set.Ioi 0) →
      IntegrableOn (fun x => V' x * ρ x) (Set.Ioi 0) →
      IntegrableOn (fun x => x * V' x * ρ x) (Set.Ioi 0) →
      (∫ x in Set.Ioi (0 : ℝ), ρ x) = 1 →
      (∫ x in Set.Ioi (0 : ℝ), x * ρ x) = Z₂ / Z₁ →
      (∫ x in Set.Ioi (0 : ℝ), V' x * ρ x) = b * Z₀ / Z₁ →
      (∫ x in Set.Ioi (0 : ℝ), x * V' x * ρ x) = b + 1 →
      (∀ x ∈ Set.Ioi (0 : ℝ), h * (x - Z₂ / Z₁) ^ 2 ≤ (x - Z₂ / Z₁) * (V' x - V' (Z₂ / Z₁))) →
      let cov := ∫ x in Set.Ioi (0 : ℝ), (x - Z₂ / Z₁) * (V' x - V' (Z₂ / Z₁)) * ρ x
      let var := ∫ x in Set.Ioi (0 : ℝ), (x - Z₂ / Z₁) ^ 2 * ρ x
      1 - (b / (b + 1)) * (Z₀ * Z₂ / Z₁ ^ 2) = cov / (b + 1) ∧
      (h / (b + 1)) * var ≤ cov / (b + 1)) ∧
    (∀ {A A' A'' : ℝ → ℝ} {t : ℝ}, t ≠ 0 →
      (∀ u : ℝ, 0 ≤ u → HasDerivAt A (A' u) u ∧ HasDerivAt A' (A'' u) u) →
      Continuous A'' →
      IntegrableOn (fun u : ℝ => A u * Real.cos (t * u)) (Set.Ioi 0) →
      IntegrableOn (fun u : ℝ => A'' u * Real.cos (t * u)) (Set.Ioi 0) →
      Tendsto (fun u : ℝ => A u) atTop (𝓝 0) →
      Tendsto (fun u : ℝ => A' u) atTop (𝓝 0) →
      (∫ u in Set.Ioi (0 : ℝ), A u * Real.cos (t * u)) =
        (-A' 0 - ∫ u in Set.Ioi (0 : ℝ), A'' u * Real.cos (t * u)) / t ^ 2 ∧
      (|∫ u in Set.Ioi (0 : ℝ), A'' u * Real.cos (t * u)| < -A' 0 →
        0 < ∫ u in Set.Ioi (0 : ℝ), A u * Real.cos (t * u))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V V' b hb hV hV'_cont hint_lhs hint_rhs htend0 htend_top
    have hderiv_fn : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun u : ℝ => u ^ b * Real.exp (-V u))
          (b * (x ^ (b - 1) * Real.exp (-V x)) - x ^ b * V' x * Real.exp (-V x)) x := fun x hx => by
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx
      have h1 : HasDerivAt (fun u : ℝ => u ^ b) (b * x ^ (b - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (-V u)) (-V' x * Real.exp (-V x)) x :=
        ((hV x hx_pos).fun_neg.exp).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hftc : ∀ {a T : ℝ}, 0 < a → a ≤ T →
        (T ^ b * Real.exp (-V T) - a ^ b * Real.exp (-V a)) =
          b * (∫ x in a..T, x ^ (b - 1) * Real.exp (-V x)) -
            ∫ x in a..T, x ^ b * V' x * Real.exp (-V x) := fun {a T} ha hat => by
      have hint_d : IntervalIntegrable
          (fun x => b * (x ^ (b - 1) * Real.exp (-V x)) - x ^ b * V' x * Real.exp (-V x)) volume a T := by
        have hsub_ioi : Set.uIcc a T ⊆ Set.Ioi 0 := fun x hx => by
          rw [Set.uIcc_of_le hat] at hx; exact lt_of_lt_of_le ha hx.1
        have hsub_ioc : Set.Ioc a T ⊆ Set.Ioi 0 := fun x hx => lt_trans ha hx.1
        have i1 : IntervalIntegrable (fun x => b * (x ^ (b - 1) * Real.exp (-V x))) volume a T :=
          intervalIntegrable_iff_integrableOn_Ioc_of_le hat |>.mpr
            ((hint_rhs.mono_set hsub_ioc).const_mul b)
        have i2 : IntervalIntegrable (fun x => x ^ b * V' x * Real.exp (-V x)) volume a T :=
          intervalIntegrable_iff_integrableOn_Ioc_of_le hat |>.mpr
            (hint_lhs.mono_set hsub_ioc)
        exact i1.sub i2
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hderiv_fn x (by rw [Set.uIcc_of_le hat] at hx; exact lt_of_lt_of_le ha hx.1)) hint_d
      have hsub_ioc : Set.Ioc a T ⊆ Set.Ioi 0 := fun x hx => lt_trans ha hx.1
      have i1 : IntervalIntegrable (fun x => b * (x ^ (b - 1) * Real.exp (-V x))) volume a T :=
        intervalIntegrable_iff_integrableOn_Ioc_of_le hat |>.mpr ((hint_rhs.mono_set hsub_ioc).const_mul b)
      have i2 : IntervalIntegrable (fun x => x ^ b * V' x * Real.exp (-V x)) volume a T :=
        intervalIntegrable_iff_integrableOn_Ioc_of_le hat |>.mpr (hint_lhs.mono_set hsub_ioc)
      rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at hval
      exact hval.symm
    have hlim_a : ∀ T : ℝ, 0 < T →
        (T ^ b * Real.exp (-V T)) =
          b * (∫ x in Set.Ioc 0 T, x ^ (b - 1) * Real.exp (-V x)) -
            ∫ x in Set.Ioc 0 T, x ^ b * V' x * Real.exp (-V x) := fun T hT => by
      have hlim_int : ∀ (f : ℝ → ℝ), IntegrableOn f (Set.Ioc 0 T) →
          Filter.Tendsto (fun a => ∫ x in a..T, f x) (𝓝[>] 0) (𝓝 (∫ x in Set.Ioc 0 T, f x)) := by
        intro f hf
        have hF_meas : ∀ᶠ a in 𝓝[>] (0 : ℝ),
            AEStronglyMeasurable (fun x => (Set.Ioc a T).indicator f x) volume := by
          filter_upwards [Ioo_mem_nhdsGT hT] with a ha
          exact ((hf.mono_set fun x (hx : x ∈ Set.Ioc a T) =>
            ⟨lt_trans ha.1 hx.1, hx.2⟩).integrable_indicator measurableSet_Ioc).aestronglyMeasurable
        have hF_bound : ∀ᶠ a in 𝓝[>] (0 : ℝ),
            ∀ᵐ x ∂volume, ‖(Set.Ioc a T).indicator f x‖ ≤ ‖(Set.Ioc 0 T).indicator f x‖ := by
          filter_upwards [Ioo_mem_nhdsGT hT] with a ha
          refine Filter.Eventually.of_forall fun x => ?_
          by_cases hx : x ∈ Set.Ioc a T
          · have hx0 : x ∈ Set.Ioc 0 T := ⟨lt_trans ha.1 hx.1, hx.2⟩
            simp [hx, hx0]
          · simp [hx]
        have h_ae : ∀ᵐ x ∂volume, Filter.Tendsto (fun a => (Set.Ioc a T).indicator f x)
            (𝓝[>] 0) (𝓝 ((Set.Ioc 0 T).indicator f x)) := by
          refine Filter.Eventually.of_forall fun x => ?_
          by_cases hx : x ∈ Set.Ioc 0 T
          · have hev_x : ∀ᶠ a in 𝓝[>] (0 : ℝ), (Set.Ioc a T).indicator f x = f x := by
              filter_upwards [Ioo_mem_nhdsGT hx.1] with a ha
              simp [Set.mem_Ioc.mpr ⟨ha.2, hx.2⟩]
            simpa [hx] using tendsto_const_nhds.congr' (hev_x.mono fun _ h => h.symm)
          · have hev_x : ∀ᶠ a in 𝓝[>] (0 : ℝ), (Set.Ioc a T).indicator f x = 0 := by
              filter_upwards [Ioo_mem_nhdsGT hT] with a ha
              have hnx : x ∉ Set.Ioc a T := fun h => hx ⟨lt_trans ha.1 h.1, h.2⟩
              simp [hnx]
            simpa [hx] using tendsto_const_nhds.congr' (hev_x.mono fun _ h => h.symm)
        have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun x => ‖(Set.Ioc 0 T).indicator f x‖) hF_meas hF_bound
          (hf.integrable_indicator measurableSet_Ioc).norm h_ae
        have heq_int : ∀ᶠ a in 𝓝[>] (0 : ℝ),
            ∫ x, (Set.Ioc a T).indicator f x = ∫ x in a..T, f x := by
          filter_upwards [Ioo_mem_nhdsGT hT] with a ha
          rw [MeasureTheory.integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le ha.2.le]
        rw [MeasureTheory.integral_indicator measurableSet_Ioc] at htend
        exact htend.congr' heq_int
      have htend1 := hlim_int (fun x => x ^ (b - 1) * Real.exp (-V x)) (hint_rhs.mono_set Set.Ioc_subset_Ioi_self)
      have htend2 := hlim_int (fun x => x ^ b * V' x * Real.exp (-V x)) (hint_lhs.mono_set Set.Ioc_subset_Ioi_self)
      have hl := htend0.const_sub (T ^ b * Real.exp (-V T))
      have hr := (htend1.const_mul b).sub htend2
      have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ),
          T ^ b * Real.exp (-V T) - a ^ b * Real.exp (-V a) =
            b * (∫ x in a..T, x ^ (b - 1) * Real.exp (-V x)) -
              ∫ x in a..T, x ^ b * V' x * Real.exp (-V x) := by
        filter_upwards [Ioo_mem_nhdsGT hT] with a ha
        exact hftc ha.1 ha.2.le
      have hres := tendsto_nhds_unique (hl.congr' hev) hr
      simpa using hres
    have htendT_lhs := intervalIntegral_tendsto_integral_Ioi 0 hint_lhs tendsto_id
    have htendT_rhs := intervalIntegral_tendsto_integral_Ioi 0 hint_rhs tendsto_id
    have hlimT_eq : ∀ᶠ T in atTop,
        T ^ b * Real.exp (-V T) =
          b * (∫ x in (0 : ℝ)..T, x ^ (b - 1) * Real.exp (-V x)) -
            ∫ x in (0 : ℝ)..T, x ^ b * V' x * Real.exp (-V x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [hlim_a T hT, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    have hfin := tendsto_nhds_unique (htend_top.congr' hlimT_eq) ((htendT_rhs.const_mul b).sub htendT_lhs)
    linarith
  · intro ρ V' b h Z₀ Z₁ Z₂ hb hh hZ₁ hρ_nn hρ hxρ hx2ρ hVρ hxVρ h1 hμ hEV hExV hcurv cov var
    let μ : ℝ := Z₂ / Z₁
    have hcov_int : IntegrableOn (fun x => (x - μ) * (V' x - V' μ) * ρ x) (Set.Ioi 0) := by
      have heq : (fun x => (x - μ) * (V' x - V' μ) * ρ x) =
          fun x => x * V' x * ρ x - V' μ * (x * ρ x) - μ * (V' x * ρ x) + (μ * V' μ) * ρ x := by
        ext x; ring
      rw [heq]
      exact (((hxVρ.sub (hxρ.const_mul _)).sub (hVρ.const_mul _)).add (hρ.const_mul _))
    have hvar_int : IntegrableOn (fun x => (x - μ) ^ 2 * ρ x) (Set.Ioi 0) := by
      have heq : (fun x => (x - μ) ^ 2 * ρ x) =
          fun x => x ^ 2 * ρ x - (2 * μ) * (x * ρ x) + (μ ^ 2) * ρ x := by
        ext x; ring
      rw [heq]
      exact (hx2ρ.sub (hxρ.const_mul _)).add (hρ.const_mul _)
    have hcov_eq : cov = (b + 1) - b * Z₀ * Z₂ / Z₁ ^ 2 := by
      dsimp only [cov]
      have heq : (fun x => (x - Z₂ / Z₁) * (V' x - V' (Z₂ / Z₁)) * ρ x) =
          fun x => x * V' x * ρ x - V' (Z₂ / Z₁) * (x * ρ x) -
            (Z₂ / Z₁) * (V' x * ρ x) + ((Z₂ / Z₁) * V' (Z₂ / Z₁)) * ρ x := by
        ext x; ring
      have h12 : IntegrableOn (fun x => x * V' x * ρ x - V' (Z₂ / Z₁) * (x * ρ x)) (Set.Ioi 0) :=
        hxVρ.sub (hxρ.const_mul _)
      have h123 : IntegrableOn (fun x => x * V' x * ρ x - V' (Z₂ / Z₁) * (x * ρ x) -
          (Z₂ / Z₁) * (V' x * ρ x)) (Set.Ioi 0) :=
        h12.sub (hVρ.const_mul _)
      have h4 : IntegrableOn (fun x => ((Z₂ / Z₁) * V' (Z₂ / Z₁)) * ρ x) (Set.Ioi 0) :=
        hρ.const_mul _
      rw [setIntegral_congr_fun measurableSet_Ioi fun x _ => congrFun heq x]
      rw [integral_add h123 h4, integral_sub h12 (hVρ.const_mul _),
        integral_sub hxVρ (hxρ.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hExV, hμ, hEV, h1]
      field_simp [hZ₁.ne']
      ring
    have hcov_div : 1 - (b / (b + 1)) * (Z₀ * Z₂ / Z₁ ^ 2) = cov / (b + 1) := by
      have hb1_ne : b + 1 ≠ 0 := by linarith
      rw [hcov_eq]; field_simp [hb1_ne]
    have hvar_le : h * var ≤ cov := by
      dsimp only [var, cov]
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hvar_int.const_mul h) hcov_int measurableSet_Ioi fun x hx => ?_
      have hx_eq : h * ((x - Z₂ / Z₁) ^ 2 * ρ x) = (h * (x - Z₂ / Z₁) ^ 2) * ρ x := by ring
      have hc_eq : (x - Z₂ / Z₁) * (V' x - V' (Z₂ / Z₁)) * ρ x =
          ((x - Z₂ / Z₁) * (V' x - V' (Z₂ / Z₁))) * ρ x := rfl
      rw [hx_eq, hc_eq]
      exact mul_le_mul_of_nonneg_right (hcurv x hx) (hρ_nn x hx)
    refine ⟨hcov_div, ?_⟩
    have hb1 : 0 < b + 1 := by linarith
    calc (h / (b + 1)) * var = (h * var) / (b + 1) := by ring
      _ ≤ cov / (b + 1) := div_le_div_of_nonneg_right hvar_le hb1.le
  · intro A A' A'' t ht hderiv hcont'' hintA hintA'' htendA htendA'
    let G : ℝ → ℝ := fun u => A u * Real.sin (t * u) / t + A' u * Real.cos (t * u) / t ^ 2
    have hA'_cont : ContinuousOn A' (Set.Ici 0) :=
      fun u hu => (hderiv u hu).2.continuousAt.continuousWithinAt
    have hA_cont : ContinuousOn A (Set.Ici 0) :=
      fun u hu => (hderiv u hu).1.continuousAt.continuousWithinAt
    have hG_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt G (A u * Real.cos (t * u) + A'' u * Real.cos (t * u) / t ^ 2) u := fun u hu => by
      have hs : HasDerivAt (fun x : ℝ => Real.sin (t * x)) (t * Real.cos (t * u)) u := by
        have hlin : HasDerivAt (fun x : ℝ => t * x) t u := by simpa using (hasDerivAt_id u).const_mul t
        simpa [mul_comm] using hlin.sin
      have hc : HasDerivAt (fun x : ℝ => Real.cos (t * x)) (-(t * Real.sin (t * u))) u := by
        have hlin : HasDerivAt (fun x : ℝ => t * x) t u := by simpa using (hasDerivAt_id u).const_mul t
        simpa [mul_comm, neg_mul] using hlin.cos
      have h1 := ((hderiv u hu).1.mul hs).div_const t
      have h2 := ((hderiv u hu).2.mul hc).div_const (t ^ 2)
      refine (h1.add h2).congr_deriv ?_
      field_simp [ht]
      ring
    have hftc : ∀ T : ℝ, 0 ≤ T →
        G T - G 0 = (∫ u in (0 : ℝ)..T, A u * Real.cos (t * u)) +
          (1 / t ^ 2) * ∫ u in (0 : ℝ)..T, A'' u * Real.cos (t * u) := fun T hT => by
      have i1 : IntervalIntegrable (fun u => A u * Real.cos (t * u)) volume 0 T :=
        (hA_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).mono
          (Set.uIcc_of_le hT ▸ Set.Icc_subset_Ici_self) |>.intervalIntegrable_of_Icc hT
      have i2 : IntervalIntegrable (fun u => A'' u * Real.cos (t * u) / t ^ 2) volume 0 T :=
        ((hcont''.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const (t ^ 2)).intervalIntegrable 0 T
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hG_deriv u (by rw [Set.uIcc_of_le hT] at hu; exact hu.1)) (i1.add i2)
      rw [intervalIntegral.integral_add i1 i2] at hval
      have hdiv_eq : (∫ u in (0 : ℝ)..T, A'' u * Real.cos (t * u) / t ^ 2) =
          (1 / t ^ 2) * ∫ u in (0 : ℝ)..T, A'' u * Real.cos (t * u) := by
        calc (∫ u in (0 : ℝ)..T, A'' u * Real.cos (t * u) / t ^ 2)
            = ∫ u in (0 : ℝ)..T, (1 / t ^ 2) * (A'' u * Real.cos (t * u)) := by
              congr 1; ext u; ring
          _ = (1 / t ^ 2) * ∫ u in (0 : ℝ)..T, A'' u * Real.cos (t * u) :=
              intervalIntegral.integral_const_mul _ _
      rw [hdiv_eq] at hval
      exact hval.symm
    have htendA_int := intervalIntegral_tendsto_integral_Ioi 0 hintA tendsto_id
    have htendA''_int := intervalIntegral_tendsto_integral_Ioi 0 hintA'' tendsto_id
    have htendG : Tendsto G atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => A u * Real.sin (t * u) / t) atTop (𝓝 0) := by
        have hzero : Tendsto (fun u : ℝ => A u * Real.sin (t * u)) atTop (𝓝 0) := by
          have habs : Tendsto (fun u : ℝ => |A u| * 1) atTop (𝓝 (0 * 1)) := by
            simpa [abs_zero] using htendA.abs.mul_const (1 : ℝ)
          rw [zero_mul] at habs
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds habs
            (fun u => norm_nonneg _) (fun u => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        simpa [zero_div] using hzero.div_const t
      have h2 : Tendsto (fun u : ℝ => A' u * Real.cos (t * u) / t ^ 2) atTop (𝓝 0) := by
        have hzero : Tendsto (fun u : ℝ => A' u * Real.cos (t * u)) atTop (𝓝 0) := by
          have habs : Tendsto (fun u : ℝ => |A' u| * 1) atTop (𝓝 (0 * 1)) := by
            simpa [abs_zero] using htendA'.abs.mul_const (1 : ℝ)
          rw [zero_mul] at habs
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds habs
            (fun u => norm_nonneg _) (fun u => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        simpa [zero_div] using hzero.div_const (t ^ 2)
      simpa [G, add_zero] using h1.add h2
    have hG0 : G 0 = A' 0 / t ^ 2 := by simp [G]
    have hlhs : Tendsto (fun T : ℝ => G T - G 0) atTop (𝓝 (0 - A' 0 / t ^ 2)) :=
      hG0 ▸ (htendG.sub tendsto_const_nhds)
    have hrhs : Tendsto (fun T : ℝ => (∫ u in (0 : ℝ)..T, A u * Real.cos (t * u)) +
        (1 / t ^ 2) * ∫ u in (0 : ℝ)..T, A'' u * Real.cos (t * u)) atTop
        (𝓝 ((∫ u in Set.Ioi (0 : ℝ), A u * Real.cos (t * u)) +
          (1 / t ^ 2) * ∫ u in Set.Ioi (0 : ℝ), A'' u * Real.cos (t * u))) :=
      htendA_int.add (tendsto_const_nhds.mul htendA''_int)
    have hid_raw := tendsto_nhds_unique (hlhs.congr' ((eventually_ge_atTop (0 : ℝ)).mono hftc)) hrhs
    have hid : (∫ u in Set.Ioi (0 : ℝ), A u * Real.cos (t * u)) =
        (-A' 0 - ∫ u in Set.Ioi (0 : ℝ), A'' u * Real.cos (t * u)) / t ^ 2 := by
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      field_simp [ht2] at hid_raw ⊢
      linarith
    refine ⟨hid, fun hlt => ?_⟩
    rw [hid]
    have hnum_pos : 0 < -A' 0 - ∫ u in Set.Ioi (0 : ℝ), A'' u * Real.cos (t * u) := by
      linarith [le_abs_self (∫ u in Set.Ioi (0 : ℝ), A'' u * Real.cos (t * u))]
    exact div_pos hnum_pos (sq_pos_of_ne_zero ht)

end

#print axioms smoothFlicker_allOrder_powerDilation_and_chi4_chi12_cubeLaw
#print axioms polya_curvature_turan_covariance_variance_bound_and_rhGuard38

end ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerAndPolyaCurvatureTuranBridge
