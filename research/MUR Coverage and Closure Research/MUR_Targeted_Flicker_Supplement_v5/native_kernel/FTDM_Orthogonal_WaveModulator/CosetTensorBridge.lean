module

public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation
public import FlickerWaveform.PrefixCoset_Definition

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.CosetTensorBridge

@[expose] public section

/-- Commuting multi-strand Burau tensor evaluation `∏_{p ∈ S} B_{p, k_p}(x)` over finite prime support `S`. -/
def multiStrandBurauTensor (S : Finset ℕ) (kOf : ℕ → ℕ) (x : ℤ) : ℤ :=
  ∏ p ∈ S, BurauGapRepresentation.depthBand p (kOf p) x

/-- **4-Axis Sparse `MajorPrefixCosetTensor` Entry `T_{j, r, q, e} = [q^e ∣ j * A + r]` (`BurauPrefixTensor_v4` §§3, 8):**
    Kept explicitly distinct from the linear Burau operator; nested across `e` (`T_{j,r,q,e+1} ≤ T_{j,r,q,e}`) with
    universal segment return period `P_{q,e}(A) = clockPeriod A (q ^ e) = q^e / gcd(A, q^e)`! -/
def prefixCosetOccupancyTensor (A j r q e : ℕ) : ℕ :=
  if q ^ e ∣ (j * A + r) then 1 else 0

private theorem coprime_prime_powers {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (i j : ℕ) :
    Nat.Coprime (p ^ i) (q ^ j) := by
  have hnd : ¬ (p ∣ q) := fun hd =>
    hne ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
  exact ((hp.coprime_iff_not_dvd.mpr hnd).pow_left i).pow_right j

private theorem depthPulse_mul_coprime_prime_powers {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (i j : ℕ) (x : ℤ) :
    BurauGapRepresentation.depthPulse p i x * BurauGapRepresentation.depthPulse q j x =
      if ((p ^ i * q ^ j : ℕ) : ℤ) ∣ x then 1 else 0 := by
  have hcop := coprime_prime_powers hp hq hne i j
  have hiff : (p : ℤ) ^ i ∣ x ∧ (q : ℤ) ^ j ∣ x ↔
      ((p ^ i * q ^ j : ℕ) : ℤ) ∣ x := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd]
    exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
      fun hd => ⟨(dvd_mul_right _ _).trans hd, (dvd_mul_left _ _).trans hd⟩⟩
  unfold BurauGapRepresentation.depthPulse
  by_cases h1 : (p : ℤ) ^ i ∣ x <;> by_cases h2 : (q : ℤ) ^ j ∣ x
  · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
        ite_eq_left_iff.mpr (fun h => absurd h2 h),
        ite_eq_left_iff.mpr (fun h => absurd (hiff.mp ⟨h1, h2⟩) h)]; rfl
  · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
        ite_eq_right_iff.mpr (fun h => absurd h h2),
        ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h).2 h2)]; rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
        ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h).1 h1)]; exact zero_mul _
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
        ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h).1 h1)]; exact zero_mul _

private theorem sum_dvd_indicator_range {N d : ℕ} (hd : 0 < d) (hdvd : d ∣ N) :
    (∑ n ∈ Finset.range N, (if (d : ℤ) ∣ (n : ℤ) then (1 : ℤ) else 0)) = ((N / d : ℕ) : ℤ) := by
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  have hCarrier : (Finset.range N).filter (fun n => d ∣ n) =
      (Finset.range (N / d)).image (fun m => d * m) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hLt, m, rfl⟩
      exact ⟨m, (Nat.mul_lt_mul_left hd).mp (hmul.symm ▸ hLt), rfl⟩
    · rintro ⟨m, hLt, rfl⟩
      exact ⟨hmul ▸ (Nat.mul_lt_mul_left hd).mpr hLt, dvd_mul_right _ _⟩
  calc
    _ = (((Finset.range N).filter (fun n => d ∣ n)).card : ℤ) := by
      simp only [Int.natCast_dvd_natCast, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [hCarrier, Finset.card_image_of_injective _
        (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h), Finset.card_range]

theorem distinct_prime_depthBand_complete_orthogonal {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    (∑ n ∈ Finset.range (p ^ (a + 1) * q ^ (b + 1)),
      BurauGapRepresentation.depthBand p a (n : ℤ) *
      BurauGapRepresentation.depthBand q b (n : ℤ)) = 0 := by
  set N := p ^ (a + 1) * q ^ (b + 1)
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hexpand : ∀ n : ℕ,
      BurauGapRepresentation.depthBand p a (n : ℤ) *
        BurauGapRepresentation.depthBand q b (n : ℤ) =
        (p : ℤ) * (q : ℤ) * (if ((p ^ (a + 1) * q ^ (b + 1) : ℕ) : ℤ) ∣ (n : ℤ) then 1 else 0) -
        (p : ℤ) * (if ((p ^ (a + 1) * q ^ b : ℕ) : ℤ) ∣ (n : ℤ) then 1 else 0) -
        (q : ℤ) * (if ((p ^ a * q ^ (b + 1) : ℕ) : ℤ) ∣ (n : ℤ) then 1 else 0) +
        (if ((p ^ a * q ^ b : ℕ) : ℤ) ∣ (n : ℤ) then 1 else 0) := by
    intro n
    calc
      _ = (p : ℤ) * (q : ℤ) *
            (BurauGapRepresentation.depthPulse p (a + 1) (n : ℤ) *
             BurauGapRepresentation.depthPulse q (b + 1) (n : ℤ)) -
          (p : ℤ) *
            (BurauGapRepresentation.depthPulse p (a + 1) (n : ℤ) *
             BurauGapRepresentation.depthPulse q b (n : ℤ)) -
          (q : ℤ) *
            (BurauGapRepresentation.depthPulse p a (n : ℤ) *
             BurauGapRepresentation.depthPulse q (b + 1) (n : ℤ)) +
          (BurauGapRepresentation.depthPulse p a (n : ℤ) *
           BurauGapRepresentation.depthPulse q b (n : ℤ)) := by
        unfold BurauGapRepresentation.depthBand; ring
      _ = _ := by
        rw [depthPulse_mul_coprime_prime_powers hp hq hne (a + 1) (b + 1),
            depthPulse_mul_coprime_prime_powers hp hq hne (a + 1) b,
            depthPulse_mul_coprime_prime_powers hp hq hne a (b + 1),
            depthPulse_mul_coprime_prime_powers hp hq hne a b]
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hd11 : N / (p ^ (a + 1) * q ^ (b + 1)) = 1 :=
    Nat.div_self (Nat.mul_pos (pow_pos hp0 (a + 1)) (pow_pos hq0 (b + 1)))
  have hd10 : N / (p ^ (a + 1) * q ^ b) = q := by
    have hN : N = q * (p ^ (a + 1) * q ^ b) := by dsimp [N]; rw [pow_succ]; ring
    rw [hN, Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos hp0 (a + 1)) (pow_pos hq0 b))]
  have hd01 : N / (p ^ a * q ^ (b + 1)) = p := by
    have hN : N = p * (p ^ a * q ^ (b + 1)) := by dsimp [N]; rw [pow_succ]; ring
    rw [hN, Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos hp0 a) (pow_pos hq0 (b + 1)))]
  have hd00 : N / (p ^ a * q ^ b) = p * q := by
    have hN : N = (p * q) * (p ^ a * q ^ b) := by dsimp [N]; rw [pow_succ, pow_succ]; ring
    rw [hN, Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos hp0 a) (pow_pos hq0 b))]
  rw [sum_dvd_indicator_range (Nat.mul_pos (pow_pos hp0 (a + 1)) (pow_pos hq0 (b + 1))) (dvd_refl N),
      sum_dvd_indicator_range (Nat.mul_pos (pow_pos hp0 (a + 1)) (pow_pos hq0 b))
        (Nat.mul_dvd_mul_left _ (pow_dvd_pow q (Nat.le_succ b))),
      sum_dvd_indicator_range (Nat.mul_pos (pow_pos hp0 a) (pow_pos hq0 (b + 1)))
        (Nat.mul_dvd_mul_right (pow_dvd_pow p (Nat.le_succ a)) _),
      sum_dvd_indicator_range (Nat.mul_pos (pow_pos hp0 a) (pow_pos hq0 b))
        (Nat.mul_dvd_mul (pow_dvd_pow p (Nat.le_succ a)) (pow_dvd_pow q (Nat.le_succ b))),
      hd11, hd10, hd01, hd00]
  push_cast; ring

private theorem sum_dvd_indicator_Ico {m : ℕ} (hm : 0 < m) (A t_0 J : ℕ) (u : ℤ) :
    (∑ t ∈ Finset.Ico t_0 (t_0 + J), (if (m : ℤ) ∣ (A : ℤ) * (t : ℤ) + u then (1 : ℤ) else 0)) =
      (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A m t_0 J u : ℤ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg (fun n : ℕ => (n : ℤ))
    (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat_eq_intFloor_and_card u hm).2.symm

/-- **`F13` (`5UP_ExactSpecies_Flicker_RSC_Formulations` §5 — Distinct-Prime Localized Window Cross-Term):**
    `∑_{t ∈ [t_0, t_0+J)} H_{p,e}(At+u) H_{q,f}(At+u) = p*q*C_{p^e q^f} - p*C_{p^e q^{f-1}} - q*C_{p^{e-1} q^f} + C_{p^{e-1} q^{f-1}}`! -/
theorem f13_distinct_prime_localized_depthBand_cross {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (A t_0 J k l : ℕ) (u : ℤ) :
    let C := fun m => (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A m t_0 J u : ℤ)
    (∑ t ∈ Finset.Ico t_0 (t_0 + J),
      BurauGapRepresentation.depthBand p k ((A : ℤ) * (t : ℤ) + u) *
      BurauGapRepresentation.depthBand q l ((A : ℤ) * (t : ℤ) + u)) =
      (p : ℤ) * (q : ℤ) * C (p ^ (k + 1) * q ^ (l + 1)) -
      (p : ℤ) * C (p ^ (k + 1) * q ^ l) -
      (q : ℤ) * C (p ^ k * q ^ (l + 1)) +
      C (p ^ k * q ^ l) := by
  dsimp only
  have hexpand : ∀ t : ℕ,
      BurauGapRepresentation.depthBand p k ((A : ℤ) * (t : ℤ) + u) *
        BurauGapRepresentation.depthBand q l ((A : ℤ) * (t : ℤ) + u) =
        (p : ℤ) * (q : ℤ) * (if ((p ^ (k + 1) * q ^ (l + 1) : ℕ) : ℤ) ∣ (A : ℤ) * (t : ℤ) + u then 1 else 0) -
        (p : ℤ) * (if ((p ^ (k + 1) * q ^ l : ℕ) : ℤ) ∣ (A : ℤ) * (t : ℤ) + u then 1 else 0) -
        (q : ℤ) * (if ((p ^ k * q ^ (l + 1) : ℕ) : ℤ) ∣ (A : ℤ) * (t : ℤ) + u then 1 else 0) +
        (if ((p ^ k * q ^ l : ℕ) : ℤ) ∣ (A : ℤ) * (t : ℤ) + u then 1 else 0) := by
    intro t
    calc
      _ = (p : ℤ) * (q : ℤ) *
            (BurauGapRepresentation.depthPulse p (k + 1) ((A : ℤ) * (t : ℤ) + u) *
             BurauGapRepresentation.depthPulse q (l + 1) ((A : ℤ) * (t : ℤ) + u)) -
          (p : ℤ) *
            (BurauGapRepresentation.depthPulse p (k + 1) ((A : ℤ) * (t : ℤ) + u) *
             BurauGapRepresentation.depthPulse q l ((A : ℤ) * (t : ℤ) + u)) -
          (q : ℤ) *
            (BurauGapRepresentation.depthPulse p k ((A : ℤ) * (t : ℤ) + u) *
             BurauGapRepresentation.depthPulse q (l + 1) ((A : ℤ) * (t : ℤ) + u)) +
          (BurauGapRepresentation.depthPulse p k ((A : ℤ) * (t : ℤ) + u) *
           BurauGapRepresentation.depthPulse q l ((A : ℤ) * (t : ℤ) + u)) := by
        unfold BurauGapRepresentation.depthBand; ring
      _ = _ := by
        rw [depthPulse_mul_coprime_prime_powers hp hq hne (k + 1) (l + 1),
            depthPulse_mul_coprime_prime_powers hp hq hne (k + 1) l,
            depthPulse_mul_coprime_prime_powers hp hq hne k (l + 1),
            depthPulse_mul_coprime_prime_powers hp hq hne k l]
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_dvd_indicator_Ico (Nat.mul_pos (pow_pos hp.pos (k + 1)) (pow_pos hq.pos (l + 1))) A t_0 J u,
      sum_dvd_indicator_Ico (Nat.mul_pos (pow_pos hp.pos (k + 1)) (pow_pos hq.pos l)) A t_0 J u,
      sum_dvd_indicator_Ico (Nat.mul_pos (pow_pos hp.pos k) (pow_pos hq.pos (l + 1))) A t_0 J u,
      sum_dvd_indicator_Ico (Nat.mul_pos (pow_pos hp.pos k) (pow_pos hq.pos l)) A t_0 J u]

/-- Universal phase-return period `P_{q,e}(A)` and nested depth monotonicity of `prefixCosetOccupancyTensor`. -/
theorem prefixCosetOccupancyTensor_nested_and_periodic (A j r q e : ℕ) (_hq : 1 ≤ q) :
    let P_ret := FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A (q ^ e)
    prefixCosetOccupancyTensor A j r q (e + 1) ≤ prefixCosetOccupancyTensor A j r q e ∧
    prefixCosetOccupancyTensor A (j + P_ret) r q e = prefixCosetOccupancyTensor A j r q e := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold prefixCosetOccupancyTensor
    by_cases hd1 : q ^ (e + 1) ∣ (j * A + r)
    · have hd0 : q ^ e ∣ (j * A + r) := (pow_dvd_pow q (Nat.le_succ e)).trans hd1
      simp [hd1, hd0]
    · simp [hd1]
  · unfold prefixCosetOccupancyTensor
    set g := A.gcd (q ^ e)
    set P_ret := FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A (q ^ e)
    have hA_eq : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A (q ^ e))
    have hq_eq : g * P_ret = q ^ e := Nat.mul_div_cancel' (Nat.gcd_dvd_right A (q ^ e))
    have hmul_dvd : q ^ e ∣ P_ret * A := by
      refine ⟨A / g, ?_⟩
      calc
        P_ret * A = P_ret * (g * (A / g)) := by rw [hA_eq]
        _ = (g * P_ret) * (A / g) := by ring
        _ = q ^ e * (A / g) := by rw [hq_eq]
    have hshift : (j + P_ret) * A + r = (j * A + r) + P_ret * A := by ring
    rw [hshift]
    exact if_congr (Nat.dvd_add_left hmul_dvd) rfl rfl

theorem origin_collimation_vs_decollimated_scale_bound
    {W_s : ℕ} (S : Finset ℕ) (_hW : 1 ≤ W_s)
    (h_primes : ∀ q ∈ S, Nat.Prime q ∧ ¬ (q ∣ W_s)) :
    W_s * (∏ q ∈ S, q) ≥ W_s := by
  have hprod_pos : 1 ≤ ∏ q ∈ S, q :=
    Finset.one_le_prod fun q hq => (h_primes q hq).1.pos
  calc
    W_s = W_s * 1 := (mul_one W_s).symm
    _ ≤ W_s * (∏ q ∈ S, q) := Nat.mul_le_mul_left W_s hprod_pos

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.CosetTensorBridge
