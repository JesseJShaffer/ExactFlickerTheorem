module

public import TwinPrimes.Research.Gate3SingleHitShiftPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3SingleHitChernoffContraction

open ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr
open ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovAndOnePrimeStep
open ExactFlickerTheorem.TwinPrimes.Research.Gate3HalfResonantAndFejerBounds
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SelbergMirrorDriftAndSuperLength
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
open ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelBankSelection
open ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation
open ExactFlickerTheorem.TwinPrimes.Research.Gate3HigherMomentsInterChannelAndGate4Duality

open ExactFlickerTheorem.TwinPrimes.Research.Gate3SingleHitShiftPrelims

@[expose] public section

attribute [local instance 10] Classical.propDecidable

export ExactFlickerTheorem.TwinPrimes.Research.Gate3SingleHitShiftPrelims
  (singleHitZeroDesertChernoffNum)

/-- **`R13.1`:** Exact Single-Hit Prime Distribution Master Identity (in both `ℕ` and `ℤ`):
    For ANY `0/1`-valued `P₁`-periodic base indicator `f₁` (twin wheel `Q₁` OR Gate 4's `(-1, -1)`
    character channel!), ANY single-hit prime `q ≥ 5` coprime to `P₁` (`∀ d ∈ Ico 1 L, ν(q; d) = 4`),
    and ANY observable `Φ : ℕ → ℕ` (or `Ψ : ℕ → ℤ`), adjoining `q` acts as an EXACT 1-step
    hypergeometric thinning:
    1. `2 * L ≤ q`;
    2. `∑_{a < P₁·q} Φ(N₁₂(a)) = ∑_{a₁ < P₁} ((q - 2 N₁(a₁)) Φ(N₁(a₁)) + 2 N₁(a₁) Φ(N₁(a₁) - 1))`;
    3. The exact same identity holds for EVERY `ℤ`-valued observable `Ψ : ℕ → ℤ`. -/
theorem single_hit_prime_exact_distribution_master_identity
    {P₁ q step b₁ b₂ L : ℕ} {f₁ : ℕ → ℕ}
    (hP₁ : 0 < P₁) (hf₁_01 : ∀ x : ℕ, f₁ x = 0 ∨ f₁ x = 1)
    (hf₁_per : ∀ x : ℕ, f₁ (x % P₁) = f₁ x)
    (hcopP : Nat.Coprime P₁ q) (hb : b₁ ≤ b₂)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hsh : ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) q d = 4) :
    let f₁₂ := fun a => f₁ a * harmonicBothOpenInd {q} step b₁ b₂ a
    2 * L ≤ q ∧
    (∀ Φ : ℕ → ℕ,
      (∑ a ∈ Finset.range (P₁ * q), Φ (slidingWindowCount (P₁ * q) L f₁₂ a)) =
        ∑ a₁ ∈ Finset.range P₁,
          ((q - 2 * slidingWindowCount P₁ L f₁ a₁) * Φ (slidingWindowCount P₁ L f₁ a₁) +
           2 * slidingWindowCount P₁ L f₁ a₁ * Φ (slidingWindowCount P₁ L f₁ a₁ - 1))) ∧
    (∀ Ψ : ℕ → ℤ,
      (∑ a ∈ Finset.range (P₁ * q), Ψ (slidingWindowCount (P₁ * q) L f₁₂ a)) =
        ∑ a₁ ∈ Finset.range P₁,
          (((q : ℤ) - 2 * (slidingWindowCount P₁ L f₁ a₁ : ℤ)) * Ψ (slidingWindowCount P₁ L f₁ a₁) +
           2 * (slidingWindowCount P₁ L f₁ a₁ : ℤ) * Ψ (slidingWindowCount P₁ L f₁ a₁ - 1))) := by
  dsimp only
  have hbase := single_hit_prime_master_nsmul hP₁ hf₁_01 hf₁_per hcopP hb hq hsh (fun _ => (0 : ℕ))
  refine ⟨hbase.1, fun Φ => ?_, fun Ψ => ?_⟩
  · have h := (single_hit_prime_master_nsmul hP₁ hf₁_01 hf₁_per hcopP hb hq hsh Φ).2
    simpa only [smul_eq_mul] using h
  · have h := (single_hit_prime_master_nsmul hP₁ hf₁_01 hf₁_per hcopP hb hq hsh Ψ).2
    rw [h]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    have hN_le_L : slidingWindowCount P₁ L f₁ a₁ ≤ L := slidingWindowCount_le_L_of_01 hf₁_01 a₁
    have h2N_le_q : 2 * slidingWindowCount P₁ L f₁ a₁ ≤ q := by linarith [hbase.1]
    simp only [nsmul_eq_mul, Nat.cast_sub h2N_le_q, Nat.cast_mul, Nat.cast_ofNat]

/-- Private helper: exact single-hit falling-factorial step identity. -/
private theorem descFactorial_single_hit_step {q n k : ℕ} (h2n : 2 * n ≤ q) (h2k : 2 * k ≤ q) :
    (q - 2 * n) * n.descFactorial k + 2 * n * (n - 1).descFactorial k =
      (q - 2 * k) * n.descFactorial k := by
  by_cases hlt : n < k
  · have h1 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    have h2 : (n - 1).descFactorial k = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt (Nat.sub_le n 1) hlt)
    simp only [h1, h2, mul_zero, add_zero]
  · have hkn : k ≤ n := not_lt.mp hlt
    rcases n with _ | m
    · have hk0 : k = 0 := Nat.le_zero.mp hkn
      subst hk0; simp
    · have hrec : (m + 1) * m.descFactorial k = (m + 1 - k) * (m + 1).descFactorial k := by
        rw [← Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
      have hstep : 2 * (m + 1) * m.descFactorial k = 2 * (m + 1 - k) * (m + 1).descFactorial k := by
        calc 2 * (m + 1) * m.descFactorial k = 2 * ((m + 1) * m.descFactorial k) := by ring
          _ = 2 * ((m + 1 - k) * (m + 1).descFactorial k) := by rw [hrec]
          _ = 2 * (m + 1 - k) * (m + 1).descFactorial k := by ring
      have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hm_sub, hstep, ← add_mul]
      congr 1
      have h1z : ((q - 2 * (m + 1) : ℕ) : ℤ) = (q : ℤ) - 2 * ((m : ℤ) + 1) := by
        rw [Nat.cast_sub h2n]; push_cast; ring
      have h2z : ((m + 1 - k : ℕ) : ℤ) = (m : ℤ) + 1 - (k : ℤ) := by
        rw [Nat.cast_sub hkn]; push_cast; ring
      have h3z : ((q - 2 * k : ℕ) : ℤ) = (q : ℤ) - 2 * (k : ℤ) := by
        rw [Nat.cast_sub h2k]; push_cast; ring
      have hq_z : ((q - 2 * (m + 1) + 2 * (m + 1 - k) : ℕ) : ℤ) = ((q - 2 * k : ℕ) : ℤ) := by
        rw [Nat.cast_add, h1z, Nat.cast_mul, h2z, h3z]; push_cast; ring
      exact_mod_cast hq_z

/-- Private helper: `q^{k - 1} * (q - 2k) ≤ (q - 2)^k` for all `1 ≤ k` and `2k ≤ q`. -/
private theorem pow_mul_sub_two_mul_le {q k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ q) :
    q ^ (k - 1) * (q - 2 * k) ≤ (q - 2) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    have h2m : 2 * (1 + m) ≤ q := by linarith
    have ihm := ih h2m
    have hq2 : 2 ≤ q := by linarith
    have hsub_eq : 1 + (m + 1) - 1 = (1 + m - 1) + 1 := by
      have : 1 + m - 1 = m := by simp
      have : 1 + (m + 1) - 1 = m + 1 := by simp
      linarith
    have hstep : q * (q - 2 * (1 + (m + 1))) ≤ (q - 2) * (q - 2 * (1 + m)) := by
      have h1z : ((q - 2 * (1 + (m + 1)) : ℕ) : ℤ) = (q : ℤ) - 2 * (1 + ((m : ℤ) + 1)) := by
        rw [Nat.cast_sub h2k]; push_cast; ring
      have h2z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub hq2
      have h3z : ((q - 2 * (1 + m) : ℕ) : ℤ) = (q : ℤ) - 2 * (1 + (m : ℤ)) := by
        rw [Nat.cast_sub h2m]; push_cast; ring
      have hz : ((q * (q - 2 * (1 + (m + 1))) : ℕ) : ℤ) ≤
          (((q - 2) * (q - 2 * (1 + m)) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, h1z, Nat.cast_mul, h2z, h3z]; nlinarith
      exact_mod_cast hz
    calc q ^ (1 + (m + 1) - 1) * (q - 2 * (1 + (m + 1)))
        = q ^ (1 + m - 1) * (q * (q - 2 * (1 + (m + 1)))) := by
          rw [hsub_eq, pow_succ]; ring
      _ ≤ q ^ (1 + m - 1) * ((q - 2) * (q - 2 * (1 + m))) := Nat.mul_le_mul_left _ hstep
      _ = (q - 2) * (q ^ (1 + m - 1) * (q - 2 * (1 + m))) := by ring
      _ ≤ (q - 2) * (q - 2) ^ (1 + m) := Nat.mul_le_mul_left _ ihm
      _ = (q - 2) ^ (1 + (m + 1)) := by
          rw [show 1 + (m + 1) = (1 + m) + 1 by ring, pow_succ']

/-- **`R13.2`:** Exact All-Order Falling-Factorial Factorization & `k`-Sub-Poisson Inheritance:
    For ANY `0/1` `P₁`-periodic base `f₁`, ANY finite prime set `Q₂` of single-hit primes coprime to `P₁`,
    and ANY moment order `k` with `∀ q ∈ Q₂, 2 * k ≤ q`:
    1. `∑_{a < P₁·P₂} descFactorial(N₁₂(a), k) = (∏_{q ∈ Q₂} (q - 2k)) · ∑_{a₁ < P₁} descFactorial(N₁(a₁), k)`;
    2. For every `k ≥ 1`, `k`-Sub-Poissonity (`E[N₁^{\underline{k}}] ≤ μ₁^k`) is **unconditionally
       inherited** by `f₁ · f_{Q₂}` across arbitrarily many single-hit primes `Q₂`! -/
theorem single_hit_all_order_falling_factorial_and_k_sub_poisson_inheritance
    (Q₂ : Finset ℕ) {P₁ step b₁ b₂ L k : ℕ} {f₁ : ℕ → ℕ}
    (hP₁ : 0 < P₁) (hf₁_01 : ∀ x : ℕ, f₁ x = 0 ∨ f₁ x = 1)
    (hf₁_per : ∀ x : ℕ, f₁ (x % P₁) = f₁ x) (hb : b₁ ≤ b₂)
    (hQ₂ : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime P₁ q ∧ Nat.Coprime step q ∧
      ¬ (q ∣ (b₂ - b₁)) ∧ 2 * k ≤ q ∧
      ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) q d = 4) :
    let P₂ := ∏ q ∈ Q₂, q
    let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let f₁₂ := fun a => f₁ a * harmonicBothOpenInd Q₂ step b₁ b₂ a
    (∑ a ∈ Finset.range (P₁ * P₂), (slidingWindowCount (P₁ * P₂) L f₁₂ a).descFactorial k) =
      (∏ q ∈ Q₂, (q - 2 * k)) *
        (∑ a₁ ∈ Finset.range P₁, (slidingWindowCount P₁ L f₁ a₁).descFactorial k) ∧
    (1 ≤ k →
      P₁ ^ (k - 1) * (∑ a₁ ∈ Finset.range P₁, (slidingWindowCount P₁ L f₁ a₁).descFactorial k) ≤
        (L * periodicTotal P₁ f₁) ^ k →
      (P₁ * P₂) ^ (k - 1) * (∑ a ∈ Finset.range (P₁ * P₂), (slidingWindowCount (P₁ * P₂) L f₁₂ a).descFactorial k) ≤
        (L * periodicTotal P₁ f₁ * Tw₂) ^ k) := by
  dsimp only
  have hfact :
      (∑ a ∈ Finset.range (P₁ * ∏ q ∈ Q₂, q),
        (slidingWindowCount (P₁ * ∏ q ∈ Q₂, q) L (fun a => f₁ a * harmonicBothOpenInd Q₂ step b₁ b₂ a) a).descFactorial k) =
      (∏ q ∈ Q₂, (q - 2 * k)) *
        (∑ a₁ ∈ Finset.range P₁, (slidingWindowCount P₁ L f₁ a₁).descFactorial k) := by
    induction Q₂ using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, mul_one, one_mul]
      have hopen : ∀ a, harmonicBothOpenInd ∅ step b₁ b₂ a = 1 := fun a => by
        unfold harmonicBothOpenInd; simp
      simp only [hopen, mul_one]
    | @insert q Q' hq_not_mem ih =>
      have hQ' : ∀ r ∈ Q', Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime P₁ r ∧ Nat.Coprime step r ∧
          ¬ (r ∣ (b₂ - b₁)) ∧ 2 * k ≤ r ∧
          ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) r d = 4 :=
        fun r hr => hQ₂ r (Finset.mem_insert_of_mem hr)
      rcases hQ₂ q (Finset.mem_insert_self q Q') with ⟨hq_pr, hq5, hcop_P1q, hcop_sq, hgap_q, h2k_q, hsh_q⟩
      set P' := ∏ r ∈ Q', r
      have hP'_pos : 0 < P' := Finset.prod_pos fun r hr => by have := (hQ' r hr).2.1; linarith
      have hcop_P'q : Nat.Coprime P' q := by
        refine Nat.Coprime.prod_left fun r hr => ?_
        have hne : r ≠ q := fun h => hq_not_mem (h ▸ hr)
        exact ((hQ' r hr).1.coprime_iff_not_dvd).mpr (fun hd =>
          hne (((Nat.prime_dvd_prime_iff_eq (hQ' r hr).1 hq_pr).mp hd)))
      have hcop_mid : Nat.Coprime (P₁ * P') q := Nat.Coprime.mul_left hcop_P1q hcop_P'q
      set f_mid : ℕ → ℕ := fun a => f₁ a * harmonicBothOpenInd Q' step b₁ b₂ a
      have hf_mid_01 : ∀ x, f_mid x = 0 ∨ f_mid x = 1 := by
        intro x; dsimp only [f_mid]
        have hopen01 : harmonicBothOpenInd Q' step b₁ b₂ x = 0 ∨ harmonicBothOpenInd Q' step b₁ b₂ x = 1 := by
          unfold harmonicBothOpenInd; split_ifs <;> simp
        rcases hf₁_01 x with h1 | h1 <;> rcases hopen01 with h2 | h2 <;> simp [h1, h2]
      have hf_mid_per : ∀ x, f_mid (x % (P₁ * P')) = f_mid x := by
        intro x; dsimp only [f_mid]
        have h1 : f₁ (x % (P₁ * P')) = f₁ x := by
          rw [← hf₁_per (x % (P₁ * P')), Nat.mod_mod_of_dvd x (dvd_mul_right P₁ P'), hf₁_per]
        have h2 : harmonicBothOpenInd Q' step b₁ b₂ (x % (P₁ * P')) =
            harmonicBothOpenInd Q' step b₁ b₂ x := by
          rw [← harmonicBothOpenInd_per Q' step b₁ b₂ (x % (P₁ * P')),
            Nat.mod_mod_of_dvd x (dvd_mul_left P' P₁), harmonicBothOpenInd_per]
        rw [h1, h2]
      have hmaster := single_hit_prime_exact_distribution_master_identity
        (Nat.mul_pos hP₁ hP'_pos) hf_mid_01 hf_mid_per hcop_mid hb
        ⟨hq_pr, hq5, hcop_sq, hgap_q⟩ hsh_q
      have hmul_eq : P₁ * ∏ r ∈ insert q Q', r = (P₁ * P') * q := by
        rw [Finset.prod_insert hq_not_mem]; ring
      have hf_eq : (fun a => f₁ a * harmonicBothOpenInd (insert q Q') step b₁ b₂ a) =
          (fun a => f_mid a * harmonicBothOpenInd {q} step b₁ b₂ a) := by
        funext a; dsimp only [f_mid]; rw [harmonicBothOpenInd_insert_eq_mul, mul_assoc]
      rw [hmul_eq, hf_eq, hmaster.2.1 (fun n => n.descFactorial k)]
      have hstep_sum :
          (∑ a₁ ∈ Finset.range (P₁ * P'),
            ((q - 2 * slidingWindowCount (P₁ * P') L f_mid a₁) *
                (slidingWindowCount (P₁ * P') L f_mid a₁).descFactorial k +
             2 * slidingWindowCount (P₁ * P') L f_mid a₁ *
                (slidingWindowCount (P₁ * P') L f_mid a₁ - 1).descFactorial k)) =
          (q - 2 * k) * ∑ a₁ ∈ Finset.range (P₁ * P'),
            (slidingWindowCount (P₁ * P') L f_mid a₁).descFactorial k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        have hN_le : slidingWindowCount (P₁ * P') L f_mid a₁ ≤ L :=
          slidingWindowCount_le_L_of_01 hf_mid_01 a₁
        exact descFactorial_single_hit_step (by linarith [hmaster.1]) h2k_q
      rw [hstep_sum, ih hQ', Finset.prod_insert hq_not_mem, mul_assoc]
  refine ⟨hfact, fun hk hbase => ?_⟩
  rw [hfact]
  have hprod_le : (∏ q ∈ Q₂, q) ^ (k - 1) * (∏ q ∈ Q₂, (q - 2 * k)) ≤ (∏ q ∈ Q₂, (q - 2)) ^ k := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun q hq =>
      pow_mul_sub_two_mul_le hk (hQ₂ q hq).2.2.2.2.2.1
  calc (P₁ * ∏ q ∈ Q₂, q) ^ (k - 1) *
        ((∏ q ∈ Q₂, (q - 2 * k)) * ∑ a₁ ∈ Finset.range P₁, (slidingWindowCount P₁ L f₁ a₁).descFactorial k)
      = ((∏ q ∈ Q₂, q) ^ (k - 1) * (∏ q ∈ Q₂, (q - 2 * k))) *
          (P₁ ^ (k - 1) * ∑ a₁ ∈ Finset.range P₁, (slidingWindowCount P₁ L f₁ a₁).descFactorial k) := by
        rw [mul_pow]; ring
    _ ≤ (∏ q ∈ Q₂, (q - 2)) ^ k * (L * periodicTotal P₁ f₁) ^ k :=
        Nat.mul_le_mul hprod_le hbase
    _ = (L * periodicTotal P₁ f₁ * ∏ q ∈ Q₂, (q - 2)) ^ k := by rw [← mul_pow, mul_comm]

/-- Private helper: pure-`ℕ` two-term binomial inequality `X^{n - 1} (X + n Y) ≤ (X + Y)^n` for `1 ≤ n`. -/
private theorem nat_binom_two_terms_le (X Y : ℕ) :
    ∀ n : ℕ, 1 ≤ n → X ^ (n - 1) * (X + n * Y) ≤ (X + Y) ^ n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : X ^ (1 + m) ≤ (X + Y) ^ (1 + m) := Nat.pow_le_pow_left (Nat.le_add_right X Y) _
    have hsub1 : 1 + (m + 1) - 1 = 1 + m := by
      rw [show 1 + (m + 1) = (1 + m) + 1 by ring, Nat.add_sub_cancel]
    have hsub0 : 1 + m - 1 = m := by simp
    rw [hsub1]
    have hrew : X ^ (1 + m) * (X + (1 + (m + 1)) * Y) =
        X * (X ^ m * (X + (1 + m) * Y)) + Y * X ^ (1 + m) := by
      have h1m : 1 + m = m + 1 := add_comm 1 m
      rw [h1m, pow_succ]; ring
    rw [hrew]
    rw [hsub0] at ih
    calc X * (X ^ m * (X + (1 + m) * Y)) + Y * X ^ (1 + m)
        ≤ X * (X + Y) ^ (1 + m) + Y * (X + Y) ^ (1 + m) :=
          Nat.add_le_add (Nat.mul_le_mul_left X ih) (Nat.mul_le_mul_left Y hpow)
      _ = (X + Y) ^ (1 + (m + 1)) := by
          rw [show 1 + (m + 1) = (1 + m) + 1 by ring, pow_succ']; ring

/-- Private helper: one-prime pure-`ℕ` Chernoff step inequality. -/
private theorem chernoff_single_hit_step {q L A B n : ℕ}
    (hq2 : 2 ≤ q) (hAB : A ≤ B) (hnL : n ≤ L) (h2n : 2 * n ≤ q) :
    q ^ L * ((q - 2 * n) * (B - A) ^ n * B ^ (L - n) +
        2 * n * (B - A) ^ (n - 1) * B ^ (L - (n - 1))) ≤
      q * (q * B - (q - 2) * A) ^ n * (q * B) ^ (L - n) := by
  rcases n with _ | m
  · simp [mul_pow]; ring_nf; exact le_rfl
  · have hmn : m + 1 ≤ L := hnL
    have hsub1 : L - m = (L - (m + 1)) + 1 := by
      have h1 : (L - (m + 1)) + (m + 1) = L := Nat.sub_add_cancel hmn
      have h2 : (L - (m + 1)) + 1 + m = L := by linarith
      exact (eq_tsub_of_add_eq h2).symm
    have hq_exp : q ^ L = q * q ^ (L - (m + 1)) * q ^ m := by
      have : L = 1 + (L - (m + 1)) + m := by
        have := Nat.sub_add_cancel hmn; linarith
      conv_lhs => rw [this, pow_add, pow_add, pow_one]
    have h1z : ((q - 2 * (m + 1) : ℕ) : ℤ) = (q : ℤ) - 2 * ((m : ℤ) + 1) := by
      rw [Nat.cast_sub h2n]; push_cast; ring
    have hBA_z : ((B - A : ℕ) : ℤ) = (B : ℤ) - (A : ℤ) := Nat.cast_sub hAB
    have hlin : (q - 2 * (m + 1)) * (B - A) + 2 * (m + 1) * B =
        q * (B - A) + (m + 1) * (2 * A) := by
      have hL1 : (((q - 2 * (m + 1)) * (B - A) : ℕ) : ℤ) =
          ((q : ℤ) - 2 * ((m : ℤ) + 1)) * ((B : ℤ) - (A : ℤ)) := by rw [Nat.cast_mul, h1z, hBA_z]
      have hR1 : ((q * (B - A) : ℕ) : ℤ) = (q : ℤ) * ((B : ℤ) - (A : ℤ)) := by rw [Nat.cast_mul, hBA_z]
      have hz : (((q - 2 * (m + 1)) * (B - A) + 2 * (m + 1) * B : ℕ) : ℤ) =
          ((q * (B - A) + (m + 1) * (2 * A) : ℕ) : ℤ) := by
        rw [Nat.cast_add, hL1, Nat.cast_add, hR1]; push_cast; ring
      exact_mod_cast hz
    have hXY : q * B - (q - 2) * A = q * (B - A) + 2 * A := by
      have hqA : (q - 2) * A ≤ q * B := Nat.mul_le_mul (Nat.sub_le q 2) hAB
      have hq2z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub hq2
      have hz : ((q * B - (q - 2) * A : ℕ) : ℤ) = ((q * (B - A) + 2 * A : ℕ) : ℤ) := by
        rw [Nat.cast_sub hqA, Nat.cast_mul, Nat.cast_mul, hq2z, Nat.cast_add, Nat.cast_mul, hBA_z]
        push_cast; ring
      exact_mod_cast hz
    have hinner : q ^ m * ((q - 2 * (m + 1)) * (B - A) ^ (m + 1) + 2 * (m + 1) * B * (B - A) ^ m) ≤
        (q * B - (q - 2) * A) ^ (m + 1) := by
      have hfac : (q - 2 * (m + 1)) * (B - A) ^ (m + 1) + 2 * (m + 1) * B * (B - A) ^ m =
          (B - A) ^ m * ((q - 2 * (m + 1)) * (B - A) + 2 * (m + 1) * B) := by
        rw [pow_succ]; ring
      rw [hfac, hlin, ← mul_assoc, ← mul_pow, hXY]
      have hb2 := nat_binom_two_terms_le (q * (B - A)) (2 * A) (m + 1) (Nat.succ_pos m)
      simpa only [Nat.add_sub_cancel] using hb2
    have hlhs_rew : q ^ L * ((q - 2 * (m + 1)) * (B - A) ^ (m + 1) * B ^ (L - (m + 1)) +
        2 * (m + 1) * (B - A) ^ (m + 1 - 1) * B ^ (L - (m + 1 - 1))) =
        q * (q * B) ^ (L - (m + 1)) *
          (q ^ m * ((q - 2 * (m + 1)) * (B - A) ^ (m + 1) + 2 * (m + 1) * B * (B - A) ^ m)) := by
      rw [Nat.add_sub_cancel, hsub1, pow_succ, hq_exp, mul_pow]; ring
    rw [hlhs_rew]
    calc q * (q * B) ^ (L - (m + 1)) *
          (q ^ m * ((q - 2 * (m + 1)) * (B - A) ^ (m + 1) + 2 * (m + 1) * B * (B - A) ^ m))
        ≤ q * (q * B) ^ (L - (m + 1)) * (q * B - (q - 2) * A) ^ (m + 1) :=
          Nat.mul_le_mul_left _ hinner
      _ = q * (q * B - (q - 2) * A) ^ (m + 1) * (q * B) ^ (L - (m + 1)) := by ring

/-- **`R13.3`:** Pure-`ℕ` Exponential Chernoff Lower-Tail Contraction & Zero-Desert Inheritance:
    For ANY `0/1` `P₁`-periodic base `f₁` (twin wheel `Q₁` OR Gate 4's `(-1, -1)` character channel!)
    and ANY finite set `Q₂` of single-hit primes (`∀ q ∈ Q₂, ∀ d ∈ Ico 1 L, ν(q; d) = 4`),
    with `P₂ = ∏_{Q₂} q` and `Tw₂ = ∏_{Q₂} (q - 2)`:
    1. **Generating-Function Contraction (`∀ A ≤ B`):**
       `P₂^L · ∑_{a < P₁·P₂} (B - A)^{N₁₂(a)} B^{L - N₁₂(a)} ≤ P₂ · ∑_{a₁ < P₁} (B·P₂ - A·Tw₂)^{N₁(a₁)} (B·P₂)^{L - N₁(a₁)}`;
    2. **Lower-Tail Markov Bound (`∀ K ≤ L, A ≤ B`):**
       `P₂^L · (B - A)^K · B^{L - K} · |{a < P₁·P₂ : N₁₂(a) ≤ K}| ≤ P₂ · ∑_{a₁ < P₁} (B·P₂ - A·Tw₂)^{N₁(a₁)} (B·P₂)^{L - N₁(a₁)}`;
    3. **Exponential Zero-Desert Bound (`A = B = 1`):**
       `P₂^L · |S_zero(f₁ · f_{Q₂})| ≤ P₂ · singleHitZeroDesertChernoffNum P₁ L P₂ Tw₂ f₁`;
    4. **Uniform `N_min` Exponential Decay (`∀ a₁ < P₁, N_min ≤ N₁(a₁)`):**
       `P₂^{N_min} · |S_zero(f₁ · f_{Q₂})| ≤ P₁ · P₂ · (P₂ - Tw₂)^{N_min}` (i.e. `|S_zero|/(P₁·P₂) ≤ (1 - ρ₂)^{N_min}`)! -/
theorem single_hit_pure_nat_chernoff_contraction_and_zero_desert_bound
    (Q₂ : Finset ℕ) {P₁ step b₁ b₂ L : ℕ} {f₁ : ℕ → ℕ}
    (hP₁ : 0 < P₁) (hf₁_01 : ∀ x : ℕ, f₁ x = 0 ∨ f₁ x = 1)
    (hf₁_per : ∀ x : ℕ, f₁ (x % P₁) = f₁ x) (hb : b₁ ≤ b₂)
    (hQ₂ : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime P₁ q ∧ Nat.Coprime step q ∧
      ¬ (q ∣ (b₂ - b₁)) ∧
      ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) q d = 4) :
    let P₂ := ∏ q ∈ Q₂, q
    let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let f₁₂ := fun a => f₁ a * harmonicBothOpenInd Q₂ step b₁ b₂ a
    let S_zero := (Finset.range (P₁ * P₂)).filter (fun a => slidingWindowCount (P₁ * P₂) L f₁₂ a = 0)
    (∀ A B : ℕ, A ≤ B →
      P₂ ^ L * (∑ a ∈ Finset.range (P₁ * P₂),
        (B - A) ^ (slidingWindowCount (P₁ * P₂) L f₁₂ a) * B ^ (L - slidingWindowCount (P₁ * P₂) L f₁₂ a)) ≤
      P₂ * (∑ a₁ ∈ Finset.range P₁,
        (B * P₂ - A * Tw₂) ^ (slidingWindowCount P₁ L f₁ a₁) * (B * P₂) ^ (L - slidingWindowCount P₁ L f₁ a₁))) ∧
    (∀ A B K : ℕ, A ≤ B → K ≤ L →
      P₂ ^ L * ((B - A) ^ K * B ^ (L - K) *
        ((Finset.range (P₁ * P₂)).filter (fun a => slidingWindowCount (P₁ * P₂) L f₁₂ a ≤ K)).card) ≤
      P₂ * (∑ a₁ ∈ Finset.range P₁,
        (B * P₂ - A * Tw₂) ^ (slidingWindowCount P₁ L f₁ a₁) * (B * P₂) ^ (L - slidingWindowCount P₁ L f₁ a₁))) ∧
    (P₂ ^ L * S_zero.card ≤ P₂ * singleHitZeroDesertChernoffNum P₁ L P₂ Tw₂ f₁) ∧
    (∀ N_min : ℕ, (∀ a₁ ∈ Finset.range P₁, N_min ≤ slidingWindowCount P₁ L f₁ a₁) →
      P₂ ^ N_min * S_zero.card ≤ P₁ * P₂ * (P₂ - Tw₂) ^ N_min) := by
  dsimp only
  have hgf : ∀ A B : ℕ, A ≤ B →
      (∏ q ∈ Q₂, q) ^ L * (∑ a ∈ Finset.range (P₁ * ∏ q ∈ Q₂, q),
        (B - A) ^ (slidingWindowCount (P₁ * ∏ q ∈ Q₂, q) L (fun a => f₁ a * harmonicBothOpenInd Q₂ step b₁ b₂ a) a) *
          B ^ (L - slidingWindowCount (P₁ * ∏ q ∈ Q₂, q) L (fun a => f₁ a * harmonicBothOpenInd Q₂ step b₁ b₂ a) a)) ≤
      (∏ q ∈ Q₂, q) * (∑ a₁ ∈ Finset.range P₁,
        (B * ∏ q ∈ Q₂, q - A * ∏ q ∈ Q₂, (q - 2)) ^ (slidingWindowCount P₁ L f₁ a₁) *
          (B * ∏ q ∈ Q₂, q) ^ (L - slidingWindowCount P₁ L f₁ a₁)) := by
    induction Q₂ using Finset.induction_on with
    | empty =>
      intro A B _
      simp only [Finset.prod_empty, one_pow, mul_one, one_mul]
      have hopen : ∀ a, harmonicBothOpenInd ∅ step b₁ b₂ a = 1 := fun a => by
        unfold harmonicBothOpenInd; simp
      simp only [hopen, mul_one]; exact le_rfl
    | @insert q Q' hq_not_mem ih =>
      intro A B hAB
      have hQ' : ∀ r ∈ Q', Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime P₁ r ∧ Nat.Coprime step r ∧
          ¬ (r ∣ (b₂ - b₁)) ∧
          ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) r d = 4 :=
        fun r hr => hQ₂ r (Finset.mem_insert_of_mem hr)
      rcases hQ₂ q (Finset.mem_insert_self q Q') with ⟨hq_pr, hq5, hcop_P1q, hcop_sq, hgap_q, hsh_q⟩
      set P' := ∏ r ∈ Q', r
      set Tw' := ∏ r ∈ Q', (r - 2)
      have hP'_pos : 0 < P' := Finset.prod_pos fun r hr => by have := (hQ' r hr).2.1; linarith
      have hcop_P'q : Nat.Coprime P' q := by
        refine Nat.Coprime.prod_left fun r hr => ?_
        have hne : r ≠ q := fun h => hq_not_mem (h ▸ hr)
        exact ((hQ' r hr).1.coprime_iff_not_dvd).mpr (fun hd =>
          hne (((Nat.prime_dvd_prime_iff_eq (hQ' r hr).1 hq_pr).mp hd)))
      have hcop_mid : Nat.Coprime (P₁ * P') q := Nat.Coprime.mul_left hcop_P1q hcop_P'q
      set f_mid : ℕ → ℕ := fun a => f₁ a * harmonicBothOpenInd Q' step b₁ b₂ a
      have hf_mid_01 : ∀ x, f_mid x = 0 ∨ f_mid x = 1 := by
        intro x; dsimp only [f_mid]
        have hopen01 : harmonicBothOpenInd Q' step b₁ b₂ x = 0 ∨ harmonicBothOpenInd Q' step b₁ b₂ x = 1 := by
          unfold harmonicBothOpenInd; split_ifs <;> simp
        rcases hf₁_01 x with h1 | h1 <;> rcases hopen01 with h2 | h2 <;> simp [h1, h2]
      have hf_mid_per : ∀ x, f_mid (x % (P₁ * P')) = f_mid x := by
        intro x; dsimp only [f_mid]
        have h1 : f₁ (x % (P₁ * P')) = f₁ x := by
          rw [← hf₁_per (x % (P₁ * P')), Nat.mod_mod_of_dvd x (dvd_mul_right P₁ P'), hf₁_per]
        have h2 : harmonicBothOpenInd Q' step b₁ b₂ (x % (P₁ * P')) =
            harmonicBothOpenInd Q' step b₁ b₂ x := by
          rw [← harmonicBothOpenInd_per Q' step b₁ b₂ (x % (P₁ * P')),
            Nat.mod_mod_of_dvd x (dvd_mul_left P' P₁), harmonicBothOpenInd_per]
        rw [h1, h2]
      have hmaster := single_hit_prime_exact_distribution_master_identity
        (Nat.mul_pos hP₁ hP'_pos) hf_mid_01 hf_mid_per hcop_mid hb
        ⟨hq_pr, hq5, hcop_sq, hgap_q⟩ hsh_q
      have hmul_eq : P₁ * ∏ r ∈ insert q Q', r = (P₁ * P') * q := by
        rw [Finset.prod_insert hq_not_mem]; ring
      have hf_eq : (fun a => f₁ a * harmonicBothOpenInd (insert q Q') step b₁ b₂ a) =
          (fun a => f_mid a * harmonicBothOpenInd {q} step b₁ b₂ a) := by
        funext a; dsimp only [f_mid]; rw [harmonicBothOpenInd_insert_eq_mul, mul_assoc]
      have hstep_q :
          q ^ L * (∑ a ∈ Finset.range ((P₁ * P') * q),
            (B - A) ^ (slidingWindowCount ((P₁ * P') * q) L (fun a => f_mid a * harmonicBothOpenInd {q} step b₁ b₂ a) a) *
              B ^ (L - slidingWindowCount ((P₁ * P') * q) L (fun a => f_mid a * harmonicBothOpenInd {q} step b₁ b₂ a) a)) ≤
          q * (∑ u ∈ Finset.range (P₁ * P'),
            (q * B - (q - 2) * A) ^ (slidingWindowCount (P₁ * P') L f_mid u) *
              (q * B) ^ (L - slidingWindowCount (P₁ * P') L f_mid u)) := by
        rw [hmaster.2.1 (fun n => (B - A) ^ n * B ^ (L - n)), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        have hNu_le : slidingWindowCount (P₁ * P') L f_mid u ≤ L :=
          slidingWindowCount_le_L_of_01 hf_mid_01 u
        have hq2 : 2 ≤ q := by linarith [hq5]
        have h2Nu : 2 * slidingWindowCount (P₁ * P') L f_mid u ≤ q := by linarith [hNu_le, hmaster.1]
        have hstep_u := chernoff_single_hit_step hq2 hAB hNu_le h2Nu
        simpa only [mul_assoc] using hstep_u
      have hAB' : (q - 2) * A ≤ q * B := Nat.mul_le_mul (Nat.sub_le q 2) hAB
      have hih := ih hQ' ((q - 2) * A) (q * B) hAB'
      rw [hmul_eq, hf_eq, Finset.prod_insert hq_not_mem, Finset.prod_insert hq_not_mem, mul_pow]
      calc q ^ L * P' ^ L * _
          = P' ^ L * (q ^ L * _) := by ring
        _ ≤ P' ^ L * (q * ∑ u ∈ Finset.range (P₁ * P'),
              (q * B - (q - 2) * A) ^ (slidingWindowCount (P₁ * P') L f_mid u) *
                (q * B) ^ (L - slidingWindowCount (P₁ * P') L f_mid u)) :=
            Nat.mul_le_mul_left _ hstep_q
        _ = q * (P' ^ L * ∑ u ∈ Finset.range (P₁ * P'),
              (q * B - (q - 2) * A) ^ (slidingWindowCount (P₁ * P') L f_mid u) *
                (q * B) ^ (L - slidingWindowCount (P₁ * P') L f_mid u)) := by ring
        _ ≤ q * (P' * ∑ a₁ ∈ Finset.range P₁,
              (q * B * P' - (q - 2) * A * Tw') ^ (slidingWindowCount P₁ L f₁ a₁) *
                (q * B * P') ^ (L - slidingWindowCount P₁ L f₁ a₁)) :=
            Nat.mul_le_mul_left q hih
        _ = q * P' * ∑ a₁ ∈ Finset.range P₁,
              (B * (q * P') - A * ((q - 2) * Tw')) ^ (slidingWindowCount P₁ L f₁ a₁) *
                (B * (q * P')) ^ (L - slidingWindowCount P₁ L f₁ a₁) := by
            rw [← mul_assoc]
            congr 1; refine Finset.sum_congr rfl fun a₁ _ => ?_
            have h1 : q * B * P' = B * (q * P') := by ring
            have h2 : (q - 2) * A * Tw' = A * ((q - 2) * Tw') := by ring
            rw [h1, h2]
  have hmarkov : ∀ A B K : ℕ, A ≤ B → K ≤ L →
      (∏ q ∈ Q₂, q) ^ L * ((B - A) ^ K * B ^ (L - K) *
        ((Finset.range (P₁ * ∏ q ∈ Q₂, q)).filter
          (fun a => slidingWindowCount (P₁ * ∏ q ∈ Q₂, q) L (fun a => f₁ a * harmonicBothOpenInd Q₂ step b₁ b₂ a) a ≤ K)).card) ≤
      (∏ q ∈ Q₂, q) * (∑ a₁ ∈ Finset.range P₁,
        (B * ∏ q ∈ Q₂, q - A * ∏ q ∈ Q₂, (q - 2)) ^ (slidingWindowCount P₁ L f₁ a₁) *
          (B * ∏ q ∈ Q₂, q) ^ (L - slidingWindowCount P₁ L f₁ a₁)) := by
    intro A B K hAB hKL
    set P₂ := ∏ q ∈ Q₂, q
    set f₁₂ : ℕ → ℕ := fun a => f₁ a * harmonicBothOpenInd Q₂ step b₁ b₂ a
    set SK := (Finset.range (P₁ * P₂)).filter (fun a => slidingWindowCount (P₁ * P₂) L f₁₂ a ≤ K)
    have hsub : SK ⊆ Finset.range (P₁ * P₂) := Finset.filter_subset _ _
    have hsum_le : (B - A) ^ K * B ^ (L - K) * SK.card ≤
        ∑ a ∈ Finset.range (P₁ * P₂),
          (B - A) ^ (slidingWindowCount (P₁ * P₂) L f₁₂ a) * B ^ (L - slidingWindowCount (P₁ * P₂) L f₁₂ a) := by
      calc (B - A) ^ K * B ^ (L - K) * SK.card
          = ∑ _a ∈ SK, (B - A) ^ K * B ^ (L - K) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ SK, (B - A) ^ (slidingWindowCount (P₁ * P₂) L f₁₂ a) * B ^ (L - slidingWindowCount (P₁ * P₂) L f₁₂ a) := by
            refine Finset.sum_le_sum fun a ha => ?_
            set n := slidingWindowCount (P₁ * P₂) L f₁₂ a
            have hnK : n ≤ K := (Finset.mem_filter.mp ha).2
            have hK_eq : K = n + (K - n) := (Nat.add_sub_of_le hnK).symm
            have hL_eq : L - n = (K - n) + (L - K) := by
              have hsum : (K - n) + (L - K) + n = L := by
                have h1 := Nat.sub_add_cancel hKL
                have h2 := Nat.sub_add_cancel hnK
                linarith
              exact (eq_tsub_of_add_eq hsum).symm
            calc (B - A) ^ K * B ^ (L - K)
                = (B - A) ^ n * ((B - A) ^ (K - n) * B ^ (L - K)) := by
                  conv_lhs => arg 1; rw [hK_eq, pow_add]
                  rw [mul_assoc]
              _ ≤ (B - A) ^ n * (B ^ (K - n) * B ^ (L - K)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le B A) _))
              _ = (B - A) ^ n * B ^ (L - n) := by rw [← pow_add, hL_eq]
        _ ≤ ∑ a ∈ Finset.range (P₁ * P₂),
              (B - A) ^ (slidingWindowCount (P₁ * P₂) L f₁₂ a) * B ^ (L - slidingWindowCount (P₁ * P₂) L f₁₂ a) :=
            Finset.sum_le_sum_of_subset hsub
    exact le_trans (Nat.mul_le_mul_left _ hsum_le) (hgf A B hAB)
  have hzero :
      (∏ q ∈ Q₂, q) ^ L *
        ((Finset.range (P₁ * ∏ q ∈ Q₂, q)).filter
          (fun a => slidingWindowCount (P₁ * ∏ q ∈ Q₂, q) L (fun a => f₁ a * harmonicBothOpenInd Q₂ step b₁ b₂ a) a = 0)).card ≤
      (∏ q ∈ Q₂, q) * singleHitZeroDesertChernoffNum P₁ L (∏ q ∈ Q₂, q) (∏ q ∈ Q₂, (q - 2)) f₁ := by
    have h11 := hgf 1 1 le_rfl
    set P₂ := ∏ q ∈ Q₂, q
    set f₁₂ : ℕ → ℕ := fun a => f₁ a * harmonicBothOpenInd Q₂ step b₁ b₂ a
    have hlhs : (∑ a ∈ Finset.range (P₁ * P₂),
        (1 - 1) ^ (slidingWindowCount (P₁ * P₂) L f₁₂ a) * 1 ^ (L - slidingWindowCount (P₁ * P₂) L f₁₂ a)) =
        ((Finset.range (P₁ * P₂)).filter (fun a => slidingWindowCount (P₁ * P₂) L f₁₂ a = 0)).card := by
      have hterm : ∀ a, (1 - 1) ^ (slidingWindowCount (P₁ * P₂) L f₁₂ a) * 1 ^ (L - slidingWindowCount (P₁ * P₂) L f₁₂ a) =
          if slidingWindowCount (P₁ * P₂) L f₁₂ a = 0 then 1 else 0 := by
        intro a; rw [Nat.sub_self, one_pow, mul_one]
        cases slidingWindowCount (P₁ * P₂) L f₁₂ a <;> simp
      simp only [hterm, Finset.sum_boole, Nat.cast_id]
    rw [hlhs] at h11
    simpa only [one_mul, singleHitZeroDesertChernoffNum] using h11
  refine ⟨hgf, hmarkov, hzero, fun N_min hNmin => ?_⟩
  set P₂ := ∏ q ∈ Q₂, q
  set Tw₂ := ∏ q ∈ Q₂, (q - 2)
  set f₁₂ : ℕ → ℕ := fun a => f₁ a * harmonicBothOpenInd Q₂ step b₁ b₂ a
  set S_zero := (Finset.range (P₁ * P₂)).filter (fun a => slidingWindowCount (P₁ * P₂) L f₁₂ a = 0)
  have hP₂_pos : 0 < P₂ := Finset.prod_pos fun q hq => by have := (hQ₂ q hq).2.1; linarith
  have hNmin_le_L : N_min ≤ L :=
    le_trans (hNmin 0 (Finset.mem_range.mpr hP₁)) (slidingWindowCount_le_L_of_01 hf₁_01 0)
  have hnum_le : singleHitZeroDesertChernoffNum P₁ L P₂ Tw₂ f₁ ≤
      P₁ * ((P₂ - Tw₂) ^ N_min * P₂ ^ (L - N_min)) := by
    unfold singleHitZeroDesertChernoffNum
    calc ∑ a₁ ∈ Finset.range P₁,
          (P₂ - Tw₂) ^ (slidingWindowCount P₁ L f₁ a₁) * P₂ ^ (L - slidingWindowCount P₁ L f₁ a₁)
        ≤ ∑ _a₁ ∈ Finset.range P₁, (P₂ - Tw₂) ^ N_min * P₂ ^ (L - N_min) := by
          refine Finset.sum_le_sum fun a₁ ha₁ => ?_
          set n := slidingWindowCount P₁ L f₁ a₁
          have hle1 : N_min ≤ n := hNmin a₁ ha₁
          have hle2 : n ≤ L := slidingWindowCount_le_L_of_01 hf₁_01 a₁
          have hn_eq : n = N_min + (n - N_min) := (Nat.add_sub_of_le hle1).symm
          have hL_eq : L - N_min = (n - N_min) + (L - n) := by
            have hsum : (n - N_min) + (L - n) + N_min = L := by
              have h1 := Nat.sub_add_cancel hle2
              have h2 := Nat.sub_add_cancel hle1
              linarith
            exact (eq_tsub_of_add_eq hsum).symm
          calc (P₂ - Tw₂) ^ n * P₂ ^ (L - n)
              = (P₂ - Tw₂) ^ N_min * ((P₂ - Tw₂) ^ (n - N_min) * P₂ ^ (L - n)) := by
                conv_lhs => arg 1; rw [hn_eq, pow_add]
                rw [mul_assoc]
            _ ≤ (P₂ - Tw₂) ^ N_min * (P₂ ^ (n - N_min) * P₂ ^ (L - n)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le P₂ Tw₂) _))
            _ = (P₂ - Tw₂) ^ N_min * P₂ ^ (L - N_min) := by rw [← pow_add, hL_eq]
      _ = P₁ * ((P₂ - Tw₂) ^ N_min * P₂ ^ (L - N_min)) := by simp
  have hcomb : P₂ ^ (L - N_min) * (P₂ ^ N_min * S_zero.card) ≤
      P₂ ^ (L - N_min) * (P₁ * P₂ * (P₂ - Tw₂) ^ N_min) := by
    have hL_split : L = (L - N_min) + N_min := (Nat.sub_add_cancel hNmin_le_L).symm
    calc P₂ ^ (L - N_min) * (P₂ ^ N_min * S_zero.card)
        = P₂ ^ L * S_zero.card := by rw [← mul_assoc, ← pow_add, ← hL_split]
      _ ≤ P₂ * singleHitZeroDesertChernoffNum P₁ L P₂ Tw₂ f₁ := hzero
      _ ≤ P₂ * (P₁ * ((P₂ - Tw₂) ^ N_min * P₂ ^ (L - N_min))) := Nat.mul_le_mul_left P₂ hnum_le
      _ = P₂ ^ (L - N_min) * (P₁ * P₂ * (P₂ - Tw₂) ^ N_min) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (pow_pos hP₂_pos (L - N_min))

end


end ExactFlickerTheorem.TwinPrimes.Research.Gate3SingleHitChernoffContraction
