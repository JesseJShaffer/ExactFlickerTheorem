module

public import Operations.ReciprocityRules.ModularComplementRules
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega primeDivisorSupport mem_primeDivisorSupport_iff eDepthExec eDepthExec_mul)
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules (eDepthExec_prime_eq)
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
  (minDiv minDiv_spec minDiv_sq_le_of_lt)
open ExactFlickerTheorem.Operations.ReciprocityRules.ModularComplementRules
  (omcDefect omcDefect_reconstruct_algebra_reciprocity_and_moments)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
  (unique_odd_short_cell_quotient)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (f28_fourth_root_primeFactorsList_extinction f28_fourth_root_bigOmega_extinction)

/-!
# Legendre Reciprocal Wall, `K_q = 2` Pointwise Bound, Multi-Shell Injectivity & Smoothness Bridge
Pure discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous imports, zero nonconstructive choice, zero forbidden tokens):
1. Cross-multiplied `#084` bifurcation wall `hi * (q - 1) ≤ N^2 * q ↔ q ≤ N / 2 + 1`, one-way floor
   corollary, explicit `N = 5, q = 4` floor-tie counterexample, single-block lock `N^2 / u = q - 1`,
   and `#172` near-band half-shell uniqueness;
2. `24-M1` `C_3`-smoothness thresholds: `K_max ≤ C_3` (`∀ N`), sharp `K_max < C_3` (`∀ N ≥ 11`),
   `N = 10` sharpness witness, and automatic `C_3`-smoothness for `q * d ≤ 2 * N`;
3. Prime-free 1-line `Finset.card_le_card` `K_q = 2` bound (`∀ N ≥ 2, 2 * N < 3 * q, q ≤ N`),
   exact odd-cofactor floor identity, and `1 ≤ card ≤ 2`;
4. General `2 * k ≤ m` multi-shell cofactor injectivity (`m = 12, k = 6` and `m = 30, k = 15`)
   plus dual `LPF × GPF` `z = √N` razor (`Ω ≥ 4` empty, `GPF > N ⇒ Ω = 2`);
5. Difference-of-squares geometry (Double Automatic Primality, High-`m` Midpoint Injectivity,
   Near-Owner = Goldbach pair for `2 * (N + 1)`) and pure-`ℚ` `17-M3` Fuss–Catalan contraction.
-/

-- Section 1: Cross-Multiplied `#084` Bifurcation Wall (`T3-1a`)
/-- Inclusive upper endpoint `hi(N) = N^2 + 2 * N = (N + 1)^2 - 1` of `(N^2, (N + 1)^2)`. -/
def legendreShellHi (N : ℕ) : ℕ := N ^ 2 + 2 * N
theorem legendreShellHi_eq_succ_sq_sub_one (N : ℕ) : legendreShellHi N = (N + 1) ^ 2 - 1 := by
  unfold legendreShellHi; exact (Nat.sub_eq_of_eq_add (by ring)).symm
/-- **Exact cross-multiplied `#084` bifurcation wall (`T3-1a`):** exact `↔` for all `N ≥ 1, q ≥ 1`. -/
theorem reciprocal_wall_cross_mul_iff {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) :
    legendreShellHi N * (q - 1) ≤ N ^ 2 * q ↔ q ≤ N / 2 + 1 := by
  rcases q with _ | q'
  · exact False.elim ((by norm_num : ¬ (1 ≤ 0)) hq)
  · unfold legendreShellHi; rw [Nat.add_sub_cancel q' 1]
    have hmul_iff : (N ^ 2 + 2 * N) * q' ≤ N ^ 2 * (q' + 1) ↔ N * (2 * q') ≤ N * N := by
      rw [show (N ^ 2 + 2 * N) * q' = N ^ 2 * q' + N * (2 * q') by ring,
        show N ^ 2 * (q' + 1) = N ^ 2 * q' + N * N by ring]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    have hN_iff : N * (2 * q') ≤ N * N ↔ 2 * q' ≤ N :=
      ⟨fun h => le_of_mul_le_mul_left h (by linarith : 0 < N), fun h => Nat.mul_le_mul_left N h⟩
    have hdiv_iff : 2 * q' ≤ N ↔ q' ≤ N / 2 := by
      rw [mul_comm 2 q', ← Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    exact hmul_iff.trans (hN_iff.trans (hdiv_iff.trans ⟨Nat.succ_le_succ, Nat.le_of_succ_le_succ⟩))
/-- **One-way `#084` floor corollary (`T3-1a`):** for `N ≥ 2, q ≥ 2`, `q ≤ N / 2 + 1 → hi / q ≤ N^2 / (q - 1)`. -/
theorem reciprocal_wall_floor_corollary {N q : ℕ} (hN : 2 ≤ N) (hq : 2 ≤ q) (hle : q ≤ N / 2 + 1) :
    legendreShellHi N / q ≤ N ^ 2 / (q - 1) := by
  have hcross := (reciprocal_wall_cross_mul_iff (by linarith) (by linarith)).mpr hle
  have hqm1_pos : 0 < q - 1 := by have := Nat.sub_add_cancel (by linarith : 1 ≤ q); linarith
  refine (Nat.le_div_iff_mul_le hqm1_pos).mpr (le_of_mul_le_mul_left ?_ (by linarith : 0 < q))
  calc q * (legendreShellHi N / q * (q - 1)) = (q * (legendreShellHi N / q)) * (q - 1) := by ring
    _ ≤ legendreShellHi N * (q - 1) := Nat.mul_le_mul_right (q - 1) (Nat.mul_div_le _ q)
    _ ≤ N ^ 2 * q := hcross
    _ = q * N ^ 2 := by ring
/-- **Explicit `Nat` floor-tie counterexample (`N = 5, q = 4`):** `35 / 4 = 8 ≤ 25 / 3 = 8` yet `4 > 5 / 2 + 1`. -/
theorem reciprocal_wall_floor_tie_counterexample_N5_q4 :
    legendreShellHi 5 / 4 = 8 ∧ 5 ^ 2 / (4 - 1) = 8 ∧ legendreShellHi 5 / 4 ≤ 5 ^ 2 / (4 - 1) ∧
    ¬ (4 ≤ 5 / 2 + 1) ∧ ¬ (legendreShellHi 5 * (4 - 1) ≤ 5 ^ 2 * 4) := by
  unfold legendreShellHi; norm_num
/-- **Single-block `#084` quotient lock (`Q = q - 1`) & defect onset:**
    For `N ≥ 2, q ≥ 2` with `q ≤ N / 2 + 1`, every `q * u ∈ (N^2, hi(N)]` satisfies `N^2 / u = q - 1`. -/
theorem reciprocal_wall_single_block_quotient_and_defect {N q u : ℕ}
    (hN : 2 ≤ N) (hq : 2 ≤ q) (hle : q ≤ N / 2 + 1) (hlo : N ^ 2 < q * u) (hhi : q * u ≤ legendreShellHi N) :
    N ^ 2 / u = q - 1 ∧ q ∣ (N ^ 2 + 1 + omcDefect (N ^ 2 + 1) q) := by
  have hu_pos : 0 < u := by
    by_contra hu0; rw [Nat.eq_zero_of_not_pos hu0, mul_zero] at hlo; exact Nat.not_lt_zero _ hlo
  have hu_le : u ≤ N ^ 2 / (q - 1) :=
    le_trans ((Nat.le_div_iff_mul_le (by linarith : 0 < q)).mpr (by rw [mul_comm]; exact hhi))
      (reciprocal_wall_floor_corollary hN hq hle)
  have hdiv_ge : q - 1 ≤ N ^ 2 / u := (Nat.le_div_iff_mul_le hu_pos).mpr
    (le_trans (Nat.mul_le_mul_left (q - 1) hu_le) (Nat.mul_div_le (N ^ 2) (q - 1)))
  have hdiv_lt : N ^ 2 / u < (q - 1) + 1 := by
    rw [Nat.sub_add_cancel (by linarith : 1 ≤ q)]; exact (Nat.div_lt_iff_lt_mul hu_pos).mpr hlo
  have hmod0 := (omcDefect_reconstruct_algebra_reciprocity_and_moments
    (N := N ^ 2 + 1) (m := q) (a := 0) (b := 0) ∅ (by linarith)).2.1
  rw [Nat.add_mod ((N ^ 2 + 1) % q), Nat.mod_mod, ← Nat.add_mod] at hmod0
  exact ⟨le_antisymm (Nat.lt_succ_iff.mp hdiv_lt) hdiv_ge, Nat.dvd_of_mod_eq_zero hmod0⟩
/-- **Near-band half-shell uniqueness (`#172` weld):**
    Above `N / 2`, any half-shell wave `[L, U]` of width `U - L ≤ N` contains at most one odd multiple `q * u`. -/
theorem near_band_half_shell_unique_odd_cofactor {N q L U u₁ u₂ : ℕ}
    (hq_near : N / 2 < q) (hLU : L ≤ U) (hwidth : U - L ≤ N) (hu1 : u₁ % 2 = 1) (hu2 : u₂ % 2 = 1)
    (h1 : L ≤ q * u₁ ∧ q * u₁ ≤ U) (h2 : L ≤ q * u₂ ∧ q * u₂ ≤ U) : u₁ = u₂ := by
  have hshort : U - L < 2 * q := by
    have := Nat.div_add_mod N 2; have := Nat.mod_lt N (by norm_num : 0 < 2); linarith
  exact unique_odd_short_cell_quotient (lt_of_le_of_lt (Nat.zero_le _) hq_near) hLU hshort hu1 hu2 h1 h2

-- Section 2: `24-M1` `C_3`-Smoothness Thresholds (`T3-1b`)
def isIntCbrt (n c : ℕ) : Prop := c ^ 3 ≤ n ∧ n < (c + 1) ^ 3
def smoothnessKMax (N c3 : ℕ) : ℕ := (2 * N) / (c3 + 1)
theorem isIntCbrt_unique {n c₁ c₂ : ℕ} (h₁ : isIntCbrt n c₁) (h₂ : isIntCbrt n c₂) : c₁ = c₂ :=
  (lt_trichotomy c₁ c₂).elim (fun hlt => by have := Nat.pow_le_pow_left (by linarith : c₁ + 1 ≤ c₂) 3; linarith [h₁.2, h₂.1])
    fun h => h.elim id fun hgt => by have := Nat.pow_le_pow_left (by linarith : c₂ + 1 ≤ c₁) 3; linarith [h₂.2, h₁.1]
theorem isIntCbrt_legendreShellHi_ge_two {N c3 : ℕ} (hN : 2 ≤ N) (hc : isIntCbrt (legendreShellHi N) c3) : 2 ≤ c3 := by
  by_contra hlt; have := Nat.pow_le_pow_left (by linarith : c3 + 1 ≤ 2) 3
  have : 8 ≤ legendreShellHi N := by unfold legendreShellHi; nlinarith
  linarith [hc.2]
/-- **Universal `24-M1` weak smoothness threshold (`T3-1b`):** `K_max(N, C_3) ≤ C_3` for EVERY `N : ℕ`. -/
theorem smoothness_KMax_le_C3 {N c3 : ℕ} (hc : isIntCbrt (legendreShellHi N) c3) :
    smoothnessKMax N c3 ≤ c3 := by
  unfold smoothnessKMax
  have h8 : 8 * N ^ 3 < (N + 1) ^ 4 := by
    have hz : (8 : ℤ) * (N : ℤ) ^ 3 < ((N : ℤ) + 1) ^ 4 := by
      have hsq : (0 : ℤ) ≤ ((N : ℤ) ^ 2 - 2 * (N : ℤ)) ^ 2 := sq_nonneg _
      have hN2 : (0 : ℤ) ≤ (N : ℤ) ^ 2 := sq_nonneg _; have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
      linarith [show ((N : ℤ) + 1) ^ 4 =
        8 * (N : ℤ) ^ 3 + ((N : ℤ) ^ 2 - 2 * (N : ℤ)) ^ 2 + 2 * (N : ℤ) ^ 2 + 4 * (N : ℤ) + 1 by ring]
    exact_mod_cast hz
  have hhi_lt : (N + 1) ^ 2 ≤ (c3 + 1) ^ 3 := by
    have : legendreShellHi N + 1 = (N + 1) ^ 2 := by unfold legendreShellHi; ring
    linarith [hc.2]
  have hpow6 : (2 * N) ^ 3 < ((c3 + 1) ^ 2) ^ 3 :=
    calc (2 * N) ^ 3 = 8 * N ^ 3 := by ring
      _ < (N + 1) ^ 4 := h8
      _ = ((N + 1) ^ 2) ^ 2 := by ring
      _ ≤ ((c3 + 1) ^ 3) ^ 2 := Nat.pow_le_pow_left hhi_lt 2
      _ = ((c3 + 1) ^ 2) ^ 3 := by ring
  have h2N_lt : 2 * N < (c3 + 1) ^ 2 := by
    by_contra hge; have := Nat.pow_le_pow_left (Nat.le_of_not_gt hge) 3; linarith
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos c3)).mpr (by rw [← sq]; exact h2N_lt))
/-- **Sharp `24-M1` strict smoothness threshold (`T3-1b`):** `K_max(N, C_3) < C_3` for EVERY `N ≥ 11`. -/
theorem smoothness_KMax_lt_C3 {N c3 : ℕ} (hN : 11 ≤ N) (hc : isIntCbrt (legendreShellHi N) c3) :
    smoothnessKMax N c3 < c3 := by
  unfold smoothnessKMax
  have hhi_ge : 125 ≤ legendreShellHi N := by unfold legendreShellHi; nlinarith
  have hc5 : 5 ≤ c3 := by by_contra hlt; have := Nat.pow_le_pow_left (by linarith : c3 + 1 ≤ 5) 3; linarith [hc.2]
  have hmul_lt : 4 * (c3 + 1) ^ 3 < (c3 * (c3 + 1)) ^ 2 :=
    calc 4 * (c3 + 1) ^ 3 = (4 * (c3 + 1)) * (c3 + 1) ^ 2 := by ring
      _ < c3 ^ 2 * (c3 + 1) ^ 2 := Nat.mul_lt_mul_of_pos_right (by nlinarith) (pow_pos (Nat.succ_pos c3) 2)
      _ = (c3 * (c3 + 1)) ^ 2 := by ring
  have h4N2_lt : (2 * N) ^ 2 < (c3 * (c3 + 1)) ^ 2 := by
    have : (2 * N) ^ 2 ≤ 4 * legendreShellHi N := by unfold legendreShellHi; nlinarith
    linarith [hc.2]
  have h2N_lt : 2 * N < c3 * (c3 + 1) := by
    by_contra hge; have := Nat.pow_le_pow_left (Nat.le_of_not_gt hge) 2; linarith
  exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos c3)).mpr h2N_lt
theorem smoothness_KMax_sharp_at_N10 : isIntCbrt (legendreShellHi 10) 4 ∧ smoothnessKMax 10 4 = 4 := by
  unfold isIntCbrt legendreShellHi smoothnessKMax; norm_num
/-- **Automatic `C_3`-smoothness corollary (`24-M1`):** `N ≥ 11, q > C_3, q * d ≤ 2 * N → d < C_3`. -/
theorem divisor_lt_C3_of_mul_le_two_N {N c3 q d : ℕ} (hN : 11 ≤ N)
    (hc : isIntCbrt (legendreShellHi N) c3) (hq : c3 < q) (hprod : q * d ≤ 2 * N) :
    d < c3 ∧ ∀ p : ℕ, p ∣ d → 0 < d → p < c3 := by
  have hd_le : d ≤ smoothnessKMax N c3 := (Nat.le_div_iff_mul_le (Nat.succ_pos c3)).mpr
    (by rw [mul_comm]; exact le_trans (Nat.mul_le_mul_right d (by linarith : c3 + 1 ≤ q)) hprod)
  have hd_lt := lt_of_le_of_lt hd_le (smoothness_KMax_lt_C3 hN hc)
  exact ⟨hd_lt, fun p hpd hd_pos => lt_of_le_of_lt (Nat.le_of_dvd hd_pos hpd) hd_lt⟩

-- Section 3: Prime-Free 1-Line `Finset.card_le_card` `K_q = 2` Bound (`T3-1c`)
def isSmoothFree (z n : ℕ) : Prop := ∀ p ∈ Finset.Icc 2 z, Nat.Prime p → ¬ (p ∣ n)
instance instDecidableIsSmoothFree (z n : ℕ) : Decidable (isSmoothFree z n) :=
  inferInstanceAs (Decidable (∀ p ∈ Finset.Icc 2 z, Nat.Prime p → ¬ (p ∣ n)))
theorem isSmoothFree_iff (z n : ℕ) : isSmoothFree z n ↔ ∀ p : ℕ, Nat.Prime p → p ≤ z → ¬ (p ∣ n) :=
  ⟨fun h p hp hpz => h p (Finset.mem_Icc.mpr ⟨hp.two_le, hpz⟩) hp, fun h p hpI hp => h p hp (Finset.mem_Icc.mp hpI).2⟩
def cofactorInterval (N q : ℕ) : Finset ℕ := Finset.Icc (N ^ 2 / q + 1) (legendreShellHi N / q)
def oddCofactorSet (N q : ℕ) : Finset ℕ := (cofactorInterval N q).filter (fun u => u % 2 = 1)
def roughCofactorSet (N c3 q : ℕ) : Finset ℕ := (cofactorInterval N q).filter (fun u => q ≤ u ∧ isSmoothFree c3 u)
theorem mem_cofactorInterval_iff {N q u : ℕ} (hq : 0 < q) :
    u ∈ cofactorInterval N q ↔ N ^ 2 < q * u ∧ q * u ≤ legendreShellHi N := by
  unfold cofactorInterval; rw [Finset.mem_Icc]
  exact ⟨fun ⟨hlo, hhi⟩ => ⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_of_succ_le hlo),
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp hhi⟩,
    fun ⟨hlo, hhi⟩ => ⟨(Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_comm]; exact hlo),
      (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hhi)⟩⟩
private theorem card_odd_Icc_succ (a b : ℕ) :
    ((Finset.Icc (a + 1) b).filter (fun u => u % 2 = 1)).card = (b - a) - (b / 2 - a / 2) := by
  set I := Finset.Icc (a + 1) b; set I_odd := I.filter (fun u => u % 2 = 1); set I_even := I.filter (fun u => u % 2 = 0)
  have hdisj : Disjoint I_odd I_even := Finset.disjoint_left.mpr fun u h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
  have hunion : I_odd ∪ I_even = I := by
    ext u; simp only [I_odd, I_even, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun x => x.1) (fun x => x.1),
      fun hu => (Nat.mod_two_eq_zero_or_one u).elim (fun h0 => Or.inr ⟨hu, h0⟩) (fun h1 => Or.inl ⟨hu, h1⟩)⟩
  have hcard_sum : I_odd.card + I_even.card = b - a := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    change (Finset.Icc (a + 1) b).card = b - a; rw [Nat.card_Icc, Nat.succ_sub_succ]
  have heven_eq : I_even = (Finset.Icc (a / 2 + 1) (b / 2)).image (fun k => 2 * k) := by
    ext u; simp only [I_even, I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]; constructor
    · rintro ⟨⟨hlo, hhi⟩, hmod⟩
      have := Nat.div_add_mod u 2
      exact ⟨u / 2, ⟨(Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr (by linarith),
        (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)⟩, by linarith⟩
    · rintro ⟨k, ⟨hklo, hkhi⟩, rfl⟩
      have := Nat.div_add_mod a 2; have := Nat.mod_lt a (by norm_num : 0 < 2); have := Nat.mul_div_le b 2
      exact ⟨⟨by linarith, by linarith⟩, Nat.mul_mod_right 2 k⟩
  have hcard_even : I_even.card = b / 2 - a / 2 := by
    rw [heven_eq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h),
      Nat.card_Icc, Nat.succ_sub_succ]
  rw [hcard_even] at hcard_sum; exact Nat.eq_sub_of_add_eq hcard_sum
/-- **Exact `raw_le_2N(q)` odd-cofactor floor identity (all `N, q : ℕ`):** -/
theorem oddCofactorSet_card_eq_floor_diff (N q : ℕ) :
    (oddCofactorSet N q).card =
      (legendreShellHi N / q - N ^ 2 / q) - (legendreShellHi N / (2 * q) - N ^ 2 / (2 * q)) := by
  unfold oddCofactorSet cofactorInterval
  rw [card_odd_Icc_succ, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm q 2]
/-- **Prime-free `K_q = 2` subset inclusion (`T3-1c`):** requires NO `Nat.Prime q` hypothesis. -/
theorem roughCofactorSet_subset_oddCofactorSet {N c3 q : ℕ} (hN : 2 ≤ N)
    (hc : isIntCbrt (legendreShellHi N) c3) : roughCofactorSet N c3 q ⊆ oddCofactorSet N q := fun u hu => by
  obtain ⟨huI, _, hrough⟩ := Finset.mem_filter.mp hu
  have hnd2 : ¬ (2 ∣ u) := (isSmoothFree_iff c3 u).mp hrough 2 Nat.prime_two (isIntCbrt_legendreShellHi_ge_two hN hc)
  exact Finset.mem_filter.mpr ⟨huI, (Nat.mod_two_eq_zero_or_one u).resolve_left fun h0 => hnd2 (Nat.dvd_of_mod_eq_zero h0)⟩
/-- **Prime-free 1-line `Finset.card_le_card` `K_q = 2` pointwise bound (`T3-1c`):**
    For ALL `N ≥ 2` and ALL integers `q` with `2 * N < 3 * q` and `q ≤ N` (no primality on `q`). -/
theorem kq2_pointwise_card_le_odd_and_bounds {N c3 q : ℕ} (hN : 2 ≤ N)
    (hc : isIntCbrt (legendreShellHi N) c3) (hlo : 2 * N < 3 * q) (hhi : q ≤ N) :
    (2 * N) / q = 2 ∧ (roughCofactorSet N c3 q).card ≤ (oddCofactorSet N q).card ∧
    1 ≤ (oddCofactorSet N q).card ∧ (oddCofactorSet N q).card ≤ 2 := by
  have hq_pos : 0 < q := by linarith
  have hKq : (2 * N) / q = 2 := le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq_pos).mpr (by linarith)))
    ((Nat.le_div_iff_mul_le hq_pos).mpr (by linarith))
  have hcard_le : (roughCofactorSet N c3 q).card ≤ (oddCofactorSet N q).card :=
    Finset.card_le_card (roughCofactorSet_subset_oddCofactorSet hN hc)
  set a := N ^ 2 / q; set b := legendreShellHi N / q
  have hab2 : a + 2 ≤ b := (Nat.le_div_iff_mul_le hq_pos).mpr (by
    have hqa : q * a ≤ N ^ 2 := Nat.mul_div_le (N ^ 2) q
    change _ ≤ N ^ 2 + 2 * N; linarith [show (a + 2) * q = q * a + 2 * q by ring])
  have hab3 : b ≤ a + 3 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq_pos).mpr (by
    have hdm : q * a + N ^ 2 % q = N ^ 2 := Nat.div_add_mod (N ^ 2) q
    have hmod := Nat.mod_lt (N ^ 2) hq_pos
    change N ^ 2 + 2 * N < _; linarith [show (a + 4) * q = q * a + 4 * q by ring]))
  have hcard_ge1 : 1 ≤ (oddCofactorSet N q).card := Finset.card_pos.mpr <|
    (Nat.mod_two_eq_zero_or_one a).elim
      (fun h0 => ⟨a + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, show a + 1 ≤ b by linarith⟩, by rw [Nat.add_mod, h0]⟩⟩)
      (fun h1 => ⟨a + 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨show a + 1 ≤ a + 2 by linarith, hab2⟩, by rw [Nat.add_mod, h1]⟩⟩)
  have hcard_le2 : (oddCofactorSet N q).card ≤ 2 := by
    have hEq : (oddCofactorSet N q).card = (b - a) - (b / 2 - a / 2) := card_odd_Icc_succ a b
    have hdiv_step : a / 2 + 1 ≤ b / 2 := by
      have h1 : (a + 2) / 2 ≤ b / 2 := Nat.div_le_div_right hab2
      have h2 : (a + 2) / 2 = a / 2 + 1 := by rw [show a + 2 = a + 1 * 2 by ring, Nat.add_mul_div_right a 1 (by norm_num : 0 < 2)]
      linarith
    have hsub1 : b - a ≤ 3 := Nat.sub_le_of_le_add (by linarith)
    have hsub2 : 1 ≤ b / 2 - a / 2 := by have := Nat.sub_add_cancel (by linarith : a / 2 ≤ b / 2); linarith
    rw [hEq]; exact Nat.sub_le_of_le_add (by linarith)
  exact ⟨hKq, hcard_le, hcard_ge1, hcard_le2⟩

-- Section 4: General `2 * k ≤ m` Multi-Shell Cofactor Injectivity & `z = √N` Razor
private theorem dvd_sub_of_mod_eq_local {x y m : ℕ} (hxy : x ≤ y) (hmod : x % m = y % m) : m ∣ (y - x) := by
  refine ⟨y / m - x / m, ?_⟩
  have h1 := Nat.div_add_mod x m; have h2 := Nat.div_add_mod y m
  rw [Nat.mul_sub_left_distrib]; apply Nat.sub_eq_of_eq_add
  have := Nat.sub_add_cancel (Nat.mul_le_mul_left m (@Nat.div_le_div_right x y m hxy)); rw [hmod] at h1; linarith
/-- **General `2 * k ≤ m` Multi-Shell Cofactor Exclusion (`R7.9` / `47-M1a`):** -/
theorem multishell_cofactor_two_sources_false {N m k q₁ q₂ u : ℕ}
    (_hm : 2 ≤ m) (_hk : 1 ≤ k) (h2km : 2 * k ≤ m)
    (hq12 : q₁ < q₂) (hq2u : q₂ ≤ u) (hdvd : m ∣ (q₂ - q₁))
    (h1_lo : N ^ 2 < q₁ * u) (h2_hi : q₂ * u < (N + k) ^ 2) : False := by
  have hm_le : m ≤ q₂ - q₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hq12) hdvd
  have hq1m : q₁ + m ≤ q₂ := by have := Nat.sub_add_cancel (le_of_lt hq12); linarith
  rcases le_or_gt u (N + k) with hule | hugt
  · have hq1k : q₁ + k ≤ N := by linarith
    have hprod_le : q₁ * u ≤ q₁ * (N + k) := Nat.mul_le_mul_left q₁ hule
    have hsq_le : q₁ * (N + k) + k ^ 2 ≤ N ^ 2 :=
      calc q₁ * (N + k) + k ^ 2 = q₁ * N + k * (q₁ + k) := by ring
        _ ≤ q₁ * N + k * N := Nat.add_le_add_left (Nat.mul_le_mul_left k hq1k) (q₁ * N)
        _ = (q₁ + k) * N := by ring
        _ ≤ N * N := Nat.mul_le_mul_right N hq1k
        _ = N ^ 2 := by ring
    nlinarith
  · have hdiff : q₁ * u + m * u ≤ q₂ * u :=
      calc q₁ * u + m * u = (q₁ + m) * u := by ring
        _ ≤ q₂ * u := Nat.mul_le_mul_right u hq1m
    have hmu : 2 * k * (N + k + 1) ≤ m * u := Nat.mul_le_mul h2km hugt
    nlinarith [show (N + k) ^ 2 = N ^ 2 + 2 * k * N + k ^ 2 by ring,
      show 2 * k * (N + k + 1) = 2 * k * N + 2 * k ^ 2 + 2 * k by ring]
/-- **General `2 * k ≤ m` Multi-Shell Cofactor Injectivity (equality form on any `mod m` rail):** -/
theorem multishell_cofactor_injectivity {N m k q₁ q₂ u : ℕ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (h2km : 2 * k ≤ m) (hmod : q₁ % m = q₂ % m) (hq1u : q₁ ≤ u) (hq2u : q₂ ≤ u)
    (h1_lo : N ^ 2 < q₁ * u) (h1_hi : q₁ * u < (N + k) ^ 2)
    (h2_lo : N ^ 2 < q₂ * u) (h2_hi : q₂ * u < (N + k) ^ 2) : q₁ = q₂ :=
  (lt_trichotomy q₁ q₂).elim
    (fun hlt => False.elim (multishell_cofactor_two_sources_false hm hk h2km hlt hq2u
      (dvd_sub_of_mod_eq_local (le_of_lt hlt) hmod) h1_lo h2_hi))
    fun h => h.elim id fun hgt => False.elim (multishell_cofactor_two_sources_false hm hk h2km hgt hq1u
      (dvd_sub_of_mod_eq_local (le_of_lt hgt) hmod.symm) h2_lo h1_hi)
theorem multishell_cofactor_injectivity_mod12_k6 {N q₁ q₂ u : ℕ}
    (hmod : q₁ % 12 = q₂ % 12) (hq1u : q₁ ≤ u) (hq2u : q₂ ≤ u)
    (h1_lo : N ^ 2 < q₁ * u) (h1_hi : q₁ * u < (N + 6) ^ 2)
    (h2_lo : N ^ 2 < q₂ * u) (h2_hi : q₂ * u < (N + 6) ^ 2) : q₁ = q₂ :=
  multishell_cofactor_injectivity (by norm_num) (by norm_num) (by norm_num) hmod hq1u hq2u h1_lo h1_hi h2_lo h2_hi
theorem multishell_cofactor_injectivity_mod30_k15 {N q₁ q₂ u : ℕ}
    (hmod : q₁ % 30 = q₂ % 30) (hq1u : q₁ ≤ u) (hq2u : q₂ ≤ u)
    (h1_lo : N ^ 2 < q₁ * u) (h1_hi : q₁ * u < (N + 15) ^ 2)
    (h2_lo : N ^ 2 < q₂ * u) (h2_hi : q₂ * u < (N + 15) ^ 2) : q₁ = q₂ :=
  multishell_cofactor_injectivity (by norm_num) (by norm_num) (by norm_num) hmod hq1u hq2u h1_lo h1_hi h2_lo h2_hi
theorem legendre_fourthRoot_pow4_gt_hi (N : ℕ) : legendreShellHi N < (Nat.sqrt N + 1) ^ 4 := by
  have h1 : (N + 1) ^ 2 ≤ ((Nat.sqrt N + 1) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left (show N + 1 ≤ (Nat.sqrt N + 1) ^ 2 by rw [sq]; exact Nat.succ_le_of_lt (Nat.lt_succ_sqrt N)) 2
  have h3 : legendreShellHi N + 1 = (N + 1) ^ 2 := by unfold legendreShellHi; ring
  linarith [show ((Nat.sqrt N + 1) ^ 2) ^ 2 = (Nat.sqrt N + 1) ^ 4 by ring]
private theorem bigOmega_prime_mul_prime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    bigOmega (p * q) = 2 ∧ (p * q).primeFactorsList.length = 2 := by
  have hlen : (p * q).primeFactorsList.length = 2 := by
    rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
      List.length_append, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]; rfl
  have hsupp : primeDivisorSupport (p * q) = {p, q} := by
    ext r; rw [mem_primeDivisorSupport_iff (Nat.mul_pos hp.pos hq.pos), Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hr, hd⟩ => (hr.dvd_mul.mp hd).elim
        (fun hdp => Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp hdp))
        (fun hdq => Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hdq)),
      fun h => h.elim (fun e => e.symm ▸ ⟨hp, dvd_mul_right p q⟩) (fun e => e.symm ▸ ⟨hq, dvd_mul_left q p⟩)⟩
  have hbo : bigOmega (p * q) = 2 := by
    unfold bigOmega; rw [hsupp]
    by_cases hpq : p = q
    · subst hpq
      have hpair : ({p, p} : Finset ℕ) = {p} := by ext r; simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
      rw [hpair, Finset.sum_singleton, eDepthExec_mul hp.pos hp.pos hp, eDepthExec_prime_eq hp hp]
      simp
    · rw [Finset.sum_pair hpq, eDepthExec_mul hp.pos hq.pos hp, eDepthExec_mul hp.pos hq.pos hq,
        eDepthExec_prime_eq hp hp, eDepthExec_prime_eq hq hp, eDepthExec_prime_eq hp hq,
        eDepthExec_prime_eq hq hq]
      simp [hpq, Ne.symm hpq]
  exact ⟨hbo, hlen⟩
/-- **Dual `LPF × GPF` `z = √N` Razor (`Ω ≥ 4` Empty & `GPF > N ⇒ Ω = 2`):** -/
theorem fourthRoot_razor_omega_le_three_and_gpf_semiprime {N x : ℕ}
    (hx_pos : 1 ≤ x) (hx_hi : x ≤ legendreShellHi N) (hrough : isSmoothFree (Nat.sqrt N) x) :
    x.primeFactorsList.length ≤ 3 ∧ bigOmega x ≤ 3 ∧
    (¬ Nat.Prime x → ∀ P : ℕ, Nat.Prime P → N < P → P ∣ x →
      ∃ m : ℕ, Nat.Prime m ∧ x = P * m ∧ bigOmega x = 2 ∧ x.primeFactorsList.length = 2) := by
  have hlt4 := lt_of_le_of_lt hx_hi (legendre_fourthRoot_pow4_gt_hi N)
  have hrough' : ∀ p : ℕ, Nat.Prime p → p ∣ x → Nat.sqrt N + 1 ≤ p := fun p hp hpd => by
    by_contra hle; exact (isSmoothFree_iff (Nat.sqrt N) x).mp hrough p hp (Nat.le_of_lt_succ (Nat.lt_of_not_ge hle)) hpd
  refine ⟨f28_fourth_root_primeFactorsList_extinction hx_pos hlt4 le_rfl hrough',
    f28_fourth_root_bigOmega_extinction hx_pos hlt4 le_rfl hrough', fun hnp P hP hPN hPx => ?_⟩
  obtain ⟨m, rfl⟩ := hPx
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m'
    · rw [mul_zero] at hx_pos; exact False.elim ((by norm_num : ¬ (1 ≤ 0)) hx_pos)
    · rw [Nat.zero_add, mul_one] at hnp; exact False.elim (hnp hP)
    · exact Nat.le_add_left 2 m'
  have hm_prime : Nat.Prime m := by
    by_contra hm_np; obtain ⟨_, hd_le, hd_dvd, hd_pr, _⟩ := minDiv_spec hm2
    have hsq_m := minDiv_sq_le_of_lt hm2 ((eq_or_lt_of_le hd_le).elim (fun e => False.elim (hm_np (e ▸ hd_pr))) id)
    have hd_ge := hrough' (minDiv m) hd_pr (dvd_mul_of_dvd_right hd_dvd P)
    have hm_ge : N + 1 ≤ m := le_trans (Nat.succ_le_of_lt (Nat.lt_succ_sqrt N)) (le_trans (Nat.mul_le_mul hd_ge hd_ge) hsq_m)
    have hprod_ge : (N + 1) ^ 2 ≤ P * m := (by ring : (N + 1) * (N + 1) = (N + 1) ^ 2) ▸ Nat.mul_le_mul hPN hm_ge
    have : legendreShellHi N + 1 = (N + 1) ^ 2 := by unfold legendreShellHi; ring
    linarith
  obtain ⟨hbo2, hlen2⟩ := bigOmega_prime_mul_prime hP hm_prime
  exact ⟨m, hm_prime, rfl, hbo2, hlen2⟩

-- Section 5: Difference-of-Squares Geometry & Pure-`ℚ` `17-M3` Contraction
private theorem prime_of_rough_mul_lt_cube {c3 a b : ℕ} (ha2 : 2 ≤ a) (hb : c3 < b)
    (hr : isSmoothFree c3 a) (hprod : a * b < (c3 + 1) ^ 3) : Nat.Prime a := by
  by_contra hnp; obtain ⟨_, hd_le, hd_dvd, hd_pr, _⟩ := minDiv_spec ha2
  have hsq := minDiv_sq_le_of_lt ha2 ((eq_or_lt_of_le hd_le).elim (fun e => False.elim (hnp (e ▸ hd_pr))) id)
  have hd_gt : c3 + 1 ≤ minDiv a := by
    by_contra hle; exact (isSmoothFree_iff c3 a).mp hr _ hd_pr (Nat.le_of_lt_succ (Nat.lt_of_not_ge hle)) hd_dvd
  have hcube : (c3 + 1) ^ 3 ≤ a * b :=
    calc (c3 + 1) ^ 3 = ((c3 + 1) * (c3 + 1)) * (c3 + 1) := by ring
      _ ≤ (minDiv a * minDiv a) * b := Nat.mul_le_mul (Nat.mul_le_mul hd_gt hd_gt) hb
      _ ≤ a * b := Nat.mul_le_mul_right b hsq
  linarith
/-- **Double Automatic Primality on `(m - h)(m + h) = m^2 - h^2 ∈ (N^2, (N+1)^2)`:** -/
theorem double_automatic_primality {N c3 m h : ℕ}
    (hc1 : 1 ≤ c3) (hc2 : legendreShellHi N < (c3 + 1) ^ 3)
    (hgt : c3 < m - h) (hprod_hi : (m - h) * (m + h) ≤ legendreShellHi N)
    (hr1 : isSmoothFree c3 (m - h)) (hr2 : isSmoothFree c3 (m + h)) :
    (m - h) * (m + h) = m ^ 2 - h ^ 2 ∧ Nat.Prime (m - h) ∧ Nat.Prime (m + h) := by
  have hle_hm : h ≤ m := by
    by_contra hgt_hm; rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_ge hgt_hm))] at hgt; exact Nat.not_lt_zero c3 hgt
  have hdiff_sq : (m - h) * (m + h) = m ^ 2 - h ^ 2 := by
    have hmh := Nat.sub_add_cancel hle_hm
    exact (Nat.sub_eq_of_eq_add (calc m ^ 2 = ((m - h) + h) ^ 2 := by rw [hmh]
      _ = (m - h) * ((m - h) + h + h) + h ^ 2 := by ring
      _ = (m - h) * (m + h) + h ^ 2 := by rw [hmh])).symm
  have hmh_le : m - h ≤ m + h := le_trans (Nat.sub_le m h) (Nat.le_add_right m h)
  have hlt_c := lt_of_le_of_lt hprod_hi hc2
  exact ⟨hdiff_sq,
    prime_of_rough_mul_lt_cube (by linarith) (lt_of_lt_of_le hgt hmh_le) hr1 hlt_c,
    prime_of_rough_mul_lt_cube (by linarith) hgt hr2 (by rw [mul_comm]; exact hlt_c)⟩
/-- **High-`m` Midpoint Injectivity:** if `m^2 ≥ 2 * N^2 + 2 * N + 1`, at most one `h` puts `m^2 - h^2 ∈ (N^2, (N+1)^2)`. -/
theorem high_m_midpoint_injectivity {N m h₁ h₂ : ℕ}
    (hm : 2 * N ^ 2 + 2 * N + 1 ≤ m ^ 2)
    (h1_lo : N ^ 2 < m ^ 2 - h₁ ^ 2) (h1_hi : m ^ 2 - h₁ ^ 2 < (N + 1) ^ 2)
    (h2_lo : N ^ 2 < m ^ 2 - h₂ ^ 2) (h2_hi : m ^ 2 - h₂ ^ 2 < (N + 1) ^ 2) : h₁ = h₂ := by
  have hle_m : ∀ {h : ℕ}, N ^ 2 < m ^ 2 - h ^ 2 → h ^ 2 ≤ m ^ 2 := fun {h} hlo => by
    by_contra hgt; rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_ge hgt))] at hlo; exact Nat.not_lt_zero _ hlo
  have hgt_N : ∀ {h : ℕ}, N ^ 2 < m ^ 2 - h ^ 2 → m ^ 2 - h ^ 2 < (N + 1) ^ 2 → N + 1 ≤ h := fun {h} hlo hhi => by
    have := Nat.sub_add_cancel (hle_m hlo); have hN2_lt : N ^ 2 < h ^ 2 := by linarith [show (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 by ring]
    by_contra hle; have := Nat.pow_le_pow_left (Nat.le_of_lt_succ (Nat.lt_of_not_ge hle)) 2; linarith
  have haux : ∀ a b : ℕ, a < b → N ^ 2 < m ^ 2 - a ^ 2 → m ^ 2 - a ^ 2 < (N + 1) ^ 2 →
      N ^ 2 < m ^ 2 - b ^ 2 → False := fun a b hab ha_lo ha_hi hb_lo => by
    have haN := hgt_N ha_lo ha_hi; have := Nat.sub_add_cancel (hle_m ha_lo); have := Nat.sub_add_cancel (hle_m hb_lo)
    have hb2_ge : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
    linarith [show (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 by ring, show (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 by ring]
  exact (lt_trichotomy h₁ h₂).elim (fun h => False.elim (haux h₁ h₂ h h1_lo h1_hi h2_lo))
    fun h => h.elim id fun h => False.elim (haux h₂ h₁ h h2_lo h2_hi h1_lo)
/-- **Near-Owner = Goldbach Pair for `2 * (N + 1)`:**
    For `q ≤ N, q % 2 = 1, (N + 1 - q)^2 ≤ 2 * q`, the unique odd cofactor `u` with `q * u ∈ (N^2, (N+1)^2)`
    is `u = 2 * (N + 1) - q`, giving `q + u = 2 * (N + 1)` and `q * u + (N + 1 - q)^2 = (N + 1)^2`. -/
theorem near_owner_goldbach_pair_unique {N q : ℕ} (hqN : q ≤ N)
    (hq_odd : q % 2 = 1) (hnear : (N + 1 - q) ^ 2 ≤ 2 * q) :
    let u₀ := 2 * (N + 1) - q
    N + 2 ≤ u₀ ∧ q + u₀ = 2 * (N + 1) ∧ q * u₀ + (N + 1 - q) ^ 2 = (N + 1) ^ 2 ∧
    N ^ 2 < q * u₀ ∧ q * u₀ < (N + 1) ^ 2 ∧
    (∀ u : ℕ, N + 2 ≤ u → (q + u = 2 * (N + 1) ↔ N + 1 - q = u - (N + 1))) ∧
    (∀ u : ℕ, u % 2 = 1 → N ^ 2 < q * u → q * u < (N + 1) ^ 2 → u = u₀ ∧ q + u = 2 * (N + 1)) := by
  dsimp only; set d := N + 1 - q; set u₀ := 2 * (N + 1) - q; change d ^ 2 ≤ 2 * q at hnear
  have hd_add : q + d = N + 1 := by have h : d + q = N + 1 := Nat.sub_add_cancel (by linarith : q ≤ N + 1); linarith
  have hd_pos : 1 ≤ d := by linarith
  have hu0_add : q + u₀ = 2 * (N + 1) := by have h : u₀ + q = 2 * (N + 1) := Nat.sub_add_cancel (by linarith : q ≤ 2 * (N + 1)); linarith
  have hpin : q * u₀ + d ^ 2 = (N + 1) ^ 2 := by
    rw [show u₀ = N + 1 + d by linarith]
    calc q * (N + 1 + d) + d ^ 2 = q * (q + d + d) + d ^ 2 := by rw [← hd_add]
      _ = (q + d) ^ 2 := by ring
      _ = (N + 1) ^ 2 := by rw [hd_add]
  have hu0_odd : u₀ % 2 = 1 := by
    have hm := congrArg (· % 2) hu0_add; rw [Nat.add_mod, hq_odd, Nat.mul_mod_right] at hm
    exact (Nat.mod_two_eq_zero_or_one u₀).resolve_left fun h0 => by rw [h0] at hm; norm_num at hm
  have hodd_step : ∀ a b : ℕ, a % 2 = 1 → b % 2 = 1 → a < b → a + 2 ≤ b := fun a b ha hb hab =>
    (eq_or_lt_of_le (Nat.succ_le_of_lt hab)).elim
      (fun heq => by have hm := congrArg (· % 2) (Nat.add_one a ▸ heq); rw [Nat.add_mod, ha, hb] at hm; norm_num at hm) Nat.succ_le_of_lt
  refine ⟨by linarith, hu0_add, hpin, by linarith [show (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 by ring],
    by have hd1 : 1 ≤ d ^ 2 := by nlinarith
       linarith,
    fun u hu => by have := Nat.sub_add_cancel (by linarith : N + 1 ≤ u); exact ⟨fun h => by linarith, fun h => by linarith⟩,
    fun u hu_odd hu_lo hu_hi => ?_⟩
  have heq : u = u₀ := (lt_trichotomy u u₀).elim
    (fun hlt => False.elim (by
      have hmul : q * u + 2 * q ≤ q * u₀ := (by ring : q * (u + 2) = q * u + 2 * q) ▸
        Nat.mul_le_mul_left q (hodd_step u u₀ hu_odd hu0_odd hlt)
      have hd_sq : 2 * d ≤ d ^ 2 + 1 := by
        exact_mod_cast (by nlinarith [sq_nonneg ((d : ℤ) - 1)] : (2 : ℤ) * (d : ℤ) ≤ (d : ℤ) ^ 2 + 1)
      linarith [show (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 by ring]))
    fun h => h.elim id fun hgt => False.elim (by
      have hmul : q * u₀ + 2 * q ≤ q * u := (by ring : q * (u₀ + 2) = q * u₀ + 2 * q) ▸
        Nat.mul_le_mul_left q (hodd_step u₀ u hu0_odd hu_odd hgt)
      linarith)
  exact ⟨heq, heq ▸ hu0_add⟩
/-- Exact `17-M3` ternary Fuss–Catalan coefficient, rational term, and contraction ratio `ρ = (27/4)*|c|*t^2`. -/
def fussCatalanCoeff (n : ℕ) : ℕ := Nat.choose (3 * n) n / (2 * n + 1)
def fussCatalanTermQ (t c : ℚ) (n : ℕ) : ℚ := (fussCatalanCoeff n : ℚ) * c ^ n * t ^ (2 * n + 1)
def fussCatalanRatioQ (t c : ℚ) : ℚ := (27 / 4 : ℚ) * |c| * t ^ 2
private theorem fussCatalanCoeff_mul_factorials (n : ℕ) :
    fussCatalanCoeff n * Nat.factorial n * Nat.factorial (2 * n + 1) = Nat.factorial (3 * n) := by
  have hdvd : (2 * n + 1) ∣ Nat.choose (3 * n) n := by
    cases n with
    | zero => exact dvd_refl 1
    | succ k =>
      have hch := Nat.choose_succ_right_eq (3 * (k + 1)) k
      rw [show 3 * (k + 1) - k = 2 * k + 3 from Nat.sub_eq_of_eq_add (by ring)] at hch
      have hsub : (2 * k + 3) * (Nat.choose (3 * (k + 1)) (k + 1) - 2 * Nat.choose (3 * (k + 1)) k) =
          Nat.choose (3 * (k + 1)) (k + 1) := by
        have hmul2 : (2 * k + 3) * (2 * Nat.choose (3 * (k + 1)) k) =
            (2 * k + 2) * Nat.choose (3 * (k + 1)) (k + 1) :=
          calc (2 * k + 3) * (2 * Nat.choose (3 * (k + 1)) k)
              = 2 * (Nat.choose (3 * (k + 1)) k * (2 * k + 3)) := by ring
            _ = 2 * (Nat.choose (3 * (k + 1)) (k + 1) * (k + 1)) := by rw [← hch]
            _ = (2 * k + 2) * Nat.choose (3 * (k + 1)) (k + 1) := by ring
        rw [Nat.mul_sub_left_distrib, hmul2]; exact Nat.sub_eq_of_eq_add (by ring)
      exact ⟨_, by simpa only [show 2 * (k + 1) + 1 = 2 * k + 3 by ring] using hsub.symm⟩
  have hmul : (2 * n + 1) * fussCatalanCoeff n = Nat.choose (3 * n) n := Nat.mul_div_cancel' hdvd
  have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by linarith)
  rw [show 3 * n - n = 2 * n from Nat.sub_eq_of_eq_add (by ring), ← hmul] at hch; rw [Nat.factorial_succ]
  linarith [hch, show fussCatalanCoeff n * Nat.factorial n * ((2 * n + 1) * Nat.factorial (2 * n)) =
    (2 * n + 1) * fussCatalanCoeff n * Nat.factorial n * Nat.factorial (2 * n) by ring]
/-- **Exact pure-`ℚ` `17-M3` Fuss–Catalan ratio identity and strict `< 27 / 4` step bound:** -/
theorem fussCatalanCoeff_succ_ratio_and_lt_rat (n : ℕ) :
    (fussCatalanCoeff (n + 1) : ℚ) * (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 3) =
      (fussCatalanCoeff n : ℚ) * 3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) ∧
    (fussCatalanCoeff (n + 1) : ℚ) < (27 / 4 : ℚ) * (fussCatalanCoeff n : ℚ) := by
  have hnat : fussCatalanCoeff (n + 1) * (2 * n + 2) * (2 * n + 3) =
      fussCatalanCoeff n * 3 * (3 * n + 1) * (3 * n + 2) := by
    let M := (n + 1) * Nat.factorial n * Nat.factorial (2 * n + 1)
    have hM : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.factorial_pos n)) (Nat.factorial_pos _)
    have h1 := fussCatalanCoeff_mul_factorials (n + 1)
    rw [Nat.factorial_succ n, show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring, Nat.factorial_succ,
      show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ] at h1
    have h2 : Nat.factorial (3 * (n + 1)) = (3 * n + 3) * (3 * n + 2) * (3 * n + 1) * Nat.factorial (3 * n) := by
      rw [show 3 * (n + 1) = (3 * n + 2) + 1 by ring, Nat.factorial_succ, show 3 * n + 2 = (3 * n + 1) + 1 by ring,
        Nat.factorial_succ, show 3 * n + 1 = (3 * n) + 1 by ring, Nat.factorial_succ]; ring
    rw [← fussCatalanCoeff_mul_factorials n] at h2
    have hcalc : fussCatalanCoeff (n + 1) * (2 * n + 2) * (2 * n + 3) * M =
        fussCatalanCoeff n * 3 * (3 * n + 1) * (3 * n + 2) * M :=
      calc fussCatalanCoeff (n + 1) * (2 * n + 2) * (2 * n + 3) * M
          = fussCatalanCoeff (n + 1) * ((n + 1) * Nat.factorial n) *
              ((2 * n + 2 + 1) * ((2 * n + 1 + 1) * Nat.factorial (2 * n + 1))) := by dsimp only [M]; ring
        _ = Nat.factorial (3 * (n + 1)) := h1
        _ = fussCatalanCoeff n * 3 * (3 * n + 1) * (3 * n + 2) * M := by rw [h2]; dsimp only [M]; ring
    exact Nat.eq_of_mul_eq_mul_right hM hcalc
  have hrat : (fussCatalanCoeff (n + 1) : ℚ) * (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 3) =
      (fussCatalanCoeff n : ℚ) * 3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) := by exact_mod_cast hnat
  have hdiff : ((27 / 4 : ℚ) * (fussCatalanCoeff n : ℚ) - (fussCatalanCoeff (n + 1) : ℚ)) *
      ((2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 3)) = (fussCatalanCoeff n : ℚ) * ((81 / 2 : ℚ) * (n : ℚ) + (69 / 2 : ℚ)) := by
    rw [sub_mul, ← mul_assoc (fussCatalanCoeff (n + 1) : ℚ), hrat]; ring
  have hfc_pos : 0 < fussCatalanCoeff n := by
    by_contra h; have hf := fussCatalanCoeff_mul_factorials n
    rw [Nat.eq_zero_of_not_pos h, zero_mul, zero_mul] at hf; exact Nat.ne_of_lt (Nat.factorial_pos _) hf
  have hn_nn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  have hpos : (0 : ℚ) < (fussCatalanCoeff n : ℚ) := Nat.cast_pos.mpr hfc_pos
  have hden : (0 : ℚ) < (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 3) := mul_pos (by linarith) (by linarith)
  have hrhs : (0 : ℚ) < (fussCatalanCoeff n : ℚ) * ((81 / 2 : ℚ) * (n : ℚ) + (69 / 2 : ℚ)) := mul_pos hpos (by linarith)
  exact ⟨hrat, by nlinarith⟩
/-- **Pure-`ℚ` `17-M3` Fuss–Catalan Cubic Contraction Criterion (`ρ = (27 / 4) * |c| * t^2 < 1`):** -/
theorem fussCatalan_cubic_contraction_rat {t c : ℚ} (hρ : fussCatalanRatioQ t c < 1) (m K : ℕ) :
    (∀ n : ℕ, |fussCatalanTermQ t c (n + 1)| ≤ fussCatalanRatioQ t c * |fussCatalanTermQ t c n|) ∧
    (∀ k : ℕ, |fussCatalanTermQ t c (k + m)| ≤ |fussCatalanTermQ t c m| * (fussCatalanRatioQ t c) ^ k) ∧
    (∑ k ∈ Finset.range K, |fussCatalanTermQ t c (k + m)|) ≤ |fussCatalanTermQ t c m| / (1 - fussCatalanRatioQ t c) ∧
    (1 < fussCatalanRatioQ (1 / 2) 1 ∧ fussCatalanRatioQ (1 / 2) 1 = 27 / 16) := by
  have hρ_nn : 0 ≤ fussCatalanRatioQ t c := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg c)) (sq_nonneg t)
  have hstep : ∀ n : ℕ, |fussCatalanTermQ t c (n + 1)| ≤ fussCatalanRatioQ t c * |fussCatalanTermQ t c n| := fun n => by
    unfold fussCatalanTermQ fussCatalanRatioQ
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) _), abs_pow, abs_pow, abs_pow, abs_pow,
      pow_succ', show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add, sq_abs]
    have hfac_nn : 0 ≤ |c| * t ^ 2 * |c| ^ n * |t| ^ (2 * n + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) (sq_nonneg t))
        (pow_nonneg (abs_nonneg c) n)) (pow_nonneg (abs_nonneg t) _)
    have hm := mul_le_mul_of_nonneg_right (le_of_lt (fussCatalanCoeff_succ_ratio_and_lt_rat n).2) hfac_nn
    linarith [hm,
      show (fussCatalanCoeff (n + 1) : ℚ) * (|c| * |c| ^ n) * (|t| ^ (2 * n + 1) * t ^ 2) =
        (fussCatalanCoeff (n + 1) : ℚ) * (|c| * t ^ 2 * |c| ^ n * |t| ^ (2 * n + 1)) by ring,
      show (27 / 4 : ℚ) * (fussCatalanCoeff n : ℚ) * (|c| * t ^ 2 * |c| ^ n * |t| ^ (2 * n + 1)) =
        (27 / 4 : ℚ) * |c| * t ^ 2 * ((fussCatalanCoeff n : ℚ) * |c| ^ n * |t| ^ (2 * n + 1)) by ring]
  have hdecay : ∀ k : ℕ, |fussCatalanTermQ t c (k + m)| ≤ |fussCatalanTermQ t c m| * (fussCatalanRatioQ t c) ^ k := fun k => by
    induction k with
    | zero => simp only [zero_add, pow_zero, mul_one, le_refl]
    | succ k ih =>
      rw [show k + 1 + m = (k + m) + 1 by ring]
      calc |fussCatalanTermQ t c ((k + m) + 1)| ≤ fussCatalanRatioQ t c * |fussCatalanTermQ t c (k + m)| := hstep (k + m)
        _ ≤ fussCatalanRatioQ t c * (|fussCatalanTermQ t c m| * (fussCatalanRatioQ t c) ^ k) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = |fussCatalanTermQ t c m| * (fussCatalanRatioQ t c) ^ (k + 1) := by rw [pow_succ']; ring
  have hgeom : (1 - fussCatalanRatioQ t c) * (∑ k ∈ Finset.range K, (fussCatalanRatioQ t c) ^ k) =
      1 - (fussCatalanRatioQ t c) ^ K := by
    induction K with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have htail : (∑ k ∈ Finset.range K, |fussCatalanTermQ t c (k + m)|) ≤
      |fussCatalanTermQ t c m| / (1 - fussCatalanRatioQ t c) := by
    have hden_pos : 0 < 1 - fussCatalanRatioQ t c := by linarith
    refine (le_div_iff₀' hden_pos).mpr ?_
    have hsum_le : (∑ k ∈ Finset.range K, |fussCatalanTermQ t c (k + m)|) ≤
        |fussCatalanTermQ t c m| * (∑ k ∈ Finset.range K, (fussCatalanRatioQ t c) ^ k) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hdecay k
    have h1 := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hden_pos)
    have h2 : (1 - fussCatalanRatioQ t c) * (|fussCatalanTermQ t c m| * (∑ k ∈ Finset.range K, (fussCatalanRatioQ t c) ^ k)) =
        |fussCatalanTermQ t c m| * (1 - (fussCatalanRatioQ t c) ^ K) := by rw [mul_left_comm, hgeom]
    have h3 : |fussCatalanTermQ t c m| * (1 - (fussCatalanRatioQ t c) ^ K) ≤ |fussCatalanTermQ t c m| := by
      have := pow_nonneg hρ_nn K; nlinarith [abs_nonneg (fussCatalanTermQ t c m)]
    linarith
  exact ⟨hstep, hdecay, htail, by unfold fussCatalanRatioQ; norm_num⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge
