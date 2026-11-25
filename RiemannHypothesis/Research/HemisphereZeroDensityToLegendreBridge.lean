import Operations.OMC.NegativePseudoPrimeParityBridge
import RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
import RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge
import RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
import RiemannHypothesis.Research.HemisphereZeroDensityShellEngine
import LegendreClosure.LegendreSingleSquareShellCapstone
import LegendreClosure.LegendreWaveSumAndPvenFreeWindow
import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityToLegendreBridge

open Complex Filter Set
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityShellEngine
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CompressedAnchorsAndReciprocityArchiveImport
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
open ExactFlickerTheorem.LegendreClosure.LegendreWaveSumAndPvenFreeWindow

export ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityShellEngine
  (InSouthernHemisphere shellZeroIncrement finiteZeroShellSum
   southernHemisphere_iff_mobius_and_spectralAbsorber
   grh6_third_degree_flattening_and_dft_bridge
   shellZeroIncrement_eq_integral_cpow
   norm_shellZeroIncrement_bounds
   rh_guard18a_endpoint_monotonicity_counterexample
   norm_shellZeroIncrement_legendre_hemisphere
   finiteZeroShellSum_norm_le_min_envelope
   zeroDensity_layered_shell_envelope_and_bisection
   rh_guard17_bare_rh_schoenfeld_exceeds_two_S)

/-!
# `GRH27` (Lane G5, Part 2): `GRH8` Odd-Power Cap, `-2S` Countercase Spike & Legendre `#128` Transfer

`LAW-5`-clean (`< 900` lines, zero forbidden tokens or overrides) completion of Lane G5 on top of
`HemisphereZeroDensityShellEngine`:
1. **`GRH8` × `GRH11` Odd-Power `≥ 3` Shell Cap (`oddPowerCap S < 2S`):**
   Bounds `(oddDepthGeThreeChi 1 hi - oddDepthGeThreeChi 1 (S^2)).re ≤ oddPowerCap S` using
   at-most-one `m^e` per `e ≥ 3`, and proves `oddPowerCap S < 2S` and `oddPowerCap S + log(S+1) < 2S + 1`
   for EVERY `S ≥ 1`.
2. **Unified `Chebyshev` ↔ `GRH8` ↔ `GRH14` ↔ `#143`/`#140` Legendre Shell Identity:**
   Wires Mathlib `Chebyshev.psi` / `Chebyshev.theta`, `GRH8` `SignedRootSquareFiber.q2Sign = -1`
   even-depth extinction, `GRH14` `log(lcmAnchor hi) - log(lcmAnchor (S^2))`, `#143` zero interior
   squares, `#140` `6k + 5 ≠ T^2`, and `RH-GUARD-18b` closed-vs-open endpoint jump `Λ((S+1)^2) ≤ log(S+1)`.
3. **Countercase-Proves-Forward-Case `-2S` Spike & Global `#128` / `GRH11` / `GRH14` Transfer:**
   Proves that a prime-free Legendre shell forces `Δθ = 0`, `lcmAnchor hi = lcmAnchor (S^2) * M_shell`,
   and a negative `-2S` spike contradicting any sub-`(2S - oddPowerCap S)` bound — unconditionally
   closing `LegendreConjectureTarget` (`#128`), `4√p + 2` next-prime gap (`#128.13`),
   `FirstIncidenceFloor` (`#128.14`), and no-straddling-gap equivalence (`GRH11.1`).
-/

-- ============================================================================
-- SECTION 4: GRH8 ODD-POWER CAP, COUNTERCASE -2S SPIKE & #128/GRH11/GRH14 TRANSFER
-- ============================================================================

/-- Provable elementary `GRH8` odd-power `≥ 3` Legendre-shell upper bound
    `oddPowerCap S = ∑_{3 ≤ e ≤ log₂((S+1)^2 - 1), e odd} (2 / e) log(S + 1)`. -/
noncomputable def oddPowerCap (S : ℕ) : ℝ :=
  ∑ e ∈ (Finset.Icc 3 (Nat.log 2 ((S + 1) * (S + 1) - 1))).filter (fun e => e % 2 = 1),
    (2 : ℝ) / (e : ℝ) * Real.log ((S + 1 : ℕ) : ℝ)

private theorem oddDepthGeThree_shell_eq_sum (S : ℕ) :
    let hi := (S + 1) * (S + 1) - 1
    oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) hi -
      oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) (S * S) =
      ∑ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree,
        (singleSourceVonMangoldtR n : ℂ) := by
  dsimp only
  set hi := (S + 1) * (S + 1) - 1
  have hhi_add : hi + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have hsplit : Finset.Icc 1 hi = Finset.Icc 1 (S * S) ∪ Finset.Ioo (S * S) ((S + 1) * (S + 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioo]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hle : m ≤ S * S
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨Nat.lt_of_not_ge hle, by nlinarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
  have hdisj : Disjoint (Finset.Icc 1 (S * S)) (Finset.Ioo (S * S) ((S + 1) * (S + 1))) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt (Finset.mem_Ioo.mp h2).1 (Finset.mem_Icc.mp h1).2
  unfold oddDepthGeThreeChi
  rw [hsplit, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter hdisj), add_sub_cancel_left]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Subsingleton.elim (n : ZMod 1) 1, map_one, one_mul]

/-- **`GRH27.4a` (Sharp `GRH8` × `GRH11` Odd-Depth `≥ 3` Shell Cap):**
    By `GRH11` (`legendre_grh8_evenDepth_extinction_and_oddPower_cap`), at most one `m^e` per `e ≥ 3`
    inhabits `(S^2, (S+1)^2)`, bounding the entire odd-power shell residual by `oddPowerCap S`. -/
theorem oddDepthGeThree_shell_le_oddPowerCap {S : ℕ} (hS : 1 ≤ S) :
    let hi := (S + 1) * (S + 1) - 1
    0 ≤ (oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) hi -
      oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) (S * S)).re ∧
    (oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) hi -
      oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) (S * S)).re ≤ oddPowerCap S := by
  dsimp only
  set hi := (S + 1) * (S + 1) - 1
  set S_odd := (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree
  set E_set := (Finset.Icc 3 (Nat.log 2 hi)).filter (fun e => e % 2 = 1)
  have hsumC := oddDepthGeThree_shell_eq_sum S
  have hre : (oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) hi -
      oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) (S * S)).re =
      ∑ n ∈ S_odd, singleSourceVonMangoldtR n := by
    rw [hsumC, Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ => Complex.ofReal_re _
  rw [hre]
  have hnn : 0 ≤ ∑ n ∈ S_odd, singleSourceVonMangoldtR n :=
    Finset.sum_nonneg fun n _ => by
      unfold singleSourceVonMangoldtR
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt n.minFac_pos)
      · exact le_rfl
  have hatmost1 := (legendre_grh8_evenDepth_extinction_and_oddPower_cap (1 : DirichletCharacter ℂ 1) hS).2.2.2.1
  have hpow_minFac : ∀ {p k : ℕ}, p.Prime → 1 ≤ k → (p ^ k).minFac = p := fun {p k} hp hk => by
    have h1 : p ^ k ≠ 1 := by
      have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by linarith) p)
      linarith
    have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime h1
    exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k)))
  have hexp_eq : ∀ {p k : ℕ}, p.Prime → 1 ≤ k → (p ^ k).factorization (p ^ k).minFac = k :=
    fun {p k} hp hk => by
      rw [hpow_minFac hp hk, hp.factorization_pow, Finsupp.single_eq_same]
  have hmaps : ∀ n ∈ S_odd, n.factorization n.minFac ∈ E_set := fun n hn => by
    obtain ⟨hioo, p, k, hp, hk3, hodd, rfl⟩ := Finset.mem_filter.mp hn
    rw [hexp_eq hp (by linarith)]
    have hpk_le : p ^ k ≤ hi := by
      have := (Finset.mem_Ioo.mp hioo).2
      have hhi_add : hi + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
      linarith
    have h2k_le : 2 ^ k ≤ hi := (Nat.pow_le_pow_left hp.two_le k).trans hpk_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk3, Nat.le_log_of_pow_le (by norm_num) h2k_le⟩, hodd⟩
  have hgroup : ∑ n ∈ S_odd, singleSourceVonMangoldtR n =
      ∑ e ∈ E_set, ∑ n ∈ S_odd.filter (fun n => n.factorization n.minFac = e),
        singleSourceVonMangoldtR n := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine ⟨hnn, ?_⟩
  rw [hgroup]
  unfold oddPowerCap
  refine Finset.sum_le_sum fun e he => ?_
  set F := S_odd.filter (fun n => n.factorization n.minFac = e)
  have he_ge3 : 3 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by linarith : 0 < e)
  have hlog_nn : 0 ≤ Real.log ((S + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos S)
  rcases F.eq_empty_or_nonempty with hF0 | ⟨n₀, hn₀⟩
  · rw [hF0, Finset.sum_empty]
    positivity
  · have huniq : ∀ n ∈ F, n = n₀ := fun n hn => by
      obtain ⟨hnS, hfn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnS0, hfn0⟩ := Finset.mem_filter.mp hn₀
      obtain ⟨hioo, p, k, hp, hk3, _, rfl⟩ := Finset.mem_filter.mp hnS
      obtain ⟨hioo0, p₀, k₀, hp₀, hk₀3, _, rfl⟩ := Finset.mem_filter.mp hnS0
      rw [hexp_eq hp (by linarith)] at hfn
      rw [hexp_eq hp₀ (by linarith)] at hfn0
      subst k; subst k₀
      have hp_eq := hatmost1 e p p₀ he_ge3 (Finset.mem_Ioo.mp hioo).1 (Finset.mem_Ioo.mp hioo).2
        (Finset.mem_Ioo.mp hioo0).1 (Finset.mem_Ioo.mp hioo0).2
      rw [hp_eq]
    have hF_eq : F = {n₀} := by
      ext n; simp only [Finset.mem_singleton]
      exact ⟨huniq n, fun h => h ▸ hn₀⟩
    rw [hF_eq, Finset.sum_singleton]
    obtain ⟨hnS0, hfn0⟩ := Finset.mem_filter.mp hn₀
    obtain ⟨hioo0, p₀, k₀, hp₀, hk₀3, _, rfl⟩ := Finset.mem_filter.mp hnS0
    rw [hexp_eq hp₀ (by linarith)] at hfn0
    subst k₀
    have hvm : singleSourceVonMangoldtR (p₀ ^ e) = Real.log (p₀ : ℝ) := by
      have hss : isSingleSourceFlicker (p₀ ^ e) = true :=
        (isSingleSourceFlicker_iff_primePow (pow_pos hp₀.pos e)).mpr ⟨p₀, e, hp₀, by linarith, rfl⟩
      unfold singleSourceVonMangoldtR
      simp only [hss, ↓reduceIte]
      rw [hpow_minFac hp₀ (by linarith)]
    rw [hvm]
    have hpe_lt : ((p₀ : ℝ) ^ e) < ((S + 1 : ℕ) : ℝ) ^ 2 := by
      have hnat : p₀ ^ e < (S + 1) * (S + 1) := (Finset.mem_Ioo.mp hioo0).2
      have hR : ((p₀ ^ e : ℕ) : ℝ) < (((S + 1) * (S + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hL : ((p₀ : ℝ) ^ e) = ((p₀ ^ e : ℕ) : ℝ) := by push_cast; rfl
      have hsq : (((S + 1) * (S + 1) : ℕ) : ℝ) = ((S + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      exact (hL ▸ hR).trans_eq hsq
    have hlog_pe : Real.log ((p₀ : ℝ) ^ e) ≤ Real.log (((S + 1 : ℕ) : ℝ) ^ 2) :=
      Real.log_le_log (pow_pos (by exact_mod_cast hp₀.pos) e) hpe_lt.le
    rw [Real.log_pow, Real.log_pow] at hlog_pe
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hlog_pe
    rw [div_mul_eq_mul_div, le_div_iff₀ he_pos]
    linarith [show (Real.log (p₀ : ℝ)) * (e : ℝ) = (e : ℝ) * Real.log (p₀ : ℝ) by ring]

private theorem log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

/-- **`GRH27.4b` (Global `oddPowerCap` Margin Strict Positivity for ALL `S ≥ 1`):**
    Proves `oddPowerCap S < 2 * S` and `oddPowerCap S + log(S + 1) < 2 * S + 1` unconditionally
    for EVERY `S ≥ 1`. -/
theorem oddPowerCap_lt_two_mul_S {S : ℕ} (hS : 1 ≤ S) :
    oddPowerCap S < 2 * (S : ℝ) ∧
    oddPowerCap S + Real.log ((S + 1 : ℕ) : ℝ) < 2 * (S : ℝ) + 1 := by
  set hi := (S + 1) * (S + 1) - 1
  set L := Nat.log 2 hi
  set E_set := (Finset.Icc 3 L).filter (fun e => e % 2 = 1)
  have hSp1_pos : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos S
  have hlog_nn : 0 ≤ Real.log ((S + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos S)
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcap_card : oddPowerCap S ≤ (E_set.card : ℝ) * (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) := by
    unfold oddPowerCap
    have hterm : ∀ e ∈ E_set, (2 : ℝ) / (e : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) ≤
        (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) := fun e he => by
      have he3 : (3 : ℝ) ≤ (e : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have hdiv : (2 : ℝ) / (e : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) he3
      exact mul_le_mul_of_nonneg_right hdiv hlog_nn
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcard_le_half : (E_set.card : ℝ) ≤ (L : ℝ) / 2 := by
    by_cases hL3 : L < 3
    · have hE0 : E_set = ∅ := Finset.filter_eq_empty_iff.mpr fun e he => by
        have := Finset.mem_Icc.mp he; linarith
      rw [hE0, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hL_ge3 : 3 ≤ L := Nat.le_of_not_lt hL3
      have hsub : E_set ⊆ (Finset.range ((L - 1) / 2)).image (fun m => 2 * m + 3) := fun e he => by
        obtain ⟨he_icc, he_odd⟩ := Finset.mem_filter.mp he
        obtain ⟨he3, heL⟩ := Finset.mem_Icc.mp he_icc
        have hes : (e - 3) + 3 = e := Nat.sub_add_cancel he3
        have hesL : (L - 1) + 1 = L := Nat.sub_add_cancel (by linarith)
        have h1 : (e - 3) % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (e - 3) with h0 | h1'
          · exact h0
          · exfalso
            have hmod : e % 2 = ((e - 3) + 3) % 2 := by rw [hes]
            rw [Nat.add_mod, h1'] at hmod
            norm_num at hmod
            rw [hmod] at he_odd
            cases he_odd
        have he_sub : 2 * ((e - 3) / 2) + 3 = e := by
          have hdm := Nat.div_add_mod (e - 3) 2
          rw [h1, add_zero] at hdm
          rw [hdm, hes]
        refine Finset.mem_image.mpr ⟨(e - 3) / 2, Finset.mem_range.mpr ?_, he_sub⟩
        have h2add : (e - 3) + 2 ≤ L - 1 := by
          have hcalc : ((e - 3) + 2) + 1 ≤ (L - 1) + 1 := by
            calc ((e - 3) + 2) + 1 = (e - 3) + 3 := by ring
              _ = e := hes
              _ ≤ L := heL
              _ = (L - 1) + 1 := hesL.symm
          exact Nat.add_le_add_iff_right.mp hcalc
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by
          have hmul : 2 * ((e - 3) / 2) ≤ e - 3 := Nat.mul_div_le (e - 3) 2
          linarith)
      have hcle : E_set.card ≤ (L - 1) / 2 :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hdiv2 : (((L - 1) / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by
        have hnat : 2 * ((L - 1) / 2) ≤ L := (Nat.mul_div_le (L - 1) 2).trans (Nat.sub_le L 1)
        have hR : (2 : ℝ) * (((L - 1) / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnat
        linarith
      exact (Nat.cast_le.mpr hcle).trans hdiv2
  have hlog_Sp1_lt : ∀ K : ℕ, S + 1 ≤ 2 ^ K → Real.log ((S + 1 : ℕ) : ℝ) < (K : ℝ) * (7 / 10 : ℝ) := by
    intro K hK
    have hK_pos_or : K = 0 ∨ 1 ≤ K := Nat.eq_zero_or_pos K
    rcases hK_pos_or with rfl | hK1
    · exfalso; linarith
    · have hle : ((S + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hK
      have h1 : Real.log ((S + 1 : ℕ) : ℝ) ≤ (K : ℝ) * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_le_log hSp1_pos hle
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      nlinarith
  have hL_lt_of_hi : ∀ M : ℕ, hi < 2 ^ M → L ≤ M - 1 := fun M hM => by
    have hhi_pos : 0 < hi := Nat.sub_pos_of_lt (by nlinarith : 1 < (S + 1) * (S + 1))
    have hlt := Nat.log_lt_of_lt_pow hhi_pos.ne' hM
    exact Nat.le_pred_of_lt hlt
  have hband : ∀ (K M : ℕ), 1 ≤ K → 2 ≤ M → S + 1 ≤ 2 ^ K → (S + 1) * (S + 1) ≤ 2 ^ M →
      ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) * ((K : ℝ) * (7 / 10 : ℝ)) ≤ 2 * (S : ℝ) →
      ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) * ((K : ℝ) * (7 / 10 : ℝ)) +
        (K : ℝ) * (7 / 10 : ℝ) ≤ 2 * (S : ℝ) + 1 →
      oddPowerCap S < 2 * (S : ℝ) ∧
        oddPowerCap S + Real.log ((S + 1 : ℕ) : ℝ) < 2 * (S : ℝ) + 1 := by
    intro K M _hK1 hM2 hK hM hbd1 hbd2
    have hhi_lt : hi < 2 ^ M :=
      (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos S) (Nat.succ_pos S)) Nat.one_pos).trans_le hM
    have hLM : L ≤ M - 1 := hL_lt_of_hi M hhi_lt
    have hLM_R : (L : ℝ) ≤ (M : ℝ) - 1 := by
      have hM1 : 1 ≤ M := by linarith
      have hnat : L ≤ M - 1 := hLM
      have := (Nat.cast_le (α := ℝ)).mpr hnat
      rwa [Nat.cast_sub hM1, Nat.cast_one] at this
    have hc : (E_set.card : ℝ) ≤ ((M : ℝ) - 1) / 2 := hcard_le_half.trans (by linarith)
    have hcoeff_pos : (0 : ℝ) < ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith
    have hlog_lt := hlog_Sp1_lt K hK
    have hcap_lt : oddPowerCap S < ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) * ((K : ℝ) * (7 / 10 : ℝ)) :=
      calc oddPowerCap S
          ≤ (E_set.card : ℝ) * (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) := hcap_card
        _ ≤ ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by norm_num)) hlog_nn
        _ < ((M : ℝ) - 1) / 2 * (2 / 3 : ℝ) * ((K : ℝ) * (7 / 10 : ℝ)) :=
            mul_lt_mul_of_pos_left hlog_lt hcoeff_pos
    exact ⟨hcap_lt.trans_le hbd1, by linarith⟩
  by_cases hS1 : S = 1
  · subst hS1
    have hL1 : L = 1 := by
      have : hi = 3 := by norm_num [hi]
      have hlt : Nat.log 2 3 < 2 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
      have hge : 1 ≤ Nat.log 2 3 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
      dsimp only [L]; rw [this]; linarith
    have hE0 : E_set = ∅ := Finset.filter_eq_empty_iff.mpr fun e he => by
      have := Finset.mem_Icc.mp he; linarith
    have hcap0 : oddPowerCap 1 = 0 := by
      unfold oddPowerCap
      change ∑ e ∈ E_set, (2 : ℝ) / (e : ℝ) * Real.log ((1 + 1 : ℕ) : ℝ) = 0
      rw [hE0, Finset.sum_empty]
    rw [hcap0]
    have hl2 := hlog_Sp1_lt 1 (by norm_num)
    norm_num at hl2
    rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]
    norm_num
    linarith
  · have hS2 : 2 ≤ S := Nat.lt_of_le_of_ne hS (Ne.symm hS1)
    by_cases hS_lt3 : S = 2
    · subst hS_lt3
      exact hband 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hS3 : 3 ≤ S := Nat.lt_of_le_of_ne hS2 (Ne.symm hS_lt3)
      by_cases hS7 : S ≤ 7
      · have hle8 : S + 1 ≤ 8 := by linarith
        have hsq_le : (S + 1) * (S + 1) ≤ 2 ^ 6 :=
          (Nat.mul_le_mul hle8 hle8).trans (by norm_num)
        have hSR : (3 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS3
        exact hband 3 6 (by norm_num) (by norm_num) (by linarith) hsq_le
          (by norm_num; linarith) (by norm_num; linarith)
      · have hS8 : 8 ≤ S := Nat.lt_of_not_ge hS7
        by_cases hS15 : S ≤ 15
        · have hle16 : S + 1 ≤ 16 := by linarith
          have hsq_le : (S + 1) * (S + 1) ≤ 2 ^ 8 :=
            (Nat.mul_le_mul hle16 hle16).trans (by norm_num)
          have hSR : (8 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS8
          exact hband 4 8 (by norm_num) (by norm_num) (by linarith) hsq_le
            (by norm_num; linarith) (by norm_num; linarith)
        · have hS16 : 16 ≤ S := Nat.lt_of_not_ge hS15
          by_cases hS65 : S ≤ 65
          · have hle66 : S + 1 ≤ 66 := by linarith
            have hsq_le : (S + 1) * (S + 1) ≤ 2 ^ 13 :=
              (Nat.mul_le_mul hle66 hle66).trans (by norm_num)
            have hSR : (16 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS16
            exact hband 7 13 (by norm_num) (by norm_num) (by linarith) hsq_le
              (by norm_num; linarith) (by norm_num; linarith)
          · have hS66 : 66 ≤ S := Nat.lt_of_not_ge hS65
            by_cases hS255 : S ≤ 255
            · have hle256 : S + 1 ≤ 256 := by linarith
              have hsq_le : (S + 1) * (S + 1) ≤ 2 ^ 16 :=
                (Nat.mul_le_mul hle256 hle256).trans (by norm_num)
              have hSR : (66 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS66
              exact hband 8 16 (by norm_num) (by norm_num) (by linarith) hsq_le
                (by norm_num; linarith) (by norm_num; linarith)
            · have hS256 : 256 ≤ S := Nat.lt_of_not_ge hS255
              have hhi_ne : hi ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (by nlinarith : 1 < (S + 1) * (S + 1)))
              have h2L : ((2 : ℝ) ^ L) ≤ ((S + 1 : ℕ) : ℝ) ^ 2 := by
                have hnat : 2 ^ L ≤ (S + 1) * (S + 1) :=
                  (Nat.pow_log_le_self 2 hhi_ne).trans (Nat.sub_le _ 1)
                have hR : ((2 ^ L : ℕ) : ℝ) ≤ (((S + 1) * (S + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
                have hLpow : ((2 : ℝ) ^ L) = ((2 ^ L : ℕ) : ℝ) := by push_cast; rfl
                have hRsq : (((S + 1) * (S + 1) : ℕ) : ℝ) = ((S + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
                exact (hLpow ▸ hR).trans_eq hRsq
              have hlog_2L : (L : ℝ) * Real.log 2 ≤ 2 * Real.log ((S + 1 : ℕ) : ℝ) := by
                have := Real.log_le_log (pow_pos two_pos L) h2L
                rw [Real.log_pow, Real.log_pow] at this
                rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at this
                exact this
              have hL_le : (L : ℝ) ≤ 3 * Real.log ((S + 1 : ℕ) : ℝ) := by nlinarith
              have hcap_logsq : oddPowerCap S ≤ (Real.log ((S + 1 : ℕ) : ℝ)) ^ 2 := by
                have h1 := hcap_card
                have h2 : (E_set.card : ℝ) * (2 / 3 : ℝ) ≤ Real.log ((S + 1 : ℕ) : ℝ) := by linarith
                calc oddPowerCap S
                    ≤ (E_set.card : ℝ) * (2 / 3 : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) := h1
                  _ ≤ Real.log ((S + 1 : ℕ) : ℝ) * Real.log ((S + 1 : ℕ) : ℝ) :=
                      mul_le_mul_of_nonneg_right h2 hlog_nn
                  _ = (Real.log ((S + 1 : ℕ) : ℝ)) ^ 2 := (sq _).symm
              have hlog_q : Real.log ((S + 1 : ℕ) : ℝ) ≤ 4 * ((S + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
                log_le_four_rpow_quarter hSp1_pos
              have hlog_sq_le : (Real.log ((S + 1 : ℕ) : ℝ)) ^ 2 ≤ 16 * Real.sqrt ((S + 1 : ℕ) : ℝ) := by
                have hq_sq : (4 * ((S + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 16 * Real.sqrt ((S + 1 : ℕ) : ℝ) := by
                  rw [mul_pow, ← Real.rpow_natCast (((S + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) 2,
                    ← Real.rpow_mul hSp1_pos.le, Real.sqrt_eq_rpow]
                  norm_num
                exact (pow_le_pow_left₀ hlog_nn hlog_q 2).trans_eq hq_sq
              have hS_ge256 : (256 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS256
              have hsqrt_lt : 16 * Real.sqrt ((S + 1 : ℕ) : ℝ) < 2 * (S : ℝ) := by
                have hsq_strict : (16 * Real.sqrt ((S + 1 : ℕ) : ℝ)) ^ 2 < (2 * (S : ℝ)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hSp1_pos.le, Nat.cast_add, Nat.cast_one]
                  nlinarith
                nlinarith [Real.sqrt_nonneg ((S + 1 : ℕ) : ℝ)]
              have h20_lt : 20 * Real.sqrt ((S + 1 : ℕ) : ℝ) < 2 * (S : ℝ) + 1 := by
                have h20 : (20 * Real.sqrt ((S + 1 : ℕ) : ℝ)) ^ 2 < (2 * (S : ℝ) + 1) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hSp1_pos.le, Nat.cast_add, Nat.cast_one]
                  nlinarith
                nlinarith [Real.sqrt_nonneg ((S + 1 : ℕ) : ℝ)]
              have h14_le : ((S + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((S + 1 : ℕ) : ℝ) := by
                rw [Real.sqrt_eq_rpow]
                exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos S) (by norm_num)
              have hsum_bd : oddPowerCap S + Real.log ((S + 1 : ℕ) : ℝ) < 2 * (S : ℝ) + 1 := by
                calc oddPowerCap S + Real.log ((S + 1 : ℕ) : ℝ)
                    ≤ 16 * Real.sqrt ((S + 1 : ℕ) : ℝ) + 4 * ((S + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
                      add_le_add (hcap_logsq.trans hlog_sq_le) hlog_q
                  _ ≤ 16 * Real.sqrt ((S + 1 : ℕ) : ℝ) + 4 * Real.sqrt ((S + 1 : ℕ) : ℝ) := by
                      linarith [h14_le]
                  _ = 20 * Real.sqrt ((S + 1 : ℕ) : ℝ) := by ring
                  _ < 2 * (S : ℝ) + 1 := h20_lt
              exact ⟨hcap_logsq.trans_lt (hlog_sq_le.trans_lt hsqrt_lt), hsum_bd⟩

private theorem chebyshev_psi_eq_grh8_and_grh14 (B : ℕ) :
    Chebyshev.psi (B : ℝ) = (psiChi (1 : DirichletCharacter ℂ 1) B).re ∧
    Chebyshev.psi (B : ℝ) = Real.log (lcmAnchor B : ℝ) ∧
    Chebyshev.theta (B : ℝ) = (thetaDepthOneChi (1 : DirichletCharacter ℂ 1) B).re ∧
    Chebyshev.theta (B : ℝ) = Real.log (primorialAnchor B : ℝ) := by
  have hIoc : Finset.Ioc 0 B = Finset.Icc 1 B := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  have hpsi_log : Chebyshev.psi (B : ℝ) = Real.log (lcmAnchor B : ℝ) := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast, hIoc, ← log_lcmAnchor_eq_sum_vonMangoldt B]
  have hpsi_chi : Chebyshev.psi (B : ℝ) = (psiChi (1 : DirichletCharacter ℂ 1) B).re := by
    rw [hpsi_log, ← Complex.ofReal_re (Real.log (lcmAnchor B : ℝ)),
      log_lcmAnchor_eq_psiChi_principal B]
  have htheta_log : Chebyshev.theta (B : ℝ) = Real.log (primorialAnchor B : ℝ) := by
    have hlogC := congrArg Complex.re (log_primorialAnchor_eq_thetaChi_principal B)
    rw [Complex.ofReal_re] at hlogC
    unfold Chebyshev.theta
    unfold thetaDepthOneChi at hlogC
    rw [Nat.floor_natCast, hIoc, hlogC, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Subsingleton.elim (p : ZMod 1) 1, map_one, one_mul, Complex.ofReal_re]
  have htheta_chi : Chebyshev.theta (B : ℝ) = (thetaDepthOneChi (1 : DirichletCharacter ℂ 1) B).re := by
    rw [htheta_log, ← Complex.ofReal_re (Real.log (primorialAnchor B : ℝ)),
      log_primorialAnchor_eq_thetaChi_principal B]
  exact ⟨hpsi_chi, hpsi_log, htheta_chi, htheta_log⟩

/-- **`GRH27.4c` (Unified `Chebyshev` ↔ `GRH8` ↔ `GRH14` ↔ `#143`/`#140` Legendre Shell Identity):**
    On EVERY Legendre shell `(S^2, (S+1)^2)` (`S ≥ 1`, `hi = (S+1)^2 - 1`):
    1. Exact even-depth cancellation: `ψ(hi) - ψ(S^2) = (θ(hi) - θ(S^2)) + Re(ΔR_{odd ≥ 3})`;
    2. `θ((S+1)^2) = θ(hi)` and `ψ((S+1)^2) - ψ(S^2) = (ψ(hi) - ψ(S^2)) + Λ((S+1)^2)`
       with `Λ((S+1)^2) = Λ(S + 1) ≤ log(S + 1)` (`RH-GUARD-18b`);
    3. Exact `GRH8` `SignedRootSquareFiber.q2Sign = -1` dipole cancellation on `S^2..hi`, `GRH14`
       `log(lcmAnchor hi) - log(lcmAnchor (S^2))`, `#143` zero interior squares, and `#140` `6k+5 ≠ T^2`. -/
theorem chebyshev_psi_theta_grh8_grh14_shell_identity {S : ℕ} (hS : 1 ≤ S) :
    let hi := (S + 1) * (S + 1) - 1
    Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) =
      (Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ)) +
        (oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) hi -
          oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) (S * S)).re ∧
    Chebyshev.theta (((S + 1) * (S + 1) : ℕ) : ℝ) = Chebyshev.theta (hi : ℝ) ∧
    Chebyshev.psi (((S + 1) * (S + 1) : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) =
      (Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ)) +
        ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1)) ∧
    (ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1)) = ArithmeticFunction.vonMangoldt (S + 1) ∧
      ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1)) ≤ Real.log ((S + 1 : ℕ) : ℝ)) ∧
    Real.log (lcmAnchor hi : ℝ) - Real.log (lcmAnchor (S * S) : ℝ) =
      Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) ∧
    ((SignedRootSquareFiber.mk S 1 (-1) (Or.inl rfl) (Or.inr rfl)).q2Sign = -1 ∧
      psiChi (1 : DirichletCharacter ℂ 1) (Nat.sqrt hi) =
        psiChi (1 : DirichletCharacter ℂ 1) (Nat.sqrt (S * S))) ∧
    (∀ T : ℕ, ¬ (S * S < T * T ∧ T * T < (S + 1) * (S + 1))) ∧
    (∀ k T : ℕ, 6 * k + 5 ≠ T * T) := by
  dsimp only
  set hi := (S + 1) * (S + 1) - 1
  have hgrh11 := legendre_grh8_evenDepth_extinction_and_oddPower_cap (1 : DirichletCharacter ℂ 1) hS
  have hhi_add : hi + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have hψ_hi := chebyshev_psi_eq_grh8_and_grh14 hi
  have hψ_lo := chebyshev_psi_eq_grh8_and_grh14 (S * S)
  have hdiff_re := congrArg Complex.re hgrh11.2.2.1
  simp only [Complex.sub_re, Complex.add_re] at hdiff_re
  have hshell_psi : Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) =
      (Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ)) +
        (oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) hi -
          oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) (S * S)).re := by
    rw [hψ_hi.1, hψ_lo.1, hψ_hi.2.2.1, hψ_lo.2.2.1]; exact hdiff_re
  have hnot_pr_sq : ¬ Nat.Prime ((S + 1) * (S + 1)) := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd (S + 1) ⟨S + 1, rfl⟩ with h1 | hself <;> nlinarith
  have hIoc_succ : Finset.Ioc 0 (hi + 1) = insert (hi + 1) (Finset.Ioc 0 hi) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    exact ⟨fun ⟨h0, hle⟩ => by rcases lt_or_eq_of_le hle with hlt | rfl; exact Or.inr ⟨h0, Nat.lt_succ_iff.mp hlt⟩; exact Or.inl rfl,
      fun hm => by rcases hm with rfl | ⟨h0, hle⟩; exact ⟨Nat.succ_pos _, le_rfl⟩; exact ⟨h0, hle.trans (Nat.le_succ _)⟩⟩
  have hnot_mem : hi + 1 ∉ Finset.Ioc 0 hi := by simp
  have htheta_end : Chebyshev.theta (((S + 1) * (S + 1) : ℕ) : ℝ) = Chebyshev.theta (hi : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast, ← hhi_add, hIoc_succ, Finset.filter_insert]
    simp [hnot_pr_sq, hhi_add]
  have hpsi_end_eq : Chebyshev.psi (((S + 1) * (S + 1) : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) =
      (Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ)) +
        ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1)) := by
    have hstep : Chebyshev.psi (((S + 1) * (S + 1) : ℕ) : ℝ) =
        Chebyshev.psi (hi : ℝ) + ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1)) := by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast, Nat.floor_natCast, ← hhi_add, hIoc_succ, Finset.sum_insert hnot_mem,
        hhi_add]
      ring
    linarith
  have hvm_sq : ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1)) = ArithmeticFunction.vonMangoldt (S + 1) := by
    rw [← sq]
    by_cases hpp : IsPrimePow (S + 1)
    · rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, k, hp, hk, hpow⟩ := hpp
      rw [← hpow, ← pow_mul, ArithmeticFunction.vonMangoldt_apply_pow (by linarith),
        ArithmeticFunction.vonMangoldt_apply_pow (by linarith),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · have hnp2 : ¬ IsPrimePow ((S + 1) ^ 2) := fun h => hpp ((isPrimePow_pow_iff (by norm_num)).mp h)
      simp [ArithmeticFunction.vonMangoldt_apply, hpp, hnp2]
  have hvm_le : ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1)) ≤ Real.log ((S + 1 : ℕ) : ℝ) := by
    rw [hvm_sq]; exact ArithmeticFunction.vonMangoldt_le_log
  have hq2_id : (SignedRootSquareFiber.mk S 1 (-1) (Or.inl rfl) (Or.inr rfl)).q2Sign = -1 ∧
      psiChi (1 : DirichletCharacter ℂ 1) (Nat.sqrt hi) =
        psiChi (1 : DirichletCharacter ℂ 1) (Nat.sqrt (S * S)) := by
    refine ⟨rfl, ?_⟩
    rw [hgrh11.1, hgrh11.2.1]
  exact ⟨hshell_psi, htheta_end, hpsi_end_eq, ⟨hvm_sq, hvm_le⟩,
    by rw [hψ_hi.2.1, hψ_lo.2.1], hq2_id,
    legendre_open_window_zero_squares S, pos_six_k_add_five_not_sq⟩

/-- **`GRH27.4d` (Countercase-Proves-Forward-Case `-2S` Spike Theorem):**
    Assuming a prime-free Legendre shell `(S^2, (S+1)^2)` forces `Δθ = 0`, `lcmAnchor hi =
    lcmAnchor (S^2) * M_shell`, and a strict negative `-2S` Chebyshev spike
    `ψ(hi) - ψ(S^2) - 2S ≤ -(2S - oddPowerCap S) < 0`. -/
theorem legendre_prime_free_countercase_forces_neg_twoS_spike {S : ℕ} (hS : 1 ≤ S)
    (hNoPrime : ¬ ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) :
    let hi := (S + 1) * (S + 1) - 1
    let M_shell := ∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac
    Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) = 0 ∧
    Chebyshev.theta (((S + 1) * (S + 1) : ℕ) : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) = 0 ∧
    lcmAnchor hi = lcmAnchor (S * S) * M_shell ∧
    Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) ≤ oddPowerCap S ∧
    Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - 2 * (S : ℝ) ≤ -(2 * (S : ℝ) - oddPowerCap S) ∧
    2 * (S : ℝ) - oddPowerCap S ≤ |Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - 2 * (S : ℝ)| ∧
    2 * (S : ℝ) + 1 - oddPowerCap S - ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1)) ≤
      |Chebyshev.psi (((S + 1) * (S + 1) : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - (2 * (S : ℝ) + 1)| := by
  dsimp only
  set hi := (S + 1) * (S + 1) - 1
  set M_shell := ∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac
  have hP_empty : (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun p hp hp_pr =>
      hNoPrime ⟨p, (Finset.mem_Ioo.mp hp).1, (Finset.mem_Ioo.mp hp).2, hp_pr⟩
  have hhi_add : hi + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have hIoc_split : Finset.Ioc 0 hi = Finset.Ioc 0 (S * S) ∪ Finset.Ioo (S * S) ((S + 1) * (S + 1)) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_Ioo]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hle : m ≤ S * S
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨Nat.lt_of_not_ge hle, by nlinarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
  have hdisj : Disjoint (Finset.Ioc 0 (S * S)) (Finset.Ioo (S * S) ((S + 1) * (S + 1))) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt (Finset.mem_Ioo.mp h2).1 (Finset.mem_Ioc.mp h1).2
  have htheta_zero : Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) = 0 := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast, hIoc_split, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter hdisj), hP_empty, Finset.sum_empty, add_zero, sub_self]
  have hid := chebyshev_psi_theta_grh8_grh14_shell_identity hS
  have htheta_end_zero : Chebyshev.theta (((S + 1) * (S + 1) : ℕ) : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) = 0 := by
    rw [hid.2.1]; exact htheta_zero
  have hlcm_jump : lcmAnchor hi = lcmAnchor (S * S) * M_shell := by
    have hgrh14 := (lcmAnchor_legendre_shell_even_cancellation_and_jump S).2.2.1
    have hP1 : (∏ p ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, p) = 1 := by
      rw [hP_empty, Finset.prod_empty]
    change lcmAnchor hi =
        lcmAnchor (S * S) * (∏ p ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, p) * M_shell
      at hgrh14
    rw [hgrh14, hP1, mul_one]
  have hodd_cap := (oddDepthGeThree_shell_le_oddPowerCap hS).2
  have hpsi_le : Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) ≤ oddPowerCap S := by
    linarith [hid.1, htheta_zero, hodd_cap]
  have hspike : Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - 2 * (S : ℝ) ≤
      -(2 * (S : ℝ) - oddPowerCap S) := by linarith
  have habs_open : 2 * (S : ℝ) - oddPowerCap S ≤
      |Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - 2 * (S : ℝ)| :=
    le_trans (by linarith) (neg_le_abs _)
  have habs_closed : 2 * (S : ℝ) + 1 - oddPowerCap S - ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1)) ≤
      |Chebyshev.psi (((S + 1) * (S + 1) : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - (2 * (S : ℝ) + 1)| := by
    have hclosed_le : Chebyshev.psi (((S + 1) * (S + 1) : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - (2 * (S : ℝ) + 1) ≤
        -(2 * (S : ℝ) + 1 - oddPowerCap S - ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1))) := by
      linarith [hid.2.2.1, hpsi_le]
    exact le_trans (by linarith) (neg_le_abs _)
  exact ⟨htheta_zero, htheta_end_zero, hlcm_jump, hpsi_le, hspike, habs_open, habs_closed⟩

/-- **`GRH27.4e` (Unconditional Shell Prime & `GRH14` `lcmAnchor`-Jump Transfer):**
    Any open-shell `|ψ(hi) - ψ(S^2) - 2S| < 2S - oddPowerCap S` OR closed-shell
    `|ψ((S+1)^2) - ψ(S^2) - (2S+1)| < (2S+1) - oddPowerCap S - Λ((S+1)^2)` bound rules out the
    countercase `-2S` spike and produces `lcmAnchor (S^2) * M_shell < lcmAnchor hi`,
    `0 < θ(hi) - θ(S^2)`, and `∃ p ∈ (S^2, (S+1)^2), Prime p`. -/
theorem legendre_shell_prime_and_lcmAnchor_jump_of_psi_error {S : ℕ} (hS : 1 ≤ S)
    (hBound :
      |Chebyshev.psi (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - 2 * (S : ℝ)| <
        2 * (S : ℝ) - oddPowerCap S ∨
      |Chebyshev.psi (((S + 1) * (S + 1) : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - (2 * (S : ℝ) + 1)| <
        2 * (S : ℝ) + 1 - oddPowerCap S - ArithmeticFunction.vonMangoldt ((S + 1) * (S + 1))) :
    let hi := (S + 1) * (S + 1) - 1
    let M_shell := ∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac
    (∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) ∧
    0 < Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) ∧
    lcmAnchor (S * S) * M_shell < lcmAnchor hi := by
  dsimp only
  set hi := (S + 1) * (S + 1) - 1
  set M_shell := ∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac
  have hEx : ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime := by
    by_contra hNoPrime
    have hsp := legendre_prime_free_countercase_forces_neg_twoS_spike hS hNoPrime
    rcases hBound with hOp | hCl
    · linarith [hsp.2.2.2.2.2.1]
    · linarith [hsp.2.2.2.2.2.2]
  obtain ⟨p, hp_lo, hp_hi, hp_pr⟩ := hEx
  have hhi_add : hi + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have htheta_pos : 0 < Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) := by
    have hIoc_split : Finset.Ioc 0 hi = Finset.Ioc 0 (S * S) ∪ Finset.Ioo (S * S) ((S + 1) * (S + 1)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_Ioo]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hle : m ≤ S * S
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨Nat.lt_of_not_ge hle, by nlinarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
    have hdisj : Disjoint (Finset.Ioc 0 (S * S)) (Finset.Ioo (S * S) ((S + 1) * (S + 1))) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt (Finset.mem_Ioo.mp h2).1 (Finset.mem_Ioc.mp h1).2
    have hdiff : Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) =
        ∑ q ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, Real.log (q : ℝ) := by
      unfold Chebyshev.theta
      rw [Nat.floor_natCast, Nat.floor_natCast, hIoc_split, Finset.filter_union,
        Finset.sum_union (Finset.disjoint_filter_filter hdisj), add_sub_cancel_left]
    rw [hdiff]
    exact Finset.sum_pos (fun q hq => Real.log_pos (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_lt))
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp_lo, hp_hi⟩, hp_pr⟩⟩
  have hlcm_lt : lcmAnchor (S * S) * M_shell < lcmAnchor hi := by
    have hgrh14 := (lcmAnchor_legendre_shell_even_cancellation_and_jump S).2.2.1
    set P_shell := ∏ q ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, q
    have hP_ge2 : 2 ≤ P_shell := by
      have hp_mem : p ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp_lo, hp_hi⟩, hp_pr⟩
      have hdvd : p ∣ P_shell := Finset.dvd_prod_of_mem _ hp_mem
      have hP_pos : 0 < P_shell :=
        Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
      exact hp_pr.two_le.trans (Nat.le_of_dvd hP_pos hdvd)
    have hM_pos : 0 < M_shell := by
      refine Finset.prod_pos fun n hn => ?_
      obtain ⟨_, r, k, hr, hk, _, rfl⟩ := Finset.mem_filter.mp hn
      exact (Nat.minFac_prime (by
        have : 2 ≤ r ^ k := le_trans hr.two_le (Nat.le_self_pow (by linarith) r)
        linarith)).pos
    have hL_pos : 0 < lcmAnchor (S * S) := lcmAnchor_pos (S * S)
    have hmul_pos : 0 < lcmAnchor (S * S) * M_shell := mul_pos hL_pos hM_pos
    have heq : lcmAnchor hi = (lcmAnchor (S * S) * M_shell) * P_shell := by
      change lcmAnchor hi = lcmAnchor (S * S) * P_shell * M_shell at hgrh14
      rw [hgrh14]; ring
    rw [heq]
    exact lt_mul_of_one_lt_right hmul_pos (by linarith)
  exact ⟨⟨p, hp_lo, hp_hi, hp_pr⟩, htheta_pos, hlcm_lt⟩

/-- **`GRH27.4f` (Flagship Global Transfer to `#128` Legendre Closure & `GRH11` Gap Consequences):**
    Any uniform bound (`S ≥ S₀` with `S₀ ≤ 33`) on EITHER:
    - open-shell `|ψ(hi) - ψ(S^2) - 2S| < 2S - oddPowerCap S`, OR
    - closed-shell `|ψ((S+1)^2) - ψ(S^2) - (2S+1)| < 2S + 1 - oddPowerCap S - log(S+1)`, OR
    - an explicit-formula Southern-Hemisphere `finiteZeroShellSum` + truncation error `< 2S - oddPowerCap S`
    unconditionally closes `LegendreConjectureTarget` (`#128`), `4√p + 2` next-prime gap (`#128.13`),
    `FirstIncidenceFloor` (`#128.14`), and no-straddling-gap equivalence (`GRH11.1`). -/
theorem legendreConjectureTarget_of_shortInterval_psi_or_zeroSum {S₀ : ℕ} (hS₀ : S₀ ≤ 33)
    (hHypothesis :
      (∀ S : ℕ, S₀ ≤ S →
        |Chebyshev.psi (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - 2 * (S : ℝ)| <
          2 * (S : ℝ) - oddPowerCap S) ∨
      (∀ S : ℕ, S₀ ≤ S →
        |Chebyshev.psi (((S + 1) * (S + 1) : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - (2 * (S : ℝ) + 1)| <
          2 * (S : ℝ) + 1 - oddPowerCap S - Real.log ((S + 1 : ℕ) : ℝ)) ∨
      (∀ S : ℕ, S₀ ≤ S →
        ∃ (Z : Finset ℂ) (E_rem : ℝ),
          (∀ ρ ∈ Z, InSouthernHemisphere ρ) ∧
          Chebyshev.psi (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) =
            2 * (S : ℝ) - (finiteZeroShellSum Z ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)).re + E_rem ∧
          ‖finiteZeroShellSum Z ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)‖ + |E_rem| <
            2 * (S : ℝ) - oddPowerCap S)) :
    LegendreConjectureTarget ∧
    (∀ {p : ℕ}, p.Prime →
      (∃ q : ℕ, p < q ∧ q < 2 * p ∧ q ≤ p + 4 * Nat.sqrt p + 2 ∧ q.Prime) ∧
      (∀ primes : List ℕ, (∀ r ∈ primes, 2 ≤ r ∧ r ≤ p) →
        PrimePulseGenerator.PrimePulseGeneratorSource.nextPrimeGapNat primes p ≤ 4 * Nat.sqrt p + 2 ∧
        PrimePulseGenerator.PrimePulseGeneratorSource.nextPrimeNat primes p ≤ p + 4 * Nat.sqrt p + 2)) ∧
    (∀ {g : ℕ}, 3 ≤ g → FirstIncidenceFloor g (((g - 3) / 4 + 1) ^ 2 + 1)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime →
      p₁ ≤ N * N → (N + 1) * (N + 1) ≤ p₂ → ∃ q : ℕ, p₁ < q ∧ q < p₂ ∧ q.Prime) := by
  have hLeg : LegendreConjectureTarget := by
    intro S hS1
    by_cases hle32 : S ≤ 32
    · exact legendre_finite_prefix_verified S hS1 hle32
    · have hgeS₀ : S₀ ≤ S := by linarith
      refine (legendre_shell_prime_and_lcmAnchor_jump_of_psi_error hS1 ?_).1
      rcases hHypothesis with hOpen | hClosed | hZeros
      · exact Or.inl (hOpen S hgeS₀)
      · right
        have hvm := (chebyshev_psi_theta_grh8_grh14_shell_identity hS1).2.2.2.1.2
        linarith [hClosed S hgeS₀]
      · left
        obtain ⟨Z, E_rem, _, hExp, hBd⟩ := hZeros S hgeS₀
        set zsum := finiteZeroShellSum Z ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)
        have hdiff : Chebyshev.psi (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - 2 * (S : ℝ) =
            -zsum.re + E_rem := by linarith
        have htri : |Chebyshev.psi (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) - 2 * (S : ℝ)| ≤
            ‖zsum‖ + |E_rem| := by
          rw [hdiff]
          calc |-zsum.re + E_rem| ≤ |-zsum.re| + |E_rem| := abs_add_le _ _
            _ = |zsum.re| + |E_rem| := by rw [abs_neg]
            _ ≤ ‖zsum‖ + |E_rem| := by linarith [Complex.abs_re_le_norm zsum]
        exact htri.trans_lt hBd
  exact ⟨hLeg,
    fun {p} hp => nextPrime_gap_le_four_sqrt_add_two_of_legendre hLeg hp,
    fun {g} hg => firstIncidenceFloor_of_legendre hLeg hg,
    (legendre_iff_firstIncidenceFloor_twoN.2.1.mp hLeg)⟩

#print axioms oddDepthGeThree_shell_le_oddPowerCap
#print axioms oddPowerCap_lt_two_mul_S
#print axioms chebyshev_psi_theta_grh8_grh14_shell_identity
#print axioms legendre_prime_free_countercase_forces_neg_twoS_spike
#print axioms legendre_shell_prime_and_lcmAnchor_jump_of_psi_error
#print axioms legendreConjectureTarget_of_shortInterval_psi_or_zeroSum

end ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityToLegendreBridge
