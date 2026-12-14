module

public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import ExactSpecies.PseudoRSC_canonicalDefinitions
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.NativeSpeciesEulerAndPeriodicLBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff smallOmega)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqExp cbExp local_primeEx_reconstruct_and_exclusivity)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 classify5Tuple exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.PseudoRSC_canonicalDefinitions (pseudoRankModelB)

/-!
# Native Species Euler–Dirichlet & Periodic `L`-Function Phase-Cancellation Bridge (`28-M1b`)
Pillar 20 bridge: PrimeEX Euler products, 14-species recovery of `LSeries 1 s` / `riemannZeta s`,
Model-B expectation `E_r * (1 + r * (Z_2 - 1))`, masked-phase decoupling, local phase-cancellation `Φ_p`,
and conductor-`N` twist `Φ_N * χ` exact sign flip.
-/

-- Section 1: Native PrimeEX Species Euler–Dirichlet Product

private theorem primeSupportFinset_eq_primeFactors {n : ℕ} (hn : 0 < n) : primeSupportFinset n = n.primeFactors := by
  ext p; rw [primeSupportFinset, mem_primeDivisorSupport_iff hn, Nat.mem_primeFactors_of_ne_zero hn.ne']

private theorem eDepthExec_eq_factorization {n p : ℕ} (hn : 0 < n) (hp : p.Prime) : eDepthExec n p = n.factorization p := by
  obtain ⟨hdvd, hnot⟩ := eDepthExec_spec hn hp.two_le
  refine le_antisymm ((hp.pow_dvd_iff_le_factorization hn.ne').mp hdvd) ?_
  by_contra hgt; exact hnot ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)))

/-- Multiplicative prime-local weight and Dirichlet series over the native PrimeEX prime support. -/
noncomputable def nativeSourceWeight (w : ℕ → ℕ → ℂ) (n : ℕ) : ℂ := ∏ p ∈ primeSupportFinset n, w p (eDepthExec n p)
noncomputable def nativeDirichletTerm (w : ℕ → ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else nativeSourceWeight w n * (n : ℂ) ^ (-s)
noncomputable def nativeDirichletSeries (w : ℕ → ℕ → ℂ) (s : ℂ) : ℂ := ∑' n : ℕ, nativeDirichletTerm w s n

private theorem nativeSourceWeight_eq_factorWeight (w : ℕ → ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    nativeSourceWeight w n = ∏ p ∈ n.primeFactors, w p (n.factorization p) := by
  unfold nativeSourceWeight; rw [primeSupportFinset_eq_primeFactors hn]
  exact Finset.prod_congr rfl fun _ hp => by rw [eDepthExec_eq_factorization hn (Nat.prime_of_mem_primeFactors hp)]

theorem nativeSourceWeight_coprime (w : ℕ → ℕ → ℂ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : Nat.Coprime m n) :
    nativeSourceWeight w (m * n) = nativeSourceWeight w m * nativeSourceWeight w n := by
  have hd := hc.disjoint_primeFactors
  rw [nativeSourceWeight_eq_factorWeight _ (Nat.mul_pos hm.bot_lt hn.bot_lt), nativeSourceWeight_eq_factorWeight _ hm.bot_lt,
    nativeSourceWeight_eq_factorWeight _ hn.bot_lt, hc.primeFactors_mul, Finset.prod_union hd, Nat.factorization_mul hm hn]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hz : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact Finset.disjoint_left.mp hd hp)
    rw [Finsupp.add_apply, hz, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hz : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact Finset.disjoint_right.mp hd hp)
    rw [Finsupp.add_apply, hz, zero_add]

theorem nativeDirichletTerm_norm_summable {w : ℕ → ℕ → ℂ} {s : ℂ} (hs : 1 < s.re) (hw : ∀ p e, ‖w p e‖ ≤ 1) :
    Summable (fun n => ‖nativeDirichletTerm w s n‖) := by
  refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn; · rw [nativeDirichletTerm, ite_eq_left rfl, norm_zero]; exact norm_nonneg _
  have hprod : ‖nativeSourceWeight w n‖ ≤ 1 := by
    rw [nativeSourceWeight, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hw _ _)
  change ‖nativeDirichletTerm w s n‖ ≤ ‖(n : ℂ) ^ (-s)‖
  rw [nativeDirichletTerm, ite_eq_right hn, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hprod

/-- **Native Species Euler Product (`1 < s.re`):** -/
theorem nativeDirichlet_hasEulerProduct {w : ℕ → ℕ → ℂ} {s : ℂ} (hs : 1 < s.re) (h0 : ∀ p, w p 0 = 1) (hw : ∀ p e, ‖w p e‖ ≤ 1) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, w p.val e * ((p.val : ℂ) ^ (-s)) ^ e) (nativeDirichletSeries w s) := by
  have hPow (p : Nat.Primes) (e : ℕ) : nativeDirichletTerm w s (p.val ^ e) = w p.val e * ((p.val : ℂ) ^ (-s)) ^ e := by
    have hCp : (((p.val ^ e : ℕ) : ℂ) ^ (-s)) = ((p.val : ℂ) ^ (-s)) ^ e := by
      induction e with
      | zero => simp
      | succ _ ih => rw [pow_succ p.val, Nat.cast_mul, Complex.natCast_mul_cpow, ih, pow_succ]
    have hPos : 0 < p.val ^ e := pow_pos p.prop.pos _
    rw [nativeDirichletTerm, ite_eq_right hPos.ne', nativeSourceWeight_eq_factorWeight _ hPos, hCp]
    rcases eq_or_ne e 0 with rfl | he; · rw [pow_zero, Nat.primeFactors_one, Finset.prod_empty, h0]
    rw [Nat.primeFactors_prime_pow he p.prop, Finset.prod_singleton, Nat.factorization_pow_self p.prop]
  have hMul : ∀ {m n : ℕ}, Nat.Coprime m n → nativeDirichletTerm w s (m * n) = nativeDirichletTerm w s m * nativeDirichletTerm w s n := fun {m n} hc => by
    rcases eq_or_ne m 0 with rfl | hm; · rw [zero_mul, nativeDirichletTerm, ite_eq_left rfl, zero_mul]
    rcases eq_or_ne n 0 with rfl | hn; · rw [mul_zero, nativeDirichletTerm, ite_eq_left rfl, mul_zero]
    rw [nativeDirichletTerm, ite_eq_right (mul_ne_zero hm hn), nativeDirichletTerm, ite_eq_right hm, nativeDirichletTerm,
      ite_eq_right hn, nativeSourceWeight_coprime w hm hn hc, Nat.cast_mul, Complex.natCast_mul_cpow]; ring
  simp_rw [← hPow]
  refine EulerProduct.eulerProduct_hasProd ?_ hMul (nativeDirichletTerm_norm_summable hs hw) (by rw [nativeDirichletTerm, ite_eq_left rfl])
  rw [nativeDirichletTerm, ite_eq_right one_ne_zero, nativeSourceWeight, primeSupportFinset_eq_primeFactors Nat.one_pos,
    Nat.primeFactors_one, Finset.prod_empty, Nat.cast_one, Complex.one_cpow, mul_one]

-- Section 2: Kernel 14-Species Subfamilies & Zeta Recovery

/-- Complete 14-tag alphabet of `ExactSpecies14` and subfamily Dirichlet series `kernelFourteenSeries`. -/
def exactSpecies14Alphabet : Finset ExactSpecies14 :=
  {.UNIT, .P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C}
noncomputable def kernelFourteenTerm (w : ℕ → ℕ → ℂ) (tag : ExactSpecies14) (s : ℂ) (n : ℕ) : ℂ :=
  if exactSpeciesOf n = tag then nativeDirichletTerm w s n else 0
noncomputable def kernelFourteenSeries (w : ℕ → ℕ → ℂ) (tag : ExactSpecies14) (s : ℂ) : ℂ := ∑' n : ℕ, kernelFourteenTerm w tag s n

theorem kernelFourteenSeries_unit (w : ℕ → ℕ → ℂ) (s : ℂ) : kernelFourteenSeries w .UNIT s = 1 := by
  have h1 : primeSupportFinset 1 = ∅ := by rw [primeSupportFinset_eq_primeFactors Nat.one_pos, Nat.primeFactors_one]
  have hUnit {n : ℕ} (hn : 0 < n) : exactSpeciesOf n = .UNIT ↔ n = 1 := by
    refine ⟨fun hTag => ?_, fun h => by subst h; simp only [exactSpeciesOf, classify5Tuple, indexedRSC5Of, h1, Finset.sum_empty]; rfl⟩
    set I := indexedRSC5Of n
    have hZero : I.k = 0 ∧ I.j = 0 ∧ I.ell = 0 := by
      by_cases h : (I.k == 0 && I.j == 0 && I.ell == 0) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
      · exfalso; change classify5Tuple I = .UNIT at hTag; unfold classify5Tuple at hTag
        rw [ite_eq_right h] at hTag; split_ifs at hTag
    obtain ⟨_, _, hj0, _, h_om, _, _⟩ := indexedRSC5_omega_and_bigOmega_conservation hn
    have hemp : n.primeFactors = ∅ := by
      rw [← primeSupportFinset_eq_primeFactors hn]; refine Finset.card_eq_zero.mp ?_
      have hj0z : I.j0 = 0 := by rw [hj0, hZero.2.1, Nat.zero_sub]
      exact show smallOmega n = 0 by rw [← h_om, hZero.1, hj0z, hZero.2.2]
    rcases Nat.primeFactors_eq_empty.mp hemp with rfl | hEq; · exact absurd rfl hn.ne'
    exact hEq
  have hTerm (n : ℕ) : kernelFourteenTerm w .UNIT s n = if n = 1 then 1 else 0 := by
    rcases eq_or_ne n 0 with rfl | hn; · rw [kernelFourteenTerm, nativeDirichletTerm, ite_eq_left rfl, ite_self, ite_eq_right zero_ne_one]
    simp only [kernelFourteenTerm, hUnit (Nat.pos_of_ne_zero hn)]
    by_cases hn1 : n = 1
    · subst hn1; rw [ite_eq_left rfl, ite_eq_left rfl, nativeDirichletTerm, ite_eq_right one_ne_zero, nativeSourceWeight, h1,
        Finset.prod_empty, Nat.cast_one, Complex.one_cpow, mul_one]
    · rw [ite_eq_right hn1, ite_eq_right hn1]
  unfold kernelFourteenSeries; simp_rw [hTerm]; rw [tsum_eq_single 1 (fun _ hn => ite_eq_right hn), ite_eq_left rfl]

theorem kernelFourteenSeries_partition {w : ℕ → ℕ → ℂ} {s : ℂ} (hs : 1 < s.re) (hw : ∀ p e, ‖w p e‖ ≤ 1) :
    (∑ tag ∈ exactSpecies14Alphabet, kernelFourteenSeries w tag s) = nativeDirichletSeries w s := by
  have hMem (tag : ExactSpecies14) : tag ∈ exactSpecies14Alphabet := by cases tag <;> simp [exactSpecies14Alphabet]
  have hSum (tag : ExactSpecies14) : Summable (kernelFourteenTerm w tag s) :=
    ((nativeDirichletTerm_norm_summable hs hw).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => by
      unfold kernelFourteenTerm; split_ifs; · exact le_rfl
      rw [norm_zero]; exact norm_nonneg _).of_norm
  unfold kernelFourteenSeries nativeDirichletSeries; rw [← Summable.tsum_finsetSum (fun tag _ => hSum tag)]
  refine tsum_congr fun n => ?_; unfold kernelFourteenTerm; rw [Finset.sum_eq_single (exactSpeciesOf n)]
  · exact ite_eq_left rfl
  · intro _ _ hne; exact ite_eq_right (Ne.symm hne)
  · intro h; exact absurd (hMem _) h

/-- **FTDM 14-Species Subfamilies Recover `LSeries 1 s` and `riemannZeta s` (`1 < s.re`):** -/
theorem ftdmFamilies_recover_zeta {s : ℂ} (hs : 1 < s.re) :
    let w1 : ℕ → ℕ → ℂ := fun _ _ => 1
    (∑ tag ∈ exactSpecies14Alphabet, kernelFourteenSeries w1 tag s) = LSeries 1 s ∧
    (∑ tag ∈ exactSpecies14Alphabet, kernelFourteenSeries w1 tag s) = riemannZeta s ∧
    1 + kernelFourteenSeries w1 .P_A s + kernelFourteenSeries w1 .P_B s + kernelFourteenSeries w1 .SQ_A s +
      kernelFourteenSeries w1 .SQ_B s + kernelFourteenSeries w1 .SQ_SQ s + kernelFourteenSeries w1 .C_A s +
      kernelFourteenSeries w1 .SQ_A_C_A s + kernelFourteenSeries w1 .SQ_B_C_A s + kernelFourteenSeries w1 .C_C s +
      kernelFourteenSeries w1 .P_SQ s + kernelFourteenSeries w1 .P_C s + kernelFourteenSeries w1 .SQ_C s +
      kernelFourteenSeries w1 .P_SQ_C s = riemannZeta s := by
  dsimp only
  have hOne : nativeDirichletSeries (fun _ _ => 1) s = LSeries 1 s := by
    unfold nativeDirichletSeries LSeries; refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn; · rw [nativeDirichletTerm, ite_eq_left rfl, LSeries.term_zero]
    simp only [nativeDirichletTerm, ite_eq_right hn, nativeSourceWeight, Finset.prod_const_one, one_mul,
      LSeries.term_of_ne_zero hn, Pi.one_apply, Complex.cpow_neg, one_div]
  have hL : (∑ tag ∈ exactSpecies14Alphabet, kernelFourteenSeries (fun _ _ => 1) tag s) = LSeries 1 s := by
    rw [kernelFourteenSeries_partition hs (fun _ _ => by simp), hOne]
  have hZ := hL.trans (LSeries_one_eq_riemannZeta hs)
  refine ⟨hL, hZ, ?_⟩; rw [← hZ]; simp [exactSpecies14Alphabet, kernelFourteenSeries_unit]; ring

-- Section 3: Model-B Expectation Identity & Masked-Phase Decoupling

/-- Optional prime-source mask and prime-local phase twist `p^e ↦ phase(p)^e * w(p, e)`. -/
noncomputable def maskedLocalWeight (keep : ℕ → Bool) (w : ℕ → ℕ → ℂ) (p e : ℕ) : ℂ := if e = 0 then 1 else if keep p then w p e else 0
noncomputable def phaseLocalWeight (phase : ℕ → ℂ) (w : ℕ → ℕ → ℂ) (p e : ℕ) : ℂ := phase p ^ e * w p e
private noncomputable def sqfreeLocalWeight (r : ℂ) (e : ℕ) : ℂ := if e = 0 then 1 else if e = 1 then r else 0
private noncomputable def oddParityLocalWeight (r : ℂ) (e : ℕ) : ℂ := r ^ (e % 2)

private theorem sqfreeLocalWeight_norm {r : ℂ} (hr : ‖r‖ ≤ 1) (e : ℕ) : ‖sqfreeLocalWeight r e‖ ≤ 1 := by
  unfold sqfreeLocalWeight; split_ifs
  · norm_num
  · exact hr
  · norm_num

private theorem oddParityLocalWeight_norm {r : ℂ} (hr : ‖r‖ ≤ 1) (e : ℕ) : ‖oddParityLocalWeight r e‖ ≤ 1 := by
  rw [oddParityLocalWeight, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr

private theorem sqfreeLocalSeries_eq (r z : ℂ) : (∑' e : ℕ, sqfreeLocalWeight r e * z ^ e) = 1 + r * z := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]; · simp [sqfreeLocalWeight]
  intro _ he; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he; simp [sqfreeLocalWeight, he.1, he.2]

private theorem oddParityLocalSeries_eq (r : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' e : ℕ, oddParityLocalWeight r e * z ^ e) = (1 + r * z) * (1 - z ^ 2)⁻¹ := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hEven : (fun k : ℕ => oddParityLocalWeight r (2 * k) * z ^ (2 * k)) = fun k => (z ^ 2) ^ k :=
    funext fun _ => by simp [oddParityLocalWeight, pow_mul]
  have hOdd : (fun k : ℕ => oddParityLocalWeight r (2 * k + 1) * z ^ (2 * k + 1)) = fun k => (r * z) * (z ^ 2) ^ k :=
    funext fun k => by
      have hmod : (2 * k + 1) % 2 = 1 := by rw [show 2 * k + 1 = 1 + k * 2 by ring, Nat.add_mul_mod_self_right]
      simp only [oddParityLocalWeight, hmod, pow_succ, pow_mul]; ring
  have he : Summable (fun k => oddParityLocalWeight r (2 * k) * z ^ (2 * k)) := by rw [hEven]; exact summable_geometric_of_norm_lt_one hz2
  have ho : Summable (fun k => oddParityLocalWeight r (2 * k + 1) * z ^ (2 * k + 1)) := by
    rw [hOdd]; exact (summable_geometric_of_norm_lt_one hz2).mul_left (r * z)
  rw [← tsum_even_add_odd he ho, hEven, hOdd, tsum_mul_left, tsum_geometric_of_norm_lt_one hz2]; ring

/-- **Masked-Phase Total Dirichlet Series Decoupling (`1 < s.re`):** -/
theorem maskedPhaseTotalSeries_decouples (keep : ℕ → Bool) (phase : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re) (hPhase : ∀ p, ‖phase p‖ ≤ 1) :
    nativeDirichletSeries (maskedLocalWeight keep (phaseLocalWeight phase (fun _ _ => 1))) s =
      (∏' p : Nat.Primes, if keep p.val then 1 + phase p.val * (p.val : ℂ) ^ (-s) else 1) *
        (∏' p : Nat.Primes, if keep p.val then (1 - (phase p.val * (p.val : ℂ) ^ (-s)) ^ 2)⁻¹ else 1) := by
  have hMP (f : ℕ → ℂ) (F : ℂ → ℂ) (hf0 : f 0 = 1) (hfn : ∀ e, ‖f e‖ ≤ 1) (hF : ∀ z : ℂ, ‖z‖ < 1 → (∑' e : ℕ, f e * z ^ e) = F z) :
      HasProd (fun p : Nat.Primes => if keep p.val then F (phase p.val * (p.val : ℂ) ^ (-s)) else 1)
        (nativeDirichletSeries (maskedLocalWeight keep (phaseLocalWeight phase (fun _ => f))) s) := by
    have hEu := nativeDirichlet_hasEulerProduct (w := maskedLocalWeight keep (phaseLocalWeight phase (fun _ => f))) hs (fun _ => ite_eq_left rfl)
      fun p e => by
        unfold maskedLocalWeight phaseLocalWeight; split_ifs
        · norm_num
        · rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hPhase p))).trans (hfn e)
        · norm_num
    have hFun : (fun p : Nat.Primes => ∑' e : ℕ, maskedLocalWeight keep (phaseLocalWeight phase (fun _ => f)) p.val e * ((p.val : ℂ) ^ (-s)) ^ e) =
        fun p => if keep p.val then F (phase p.val * (p.val : ℂ) ^ (-s)) else 1 := funext fun p => by
      by_cases hp : keep p.val = true
      · have hz : ‖phase p.val * (p.val : ℂ) ^ (-s)‖ < 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hPhase p.val)).trans_lt ((Complex.norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num))
        rw [ite_eq_left hp, ← hF _ hz]; refine tsum_congr fun e => ?_
        rcases eq_or_ne e 0 with rfl | he; · simp [maskedLocalWeight, hf0]
        simp only [maskedLocalWeight, ite_eq_right he, ite_eq_left hp, phaseLocalWeight, mul_pow]; ring
      · rw [ite_eq_right hp, tsum_eq_single 0]; · simp [maskedLocalWeight]
        intro _ he; simp [maskedLocalWeight, he, hp]
    rwa [hFun] at hEu
  have hE := hMP (sqfreeLocalWeight 1) (fun z => 1 + 1 * z) (ite_eq_left rfl) (sqfreeLocalWeight_norm (by simp)) (fun z _ => sqfreeLocalSeries_eq 1 z)
  have hQ := hMP (oddParityLocalWeight 0) (fun z => (1 - z ^ 2)⁻¹) (pow_zero _) (oddParityLocalWeight_norm (by simp))
    (fun _ hz => by simpa only [zero_mul, add_zero, one_mul] using oddParityLocalSeries_eq 0 hz)
  have hK := hMP (oddParityLocalWeight 1) (fun z => (1 + 1 * z) * (1 - z ^ 2)⁻¹) (pow_zero _) (oddParityLocalWeight_norm (by simp)) (fun _ hz => oddParityLocalSeries_eq 1 hz)
  have hW : (fun _ : ℕ => oddParityLocalWeight 1) = (fun _ _ => (1 : ℂ)) := funext fun _ => funext fun _ => one_pow _
  rw [hW] at hK
  have hMF : (fun p : Nat.Primes => (if keep p.val then 1 + 1 * (phase p.val * (p.val : ℂ) ^ (-s)) else 1) *
      (if keep p.val then (1 - (phase p.val * (p.val : ℂ) ^ (-s)) ^ 2)⁻¹ else 1)) =
      fun p => if keep p.val then (1 + 1 * (phase p.val * (p.val : ℂ) ^ (-s))) *
        (1 - (phase p.val * (p.val : ℂ) ^ (-s)) ^ 2)⁻¹ else 1 := funext fun p => by by_cases hp : keep p.val = true <;> simp [hp]
  have hMul := hE.mul hQ; rw [hMF] at hMul
  have hEq := hK.unique hMul; rw [← hE.tprod_eq, ← hQ.tprod_eq] at hEq; simpa only [one_mul] using hEq

/-- **Model-B Expectation Identity `E_r * (1 + r * (Z_2 - 1))` (`1 < s.re`, `‖r‖ ≤ 1`):** -/
theorem modelB_expectation_and_euler_identity {s r : ℂ} (hs : 1 < s.re) (hr : ‖r‖ ≤ 1) :
    (∀ E_r Z_2 : ℂ, r * (E_r * Z_2) + (1 - r) * E_r = E_r * (1 + r * (Z_2 - 1))) ∧
    (∑' n : ℕ, if n = 0 then 0 else r ^ (pseudoRankModelB (indexedRSC5Of n)) * (n : ℂ) ^ (-s)) =
      (∏' p : Nat.Primes, (1 + r * (p.val : ℂ) ^ (-s))) *
        (1 + r * ((∏' p : Nat.Primes, (1 - ((p.val : ℂ) ^ (-s)) ^ 2)⁻¹) - 1)) := by
  refine ⟨fun _ _ => by ring, ?_⟩
  have hDecomp (n : ℕ) : (if n = 0 then 0 else r ^ (pseudoRankModelB (indexedRSC5Of n)) * (n : ℂ) ^ (-s)) =
      r * nativeDirichletTerm (fun _ => oddParityLocalWeight r) s n + (1 - r) * nativeDirichletTerm (fun _ => sqfreeLocalWeight r) s n := by
    rcases eq_or_ne n 0 with rfl | hn; · simp [nativeDirichletTerm]
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn; set S := primeSupportFinset n; set I := indexedRSC5Of n
    have hOddW : nativeSourceWeight (fun _ => oddParityLocalWeight r) n = r ^ (I.k + I.ell) := by
      unfold nativeSourceWeight oddParityLocalWeight; rw [Finset.prod_pow_eq_pow_sum]; congr 1
      dsimp only [I, indexedRSC5Of]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => (local_primeEx_reconstruct_and_exclusivity _).2.2.2.2.2.symm
    have hSumB : (∑ p ∈ S, (sqExp (eDepthExec n p) + cbExp (eDepthExec n p))) = I.B + I.ell := by dsimp only [I, indexedRSC5Of]; rw [Finset.sum_add_distrib]
    rw [ite_eq_right hn, nativeDirichletTerm, ite_eq_right hn, nativeDirichletTerm, ite_eq_right hn, hOddW]
    rcases Nat.eq_zero_or_pos (I.B + I.ell) with h0 | hpos
    · have hell0 : I.ell = 0 := by linarith
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (hSumB.trans h0)
      have hAllOne : ∀ p ∈ S, eDepthExec n p = 1 ∧ linExp (eDepthExec n p) = 1 := fun p hp => by
        have hpr := (mem_primeDivisorSupport_iff hnPos).mp hp
        have hge1 : 1 ≤ eDepthExec n p := by rw [eDepthExec_eq_factorization hnPos hpr.1]; exact hpr.1.factorization_pos_of_dvd hn hpr.2
        have hrec := local_primeEx_reconstruct_and_exclusivity (eDepthExec n p)
        exact ⟨by linarith [hzero p hp, hrec.1, hrec.2.1], by linarith [hzero p hp, hrec.1, hrec.2.1]⟩
      have hSqfW : nativeSourceWeight (fun _ => sqfreeLocalWeight r) n = r ^ I.k := by
        have hCard : I.k = S.card := by dsimp only [I, indexedRSC5Of]; exact (Finset.sum_congr rfl fun p hp => (hAllOne p hp).2).trans (Finset.card_eq_sum_ones S).symm
        rw [hCard]; unfold nativeSourceWeight
        exact (Finset.prod_congr rfl fun p hp => by
          dsimp only; unfold sqfreeLocalWeight
          rw [(hAllOne p hp).1, ite_eq_right one_ne_zero, ite_eq_left rfl]).trans (Finset.prod_const r)
      have hRank : pseudoRankModelB I = I.k := by unfold pseudoRankModelB natMin; rw [h0, hell0, add_zero, Nat.sub_zero, Nat.sub_self, add_zero]
      rw [hSqfW, hRank, hell0, add_zero]; ring
    · have hEx : ∃ p ∈ S, 1 ≤ sqExp (eDepthExec n p) + cbExp (eDepthExec n p) := by
        by_contra hall
        have hsum0 : (∑ p ∈ S, (sqExp (eDepthExec n p) + cbExp (eDepthExec n p))) = 0 :=
          Finset.sum_eq_zero fun p hp => Nat.eq_zero_of_not_pos fun h1 => hall ⟨p, hp, h1⟩
        linarith
      obtain ⟨p, hp, hge⟩ := hEx; have hrec := (local_primeEx_reconstruct_and_exclusivity (eDepthExec n p)).1
      have hSqfW : nativeSourceWeight (fun _ => sqfreeLocalWeight r) n = 0 := by
        have hne0 : eDepthExec n p ≠ 0 := by linarith
        have hne1 : eDepthExec n p ≠ 1 := by linarith
        unfold nativeSourceWeight
        exact Finset.prod_eq_zero hp (by dsimp only; unfold sqfreeLocalWeight; rw [ite_eq_right hne0, ite_eq_right hne1])
      have hRank : pseudoRankModelB I = I.k + I.ell + 1 := by unfold pseudoRankModelB natMin; rw [Nat.sub_eq_zero_of_le hpos, Nat.sub_zero]
      rw [hSqfW, hRank, pow_succ]; ring
  have hLoc (f : ℕ → ℂ) (F : ℂ → ℂ) (hf0 : f 0 = 1) (hfn : ∀ e, ‖f e‖ ≤ 1) (hF : ∀ z : ℂ, ‖z‖ < 1 → (∑' e : ℕ, f e * z ^ e) = F z) :
      HasProd (fun p : Nat.Primes => F ((p.val : ℂ) ^ (-s))) (nativeDirichletSeries (fun _ => f) s) := by
    have h0 := nativeDirichlet_hasEulerProduct (w := fun _ => f) hs (fun _ => hf0) (fun _ => hfn)
    have hEq : (fun p : Nat.Primes => ∑' e : ℕ, f e * ((p.val : ℂ) ^ (-s)) ^ e) = fun p => F ((p.val : ℂ) ^ (-s)) :=
      funext fun p => hF _ ((Complex.norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num))
    rwa [hEq] at h0
  have hE := hLoc (sqfreeLocalWeight r) (fun z => 1 + r * z) (ite_eq_left rfl) (sqfreeLocalWeight_norm hr) (fun z _ => sqfreeLocalSeries_eq r z)
  have hQ := hLoc (oddParityLocalWeight 0) (fun z => (1 - z ^ 2)⁻¹) (pow_zero _) (oddParityLocalWeight_norm (by simp))
    (fun _ hz => by simpa only [zero_mul, add_zero, one_mul] using oddParityLocalSeries_eq 0 hz)
  have hK := hLoc (oddParityLocalWeight r) (fun z => (1 + r * z) * (1 - z ^ 2)⁻¹) (pow_zero _) (oddParityLocalWeight_norm hr) (fun _ hz => oddParityLocalSeries_eq r hz)
  have hSK := (nativeDirichletTerm_norm_summable (w := fun _ => oddParityLocalWeight r) hs fun _ => oddParityLocalWeight_norm hr).of_norm
  have hSE := (nativeDirichletTerm_norm_summable (w := fun _ => sqfreeLocalWeight r) hs fun _ => sqfreeLocalWeight_norm hr).of_norm
  simp_rw [hDecomp]; rw [(hSK.mul_left r).tsum_add (hSE.mul_left (1 - r)), tsum_mul_left, tsum_mul_left]
  change r * nativeDirichletSeries (fun _ => oddParityLocalWeight r) s + (1 - r) * nativeDirichletSeries (fun _ => sqfreeLocalWeight r) s = _
  rw [hK.unique (hE.mul hQ), hE.tprod_eq, hQ.tprod_eq]; ring

-- Section 4: Periodic `L`-Function Phase-Cancellation Bridge

/-- Local modulus-`p` zero-mean character `Φ_p(a) = (if a = 0 then p else 0) - 1`, orbit hits, and error. -/
noncomputable def resonantPhaseChar (p : ℕ) (a : ZMod p) : ℂ := (if a = 0 then (p : ℂ) else 0) - 1
def orbitHitCount {p : ℕ} (F : Finset (ZMod p)) (S : Finset ℕ) (a : ZMod p) : ℕ := (S.filter (fun R : ℕ => (R : ZMod p) + a ∈ F)).card
noncomputable def orbitPhaseError {p : ℕ} (F : Finset (ZMod p)) (S : Finset ℕ) (a : ZMod p) : ℂ :=
  (((p : ℤ) * (orbitHitCount F S a : ℤ) - (F.card : ℤ) * (S.card : ℤ) : ℤ) : ℂ)

/-- **Local Residue-Orbit Phase Cancellation & Entireness:** -/
theorem orbitPhaseError_sum_zero_and_entire {p : ℕ} [NeZero p] (F : Finset (ZMod p)) (S : Finset ℕ) :
    (∑ a : ZMod p, orbitHitCount F S a) = F.card * S.card ∧
    (∑ a : ZMod p, orbitPhaseError F S a) = 0 ∧ Differentiable ℂ (ZMod.LFunction (orbitPhaseError F S)) := by
  have hCount : (∑ a : ZMod p, orbitHitCount F S a) = F.card * S.card := by
    have h1 : (∑ a : ZMod p, orbitHitCount F S a) = ∑ a : ZMod p, ∑ R ∈ S, if (R : ZMod p) + a ∈ F then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun _ _ => by unfold orbitHitCount; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    calc ∑ R ∈ S, ∑ a : ZMod p, (if (R : ZMod p) + a ∈ F then (1 : ℕ) else 0)
        = ∑ _R ∈ S, F.card := Finset.sum_congr rfl fun R _ => by
          have hsh : (∑ a : ZMod p, if (R : ZMod p) + a ∈ F then (1 : ℕ) else 0) = ∑ z : ZMod p, if z ∈ F then (1 : ℕ) else 0 :=
            Equiv.sum_comp (Equiv.addLeft (R : ZMod p)) (fun z => if z ∈ F then (1 : ℕ) else 0)
          rw [hsh, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.card_eq_sum_ones]
      _ = F.card * S.card := by simp [mul_comm]
  have hZero : (∑ a : ZMod p, orbitPhaseError F S a) = 0 := by
    unfold orbitPhaseError
    have hCountC : (∑ a : ZMod p, (orbitHitCount F S a : ℂ)) = (F.card : ℂ) * (S.card : ℂ) := by rw [← Nat.cast_sum, hCount, Nat.cast_mul]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Finset.sum_sub_distrib, ← Finset.mul_sum, hCountC,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
  exact ⟨hCount, hZero, ZMod.differentiable_LFunction_of_sum_zero hZero⟩

theorem orbitPhaseError_singleton_eq_resonant (p : ℕ) : orbitPhaseError ({0} : Finset (ZMod p)) ({0} : Finset ℕ) = resonantPhaseChar p := by
  funext a; by_cases ha : a = 0
  · subst ha; simp [orbitPhaseError, orbitHitCount, resonantPhaseChar, Finset.filter_singleton]
  · simp [orbitPhaseError, orbitHitCount, resonantPhaseChar, ha]

theorem resonantPhaseChar_LFunction_eq_zeta {p : ℕ} [NeZero p] {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction (resonantPhaseChar p) s = ((p : ℂ) ^ (1 - s) - 1) * riemannZeta s := by
  let H := fun a : ZMod p => HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s
  have hone : ZMod.LFunction (fun _ : ZMod p => (1 : ℂ)) s = riemannZeta s := by
    simpa [HurwitzZeta.expZeta_zero] using ZMod.LFunction_stdAddChar_eq_expZeta (0 : ZMod p) s (Or.inr hs)
  have hc : (p : ℂ) ^ (-s) * ∑ a : ZMod p, H a = riemannZeta s := by simpa only [ZMod.LFunction, one_mul, H] using hone
  have hsum : (∑ a : ZMod p, resonantPhaseChar p a * H a) = (p : ℂ) * riemannZeta s - ∑ a : ZMod p, H a := by
    simp [resonantPhaseChar, sub_mul, Finset.sum_sub_distrib, ite_mul, H, HurwitzZeta.hurwitzZeta_zero]
  change (p : ℂ) ^ (-s) * (∑ a : ZMod p, resonantPhaseChar p a * H a) = _
  rw [hsum, mul_sub, hc, sub_eq_add_neg (1 : ℂ) s, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne p)), Complex.cpow_one]; ring

/-- **Local `LSeries Φ_p` Identity on `1 < s.re` (`riemannZeta s` and `LSeries 1 s`):** -/
theorem resonantPhaseChar_LSeries_eq_zeta {p : ℕ} [NeZero p] {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => resonantPhaseChar p (n : ZMod p)) s = ((p : ℂ) ^ (1 - s) - 1) * riemannZeta s ∧
    LSeries (fun n : ℕ => resonantPhaseChar p (n : ZMod p)) s = ((p : ℂ) ^ (1 - s) - 1) * LSeries 1 s := by
  have hL : LSeries (fun n : ℕ => resonantPhaseChar p (n : ZMod p)) s = ((p : ℂ) ^ (1 - s) - 1) * riemannZeta s := by
    rw [← ZMod.LFunction_eq_LSeries (resonantPhaseChar p) hs]
    exact resonantPhaseChar_LFunction_eq_zeta fun h => by simp only [h, Complex.one_re, lt_self_iff_false] at hs
  exact ⟨hL, hL.trans (by rw [LSeries_one_eq_riemannZeta hs])⟩

theorem resonantPhaseChar_zero_iff {p : ℕ} [NeZero p] (hp : 1 < p) {s : ℂ} (hs : s.re < 1) :
    ZMod.LFunction (resonantPhaseChar p) s = 0 ↔ riemannZeta s = 0 := by
  have hnorm : 1 < ‖(p : ℂ) ^ (1 - s)‖ := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne p)), Complex.sub_re, Complex.one_re]
    exact Real.one_lt_rpow (Nat.one_lt_cast.mpr hp) (sub_pos.mpr hs)
  have hne : (p : ℂ) ^ (1 - s) ≠ 1 := fun h => by simp only [h, norm_one, lt_self_iff_false] at hnorm
  rw [resonantPhaseChar_LFunction_eq_zeta fun h => by simp only [h, Complex.one_re, lt_self_iff_false] at hs, mul_eq_zero]
  exact or_iff_right (sub_ne_zero.mpr hne)

/-- **Conductor-`N` Periodic Twist Exact Sign Flip (`ZMod.LFunction` & `LSeries`):** -/
theorem resonantPhaseChar_twist_character {N : ℕ} [NeZero N] (hN : 1 < N) (χ : DirichletCharacter ℂ N) (s : ℂ) :
    ZMod.LFunction (fun a => resonantPhaseChar N a * χ a) s = -DirichletCharacter.LFunction χ s := by
  have h : (fun a : ZMod N => resonantPhaseChar N a * χ a) = fun a => -(χ a) := funext fun a => by
    by_cases ha : a = 0; · subst a; simp [χ.map_zero' (ne_of_gt hN)]
    simp [resonantPhaseChar, ha]
  rw [h]; simp only [DirichletCharacter.LFunction, ZMod.LFunction, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem resonantPhaseChar_twist_LSeries {N : ℕ} [NeZero N] (hN : 1 < N) (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => resonantPhaseChar N (n : ZMod N) * χ (n : ZMod N)) s = -LSeries (fun n : ℕ => χ (n : ZMod N)) s := by
  rw [← ZMod.LFunction_eq_LSeries (fun a => resonantPhaseChar N a * χ a) hs, resonantPhaseChar_twist_character hN χ s, DirichletCharacter.LFunction_eq_LSeries χ hs]

-- Section 5: Master Pillar-20 `28-M1b` Bundle

/-- **Master Pillar-20 (`28-M1b`) Native Species Euler–Dirichlet & Periodic `L`-Function Bundle:** -/
def NativeSpeciesEulerAndPeriodicLBundle : Prop :=
  (∀ (w : ℕ → ℕ → ℂ) (s : ℂ), 1 < s.re → (∀ p, w p 0 = 1) → (∀ p e, ‖w p e‖ ≤ 1) →
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, w p.val e * ((p.val : ℂ) ^ (-s)) ^ e) (nativeDirichletSeries w s)) ∧
  (∀ (s : ℂ), 1 < s.re → (∑ tag ∈ exactSpecies14Alphabet, kernelFourteenSeries (fun _ _ => 1) tag s) = LSeries 1 s ∧
    (∑ tag ∈ exactSpecies14Alphabet, kernelFourteenSeries (fun _ _ => 1) tag s) = riemannZeta s) ∧
  (∀ (s r : ℂ), 1 < s.re → ‖r‖ ≤ 1 → (∀ E_r Z_2 : ℂ, r * (E_r * Z_2) + (1 - r) * E_r = E_r * (1 + r * (Z_2 - 1))) ∧
    (∑' n : ℕ, if n = 0 then 0 else r ^ (pseudoRankModelB (indexedRSC5Of n)) * (n : ℂ) ^ (-s)) =
      (∏' p : Nat.Primes, (1 + r * (p.val : ℂ) ^ (-s))) * (1 + r * ((∏' p : Nat.Primes, (1 - ((p.val : ℂ) ^ (-s)) ^ 2)⁻¹) - 1))) ∧
  (∀ (keep : ℕ → Bool) (phase : ℕ → ℂ) (s : ℂ), 1 < s.re → (∀ p, ‖phase p‖ ≤ 1) →
    nativeDirichletSeries (maskedLocalWeight keep (phaseLocalWeight phase (fun _ _ => 1))) s =
      (∏' p : Nat.Primes, if keep p.val then 1 + phase p.val * (p.val : ℂ) ^ (-s) else 1) *
        (∏' p : Nat.Primes, if keep p.val then (1 - (phase p.val * (p.val : ℂ) ^ (-s)) ^ 2)⁻¹ else 1)) ∧
  (∀ (p : ℕ) [NeZero p] (F : Finset (ZMod p)) (S : Finset ℕ),
    (∑ a : ZMod p, orbitPhaseError F S a) = 0 ∧ Differentiable ℂ (ZMod.LFunction (orbitPhaseError F S))) ∧
  (∀ (p : ℕ) [NeZero p] (s : ℂ), 1 < s.re →
    LSeries (fun n : ℕ => resonantPhaseChar p (n : ZMod p)) s = ((p : ℂ) ^ (1 - s) - 1) * riemannZeta s ∧
    LSeries (fun n : ℕ => resonantPhaseChar p (n : ZMod p)) s = ((p : ℂ) ^ (1 - s) - 1) * LSeries 1 s) ∧
  (∀ (p : ℕ) [NeZero p], 1 < p → ∀ (s : ℂ), s.re < 1 → (ZMod.LFunction (resonantPhaseChar p) s = 0 ↔ riemannZeta s = 0)) ∧
  (∀ (N : ℕ) [NeZero N], 1 < N → ∀ (χ : DirichletCharacter ℂ N) (s : ℂ), 1 < s.re →
    LSeries (fun n : ℕ => resonantPhaseChar N (n : ZMod N) * χ (n : ZMod N)) s = -LSeries (fun n : ℕ => χ (n : ZMod N)) s ∧
    ZMod.LFunction (fun a => resonantPhaseChar N a * χ a) s = -DirichletCharacter.LFunction χ s)

theorem nativeSpeciesEulerAndPeriodicLBundle_holds : NativeSpeciesEulerAndPeriodicLBundle :=
  ⟨fun _ _ hs h0 hw => nativeDirichlet_hasEulerProduct hs h0 hw,
   fun _ hs => ⟨(ftdmFamilies_recover_zeta hs).1, (ftdmFamilies_recover_zeta hs).2.1⟩,
   fun _ _ hs hr => modelB_expectation_and_euler_identity hs hr,
   fun keep phase _ hs hPhase => maskedPhaseTotalSeries_decouples keep phase hs hPhase,
   fun _ _ F S => ⟨(orbitPhaseError_sum_zero_and_entire F S).2.1, (orbitPhaseError_sum_zero_and_entire F S).2.2⟩,
   fun _ _ _ hs => resonantPhaseChar_LSeries_eq_zeta hs,
   fun p [NeZero p] hp s hs => resonantPhaseChar_zero_iff (p := p) hp (s := s) hs,
   fun _ _ hN χ s hs => ⟨resonantPhaseChar_twist_LSeries hN χ hs, resonantPhaseChar_twist_character hN χ s⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.NativeSpeciesEulerAndPeriodicLBridge
