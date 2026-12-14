module

public import Goldbach.Research.CosetContinuation
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.AnalyticLegacy.CosetContinuationAnalytic

@[expose] public section

open Goldbach.Research
open Goldbach.Research.CosetContinuation
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- In each even target residue there is a fixed lower prime above any supplied
    bound, and arbitrarily large upper primes giving that target residue. -/
theorem unbounded_prime_pairs_on_coset {W : ℕ} (hW : 0 < W) (M K : ℕ) :
    ∃ p : ℕ, K < p ∧ Nat.Prime p ∧ ∀ B : ℕ, ∃ q : ℕ,
      max p B < q ∧ Nat.Prime q ∧ p + q ≡ 2*M [MOD W] := by
  let r := wheelRadius W M
  obtain ⟨hplus, hminus⟩ := wheelRadius_clears_both (M := M) hW
  obtain ⟨p, hpK, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq K hW.ne' hplus
  refine ⟨p, hpK, hp, ?_⟩
  intro B
  obtain ⟨q,hbig,hq,hqmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max p B) hW.ne' hminus
  have hsum : (M+r)+(M+(W-1)*r) = 2*M + W*r := by
    nlinarith [congrArg (· * r) (Nat.sub_add_cancel hW)]
  have hmod : 2*M + W*r ≡ 2*M [MOD W] := by simp [Nat.ModEq]
  exact ⟨q,hbig,hq,(hpmod.add hqmod).trans (hsum ▸ hmod)⟩

private theorem composite_from_sum {d n : ℕ} (hd : 2 ≤ d) (hlt : d < n)
    (h : d ∣ n + d) : ¬ Nat.Prime n := by
  intro hp
  have hdiv := (Nat.dvd_add_left (dvd_refl d)).mp h
  rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> linarith

/-- Cost of preserving a wheel while blocking both windows. The constants
    are explicit so the radius may grow in subsequent counting arguments. -/
theorem window_modulus_log_le {W b R : ℕ} (hW : 0 < W) (hb : b ≤ R+3+W) :
    Real.log ((W * Nat.lcmUpto (2*b+R) : ℕ) : ℝ) ≤
      Real.log (W : ℝ) + (Real.log 4 + 4) * (3*(R : ℝ)+6+2*(W : ℝ)) := by
  have hL := Nat.lcmUpto_pos (2*b+R)
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    ← Chebyshev.psi_eq_log_lcmUpto]
  apply add_le_add le_rfl
  apply (Chebyshev.psi_le_const_mul_self (by positivity)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (show 2*b+R ≤ 3*R+6+2*W by linarith)

/-- Every midpoint coset contains arbitrarily large genuine Goldbach targets
    where all lower complements through R and both sides of the central radius
    window through R are composite. The witness must lie between these windows. -/
theorem prime_pair_outside_both_windows {W : ℕ} (hW : 0 < W) (M R H : ℕ) :
    ∃ N : ℕ, H < N ∧ N ≡ M [MOD W] ∧
      (∃ G : GoldbachPrimePair (2*N), G.p₁ ∈
        SemiprimeDifference.matchingRectangles (Finset.Icc 2 N) (2*N)) ∧
      (∀ a ≤ R, ¬ Nat.Prime (2*N-a)) ∧
      (∀ r ≤ R, ¬ Nat.Prime (N-r) ∧ ¬ Nat.Prime (N+r)) := by
  obtain ⟨b,hbR,_,hWM⟩ := exists_window_shift hW M R
  let F := W * Nat.lcmUpto (2*b+R)
  have hF : 0 < F := Nat.mul_pos hW (Nat.lcmUpto_pos _)
  have hWF : W ∣ F := dvd_mul_right W _
  let C := (F-1)*b
  have hC : C+b = F*b := by
    dsimp [C]
    nlinarith [congrArg (· * b) (Nat.sub_add_cancel hF)]
  obtain ⟨p,hpK,hp,hmore⟩ := unbounded_prime_pairs_on_coset
    (show 0 < 2*F by linarith) C (H+3*b+R+5)
  obtain ⟨q,hbig,hq,hmod⟩ := hmore p
  have hpq : p < q := by simpa using hbig
  have heven : 2 ∣ p+q := (hmod.dvd_iff (dvd_mul_right 2 F)).mpr (dvd_mul_right 2 C)
  let N := (p+q)/2
  have hsum : 2*N = p+q := Nat.mul_div_cancel' heven
  have hNC : N ≡ C [MOD F] := Nat.ModEq.mul_left_cancel' (by norm_num : 2 ≠ 0) (hsum ▸ hmod)
  have hFN : F ∣ N+b := ((hNC.add_right b).dvd_iff (dvd_refl F)).mpr (hC ▸ dvd_mul_right F b)
  have hclass : N ≡ M [MOD W] := Nat.ModEq.add_right_cancel' b
    ((Nat.modEq_zero_iff_dvd.mpr (hWF.trans hFN)).trans (Nat.modEq_zero_iff_dvd.mpr hWM).symm)
  have hcheck : p ∈ SemiprimeDifference.matchingRectangles (Finset.Icc 2 N) (2*N) := by
    apply Finset.mem_filter.mpr
    have hu := (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div
      (show 2 ≤ p*q by nlinarith [hp.two_le, hq.two_le])).1.trans
      (LimitsAndBounds.GPFownershipRules.minFac_and_gpfOf_semiprime hp hq hpq.le).1
    rw [show 2*N-p = q by rw [hsum, Nat.add_sub_cancel_left]]
    exact ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by linarith⟩, hu,
      (SemiprimeDifference.square_procession_of_prime_product hp hq hpq).1⟩
  exact ⟨N, by linarith, hclass, ⟨⟨p,q,hp,hq,hpq.le,hsum.symm⟩, hcheck⟩,
    both_windows_composite_of_lcm_dvd hbR (by linarith) ((dvd_mul_left _ W).trans hFN)⟩

private theorem negative_residue_coprime {u W : ℕ} (hW : 0 < W) (hu : u.Coprime W) :
    ((W-1)*u).Coprime W := by
  apply Nat.Coprime.mul_left _ hu
  exact (Nat.coprime_self_sub_left hW).mpr (Nat.coprime_one_left W)

/-- A fixed multiple of a single large prime can have both windows blocked,
    even after specifying the prime's residue modulo any fixed wheel. The
    entire progression of primes satisfies the obstruction, with the two
    central composites at radius zero supplied directly by the multiplier. -/
theorem fixed_multiplier_prime_core_windows {A W u : ℕ} (hA : 2 ≤ A) (hW : 0 < W)
    (hu : u.Coprime W) (R : ℕ) :
    ∃ F v K : ℕ, 0 < F ∧ v.Coprime F ∧ W ∣ F ∧ v ≡ u [MOD W] ∧
      ∀ s : ℕ, K < s → s ≡ v [MOD F] →
      (∀ a ≤ R, ¬ Nat.Prime (2*(A*s)-a)) ∧
        (∀ r ≤ R, ¬ Nat.Prime (A*s-r) ∧ ¬ Nat.Prime (A*s+r)) := by
  obtain ⟨c,hcsize,hc,hcmod⟩ := Nat.forall_exists_prime_gt_and_modEq (W+R+3) hW.ne'
    (negative_residue_coprime hW hu)
  let b := A*c
  let L := Nat.lcmUpto (2*b+R)
  let F := W * (ordCompl[c] L)
  let v := (F-1)*c
  have hL : 0 < L := Nat.lcmUpto_pos _
  have hcW : ¬c ∣ W := fun h => (show W < c by linarith).not_ge (Nat.le_of_dvd hW h)
  have hF : 0 < F := Nat.mul_pos hW (Nat.pos_of_dvd_of_pos (Nat.ordCompl_dvd L c) hL)
  have hWF : W ∣ F := dvd_mul_right W _
  have hcF : c.Coprime F := (hc.coprime_iff_not_dvd.mpr hcW).mul_right
    (hc.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hc hL.ne'))
  have hv : v.Coprime F := negative_residue_coprime hF hcF
  have hvc : v+c = F*c := by dsimp [v]; nlinarith [congrArg (· * c) (Nat.sub_add_cancel hF)]
  have negu : (W-1)*u+u = W*u := by nlinarith [congrArg (· * u) (Nat.sub_add_cancel hW)]
  have hcuz : c+u ≡ 0 [MOD W] := (hcmod.add_right u).trans
    (Nat.modEq_zero_iff_dvd.mpr (negu ▸ dvd_mul_right W u))
  have hclass : v ≡ u [MOD W] := Nat.ModEq.add_left_cancel' c
    ((Nat.modEq_zero_iff_dvd.mpr (show W ∣ c+v by
      rw [add_comm,hvc]; exact dvd_mul_of_dvd_left hWF c)).trans hcuz.symm)
  refine ⟨F,v,4*b+2*R+4,hF,hv,hWF,hclass,?_⟩
  intro s hs hsmod
  have hFs : F ∣ s+c := ((hsmod.add_right c).dvd_iff (dvd_refl F)).mpr (hvc ▸ dvd_mul_right F c)
  have hAs : A*s+b = (s+c)*A := by dsimp [b]; ring
  have hb : c ≤ b := le_mul_of_one_le_left' (by linarith : 1 ≤ A)
  have hNs : s ≤ A*s := le_mul_of_one_le_left' (by linarith : 1 ≤ A)
  have hcb : c ∣ b := dvd_mul_left c A
  have hc2b : c ∣ 2*b := dvd_mul_of_dvd_right hcb 2
  have hcover (d : ℕ) (hd : 2 ≤ d) (hmax : d ≤ 2*b+R) (hcop : ¬ c ∣ d) : d ∣ A*s+b := by
    have hdL : d ∣ L := Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by linarith,hmax⟩)
    have hdF := (Nat.dvd_ordCompl_of_dvd_not_dvd hdL hcop).trans (dvd_mul_left _ W)
    rw [hAs]
    exact dvd_mul_of_dvd_left (hdF.trans hFs) A
  have hnonzero (r : ℕ) (hr0 : 0 < r) (hr : r ≤ R) : ¬c ∣ r :=
    fun h => (show r < c by linarith).not_ge (Nat.le_of_dvd hr0 h)
  have hmid : ¬ Nat.Prime (A*s) := Nat.not_prime_mul (by linarith) (by linarith)
  constructor
  · intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp only [Nat.sub_zero]
      exact Nat.not_prime_mul (by norm_num) (by linarith)
    · have hsub_a : 2*(A*s)-a+a = 2*(A*s) := Nat.sub_add_cancel (by linarith)
      apply composite_from_sum (d := 2*b+a) (by linarith) (by linarith)
      have hd := hcover (2*b+a) (by linarith) (by linarith)
        (fun h => hnonzero a ha0 ha ((Nat.dvd_add_right hc2b).mp h))
      simpa only [show 2*(A*s)-a+(2*b+a) = (A*s+b)*2 by linarith] using dvd_mul_of_dvd_left hd 2
  · intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simpa using And.intro hmid hmid
    · constructor
      · have hsub_r : A*s-r+r = A*s := Nat.sub_add_cancel (by linarith)
        apply composite_from_sum (d := b+r) (by linarith) (by linarith)
        have hd := hcover (b+r) (by linarith) (by linarith)
          (fun h => hnonzero r hr0 hr ((Nat.dvd_add_right hcb).mp h))
        simpa only [show A*s-r+(b+r) = A*s+b by linarith] using hd
      · have hdiff : b-r+r = b := Nat.sub_add_cancel (by linarith)
        apply composite_from_sum (d := b-r) (by linarith) (by linarith)
        have hdSum : c ∣ b-r+r := by simpa only [hdiff] using hcb
        have hd := hcover (b-r) (by linarith) (by linarith)
          (fun h => hnonzero r hr0 hr ((Nat.dvd_add_right h).mp hdSum))
        simpa only [show A*s+r+(b-r) = A*s+b by linarith] using hd

end
end ExactFlickerTheorem.Goldbach.AnalyticLegacy.CosetContinuationAnalytic
