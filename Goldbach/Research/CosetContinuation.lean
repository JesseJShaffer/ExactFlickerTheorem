module

public import Goldbach.Research.SemiprimeDifference
public import Goldbach.OtherLocalLawsAndLimits
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.CosetContinuation

@[expose] public section

open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- A radius divisible by exactly the wheel primes that do not divide M. -/
def wheelRadius (W M : ℕ) : ℕ :=
  ∏ d ∈ W.primeFactors.filter (fun q => ¬ q ∣ M), d

theorem dvd_wheelRadius_iff {W M d : ℕ} (hW : 0 < W) (hd : Nat.Prime d) (hdW : d ∣ W) :
    d ∣ wheelRadius W M ↔ ¬ d ∣ M := by
  unfold wheelRadius
  rw [hd.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hdq⟩
    obtain ⟨hqW, hqM⟩ := Finset.mem_filter.mp hq
    exact ((Nat.prime_dvd_prime_iff_eq hd (Nat.prime_of_mem_primeFactors hqW)).mp hdq) ▸ hqM
  · intro h
    exact ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hd, hdW, hW.ne'⟩, h⟩, dvd_refl d⟩

/-- Two nonnegative representatives of M+r and M-r are simultaneously units modulo W. -/
theorem wheelRadius_clears_both {W M : ℕ} (hW : 0 < W) :
    let r := wheelRadius W M
    (M+r).Coprime W ∧ (M+(W-1)*r).Coprime W := by
  dsimp only
  let r := wheelRadius W M
  change (M+r).Coprime W ∧ (M+(W-1)*r).Coprime W
  have hsum : (W-1)*r+r = W*r := by
    nlinarith [congrArg (· * r) (Nat.sub_add_cancel hW)]
  constructor
  · by_contra h
    obtain ⟨d, hd, hplus, hdW⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hr : d ∣ r ↔ ¬ d ∣ M := dvd_wheelRadius_iff hW hd hdW
    by_cases hM : d ∣ M
    · exact (hr.mp ((Nat.dvd_add_right hM).mp hplus)) hM
    · exact hM ((Nat.dvd_add_left (hr.mpr hM)).mp hplus)
  · by_contra h
    obtain ⟨d, hd, hminus, hdW⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hr : d ∣ r ↔ ¬ d ∣ M := dvd_wheelRadius_iff hW hd hdW
    by_cases hM : d ∣ M
    · have hpart := (Nat.dvd_add_right hM).mp hminus
      have htotal : d ∣ (W-1)*r+r := hsum ▸ dvd_mul_of_dvd_left hdW r
      exact (hr.mp ((Nat.dvd_add_right hpart).mp htotal)) hM
    · exact hM ((Nat.dvd_add_left (dvd_mul_of_dvd_right (hr.mpr hM) (W-1))).mp hminus)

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

/-- Translate the midpoint by at most one wheel beyond R+3. This keeps the
    common multiple used for the two blocked windows exponentially bounded in R. -/
theorem exists_window_shift {W : ℕ} (hW : 0 < W) (M R : ℕ) :
    ∃ b : ℕ, R+3 ≤ b ∧ b ≤ R+3+W ∧ W ∣ M+b := by
  let s := M+R+3
  refine ⟨R+3+(W-s%W), by lia, by lia, ?_⟩
  have hmod := Nat.mod_lt s hW
  have heq : M+(R+3+(W-s%W)) = W*(s/W+1) := by
    have hdiv := Nat.mod_add_div s W
    dsimp [s] at *
    rw [Nat.mul_add, Nat.mul_one]
    lia
  exact ⟨s/W+1, heq⟩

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
  exact_mod_cast (show 2*b+R ≤ 3*R+6+2*W by lia)

/-- All sufficiently large midpoints in the indicated progression have both
    windows blocked, regardless of whether they possess a Goldbach pair. -/
theorem both_windows_composite_of_lcm_dvd {N b R : ℕ} (hbR : R+3 ≤ b)
    (hlarge : 3*b+R < N) (hf : Nat.lcmUpto (2*b+R) ∣ N+b) :
    (∀ a ≤ R, ¬ Nat.Prime (2*N-a)) ∧
      (∀ r ≤ R, ¬ Nat.Prime (N-r) ∧ ¬ Nat.Prime (N+r)) := by
  have hcover (d : ℕ) (hlo : 0 < d) (hhi : d ≤ 2*b+R) : d ∣ N+b :=
    (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)).trans hf
  constructor
  · intro a ha
    apply composite_from_sum (d := 2*b+a) (by lia) (by lia)
    have h := dvd_mul_of_dvd_left (hcover (2*b+a) (by lia) (by lia)) 2
    simpa only [show 2*N-a+(2*b+a) = (N+b)*2 by lia] using h
  · intro r hr
    constructor
    · apply composite_from_sum (d := b+r) (by lia) (by lia)
      simpa only [show N-r+(b+r) = N+b by lia] using hcover (b+r) (by lia) (by lia)
    · apply composite_from_sum (d := b-r) (by lia) (by lia)
      simpa only [show N+r+(b-r) = N+b by lia] using hcover (b-r) (by lia) (by lia)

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
    (show 0 < 2*F by lia) C (H+3*b+R+5)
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
    rw [show 2*N-p = q by lia]
    exact ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by lia⟩, hu,
      (SemiprimeDifference.square_procession_of_prime_product hp hq hpq).1⟩
  exact ⟨N, by lia, hclass, ⟨⟨p,q,hp,hq,hpq.le,hsum.symm⟩, hcheck⟩,
    both_windows_composite_of_lcm_dvd hbR (by lia) ((dvd_mul_left _ W).trans hFN)⟩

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
  have hcW : ¬c ∣ W := fun h => (show W < c by lia).not_ge (Nat.le_of_dvd hW h)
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
  have hb : c ≤ b := le_mul_of_one_le_left' (by lia : 1 ≤ A)
  have hNs : s ≤ A*s := le_mul_of_one_le_left' (by lia : 1 ≤ A)
  have hcb : c ∣ b := dvd_mul_left c A
  have hc2b : c ∣ 2*b := dvd_mul_of_dvd_right hcb 2
  have hcover (d : ℕ) (hd : 2 ≤ d) (hmax : d ≤ 2*b+R) (hcop : ¬ c ∣ d) : d ∣ A*s+b := by
    have hdL : d ∣ L := Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by lia,hmax⟩)
    have hdF := (Nat.dvd_ordCompl_of_dvd_not_dvd hdL hcop).trans (dvd_mul_left _ W)
    rw [hAs]
    exact dvd_mul_of_dvd_left (hdF.trans hFs) A
  have hnonzero (r : ℕ) (hr0 : 0 < r) (hr : r ≤ R) : ¬c ∣ r :=
    fun h => (show r < c by lia).not_ge (Nat.le_of_dvd hr0 h)
  have hmid : ¬ Nat.Prime (A*s) := fun hp => by
    rcases (Nat.prime_mul_iff.mp hp) with h | h <;> lia
  constructor
  · intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp only [Nat.sub_zero]
      intro hp
      rcases (Nat.prime_mul_iff.mp hp) with h | h <;> lia
    · apply composite_from_sum (d := 2*b+a) (by lia) (by lia)
      have hd := hcover (2*b+a) (by lia) (by lia)
        (fun h => hnonzero a ha0 ha ((Nat.dvd_add_right hc2b).mp h))
      simpa only [show 2*(A*s)-a+(2*b+a) = (A*s+b)*2 by lia] using dvd_mul_of_dvd_left hd 2
  · intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simpa using And.intro hmid hmid
    · constructor
      · apply composite_from_sum (d := b+r) (by lia) (by lia)
        have hd := hcover (b+r) (by lia) (by lia)
          (fun h => hnonzero r hr0 hr ((Nat.dvd_add_right hcb).mp h))
        simpa only [show A*s-r+(b+r) = A*s+b by lia] using hd
      · apply composite_from_sum (d := b-r) (by lia) (by lia)
        have hdiff : b-r+r = b := by lia
        have hdSum : c ∣ b-r+r := by simpa only [hdiff] using hcb
        have hd := hcover (b-r) (by lia) (by lia)
          (fun h => hnonzero r hr0 hr ((Nat.dvd_add_right h).mp hdSum))
        simpa only [show A*s+r+(b-r) = A*s+b by lia] using hd

open OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

private def windowTripleComp740648 (i : ℕ) : Bool :=
  if Nat.ble i 35 then
    !isPrimeSqrtExec (740648 - i) && !isPrimeSqrtExec (370324 - i) && !isPrimeSqrtExec (370324 + i)
  else true

private def windowTree740648 : ℕ → ℕ → Bool
  | 0, s => windowTripleComp740648 s
  | d + 1, s => windowTree740648 d s && windowTree740648 d (s + 2 ^ d)

private theorem windowTree740648_sound :
    ∀ d s i : ℕ, windowTree740648 d s = true → s ≤ i → i < s + 2 ^ d →
      windowTripleComp740648 i = true
  | 0, s, i, h, hlo, hhi => by
    have : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rwa [this]
  | d + 1, s, i, h, hlo, hhi => by
    simp only [windowTree740648, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with hlt | hge
    · exact windowTree740648_sound d s i h.1 hlo hlt
    · exact windowTree740648_sound d (s + 2 ^ d) i h.2 hge (by rw [pow_succ] at hhi; lia)

private theorem windows_740648_chunk0 : windowTree740648 4 0 = true := rfl
private theorem windows_740648_chunk1 : windowTree740648 4 16 = true := rfl
private theorem windows_740648_chunk2 : windowTree740648 3 32 = true := rfl

/-- A prime odd core on the E8 rail whose boundary and central windows are
    empty through 35. The interior rectangle has prime sides 67 and 740581. -/
theorem prime_core_pair_at_740648 :
    740648 = 8*92581 ∧ Nat.Prime 92581 ∧
    (∃ G : GoldbachPrimePair 740648, G.p₁ = 67 ∧ G.p₂ = 740581) ∧
    ∀ i ≤ 35, ¬ Nat.Prime (740648-i) ∧ ¬ Nat.Prime (370324-i) ∧ ¬ Nat.Prime (370324+i) := by
  refine ⟨rfl, by norm_num, ?_, ?_⟩
  · exact ⟨⟨67, 740581, by change Nat.Prime 67; norm_num,
      by change Nat.Prime 740581; norm_num, by norm_num, rfl⟩, rfl, rfl⟩
  · intro i hi
    have htri : windowTripleComp740648 i = true := by
      rcases lt_or_ge i 16 with h16 | h16
      · exact windowTree740648_sound 4 0 i windows_740648_chunk0 (Nat.zero_le i) h16
      · rcases lt_or_ge i 32 with h32 | h32
        · exact windowTree740648_sound 4 16 i windows_740648_chunk1 h16 h32
        · exact windowTree740648_sound 3 32 i windows_740648_chunk2 h32 (by lia)
    have hble : Nat.ble i 35 = true := Nat.ble_eq_true_of_le hi
    simp only [windowTripleComp740648, hble, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at htri
    have hcomp {n : ℕ} (hf : isPrimeSqrtExec n = false) : ¬ Nat.Prime n :=
      fun hp => Bool.noConfusion (hf.symm.trans ((isPrimeSqrtExec_eq_true_iff_prime n).mpr hp))
    exact ⟨hcomp htri.1.1, hcomp htri.1.2, hcomp htri.2⟩

end
end ExactFlickerTheorem.Goldbach.Research.CosetContinuation
