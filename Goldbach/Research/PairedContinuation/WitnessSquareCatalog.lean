import Goldbach.Research.PairedContinuation.WitnessCommonPivots
import Goldbach.Research.PairedContinuation.SemiprimeWitnessPacking
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Square strata on jointly returned FTDM addresses. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

/-- The signed square lane is translated by the actual target. -/
theorem reflected_square_phase (E p m : ℤ) :
    (E-p^2)%m = (E%m + (-p^2)%m)%m := by
  simpa only [sub_eq_add_neg] using Int.add_emod E (-(p^2)) m

/-- An inert divisor of the translated sum forces two prime-square roots to
coincide with that divisor. This retains the diagonal, including q=3. -/
theorem inert_divisor_of_prime_square_pair {p r q T : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hq : q.Prime) (inert : q%4=3) (hd : q ∣ T) (squares : T=p^2+r^2) :
    p=q ∧ r=q := by
  have same : p=r := by
    by_contra h
    have : Fact q.Prime := ⟨hq⟩
    have hy : (r : ZMod q) ≠ 0 := by
      intro hz
      have hqr : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hz
      have hqp2 : q ∣ p ^ 2 := (Nat.dvd_add_left (dvd_pow hqr (by norm_num : 2 ≠ 0))).mp (squares ▸ hd)
      have hqp : q ∣ p := hq.dvd_of_dvd_pow hqp2
      have eq1 : p = q := ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
      have eq2 : r = q := ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr).symm
      exact h (eq1.trans eq2.symm)
    have hsumZ : ((p : ZMod q) ^ 2 + (r : ZMod q) ^ 2) = 0 := by
      have h0 : ((T : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff T q).mpr hd
      rw [squares] at h0
      push_cast at h0
      exact h0
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy (eq_neg_of_add_eq_zero_left hsumZ) inert
  subst r
  rw [squares,← two_mul] at hd
  rcases hq.dvd_mul.mp hd with h₂ | hsq
  · have h := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h₂
    rw [h] at inert
    norm_num at inert
  · have h := ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hsq)).symm
    exact ⟨h,h⟩

/-- On one returned pair the Gaussian restriction is applied to 2E-F. -/
theorem returned_double_square_diagonal {E F x p r q : ℕ} (hxf : x ≤ F) (hf : F ≤ E/2)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (inert : q%4=3) (hd : q ∣ 2*E-F)
    (pivot : E-x=p^2) (arm : E-(F-x)=r^2) :
    p=q ∧ r=q ∧ 2*x=F ∧ 2*E-F=2*q^2 := by
  have hFE : F ≤ E := hf.trans (Nat.div_le_self E 2)
  have hF2E : F ≤ 2 * E := hFE.trans (Nat.le_mul_of_pos_left E (Nat.succ_pos 1))
  have s1 := Nat.sub_add_cancel hxf
  have s2 := Nat.sub_add_cancel (hxf.trans hFE)
  have s3 := Nat.sub_add_cancel ((Nat.sub_le F x).trans hFE)
  have s4 := Nat.sub_add_cancel hF2E
  have sum : 2*E-F=p^2+r^2 := by linarith
  obtain ⟨rfl,rfl⟩ := inert_divisor_of_prime_square_pair hp hr hq inert hd sum
  exact ⟨rfl,rfl,by linarith,by rw [sum, two_mul]⟩

/-- Generate physical odd prime squares by their roots, with both endpoints included. -/
def oddPrimeSquares (L H : ℕ) : Finset ℕ :=
  ((Finset.Icc L.sqrt H.sqrt).filter fun p =>
    p.Prime ∧ p%2=1 ∧ L ≤ p^2 ∧ p^2 ≤ H).image (·^2)

theorem mem_oddPrimeSquares {L H n : ℕ} :
    n ∈ oddPrimeSquares L H ↔ L ≤ n ∧ n ≤ H ∧ ∃ p, p.Prime ∧ p%2=1 ∧ n=p^2 := by
  constructor
  · intro hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨_,h,odd,hl,hh⟩ := Finset.mem_filter.mp hp
    exact ⟨hl,hh,p,h,odd,rfl⟩
  · rintro ⟨hl,hh,p,hp,odd,rfl⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by simpa using Nat.sqrt_le_sqrt hl,by simpa using Nat.sqrt_le_sqrt hh⟩,
      hp,odd,hl,hh⟩,rfl⟩

/-- A physical band narrower than the local odd-square spacing contains at most one SQ-A. -/
theorem short_band_square_cap {L H : ℕ} (width : H < L+4*L.sqrt+4) :
    (oddPrimeSquares L H).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨hla,hha,p,_,op,rfl⟩ := mem_oddPrimeSquares.mp ha
  obtain ⟨hlb,hhb,r,_,orr,rfl⟩ := mem_oddPrimeSquares.mp hb
  have unique {s t : ℕ} (hs : L ≤ s^2) (ht : t^2 ≤ H) (os : s%2=1) (ot : t%2=1) :
      ¬ s < t := by
    intro lt
    have root : L.sqrt ≤ s := by simpa using Nat.sqrt_le_sqrt hs
    have gap : s+2 ≤ t := by
      have hs2 : s = 2 * (s / 2) + 1 := by linarith [Nat.div_add_mod s 2]
      have ht2 : t = 2 * (t / 2) + 1 := by linarith [Nat.div_add_mod t 2]
      have hdiv : s / 2 < t / 2 := by linarith
      have hdiv' : s / 2 + 1 ≤ t / 2 := Nat.succ_le_of_lt hdiv
      linarith
    have sqgap := Nat.pow_le_pow_left gap 2
    nlinarith
  have h := unique hla hhb op orr
  have j := unique hlb hha orr op
  exact congrArg (·^2) (Nat.le_antisymm (Nat.le_of_not_lt j) (Nat.le_of_not_lt h))

/-- Removing the single shared square on the pivot band and the squares on the
other band costs at most one address per center for each such square. -/
theorem square_hit_pivots_le {E : ℕ} {X J P S : Finset ℕ}
    (xe : ∀ x ∈ X, x ≤ E) (fit : ∀ F ∈ J, F ≤ E)
    (xf : ∀ x ∈ X, ∀ F ∈ J, x ≤ F) :
    (X.filter fun x => E-x ∈ P ∨ ∃ F ∈ J, E-(F-x) ∈ S).card ≤ P.card + J.card*S.card := by
  classical
  let pivot := X.filter fun x => E-x ∈ P
  let arm := fun F => X.filter fun x => E-(F-x) ∈ S
  have hP : pivot.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun x => E-x) (fun _ h => (Finset.mem_filter.mp h).2)
    intro x hx y hy eqn
    have h₁ := xe x (Finset.mem_filter.mp hx).1
    have h₂ := xe y (Finset.mem_filter.mp hy).1
    change E-x=E-y at eqn
    linarith [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂]
  have hS (F : ℕ) (hF : F ∈ J) : (arm F).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun x => E-(F-x)) (fun _ h => (Finset.mem_filter.mp h).2)
    intro x hx y hy eqn
    have h₁ := xf x (Finset.mem_filter.mp hx).1 F hF
    have h₂ := xf y (Finset.mem_filter.mp hy).1 F hF
    have hf := fit F hF
    change E-(F-x)=E-(F-y) at eqn
    linarith [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂,
      Nat.sub_add_cancel ((Nat.sub_le F x).trans hf),
      Nat.sub_add_cancel ((Nat.sub_le F y).trans hf)]
  have sub : (X.filter fun x => E-x ∈ P ∨ ∃ F ∈ J, E-(F-x) ∈ S) ⊆ pivot ∪ J.biUnion arm := by
    intro x hx
    obtain ⟨hx,h|⟨F,hF,h⟩⟩ := Finset.mem_filter.mp hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F,hF,Finset.mem_filter.mpr ⟨hx,h⟩⟩)
  have allArms := (Finset.card_biUnion_le (s := J) (t := arm)).trans (Finset.sum_le_sum hS)
  simp only [Finset.sum_const,smul_eq_mul] at allArms
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hP allArms))

/-- Across two short upper bands all diagonal square charges can be removed
from the shared pivot bank at a cost of at most one plus the number of centers. -/
theorem two_band_square_cost {E L H l h : ℕ} {X J : Finset ℕ}
    (xe : ∀ x ∈ X, x ≤ E) (fit : ∀ F ∈ J, F ≤ E) (xf : ∀ x ∈ X, ∀ F ∈ J, x ≤ F)
    (wp : H < L+4*L.sqrt+4) (wa : h < l+4*l.sqrt+4) :
    (X.filter fun x => E-x ∈ oddPrimeSquares L H ∨
      ∃ F ∈ J, E-(F-x) ∈ oddPrimeSquares l h).card ≤ 1+J.card := by
  have b := square_hit_pivots_le (P := oddPrimeSquares L H) (S := oddPrimeSquares l h) xe fit xf
  have a := Nat.mul_le_mul_left J.card (short_band_square_cap wa)
  rw [Nat.mul_one] at a
  exact b.trans (Nat.add_le_add (short_band_square_cap wp) a)

/-- At fixed half-gap d, only centers whose squares land in the translated
interval can contribute. Both prime factors are retained, including equality. -/
def factorCenters (L H d : ℕ) : Finset ℕ :=
  (Finset.Icc (L+d^2).sqrt (H+d^2).sqrt).filter fun c =>
    L+d^2 ≤ c^2 ∧ c^2 ≤ H+d^2 ∧ (c-d).Prime ∧ (c+d).Prime

def closeFactorProducts (L H D : ℕ) : Finset ℕ :=
  (Finset.range D).biUnion fun d => (factorCenters L H d).image (fun c => c^2-d^2)

theorem close_factor_product_mem {L H D p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (op : p%2=1) (orr : r%2=1) (order : p ≤ r) (lo : L ≤ p*r) (hi : p*r ≤ H)
    (gap : (r-p)/2 < D) : p*r ∈ closeFactorProducts L H D := by
  let c := (p+r)/2
  let d := (r-p)/2
  obtain ⟨h₁,h₂,_,hs,_⟩ := WitnessPacking.odd_factor_coordinates op orr order
  change c-d=p at h₁
  change c+d=r at h₂
  change c^2=p*r+d^2 at hs
  have hl : L+d^2 ≤ c^2 := by linarith
  have hh : c^2 ≤ H+d^2 := by linarith
  apply Finset.mem_biUnion.mpr
  refine ⟨d,Finset.mem_range.mpr gap,Finset.mem_image.mpr
    ⟨c,?_,by rw [hs, Nat.add_sub_cancel]⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨by simpa using Nat.sqrt_le_sqrt hl,by simpa using Nat.sqrt_le_sqrt hh⟩,
    hl,hh,h₁ ▸ hp,h₂ ▸ hr⟩

/-- Each half-gap costs at most the square-coordinate diameter of the physical band. -/
theorem close_factor_product_cap (L H D : ℕ) :
    (closeFactorProducts L H D).card ≤ D*(1+(H-L)/(2*L.sqrt+1)) := by
  have cap (d : ℕ) : (factorCenters L H d).card ≤ 1+(H-L)/(2*L.sqrt+1) := by
    apply WitnessPacking.square_coordinate_cap
    · intro c hc
      obtain ⟨_,hl,_,_,_⟩ := Finset.mem_filter.mp hc
      have h : L ≤ c^2 := (Nat.le_add_right L (d^2)).trans hl
      simpa using Nat.sqrt_le_sqrt h
    · intro a ha b hb
      obtain ⟨_,hla,hh,_,_⟩ := Finset.mem_filter.mp ha
      obtain ⟨_,hl,_,_,_⟩ := Finset.mem_filter.mp hb
      have hLH : L ≤ H := by linarith
      linarith [Nat.sub_add_cancel hLH]
  have row (d : ℕ) (_ : d ∈ Finset.range D) :
      ((factorCenters L H d).image (fun c => c^2-d^2)).card ≤ 1+(H-L)/(2*L.sqrt+1) :=
    Finset.card_image_le.trans (cap d)
  simpa only [closeFactorProducts, Finset.sum_const, Finset.card_range,smul_eq_mul] using
    (Finset.card_biUnion_le (s := Finset.range D)
      (t := fun d => (factorCenters L H d).image (fun c => c^2-d^2))).trans (Finset.sum_le_sum row)

/-- After square removal, each late upper composite has two distinct prime
factors at its actual LPF/GPF address. Earlier sources retain their own charges. -/
theorem distinct_factors_after_square_removal {A z L H n : ℕ} (hz : 3 ≤ z)
    (hl : L ≤ n) (hh : n ≤ H) (h₂ : 2 ≤ n) (floor : H/z < z^2)
    (head : earlierOwnersClear A z n) (free : n ∉ oddPrimeSquares L H) (bad : ¬ n.Prime) :
    ∃ p r, p.Prime ∧ r.Prime ∧ z ≤ p ∧ p < r ∧ n=p*r := by
  have row := composite_mem_upperProducts (by linarith : 0 < z) hl hh h₂ floor head bad
  obtain ⟨p,hp,hi⟩ := Finset.mem_biUnion.mp row
  obtain ⟨r,hr,heq⟩ := Finset.mem_image.mp hi
  obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp hp
  obtain ⟨hrI,hrP,_⟩ := Finset.mem_filter.mp hr
  have pp := (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime _).mp hpP
  have rp := (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime _).mp hrP
  have hzp := (Finset.mem_Icc.mp hpI).1
  have hpr := (Finset.mem_Icc.mp hrI).1
  refine ⟨p,r,pp,rp,hzp,lt_of_le_of_ne hpr ?_,heq.symm⟩
  rintro rfl
  apply free
  have odd := pp.odd_of_ne_two (Nat.ne_of_gt (by linarith))
  exact mem_oddPrimeSquares.mpr ⟨hl,hh,p,pp,Nat.odd_iff.mp odd,by simpa only [sq] using heq.symm⟩

/-- Removing a positive half-gap range also guarantees a separated LPF and
GPF for every composite remaining after the earlier proper P-ven screen. -/
theorem separated_factors_after_gap_removal {A z L H D n : ℕ} (hz : 3 ≤ z) (hD : 0 < D)
    (hl : L ≤ n) (hh : n ≤ H) (h₂ : 2 ≤ n) (floor : H/z < z^2)
    (head : earlierOwnersClear A z n) (free : n ∉ closeFactorProducts L H D) (bad : ¬ n.Prime) :
    ∃ p r, p.Prime ∧ r.Prime ∧ z ≤ p ∧ p < r ∧ n=p*r ∧ D ≤ (r-p)/2 := by
  have nonsquare : n ∉ oddPrimeSquares L H := by
    intro hs
    obtain ⟨_,_,p,hp,op,rfl⟩ := mem_oddPrimeSquares.mp hs
    rw [sq] at hl hh free
    exact free (close_factor_product_mem hp hp op op (Nat.le_refl _) hl hh
      (by rw [Nat.sub_self, Nat.zero_div]; exact hD))
  obtain ⟨p,r,hp,hr,hzp,hpr,rfl⟩ :=
    distinct_factors_after_square_removal hz hl hh h₂ floor head nonsquare bad
  refine ⟨p,r,hp,hr,hzp,hpr,rfl,le_of_not_gt fun gap => free ?_⟩
  exact close_factor_product_mem hp hr
    (Nat.odd_iff.mp (hp.odd_of_ne_two (Nat.ne_of_gt (by linarith))))
    (Nat.odd_iff.mp (hr.odd_of_ne_two (Nat.ne_of_gt (by linarith)))) hpr.le hl hh gap

/-- The open Legendre shell itself excludes every integer square. -/
theorem open_shell_has_no_odd_prime_square (s : ℕ) :
    oddPrimeSquares (s^2+1) ((s+1)^2-1) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hl,hh,p,_,_,rfl⟩ := mem_oddPrimeSquares.mp hn
  rcases le_or_gt p s with h | h
  · linarith [Nat.pow_le_pow_left h 2]
  · have hsq : (s+1)^2 ≤ p^2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2
    have hp : 0 < (s+1)^2 := by positivity
    exact Nat.not_lt_of_ge (hsq.trans hh) (Nat.sub_lt hp Nat.one_pos)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
