module

public import GpfHeadProjection

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
  (primeFactorsList_length_le_of_lt_pow)
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

@[expose] public section

/-- Remove the obligatory medium prime before locating the cubic frontier.
This counts repeated labels, including those not in the proper bank. -/
theorem gpf_cube_depth {N x y z : ℕ} (hn : 4 ≤ N)
    (hl : N*N < x) (hh : x ≤ N*N+2*N)
    (hcut : N*N+2*N < (y+1)*(z+1)^3)
    (hm : y < x.minFac ∧ x.minFac ≤ z) :
    y < headPart (z+1) x ∧ futurePart (z+1) x < (z+1)^3 ∧
    (futurePart (z+1) x).primeFactorsList.length ≤ 2 := by
  have hx : 0 < x := Nat.zero_lt_of_lt hl
  have hprod := head_future_product (z+1) hx
  have hpos : 0 < headPart (z+1) x * futurePart (z+1) x := hprod.symm ▸ hx
  have hv : 0 < futurePart (z+1) x := Nat.pos_of_mul_pos_left hpos
  have hm' := (head_part_support (q := z+1) hx).mpr
    ⟨Nat.minFac_prime (by nlinarith),Nat.minFac_dvd x,Nat.lt_succ_of_le hm.2⟩
  have hw := hm.1.trans_le (Nat.le_of_dvd (Nat.pos_of_mul_pos_right hpos)
    (Nat.dvd_of_mem_primeFactors hm'))
  have hv3 : futurePart (z+1) x < (z+1)^3 := by
    by_contra! h
    exact hcut.not_ge ((Nat.mul_le_mul hw h).trans (hprod.le.trans hh))
  refine ⟨hw,hv3,primeFactorsList_length_le_of_lt_pow hv ?_ hv3⟩
  intro p hp hd
  exact ((future_part_support hx).mp
    ((Nat.mem_primeFactors_of_ne_zero hv.ne').mpr ⟨hp,hd⟩)).2.2

theorem gpf_square_no_pairs {N z : ℕ} (S : Finset ℕ) (hs : N < (z+1)*(z+1)) :
    shortQuintetPairs (futureLabels (z+1) S) N = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht',hle⟩ := Finset.mem_filter.mp ht
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp ht'
  have hprod : ∏ _a ∈ t, (z+1) ≤ ∏ a ∈ t, a :=
    Finset.prod_le_prod fun a ha => (Finset.mem_filter.mp (hsub ha)).2
  rw [Finset.prod_const,hcard,pow_two] at hprod
  exact hs.not_ge (hprod.trans hle)

/-- The only negative medium debit is one unit for a distinct proper
pair. The equivalence covers both sides of the long-product boundary. -/
theorem gpf_cube_credit {N x y z : ℕ} (hn : 4 ≤ N)
    (hl : N*N < x) (hh : x ≤ N*N+2*N)
    (hs : N < (z+1)*(z+1)) (hcut : N*N+2*N < (y+1)*(z+1)^3)
    (hm : y < x.minFac ∧ x.minFac ≤ z) :
    let v := futurePart (z+1) x
    let T := placedFuture N (z+1) x
    (gpfMediumPrice N y z x < 0 ↔
        ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ v = a*b ∧ T = {a,b}) ∧
    (-1 ≤ gpfMediumPrice N y z x ∧ gpfMediumPrice N y z x ≤ 1) := by
  intro v T
  have hx := Nat.zero_lt_of_lt hl
  have hpos : 0 < headPart (z+1) x * v := by
    rw [show v = futurePart (z+1) x from rfl,head_future_product _ hx]
    exact hx
  have hv : 0 < v := Nat.pos_of_mul_pos_left hpos
  have hcap : v < (z+1)^3 := (gpf_cube_depth hn hl hh hcut hm).2.1
  have he : shortQuintetPairs T N = ∅ := gpf_square_no_pairs _ hs
  have hval : gpfMediumPrice N y z x = 1-(T.card : ℤ) := by
    rw [gpfMediumPrice,ite_eq_left hm,gpfFace,ite_eq_left he]
  have hT : T = v.primeFactors.filter (fun p => p ≤ N) := future_part_marks (z+1) hl
  have htwo (h : 2 ≤ T.card) :
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ v = a*b ∧ T = {a,b} := by
    obtain ⟨s,hsub,h2⟩ := Finset.exists_subset_card_eq h
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h2
    have ha := hsub (show a ∈ ({a,b} : Finset ℕ) by simp)
    have hb := hsub (show b ∈ ({a,b} : Finset ℕ) by simp)
    have htv : T ⊆ v.primeFactors := hT ▸ Finset.filter_subset _ _
    have pa := Nat.prime_of_mem_primeFactors (htv ha)
    have pb := Nat.prime_of_mem_primeFactors (htv hb)
    have hdiv : a*b ∣ v := by
      have d := (Finset.prod_dvd_prod_of_subset _ _ id (hsub.trans htv)).trans
        (Nat.prod_primeFactors_dvd v)
      simpa [hab] using d
    obtain ⟨c,hc⟩ := hdiv
    have h1 : c = 1 := by
      by_contra hc1
      have hc0 := Nat.pos_of_mul_pos_left (hc ▸ hv : 0 < a*b*c)
      have hp := (Nat.mem_primeFactors_of_ne_zero hv.ne').mpr
        ⟨Nat.minFac_prime hc1,(Nat.minFac_dvd c).trans
          (show c ∣ v from ⟨a*b,hc.trans (mul_comm _ _)⟩)⟩
      have hq := ((future_part_support hx).mp hp).2.2.trans (Nat.le_of_dvd hc0 (Nat.minFac_dvd c))
      have ht : (z+1)*(z+1) ≤ a*b := Nat.mul_le_mul (Finset.mem_filter.mp ha).2
        (Finset.mem_filter.mp hb).2
      rw [pow_succ,pow_two] at hcap
      exact hcap.not_ge ((Nat.mul_le_mul ht hq).trans_eq hc.symm)
    rw [h1,mul_one] at hc
    refine ⟨a,b,pa,pb,hab,hc,Finset.Subset.antisymm ?_ hsub⟩
    rw [hc,Nat.primeFactors_mul pa.ne_zero pb.ne_zero,pa.primeFactors,
      pb.primeFactors,Finset.singleton_union] at htv
    exact htv
  have hsize : T.card ≤ 2 := by
    by_contra! h
    obtain ⟨a,b,_,_,hab,_,ht⟩ := htwo h.le
    simp [ht,hab] at h
  rw [hval]
  constructor
  · constructor
    · intro h
      apply htwo
      exact_mod_cast (show (2:ℤ) ≤ T.card by linarith)
    · rintro ⟨a,b,_,_,hab,_,heq⟩
      simp [heq,hab]
  · have h : (T.card : ℤ) ≤ 2 := by exact_mod_cast hsize
    constructor <;> linarith [Int.natCast_nonneg T.card]

open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
  (gpfOf gpfOf_prime_and_dvd mem_primeSupport_le_gpfOf mem_primeSupportFinset_iff)

/-- No terminal or prime on the terminal axis has been chosen.
The two product bounds suffice to collapse the cofactor support. -/
theorem gpf_cube_cofactor {N y z u : ℕ} (hu : 2 ≤ u)
    (hm : y < u.minFac ∧ u.minFac ≤ z)
    (hcut : N*N+2*N < (y+1)*(z+1)^3)
    (hq : u*(z+1) ≤ N*N+2*N) (hg : u*gpfOf u ≤ N*N+2*N) :
    gpfFuture N z u = if z < gpfOf u then {gpfOf u} else ∅ := by
  obtain ⟨pg,dg,_⟩ := gpfOf_prime_and_dvd hu
  have hu0 : 0 < u := by linarith
  have hgn : gpfOf u ≤ N := by
    by_contra! h
    nlinarith [Nat.mul_le_mul h (h.trans_le (Nat.le_of_dvd hu0 dg))]
  have hle (p : ℕ) (ha : p ∈ gpfFuture N z u) : z < p ∧ p ≤ gpfOf u := by
    obtain ⟨ha',hp⟩ := Finset.mem_filter.mp ha
    have hm' := (Nat.mem_primeFactors_of_ne_zero hu0.ne').mp (Finset.mem_filter.mp ha').1
    exact ⟨hp,mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff hu0).mpr hm')⟩
  split
  next hi =>
    apply Finset.Subset.antisymm
    · intro a ha
      rw [Finset.mem_singleton]
      by_contra hne
      have pa := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have da := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have qa := (hle a ha).1
      have p0 := Nat.minFac_prime (by linarith : u ≠ 1)
      have hco := pa.coprime_iff_not_dvd.mpr (fun d => hne ((Nat.prime_dvd_prime_iff_eq pa pg).mp d))
      have hco' : u.minFac.Coprime (a*gpfOf u) := by
        apply p0.coprime_iff_not_dvd.mpr
        intro hd
        rcases p0.dvd_mul.mp hd with d|d
        · exact (hm.2.trans_lt qa).ne ((Nat.prime_dvd_prime_iff_eq p0 pa).mp d)
        · exact (hm.2.trans_lt hi).ne ((Nat.prime_dvd_prime_iff_eq p0 pg).mp d)
      have hdiv := hco'.mul_dvd_of_dvd_of_dvd (Nat.minFac_dvd u)
        (hco.mul_dvd_of_dvd_of_dvd da dg)
      apply hcut.not_ge
      calc
        (y+1)*(z+1)^3 = ((y+1)*((z+1)*(z+1)))*(z+1) := by ring
        _ ≤ u*(z+1) := Nat.mul_le_mul_right _
          ((Nat.mul_le_mul hm.1 (Nat.mul_le_mul qa hi)).trans (Nat.le_of_dvd hu0 hdiv))
        _ ≤ _ := hq
    · exact Finset.singleton_subset_iff.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨pg,dg,hu0.ne'⟩,hgn⟩,hi⟩)
  next hi =>
    exact Finset.eq_empty_iff_forall_notMem.mpr fun p h => hi ((hle p h).1.trans_le (hle p h).2)

/-- Scalar price on a whole column. The diagonal of a repeated
terminal is zero. No factorization of a destination is used. -/
theorem gpf_cube_scalar {N y z u : ℕ} (hu : 2 ≤ u)
    (hm : y < u.minFac ∧ u.minFac ≤ z)
    (hs : N < (z+1)*(z+1)) (hcut : N*N+2*N < (y+1)*(z+1)^3)
    (hq : u*(z+1) ≤ N*N+2*N) (hg : u*gpfOf u ≤ N*N+2*N) (hz : u*z ≤ N*N) :
    gpfColumn N y z u =
      (if u ≤ N ∧ gpfOf u ≤ z then 1 else 0) -
      (if N < u ∧ z < gpfOf u ∧ u*gpfOf u ≤ N*N then 1 else 0) := by
  rw [gpfColumn,ite_eq_left ⟨hu,hm.1,hm.2,hg⟩,gpf_cube_cofactor hu hm hcut hq hg]
  by_cases big : z < gpfOf u
  · have small : u/gpfOf u ≤ N := by
      have hm' : u/gpfOf u*(gpfOf u*(z+1)) = u*(z+1) := by
        rw [← mul_assoc,Nat.div_mul_cancel (gpfOf_prime_and_dvd hu).2.1]
      by_contra! h
      have hhigh := hs.trans_le (Nat.mul_le_mul_right (z+1) (Nat.succ_le_of_lt big))
      have he := Nat.mul_le_mul h hhigh
      rw [hm'] at he
      nlinarith
    rcases le_or_gt u N with h|h
    · simp [big,big.not_ge,h,h.not_gt,gpfFace,shortQuintetPairs]
    rcases le_or_gt (u*gpfOf u) (N*N) with h'|h'
    · simp [big,h,h.not_ge,h',h'.not_gt,hz.not_gt,shortQuintetPairs,small]
    · simp [big,h.not_ge,h'.not_ge,h',gpfFace,shortQuintetPairs]
  · have le := le_of_not_gt big
    have low := (Nat.mul_le_mul_left u le).trans hz
    by_cases h : u ≤ N <;> simp [h,big,le,hz.not_gt,low.not_gt,gpfFace,shortQuintetPairs]

/-- The thirteenth-root chart satisfies all size conditions from 16.
Only the one-sided power bound on y is used. -/
theorem gpf_cube_geometry {N y z : ℕ} (hn : 16 ≤ N) (hy : y^13 ≤ N)
    (hlo : (y+1)*z^3 ≤ N*N+2*N) (hhi : N*N+2*N < (y+1)*(z+1)^3) :
    N < (z+1)*(z+1) ∧ 2*z ≤ N ∧ 2 ≤ z ∧ y ≤ z ∧ N*(N+2) < (z+1)^5 := by
  have hyy : (y+1)^2 ≤ N := by
    rcases lt_or_ge y 2 with h|h
    · nlinarith
    have hle : y+1 ≤ y^2 := by nlinarith
    calc
      _ ≤ (y^2)^2 := Nat.pow_le_pow_left hle _
      _ = y^4 := by ring
      _ ≤ y^13 := Nat.pow_le_pow_right (by linarith) (by norm_num)
      _ ≤ N := hy
  have hs : N < (z+1)*(z+1) := by
    by_contra! he
    have h : ((y+1)*(z+1)^3)^2 ≤ (N*N)^2 := by
      calc
        _ = (y+1)^2*((z+1)*(z+1))^3 := by ring
        _ ≤ N*N^3 := Nat.mul_le_mul hyy (Nat.pow_le_pow_left he 3)
        _ = (N*N)^2 := by ring
    exact h.not_gt (Nat.pow_lt_pow_left (by linarith : N*N < (y+1)*(z+1)^3) (by norm_num))
  have hz : 2*z ≤ N := by
    by_contra! he
    have h : 8*(N*N+2*N) ≤ N^3 := by
      nlinarith [Nat.mul_le_mul_right N (show 8*(N+2) ≤ N*N by nlinarith)]
    have h' := (Nat.le_mul_of_pos_left (z^3) (Nat.succ_pos y)).trans hlo
    nlinarith [Nat.pow_lt_pow_left he (by norm_num : (3:ℕ) ≠ 0)]
  have hz2 : 2 ≤ z := by
    by_contra! he
    nlinarith
  have hyz : y ≤ z := by
    by_contra! he
    nlinarith [Nat.mul_le_mul he he]
  have h5 : N*(N+2) < (z+1)^5 := calc
    _ < (N+1)*(N+1) := by nlinarith
    _ ≤ ((z+1)*(z+1))*((z+1)*(z+1)) := Nat.mul_le_mul hs hs
    _ = (z+1)^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  exact ⟨hs,hz,hz2,hyz,h5⟩

/-- At this cut there is no residual half-pair loss, even off the
medium rows. The projected expression recovers the physical score on I. -/
theorem gpf_cube_score {N y z : ℕ} (hn : 16 ≤ N) (hy : y^13 ≤ N)
    (hlo : (y+1)*z^3 ≤ N*N+2*N) (hhi : N*N+2*N < (y+1)*(z+1)^3)
    {M : ℤ} {weight : ℕ → ℤ} (hw : ∀ x, N*N < x → x ≤ N*N+2*N → weight x = M)
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) :
    M * (∑ x ∈ I, unliftedPrice N N (z+1) (sharpFrontierSources N x)) =
      M * (∑ x ∈ I, futureHeadRow N 0 (z+1) y (sharpFrontierSources N x)) -
      (∑ x ∈ I, gpfHeadMark y z weight x) -
      ∑ u ∈ Finset.Icc 2 ((N*N+2*N)/(z+1)),
        ((gpfTerminals N u I).card : ℤ)*gpfProjected N y z M weight u := by
  obtain ⟨hs,hz,_,hyz,_⟩ := gpf_cube_geometry hn hy hlo hhi
  have hn' : 4 ≤ N := by linarith
  have ht : gpfClipScore N y z I =
      2*∑ x ∈ I, unliftedPrice N N (z+1) (sharpFrontierSources N x) := by
    rw [gpf_retained_score y hn' hz I hi,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ =>
      retained_empty_edges (Nat.lt_succ_of_le hyz) (gpf_square_no_pairs _ hs)
  have hp (S : Finset ℕ) : earlyPairCount N (z+1) y S = 0 := by
    simp [earlyPairCount,gpf_square_no_pairs S hs]
  simp only [gpfClipScore,hp,add_zero,← Finset.mul_sum,
    ← gpf_prime_columns y hn' hz I hi] at ht
  rw [sub_sub,← gpf_projection_identity y hn' hz hw I hi,← mul_sub]
  exact congrArg (M*·) (by linarith only [ht])

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
