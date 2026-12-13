module

public import GpfCubeCut
public import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
  (shell_fixed_cofactor_square_unique)

@[expose] public section

/-- The cofactor side of the incidence matrix. A unit cannot have a first owner. -/
abbrev gpfMiddle (y z v : ℕ) := 2 ≤ v ∧ y < v.minFac ∧ v.minFac ≤ z

def gpfPrimeAxis (N z : ℕ) : Finset ℕ :=
  (Finset.Icc (z+1) (N*N+2*N)).filter Nat.Prime

def gpfMiddleFiber (I : Finset ℕ) (y z p : ℕ) : Finset ℕ :=
  I.filter fun x => p ∣ x ∧ gpfMiddle y z (x/p)

def gpfAxisWeight (N : ℕ) (M : ℤ) (cost : ℕ → ℤ) (p : ℕ) : ℤ :=
  cost p - (if p ≤ N then M else 0)

def gpfTieCost (cost : ℕ → ℤ) : List ℕ → ℤ
  | [p,r] => if p = r then cost p else 0
  | _ => 0

def gpfSecondPulse (y z : ℕ) (cost : ℕ → ℤ) (x : ℕ) : ℤ :=
  if gpfMiddle y z x then gpfTieCost cost (futurePart (z+1) x).primeFactorsList else 0

/-- Remove a prime beyond the head, regardless of its rank among future labels. -/
theorem gpf_middle_quotient {y z p x : ℕ} (hx : 2 ≤ x) (hp : p.Prime) (hz : z < p)
    (hd : p ∣ x) : gpfMiddle y z x ↔ gpfMiddle y z (x/p) := by
  have hdiv : x/p ∣ x := Nat.div_dvd_of_dvd hd
  have he : p*(x/p) = x := Nat.mul_div_cancel' hd
  have hm := Nat.minFac_prime (by linarith : x ≠ 1)
  have h0 : 0 < x/p := Nat.pos_of_mul_pos_left (he.symm ▸ (by linarith : 0 < x) : 0 < p*(x/p))
  have step (hl : x.minFac ≤ z) : 2 ≤ x/p ∧ (x/p).minFac = x.minFac := by
    have hnd : ¬ x.minFac ∣ p := by
      intro ha
      exact (hl.trans_lt hz).ne ((Nat.prime_dvd_prime_iff_eq hm hp).mp ha)
    have hq := (hm.dvd_mul.mp (show x.minFac ∣ p*(x/p) by rw [he]; exact Nat.minFac_dvd x)).resolve_left hnd
    have hu := hm.two_le.trans (Nat.le_of_dvd h0 hq)
    have hr := Nat.minFac_prime (by linarith : x/p ≠ 1)
    exact ⟨hu,le_antisymm (Nat.minFac_le_of_dvd hm.two_le hq)
      (Nat.minFac_le_of_dvd hr.two_le ((Nat.minFac_dvd _).trans hdiv))⟩
  constructor
  · rintro ⟨_,ha,hb⟩
    obtain ⟨h,h'⟩ := step hb
    exact ⟨h,h'.symm ▸ ha,h'.symm ▸ hb⟩
  · rintro ⟨hu,ha,hb⟩
    have hr := Nat.minFac_prime (by linarith : x/p ≠ 1)
    have hl := (Nat.minFac_le_of_dvd hr.two_le ((Nat.minFac_dvd _).trans hdiv)).trans hb
    exact ⟨hx,(step hl).2 ▸ ha,hl⟩

theorem gpf_list_second_pulse (cost : ℕ → ℤ) (l : List ℕ) (h : l.length ≤ 2) :
    (l.map cost).sum = (∑ p ∈ l.toFinset, cost p) + gpfTieCost cost l := by
  match l with
  | [] => simp [gpfTieCost]
  | [a] => simp [gpfTieCost]
  | [a,b] =>
    by_cases hab : a = b
    · subst b
      simp [gpfTieCost]
    · simp [hab,gpfTieCost]
  | _::_::_::_ => simp at h

theorem gpf_source_transfer {N z x : ℕ} (y : ℕ) (hl : N*N < x) (hh : x ≤ N*N+2*N)
    (hx : 2 ≤ x) (f : ℕ → ℤ) :
    (if gpfMiddle y z x then ∑ p ∈ (futurePart (z+1) x).primeFactors, f p else 0) =
    ∑ p ∈ gpfPrimeAxis N z, if p ∣ x ∧ gpfMiddle y z (x/p) then f p else 0 := by
  have hpos := Nat.zero_lt_of_lt hl
  have hs : (futurePart (z+1) x).primeFactors = (gpfPrimeAxis N z).filter (· ∣ x) := by
    ext p
    rw [future_part_support hpos,Finset.mem_filter,gpfPrimeAxis,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨⟨h.2.2,(Nat.le_of_dvd hpos h.2.1).trans hh⟩,h.1⟩,h.2.1⟩,
      fun h => ⟨h.1.2,h.2,h.1.1.1⟩⟩
  rw [hs,Finset.sum_filter]
  by_cases hm : gpfMiddle y z x
  · rw [ite_eq_left hm]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    by_cases hd : p ∣ x
    · simp [hd,(gpf_middle_quotient hx hp (Finset.mem_Icc.mp hi).1 hd).mp hm]
    · simp [hd]
  · rw [ite_eq_right hm]
    symm
    exact Finset.sum_eq_zero fun p hp => ite_eq_right fun h =>
      hm ((gpf_middle_quotient hx (Finset.mem_filter.mp hp).2
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1 h.1).mpr h.2)

/-- Retain distinct proper labels for the subtraction and exact valuation
depth for the additive axis. This gives separate coefficients on p and x/p. -/
theorem gpf_two_axis_sign {N y z : ℕ} (hn : 4 ≤ N)
    (hcut : N*N+2*N < (y+1)*(z+1)^3) (I : Finset ℕ)
    (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) (M : ℤ) (cost : ℕ → ℤ) :
    (∑ x ∈ I, if gpfMiddle y z x then
      (((futurePart (z+1) x).primeFactorsList.map cost).sum -
       M * ((placedFuture N (z+1) x).card : ℤ)) else 0) =
    (∑ p ∈ gpfPrimeAxis N z, ((gpfMiddleFiber I y z p).card : ℤ)*gpfAxisWeight N M cost p) +
      ∑ x ∈ I, gpfSecondPulse y z cost x := by
  have hf (p : ℕ) :
      ((gpfMiddleFiber I y z p).card : ℤ)*gpfAxisWeight N M cost p =
      ∑ x ∈ I, if p ∣ x ∧ gpfMiddle y z (x/p) then gpfAxisWeight N M cost p else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,gpfMiddleFiber]
  simp_rw [hf]
  rw [Finset.sum_comm (s := gpfPrimeAxis N z),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x h
  obtain ⟨hl,hh⟩ := hi x h
  rw [← gpf_source_transfer y hl hh (by nlinarith),gpfSecondPulse]
  by_cases hm : gpfMiddle y z x
  · rw [ite_eq_left hm,ite_eq_left hm,ite_eq_left hm,
      gpf_list_second_pulse _ _ (gpf_cube_depth hn hl hh hcut hm.2).2.2,
      placedFuture,future_part_marks _ hl]
    unfold gpfAxisWeight
    rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    unfold Nat.primeFactors
    ring
  · simp [hm]

/-- A repeated future label both determines the head and imposes a strict
upper bound on its range. -/
theorem gpf_second_pulse_data {N y z x : ℕ} {cost : ℕ → ℤ}
    (hl : N*N < x) (hh : x ≤ N*N+2*N) (h : gpfSecondPulse y z cost x ≠ 0) :
    let w := headPart (z+1) x
    w ∈ Finset.Icc (y+1) ((N*N+2*N)/((z+1)^2)) ∧
    ∃ p : ℕ, p.Prime ∧ z < p ∧ p ≤ N ∧ x = p^2*w ∧ gpfSecondPulse y z cost x = cost p := by
  intro w
  have hx := Nat.zero_lt_of_lt hl
  have hm : gpfMiddle y z x := by
    by_contra hm
    exact h (ite_eq_right hm)
  have hv : 0 < futurePart (z+1) x :=
    Nat.pos_of_mul_pos_left (show 0 < w * futurePart (z+1) x by
      rw [show w = headPart (z+1) x from rfl,head_future_product _ hx]; exact hx)
  have hw : y < w := by
    have hw0 : 0 < w := Nat.pos_of_mul_pos_right
      (show 0 < w * futurePart (z+1) x by
        rw [show w = headPart (z+1) x from rfl,head_future_product _ hx]; exact hx)
    have hmem : x.minFac ∈ w.primeFactors := (head_part_support hx).mpr
      ⟨Nat.minFac_prime (by linarith [hm.1]), Nat.minFac_dvd _, Nat.lt_succ_of_le hm.2.2⟩
    exact hm.2.1.trans_le (Nat.le_of_dvd hw0 (Nat.dvd_of_mem_primeFactors hmem))
  obtain ⟨p,he⟩ : ∃ p, (futurePart (z+1) x).primeFactorsList = [p,p] := by
    unfold gpfSecondPulse at h
    rw [ite_eq_left hm] at h
    cases he : (futurePart (z+1) x).primeFactorsList with
    | nil => simp [he,gpfTieCost] at h
    | cons a l =>
      cases l with
      | nil => simp [he,gpfTieCost] at h
      | cons b t =>
        cases t with
        | nil =>
          have hab : a = b := by
            by_contra hd
            simp [he,gpfTieCost,hd] at h
          exact ⟨a,by rw [hab]⟩
        | cons _ _ => simp [he,gpfTieCost] at h
  have hp := (future_part_support hx).mp (show p ∈ (futurePart (z+1) x).primeFactors by
    simp [Nat.primeFactors,he])
  have heq : x = p^2*w := by
    have ha := Nat.prod_primeFactorsList hv.ne'
    simp [he] at ha
    rw [← head_future_product (z+1) hx,← ha,mul_comm,pow_two]
  have hcap : p^2*w ≤ N*N+2*N := heq.symm.trans_le hh
  have hpN : p ≤ N := by
    by_contra! hgt
    have hle := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_of_lt hgt) 2)
      (show 1 ≤ w by linarith)
    nlinarith
  refine ⟨Finset.mem_Icc.mpr ⟨hw, (Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩,
    p,hp.1,hp.2.2,hpN,heq,?_⟩
  · rw [mul_comm]
    exact (Nat.mul_le_mul_right w (Nat.pow_le_pow_left hp.2.2 2)).trans hcap
  · simp [gpfSecondPulse,hm,he,gpfTieCost]

/-- The number of nonzero corrections is bounded even if each prime has
its own weight. The upper bound is shared across the whole carrier. -/
theorem gpf_second_pulse_cap {N : ℕ} (y z : ℕ) (I : Finset ℕ)
    (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) (cost : ℕ → ℤ) :
    (I.filter fun x => gpfSecondPulse y z cost x ≠ 0).card ≤
      (N*N+2*N)/((z+1)^2) - y := by
  suffices (I.filter fun x => gpfSecondPulse y z cost x ≠ 0).card ≤
      (Finset.Icc (y+1) ((N*N+2*N)/((z+1)^2))).card by
    simpa [Nat.card_Icc] using this
  apply Finset.card_le_card_of_injOn (headPart (z+1))
  · intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
    exact (gpf_second_pulse_data (hi _ ha).1 (hi _ ha).2 hb).1
  · intro x hx t ht het
    obtain ⟨hi1,h1⟩ := Finset.mem_filter.mp hx
    obtain ⟨hi2,h2⟩ := Finset.mem_filter.mp ht
    have ex := hi _ hi1
    have et := hi _ hi2
    obtain ⟨hw,p,_,_,_,hx',_⟩ := gpf_second_pulse_data ex.1 ex.2 h1
    obtain ⟨_,r,_,_,_,ht',_⟩ := gpf_second_pulse_data et.1 et.2 h2
    rw [← het] at ht'
    rw [hx',← pow_two] at ex
    rw [ht',← pow_two] at et
    have he := shell_fixed_cofactor_square_unique
      ((Nat.succ_pos y).trans_le (Finset.mem_Icc.mp hw).1) ex et
    rw [he] at hx'
    exact hx'.trans ht'.symm

theorem gpf_second_pulse_sum {N : ℕ} (y z : ℕ) (I : Finset ℕ)
    (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) {cost : ℕ → ℤ} {B : ℤ} (hb : 0 ≤ B)
    (hc : ∀ p : ℕ, p.Prime → z < p → p ≤ N → cost p ≤ B) :
    (∑ x ∈ I, gpfSecondPulse y z cost x) ≤
      (((N*N+2*N)/((z+1)^2) - y : ℕ) : ℤ)*B := by
  let S := I.filter fun x => gpfSecondPulse y z cost x ≠ 0
  calc
    _ = ∑ x ∈ S, gpfSecondPulse y z cost x := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro x hx hn
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hx,h⟩)
    _ ≤ ∑ _x ∈ S, B := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hx
      obtain ⟨_,p,hp,hz,hn,_,he⟩ := gpf_second_pulse_data (hi _ h).1 (hi _ h).2 h'
      rw [he]
      exact hc p hp hz hn
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (gpf_second_pulse_cap y z I hi cost)) hb

/-- The exact difference between the two choices of marking.
A saturated head has zero difference on a smooth row. -/
def gpfMarkDifference (y z : ℕ) (M : ℤ) (weight cost : ℕ → ℤ) (x : ℕ) : ℤ :=
  if gpfMiddle y z x then
    ((futurePart (z+1) x).primeFactorsList.map cost).sum +
    weight (headPart (z+1) x) - M
  else 0

theorem gpf_projected_axis_identity {N y z : ℕ} (hn : 4 ≤ N)
    (hz : 2*z ≤ N) (hs : N < (z+1)*(z+1)) (hcut : N*N+2*N < (y+1)*(z+1)^3)
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N)
    (M : ℤ) (weight cost : ℕ → ℤ) (hw : ∀ x, N*N < x → x ≤ N*N+2*N → weight x = M) :
    (∑ u ∈ Finset.Icc 2 ((N*N+2*N)/(z+1)),
        ((gpfTerminals N u I).card : ℤ)*gpfProjected N y z M weight u) +
    (∑ x ∈ I, gpfMarkDifference y z M weight cost x) =
    (∑ p ∈ gpfPrimeAxis N z, ((gpfMiddleFiber I y z p).card : ℤ)*gpfAxisWeight N M cost p) +
    ∑ x ∈ I, gpfSecondPulse y z cost x := by
  have he := gpf_projection_identity y hn hz hw I hi
  rw [add_comm,← sub_eq_iff_eq_add] at he
  rw [← he,← gpf_two_axis_sign hn hcut I hi M cost,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hl := (hi x hx).1
  have h2 : 2 ≤ x := by nlinarith
  have hempty : shortQuintetPairs (placedFuture N (z+1) x) N = ∅ :=
    gpf_square_no_pairs _ hs
  simp only [gpfMediumPrice,gpfFace,hempty,ite_true,gpfHeadMark,gpfMarkDifference,
    gpfMiddle,h2,true_and]
  split <;> ring

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
