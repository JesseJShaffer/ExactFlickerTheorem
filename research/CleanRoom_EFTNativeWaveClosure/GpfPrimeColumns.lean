module

public import GpfSignedTransfer

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
  (gpfOf gpfCofactor gpfOf_prime_and_dvd)

@[expose] public section

/-- The target side of a column contains exactly the terminal primes
whose physical product lands in the given carrier. -/
def gpfTerminals (N u : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 2 (N*N+2*N)).filter fun b => b.Prime ∧ u*b ∈ I

def gpfIncidence (C : ℕ → ℤ) (x u : ℕ) : ℤ :=
  if u ∣ x ∧ (x/u).Prime then C u else 0

private theorem gpf_other_zero {N x u : ℕ} (hn : 4 ≤ N)
    {C : ℕ → ℤ} (hC : ∀ v, N*N+2*N < v*gpfOf v → C v = 0)
    (hl : N*N < x) (hh : x ≤ N*N+2*N) (hu : 2 ≤ u)
    (hne : u ≠ gpfCofactor x) :
    gpfIncidence C x u = 0 := by
  unfold gpfIncidence
  split
  next he =>
    have h := Nat.mul_div_cancel' he.1
    have ha : ¬ u*gpfOf u ≤ N*N+2*N := by
      intro hg
      have hb := (gpf_terminal_iff hn hu he.2 (h.symm ▸ hl) (h.symm ▸ hh)).mp hg
      rw [h] at hb
      apply hne
      unfold gpfCofactor
      rw [← hb]
      apply Nat.eq_of_mul_eq_mul_right he.2.pos
      exact h.trans (Nat.div_mul_cancel (Nat.div_dvd_of_dvd he.1)).symm
    exact hC u (lt_of_not_ge ha)
  next => rfl

/-- Exactly one candidate cofactor can contribute, even on a tie. -/
theorem gpf_incidence_sum {N x : ℕ} (hn : 4 ≤ N)
    {C F : ℕ → ℤ} (hC : ∀ v, N*N+2*N < v*gpfOf v → C v = 0)
    (hP : x.Prime → F x = 0)
    (hF : ∀ u b : ℕ, 2 ≤ u → b.Prime → N*N < u*b → u*b ≤ N*N+2*N →
      gpfOf u ≤ b → C u = F (u*b))
    (hl : N*N < x) (hh : x ≤ N*N+2*N) :
    ∑ u ∈ Finset.Icc 2 (N*N+2*N), gpfIncidence C x u = F x := by
  have hx : 2 ≤ x := by nlinarith
  obtain ⟨hp,hd,hfact,_⟩ := gpfOf_prime_and_dvd hx
  have hprod : gpfCofactor x * gpfOf x = x := (mul_comm _ _).trans hfact
  have hu0 : 0 < gpfCofactor x :=
    Nat.pos_of_mul_pos_right (show 0 < gpfCofactor x * gpfOf x by rw [hprod]; linarith)
  by_cases hu : 2 ≤ gpfCofactor x
  · have hs : gpfCofactor x ∈ Finset.Icc 2 (N*N+2*N) :=
      Finset.mem_Icc.mpr ⟨hu,(Nat.div_le_self x (gpfOf x)).trans hh⟩
    rw [Finset.sum_eq_single_of_mem _ hs]
    · have hu' : gpfCofactor x ∣ x := ⟨gpfOf x,hprod.symm⟩
      have hc : x/gpfCofactor x = gpfOf x :=
        Nat.eq_of_mul_eq_mul_left hu0 ((Nat.mul_div_cancel' hu').trans hprod.symm)
      rw [gpfIncidence,ite_eq_left ⟨hu',hc.symm ▸ hp⟩]
      have hlo : N*N < gpfCofactor x * gpfOf x := hl.trans_eq hprod.symm
      have hhi := hprod.le.trans hh
      have hc' := (gpf_terminal_iff hn hu hp hlo hhi).mpr (by rw [hprod])
      exact (hF _ _ hu hp hlo hhi
        ((gpf_shell_owner hn hu hp hlo hhi).mp hc')).trans (congrArg F hprod)
    · intro u h hne
      exact gpf_other_zero hn hC hl hh (Finset.mem_Icc.mp h).1 hne
  · have he : gpfCofactor x = 1 := by linarith
    rw [he,one_mul] at hprod
    have hpx : x.Prime := hprod ▸ hp
    rw [hP hpx]
    exact Finset.sum_eq_zero (fun u h => gpf_other_zero hn hC hl hh (Finset.mem_Icc.mp h).1
      (fun e => hu (e ▸ (Finset.mem_Icc.mp h).1)))

private theorem terminal_card {N u : ℕ} (hu : 2 ≤ u) (I : Finset ℕ)
    (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) :
    (I.filter fun x => u ∣ x ∧ (x/u).Prime).card = (gpfTerminals N u I).card := by
  have hu0 : 0 < u := by linarith
  apply Finset.card_bij (fun x _ => x/u)
  · intro x hx
    obtain ⟨h,hdu,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp.two_le,(Nat.div_le_self x u).trans (hi x h).2⟩,hp,by rwa [Nat.mul_div_cancel' hdu]⟩
  · intro x hx y hy he
    exact (Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2.1).symm.trans
      ((congrArg (u*·) he).trans (Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2.1))
  · intro b hb
    obtain ⟨_,hp,hb'⟩ := Finset.mem_filter.mp hb
    have hc := Nat.mul_div_cancel_left b hu0
    exact ⟨u*b,Finset.mem_filter.mpr ⟨hb',dvd_mul_right u b,hc.symm ▸ hp⟩,hc⟩

theorem gpf_weighted_columns {N : ℕ} (hn : 4 ≤ N)
    {C F : ℕ → ℤ} (hC : ∀ v, N*N+2*N < v*gpfOf v → C v = 0)
    (hF : ∀ u b : ℕ, 2 ≤ u → b.Prime → N*N < u*b → u*b ≤ N*N+2*N →
      gpfOf u ≤ b → C u = F (u*b))
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N)
    (hP : ∀ x ∈ I, Nat.Prime x → F x = 0) :
    (∑ x ∈ I, F x) =
    ∑ u ∈ Finset.Icc 2 (N*N+2*N), ((gpfTerminals N u I).card : ℤ)*C u := by
  calc
    _ = ∑ x ∈ I, ∑ u ∈ Finset.Icc 2 (N*N+2*N), gpfIncidence C x u :=
      Finset.sum_congr rfl fun x h => (gpf_incidence_sum hn hC (hP x h) hF (hi x h).1 (hi x h).2).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      simp only [gpfIncidence,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
        terminal_card (Finset.mem_Icc.mp hu).1 I hi]

/-- The full signed E minus R₀ on any carrier is a prime convolution
with one array fixed independently of the clip. -/
theorem gpf_prime_columns {N z : ℕ} (y : ℕ) (hn : 4 ≤ N) (hz : 2*z ≤ N)
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) :
    (∑ x ∈ I, gpfMediumPrice N y z x) =
    ∑ u ∈ Finset.Icc 2 (N*N+2*N), ((gpfTerminals N u I).card : ℤ)*gpfColumn N y z u := by
  refine gpf_weighted_columns hn ?_ (fun _ _ hu hb hl hh hg =>
    gpf_price_transfer hn hz hu hb hl hh hg) I hi ?_
  · intro u h
    simp [gpfColumn,h.not_ge]
  · intro x hx hp
    rw [gpfMediumPrice,ite_eq_right]
    intro he
    have h := he.2
    rw [hp.minFac_eq] at h
    nlinarith [(hi x hx).1]

private theorem gpf_first {N x p : ℕ} (hn : 4 ≤ N) (hl : N*N < x)
    (hp : p ∈ sharpFrontierSources N x)
    (h : ∀ a ∈ sharpFrontierSources N x, p ≤ a) : p = x.minFac := by
  have hd := (Finset.mem_filter.mp hp).2
  have hmin := Nat.minFac_le_of_dvd hd.1.two_le hd.2.1
  have hn' := hmin.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  refine le_antisymm (h _ ?_) hmin
  rw [sharpFrontierSources,← full_fold_proper_support (Nat.zero_lt_of_lt hl) hl.le]
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by nlinarith),Nat.minFac_dvd _,(Nat.zero_lt_of_lt hl).ne'⟩,hn'⟩

/-- The signed cofactor price is precisely the previous first-owner
debit, preserving the zero-pair credit. -/
theorem gpf_debit_eq {N z x : ℕ} (y : ℕ) (hn : 4 ≤ N) (hz : 2*z ≤ N)
    (hl : N*N < x) :
    let S := sharpFrontierSources N x
    gpfMediumPrice N y z x = (∑ p ∈ S, emptyFutureCost (z+1) y S p) -
      noPairCredit N (z+1) y S := by
  let S := sharpFrontierSources N x
  let T := futureLabels (z+1) S
  change (if y < x.minFac ∧ x.minFac ≤ z then gpfFace N T else 0) =
    (∑ p ∈ S, emptyFutureCost (z+1) y S p) - noPairCredit N (z+1) y S
  by_cases he : shortQuintetPairs T N = ∅
  · rw [noPairCredit,ite_eq_left he,← Finset.sum_sub_distrib]
    simp only [← medium_owner_charge N]
    by_cases hm : y < x.minFac ∧ x.minFac ≤ z
    · have hmin : x.minFac ∈ S := by
        unfold S sharpFrontierSources
        rw [
          ← full_fold_proper_support (Nat.zero_lt_of_lt hl) hl.le]
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by nlinarith),Nat.minFac_dvd _,(Nat.zero_lt_of_lt hl).ne'⟩,by linarith [hm.2]⟩
      have horder (a : ℕ) (ha : a ∈ S) : x.minFac ≤ a :=
        Nat.minFac_le_of_dvd (Finset.mem_filter.mp ha).2.1.two_le (Finset.mem_filter.mp ha).2.2.1
      rw [ite_eq_left hm,Finset.sum_eq_single_of_mem _ hmin]
      · rw [headOwnerLoss,ite_eq_left ⟨hm.1,Nat.lt_succ_of_le hm.2,horder⟩,futureHeadRow,
          ite_eq_left (show ∀ a ∈ S, y < a from fun a ha => hm.1.trans_le (horder a ha)),
          zero_pair_gate,Finset.card_empty,Nat.cast_zero,add_zero,gpfFace,ite_eq_left he]
        rfl
      · intro p hp hne
        unfold headOwnerLoss
        exact ite_eq_right (fun h => hne (gpf_first hn hl hp h.2.2))
    · rw [ite_eq_right hm]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      unfold headOwnerLoss
      split
      next h =>
        have heq := gpf_first hn hl hp h.2.2
        exact (hm (heq ▸ (show y < p ∧ p ≤ z from ⟨h.1,Nat.le_of_lt_succ h.2.1⟩))).elim
      next => rfl
  · have ht : T ≠ ∅ := by
      intro e
      apply he
      simp [e,shortQuintetPairs]
    simp only [noPairCredit,gpfFace,emptyFutureCost,show futureLabels (z+1) S = T from rfl,
      he,ht,and_false,ite_false,Finset.sum_const_zero,sub_zero,ite_self]

def gpfClipScore (N y z : ℕ) (I : Finset ℕ) : ℤ :=
  (∑ x ∈ I, let S := sharpFrontierSources N x
      2*futureHeadRow N 0 (z+1) y S + earlyPairCount N (z+1) y S) -
  2*∑ u ∈ Finset.Icc 2 (N*N+2*N), ((gpfTerminals N u I).card : ℤ)*gpfColumn N y z u

theorem gpf_retained_score {N z : ℕ} (y : ℕ) (hn : 4 ≤ N) (hz : 2*z ≤ N)
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) :
    gpfClipScore N y z I =
      ∑ x ∈ I, retainedHeadPrice N (z+1) y (sharpFrontierSources N x) := by
  rw [gpfClipScore,← gpf_prime_columns y hn hz I hi,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [gpf_debit_eq y hn hz (hi x hx).1,retainedHeadPrice]
  ring

private theorem gpf_retained_le {N z y x : ℕ} (hy : y ≤ z)
    (h5 : N*(N+2) < (z+1)^5) (hl : N*N < x) (hh : x < (N+1)*(N+1)) :
    retainedHeadPrice N (z+1) y (sharpFrontierSources N x) ≤
      2*jointPairPrice N z x (sharpFrontierSources N x) := by
  have h := reserve_credit_split (y := y) h5 (reserve_future_rank hl hh h5)
  have h' := unlifted_le_joint (q := z+1) (C := N) (z := z) (S := sharpFrontierSources N x)
    hh (fun _ _ => Iff.rfl)
  rw [medium_row_balance (Nat.lt_succ_of_le hy)] at h'
  unfold retainedHeadPrice
  linarith only [h,h']

/-- Both the generated full Flicker read at any stage and the prime
count dominate the same signed column score, on the same clip. -/
theorem gpf_clip_bounds {N z y : ℕ} (n : ℕ) (hn : 4 ≤ N) (hz : 2*z ≤ N)
    (h2 : 2 ≤ z) (hy : y ≤ z) (h5 : N*(N+2) < (z+1)^5)
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) :
    gpfClipScore N y z I ≤ 2*∑ x ∈ I, physicalPairRead N z n x ∧
    gpfClipScore N y z I ≤ 2*((I.filter Nat.Prime).card : ℤ) := by
  rw [gpf_retained_score y hn hz I hi]
  have hhi (x : ℕ) (hx : x ∈ I) : x < (N+1)*(N+1) := by nlinarith [(hi x hx).2]
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [physical_pair_read_eq (hi x hx).1 (hhi x hx)]
    apply (gpf_retained_le hy h5 (hi x hx).1 (hhi x hx)).trans
    unfold recoveredPairPrice
    split <;> linarith
  · have he : ((I.filter Nat.Prime).card : ℤ) = ∑ x ∈ I, if x.Prime then (1:ℤ) else 0 := by
      simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [he,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    exact (gpf_retained_le hy h5 (hi x hx).1 (hhi x hx)).trans
      (mul_le_mul_of_nonneg_left (joint_pair_prime_floor (by linarith) h2 (hi x hx).1 (hhi x hx))
        (by norm_num))

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
