module

public import FoldedPortFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- A product of source labels lies above the least-prime power. -/
theorem collar_label_power {N x : ℕ} {t : Finset ℕ}
    (ht : t ⊆ sharpFrontierSources N x) :
    x.minFac^t.card ≤ ∏ p ∈ t,p := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod fun p hp =>
    let hsrc := (Finset.mem_filter.mp (ht hp)).2
    Nat.minFac_le_of_dvd hsrc.1.two_le hsrc.2.1

theorem collar_label_dvd {N x : ℕ} (hl : N*N < x)
    {t : Finset ℕ} (ht : t ⊆ sharpFrontierSources N x) :
    (∏ p ∈ t,p) ∣ x := by
  exact (port_short_label hl (Finset.mem_powerset.mpr (by
    intro p h
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp (ht h)
    exact Finset.mem_filter.mpr ⟨hb,hb'.1⟩))).mpr (Finset.mem_powerset.mpr ht)

/-- The unmarked cofactor of any omitted subset has fewer than five
prime occurrences. This includes a possible additional copy of the least prime. -/
theorem collar_quotient_lock {x q A m u : ℕ} (ha : x^5 ≤ A^9)
    (hx : m*u = x) (h : A < q*m) (hu : A < u) :
    u < q^5 := by
  have hm := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
  have hp := Nat.zero_lt_of_lt hu
  have h1 : A^9 < u^4 * (q*m)^5 := by
    rw [show (9:ℕ) = 4 + 5 by norm_num,pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu.le 4)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by norm_num)) (pow_pos hp _))
  apply Nat.lt_of_mul_lt_mul_left (a := u^4)
  apply Nat.lt_of_mul_lt_mul_left (a := m^5)
  rw [← pow_succ,← mul_pow,hx]
  exact (ha.trans_lt h1).trans_eq (by ring)

theorem collar_stride_ranks {N x A : ℕ} (hn : 1 ≤ N) (hl : N*N < x)
    (ha : x^5 ≤ A^9) {t : Finset ℕ}
    (ht : t ∈ (sharpFrontierSources N x).powerset)
    (hs : A < foldedStride x t) :
    t.card ≤ 3 ∧ (sharpFrontierSources N x \ t).card ≤ 4 := by
  let S := sharpFrontierSources N x
  let m := ∏ p ∈ t,p
  have sub : t ⊆ S := Finset.mem_powerset.mp ht
  have hx := Nat.zero_lt_of_lt hl
  have hq := (Nat.minFac_prime (show x ≠ 1 by nlinarith)).pos
  have hd : m ∣ x := collar_label_dvd hl sub
  have hm := Nat.pos_of_dvd_of_pos hd hx
  have hg : A < x.minFac*m := hs.trans_le (min_le_left _ _)
  have hu : A < x/m := hs.trans_le (min_le_right _ _)
  have h4 := folded_complement_rank (j := 4) ha hg
    ((Nat.mul_lt_mul_of_pos_right hu hm).trans_le (Nat.div_mul_le_self _ _))
  have h5 := collar_quotient_lock ha (Nat.mul_div_cancel' hd) hg hu
  have hh : (∏ p ∈ S \ t,p) ≤ x/m := by
    rw [Nat.le_div_iff_mul_le hm,Finset.prod_sdiff sub]
    exact Nat.le_of_dvd hx (collar_label_dvd hl (Finset.Subset.refl S))
  constructor
  · exact le_of_not_gt fun he => h4.not_ge ((Nat.pow_le_pow_right hq he).trans
      (collar_label_power sub))
  · exact le_of_not_gt fun he => h5.not_ge ((Nat.pow_le_pow_right hq he).trans
      ((collar_label_power (show S \ t ⊆ S from Finset.sdiff_subset)).trans hh))

theorem collar_rank_cut {N x A : ℕ} (hn : 1 ≤ N) (hl : N*N < x)
    (ha : x^5 ≤ A^9) {t : Finset ℕ}
    (ht : t ∈ (sharpFrontierSources N x).powerset)
    (hs : A < foldedStride x t) :
    (sharpFrontierSources N x).card ≤ 7 ∧
    (t.card = 2 → (sharpFrontierSources N x).card ≤ 6) := by
  obtain ⟨hm,hh⟩ := collar_stride_ranks hn hl ha ht hs
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht)
  rw [← hc]
  exact ⟨Nat.add_le_add hh hm,fun he => Nat.add_le_add hh he.le⟩



theorem folded_exact_high_rank {N x A : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (ha : x^5 ≤ A^9)
    (hc : 8 ≤ (sharpFrontierSources N x).card) :
    foldedRead N x (A^5) = if x.Prime then 1 else 0 := by
  rw [← port_signed_row hn hl hu,foldedRead]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have he : foldedStride x t ≤ A := le_of_not_gt fun h =>
    (Nat.not_succ_le_self 7) (hc.trans (collar_rank_cut hn hl ha ht h).1)
  exact ite_eq_left (Nat.pow_le_pow_left he 5)

/-- Every squareful row with an omitted term has a repeated
prime beyond the short prefix A²/x. -/
theorem collar_repeat_outside {x A : ℕ} {t : Finset ℕ} (h : ¬ Squarefree x) (hs : A < foldedStride x t) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ x ∧ A^2 < p*x := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,hp2⟩ := h
  rw [← pow_two] at hp2
  have hd : p ∣ x := (dvd_pow_self _ (show 2 ≠ 0 by norm_num)).trans hp2
  have hm := Nat.minFac_le_of_dvd hp.two_le hd
  exact ⟨p,hp,hp2,(Nat.pow_lt_pow_left hs (by norm_num)).trans_le
    ((folded_stride_square x t).trans (Nat.mul_le_mul_right x hm))⟩

theorem collar_support_complete {N x : ℕ} (hl : N*N < x)
    (hs : Squarefree x) {q m b : ℕ} (hq : q ≤ N)
    (hm : m ≤ N) (hb : b ≤ N) (he : q*m*b = x) :
    (∏ p ∈ sharpFrontierSources N x,p) = x := by
  have hx := Nat.zero_lt_of_lt hl
  have hp : ∀ p ∈ x.primeFactors, p ≤ N := by
    intro p h
    obtain ⟨hpr,hd,-⟩ := Nat.mem_primeFactors.mp h
    have hg := hx.trans_eq he.symm
    have hv := Nat.pos_of_mul_pos_right hg
    rcases hpr.dvd_or_dvd (show p ∣ q*m*b by rw [he]; exact hd) with h'|h'
    · rcases hpr.dvd_or_dvd h' with h''|h''
      · exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_right hv) h'').trans hq
      · exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_left hv) h'').trans hm
    · exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_left hg) h').trans hb
  rw [sharpFrontierSources,← full_fold_proper_support hx hl.le,Finset.filter_eq_self.mpr hp]
  exact Nat.prod_primeFactors_of_squarefree hs


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
