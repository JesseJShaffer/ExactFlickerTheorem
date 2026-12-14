module

public import FoldedCollarRanks

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- A charge must have another charge on a disjoint prime set. -/
def collarLinked (N x A : ℕ) (t : Finset ℕ) : Prop :=
  pairCollar A x t ∧ ∃ v ∈ (sharpFrontierSources N x).powerset,
    pairCollar A x v ∧ Disjoint t v

instance collarLinkedTest (N x A : ℕ) (t : Finset ℕ) : Decidable (collarLinked N x A t) := by
  unfold collarLinked
  infer_instance

theorem collar_net_pair {N x A : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (ha : x^5 ≤ A^9)
    {t : Finset ℕ} (ht : t ∈ (sharpFrontierSources N x).powerset)
    (hs : A < foldedStride x t) (h : 0 < portNet N x t) :
    pairCollar A x t ∧ portNet N x t = 1 ∧ portCap N x 3 t = 1 := by
  have he : portNet N x t = portCap N x 3 t := by
    rw [portNet,sub_eq_self]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hnm : ¬ portMatch N x t v :=
      fun hm => h.ne' (port_match_zero (Nat.zero_lt_of_lt hl) hv hm)
    simp [portMatchFee,hnm]
  have he' := h.trans_eq he
  have hp : 0 < portPrice N x t := by
    unfold portCap at he'
    split at he'
    · exact (lt_irrefl _ he').elim
    · exact he'
  obtain ⟨hc,hh⟩ := folded_short_support hn hl hu ha ht hs hp
  have hc' : portCap N x 3 t = 1 := by simp [portCap,hc.1,hh]
  exact ⟨hc,he.trans hc',hc'⟩

theorem collar_complete_or_repeat {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    {t : Finset ℕ} (ht : t ∈ (sharpFrontierSources N x).powerset)
    (hc : 0 < portCap N x 3 t) (hsq : Squarefree x) :
    (∏ p ∈ sharpFrontierSources N x,p) = x := by
  let q := x.minFac
  let m := ∏ p ∈ t,p
  obtain ⟨hd,hf,hN,hq,_,_⟩ := port_debit_shape hn hl hu ht hc
  have hx : 1 < x := by nlinarith
  have hp : q.Prime := Nat.minFac_prime hx.ne'
  have he : m*(x/m) = x := Nat.mul_div_cancel' hd
  have hdiv := (hp.dvd_or_dvd (show q ∣ m*(x/m) by rw [he]; exact Nat.minFac_dvd _)).resolve_left hf
  obtain ⟨b,hb⟩ := hdiv
  have hxb : q*m*b = x := by rw [mul_comm q m,mul_assoc,← hb,he]
  have hb' := (prefix_clip_iff (hl.trans_eq hxb.symm) (hxb.trans_lt hu)).mpr hq
  have hsmall : q ≤ N :=
    (Nat.le_self_pow (by norm_num : 2 ≠ 0) q).trans ((port_debit_shape hn hl hu ht hc).2.2.2.2.1.le.trans hN)
  exact collar_support_complete hl hsq hsmall hN hb' hxb



/-- A complete address can have a positive unmatched omitted fee only
on five sources. The partner is a second admissible pair on this address. -/
theorem collar_partner_forced {N x A : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hA : N ≤ A) (ha : x^5 ≤ A^9)
    {t : Finset ℕ} (ht : t ∈ (sharpFrontierSources N x).powerset)
    (hs : A < foldedStride x t) (h : 0 < portNet N x t)
    (hd : (∏ p ∈ sharpFrontierSources N x,p) = x) :
    collarLinked N x A t ∧ (sharpFrontierSources N x).card = 5 := by
  let q := x.minFac
  let S := sharpFrontierSources N x
  let v := S.erase q \ t
  let m := ∏ p ∈ t,p
  let b := ∏ p ∈ v,p
  obtain ⟨hpair,_,hfee⟩ := collar_net_pair hn hl hu ha ht hs h
  have hpos : 0 < portCap N x 3 t := hfee.symm ▸ zero_lt_one
  obtain ⟨_,hf,hm,_,hbig,_⟩ := port_debit_shape hn hl hu ht hpos
  have hx : 1 < x := by nlinarith
  have hx0 := Nat.zero_lt_of_lt hx
  have hq0 : q.Prime := Nat.minFac_prime hx.ne'
  have hqN : q ≤ N := (Nat.le_self_pow (by norm_num : 2 ≠ 0) q).trans (hbig.le.trans hm)
  have hq : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq0.two_le,hqN⟩,
    hq0,Nat.minFac_dvd _,(Nat.mul_le_mul hqN hqN).trans hl.le⟩
  have hsub : t ⊆ S.erase q := Finset.subset_erase.mpr
    ⟨Finset.mem_powerset.mp ht,fun hh => hf (Finset.dvd_prod_of_mem id hh)⟩
  have hv : v ∈ S.powerset :=
    Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.erase_subset _ _))
  have he : q*m*b = x := by
    rw [mul_assoc,mul_comm m b]
    unfold m b v
    rw [Finset.prod_sdiff hsub,Finset.mul_prod_erase S (fun i => i) hq]
    exact hd
  have hm0 : 0 < m := Nat.zero_lt_of_lt hbig
  have hb0 := Nat.pos_of_mul_pos_left (hx0.trans_eq he.symm)
  have hm' : m*(q*b) = x := by rw [← mul_assoc,mul_comm m,he]
  have hb' : b*(q*m) = x := by rw [mul_comm,he]
  have he1 : x/m = q*b := by
    conv => lhs; rw [← hm']
    exact Nat.mul_div_cancel_left _ hm0
  have he2 : x/b = q*m := by
    conv => lhs; rw [← hb']
    exact Nat.mul_div_cancel_left _ hb0
  have hg : A < q*m := hs.trans_le (min_le_left _ _)
  have hh : A < q*b := (hs.trans_le (min_le_right _ _)).trans_eq he1
  have hs' : A < foldedStride x v := lt_min hh (hg.trans_eq he2.symm)
  have hv3 := (collar_stride_ranks hn hl ha hv hs').1
  have hv0 : 0 < v.card := Nat.pos_of_ne_zero (by
    intro hz
    have he' : b = 1 := by simp [b,Finset.card_eq_zero.mp hz]
    rw [he',mul_one] at hh
    exact hh.not_ge (hqN.trans hA))
  have hgate : portGate N b (x/b) :=
    (port_gate_on_row hn hl hq hv).mpr ⟨fun h' =>
      Finset.notMem_erase _ _ (Finset.mem_sdiff.mp h').1,
      (prefix_clip_iff (hl.trans_eq he.symm) (he.trans_lt hu)).mpr (hA.trans_lt hg),
      hA.trans_lt hh⟩
  have hev : Even v.card := by
    rcases Nat.even_or_odd v.card with hv'|ho
    · exact hv'
    have hprice : portCap N x 3 v = -1 := by
      unfold b at hgate
      simp [portCap,portPrice,hgate,ho.neg_one_pow,hv3.not_gt]
    exact (h.ne' (port_match_zero hx0 hv ⟨hm',by rw [hfee,hprice,add_neg_cancel]⟩)).elim
  have hv2 : v.card = 2 := by
    obtain ⟨i,hi⟩ := hev
    have hi0 : 1 ≤ i := Nat.pos_of_ne_zero (by intro hz; rw [hz] at hi; exact hv0.ne' hi)
    have hi1 : i ≤ 1 := by by_contra! hg; linarith only [hi,hg,hv3]
    rw [hi,Nat.le_antisymm hi1 hi0]
  refine ⟨⟨hpair,v,hv,(collar_iff_stride hn hl hA hv).mpr ⟨hv2,hs'⟩,
    Finset.disjoint_left.mpr fun _ ht' hv' => (Finset.mem_sdiff.mp hv').2 ht'⟩,?_⟩
  change S.card = 5
  rw [← Finset.card_erase_add_one hq,← Finset.card_sdiff_add_card_eq_card hsub,
    show (S.erase q \ t).card = 2 from hv2,hpair.1]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
