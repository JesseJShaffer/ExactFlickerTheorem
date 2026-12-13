module

public import FifthFrontierUpperPairs

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion

@[expose] public section

/-- Only the two labels, the cubic lower cut and the shell ceiling
are used to recover full price from a short pair. -/
def cubicFullShort (N Z : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (shortQuintetPairs S N).filter (fun t => N*(N+2) < (∏ p ∈ t, p)*Z^3)

/-- The upper pair has a smaller residual cutoff. -/
def cubicFullUpper (N Z : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (upperPartnerSources N S).filter (fun a =>
    ∃ b ∈ S, a < b ∧ N*N < a*b*b ∧ N*(N+2) < a*b*Z^2)

def cubicPairCredit (N Z : ℕ) (S : Finset ℕ) : ℕ :=
  2*(shortQuintetPairs S N).card + 3*(cubicFullShort N Z S).card +
  3*(upperPartnerSources N S).card + 2*(cubicFullUpper N Z S).card

private theorem panel_product {S : Finset ℕ} {Z : ℕ} (h : ∀ a ∈ S, Z ≤ a) :
    Z^S.card ≤ ∏ p ∈ S, p := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod fun p hp => h p hp

/-- Lower bound on the complementary product after any two marks.
The leftover after removing the distinct support is still present. -/
theorem cubic_complement_depth {S t : Finset ℕ} {Z c x j : ℕ}
    (_hZ : 1 ≤ Z) (h : ∀ a ∈ S, Z ≤ a)
    (hx : x = c*(∏ a ∈ S, a)) (ht : t ∈ S.powersetCard 2)
    (hc : Z^j ≤ c) :
    (∏ a ∈ t, a)*Z^(S.card-2+j) ≤ x := by
  obtain ⟨hs,hc'⟩ := Finset.mem_powersetCard.mp ht
  have he : (S \ t).card = S.card-2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs,hc']
  have hp := panel_product (S:=S \ t) (fun a ha => h a (Finset.mem_sdiff.mp ha).1)
  rw [he] at hp
  have hu : (∏ a ∈ t, a) * ((∏ a ∈ S \ t, a)*c) = x := by
    rw [hx,← Finset.prod_sdiff hs]
    ac_rfl
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hc)).trans_eq hu

private theorem cubic_pair_depth {S : Finset ℕ} {Z c x a b j : ℕ}
    (hZ : 1 ≤ Z) (h : ∀ s ∈ S, Z ≤ s)
    (hx : x = c*(∏ s ∈ S, s)) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (hc : Z^j ≤ c) :
    a*b*Z^(S.card-2+j) ≤ x := by
  have ht : ({a,b} : Finset ℕ) ∈ S.powersetCard 2 := by
    simp [Finset.mem_powersetCard, Finset.insert_subset_iff,ha,hb,hab.ne]
  simpa only [Finset.prod_pair hab.ne] using cubic_complement_depth hZ h hx ht hc

private theorem cubic_caps {S : Finset ℕ} {N Z : ℕ} (hs : S.Nonempty) :
    (shortQuintetPairs S N).card ≤ S.card.choose 2 ∧
    (upperPartnerSources N S).card+1 ≤ S.card ∧
    cubicPairCredit N Z S ≤
      5*(shortQuintetPairs S N).card+5*(upperPartnerSources N S).card := by
  have hu : upperPartnerSources N S ⊂ S := by
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    obtain ⟨_,b,hb,hb',_⟩ := Finset.mem_filter.mp (h (S.max'_mem hs))
    exact hb'.not_ge (Finset.le_max' S b hb)
  have hs' : (cubicFullShort N Z S).card ≤ (shortQuintetPairs S N).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hu' : (cubicFullUpper N Z S).card ≤ (upperPartnerSources N S).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  refine ⟨(Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (Finset.card_powersetCard _ _),Finset.card_lt_card hu,?_⟩
  unfold cubicPairCredit
  linarith

private theorem cubic_empty_short {S : Finset ℕ} {N Z : ℕ} (hs : S.Nonempty)
    (he : shortQuintetPairs S N = ∅) : 5+cubicPairCredit N Z S ≤ 5*S.card := by
  obtain ⟨_,hu,hc⟩ := cubic_caps (N:=N) (Z:=Z) hs
  rw [he,Finset.card_empty] at hc
  linarith

private theorem cubic_all_discounted {S : Finset ℕ} {N Z x c j : ℕ}
    (hZ : 1 ≤ Z) (h : ∀ s ∈ S, Z ≤ s) (hn : N < Z^3)
    (hp : ∀ s ∈ S, s ≤ N)
    (hx : x = c*(∏ s ∈ S, s)) (hU : x ≤ N*(N+2)) (hc : Z^j ≤ c)
    (hs : S.Nonempty) (hk : S.card ≤ 5) (he : 3 ≤ S.card-2+j) :
    5+cubicPairCredit N Z S ≤ 5*S.card := by
  have h0 : 0 < Z := hZ
  have hl : cubicFullShort N Z S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨hm,hgt⟩ := Finset.mem_filter.mp ht
    have hd := cubic_complement_depth hZ h hx (Finset.mem_filter.mp hm).1 hc
    exact hgt.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h0 he)).trans (hd.trans hU))
  have hu : upperPartnerSources N S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨ha',b,hb,hab,hg⟩ := Finset.mem_filter.mp ha
    have hd := cubic_pair_depth hZ h hx ha' hb hab hc
    have hprod : N < a*b := lt_of_not_ge fun hle => hg.not_ge (Nat.mul_le_mul hle (hp b hb))
    have hlt : a*b*(N+1) ≤ N*(N+2) :=
      (Nat.mul_le_mul_left _ (hn.trans_le (Nat.pow_le_pow_right h0 he))).trans (hd.trans hU)
    exact (show N*(N+2) < (N+1)*(N+1) by nlinarith).not_ge
      ((Nat.mul_le_mul_right (N+1) hprod).trans hlt)
  have hw : cubicFullUpper N Z S = ∅ := by simp [cubicFullUpper,hu]
  have hc' := (cubic_caps (N:=N) (Z:=Z) hs).1
  have hpos := Finset.card_pos.mpr hs
  simp only [cubicPairCredit,hl,hu,hw,Finset.card_empty]
  have hm : 5+2*S.card.choose 2 ≤ 5*S.card := by
    interval_cases S.card <;> norm_num [Nat.choose]
  linarith


/-- Both pair ranges active. A long upper partner consumes one entire
label, and every short pair among the other labels loses its bonus. -/
theorem cubic_mixed_pair_cut {S : Finset ℕ} {N Z x c j : ℕ}
    (hZ : 1 ≤ Z) (h : ∀ s ∈ S, Z ≤ s) (hn : N < Z^3)
    (hp : ∀ s ∈ S, s ≤ N)
    (hx : x = c*(∏ s ∈ S, s)) (hU : x ≤ N*(N+2)) (hc : Z^j ≤ c)
    (hk : 3 ≤ S.card) (hk' : S.card ≤ 4) (he : 2 ≤ S.card-2+j)
    (hodd : ¬ 2 ∣ x) (hu : (upperPartnerSources N S).Nonempty) :
    5+cubicPairCredit N Z S ≤ 5*S.card := by
  have h0 : 0 < Z := hZ
  have hbnd : ∀ a ∈ S, ∀ b ∈ S, a < b → N*N < a*b*b →
      a*b*Z^2 ≤ x ∧ Z^2 ≤ b := by
    intro a ha b hb hab hh
    have hlow := (Nat.mul_le_mul_left (a*b) (Nat.pow_le_pow_right h0 he)).trans
      (cubic_pair_depth hZ h hx ha hb hab hc)
    refine ⟨hlow,?_⟩
    have hd : a*b ∣ x := by
      have ht : ({a,b} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,ha,hb]
      rw [hx,← Finset.prod_sdiff ht,Finset.prod_pair hab.ne]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    obtain ⟨v,hv⟩ := hd
    have hc' := upper_pair_square_cut hodd hv (hp b hb)
      (hU.trans_lt (show N*(N+2) < (N+1)*(N+1) by nlinarith)) hh
    exact (Nat.le_of_mul_le_mul_left (hlow.trans_eq hv)
      (Nat.zero_lt_of_lt hc'.1)).trans hc'.2
  have hfu : cubicFullUpper N Z S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨ha',b,hb,hab,hh,hgt⟩ := Finset.mem_filter.mp ha
    exact hgt.not_ge ((hbnd a (Finset.mem_filter.mp ha').1 b hb hab hh).1.trans hU)
  obtain ⟨a,hm⟩ := hu
  obtain ⟨ha,b,hb,hab,hh⟩ := Finset.mem_filter.mp hm
  have hbig := (hbnd a ha b hb hab hh).2
  have hex : ∀ t ∈ shortQuintetPairs S N, b ∉ t := by
    intro t ht hbt
    obtain ⟨ht',hd⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs,hw⟩ := Finset.mem_powersetCard.mp ht'
    have hlen : (t.erase b).card = 1 := by rw [Finset.card_erase_of_mem hbt,hw]
    have hw' := panel_product (S:=t.erase b) (fun p hp => h p (hs (Finset.mem_erase.mp hp).2))
    rw [hlen,pow_one] at hw'
    have hg := Nat.mul_le_mul hbig hw'
    rw [Finset.mul_prod_erase _ (fun p : ℕ => p) hbt,← pow_succ] at hg
    exact hn.not_ge (hg.trans hd)
  have hfs : cubicFullShort N Z S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨ht',hgt⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs,hw⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht').1
    have hmem : b ∈ S \ t := Finset.mem_sdiff.mpr ⟨hb,hex t ht'⟩
    let R := (S \ t).erase b
    have hr : (S \ t).card+2 = S.card := by
      rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hs,hw]
      exact Nat.sub_add_cancel (by linarith)
    have hrc : R.card+1 = (S \ t).card := Finset.card_erase_add_one hmem
    have hel : 1 ≤ R.card+j := by
      rw [← hr,Nat.add_sub_cancel,← hrc] at he
      linarith
    have hd := panel_product (S:=R) (fun p hp =>
      h p (Finset.mem_sdiff.mp (Finset.mem_erase.mp hp).2).1)
    have hprod : Z ≤ (∏ p ∈ R, p) * c := by
      have hh' := Nat.pow_le_pow_right h0 hel
      rw [pow_one,pow_add] at hh'
      exact hh'.trans (Nat.mul_le_mul hd hc)
    apply hgt.not_ge
    apply le_trans _ hU
    calc
      _ = (∏ p ∈ t, p)*(Z^2*Z) := by rw [← pow_succ]
      _ ≤ (∏ p ∈ t, p)*(b*((∏ p ∈ R, p)*c)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hbig hprod)
      _ = x := by
        unfold R
        rw [← mul_assoc b,Finset.mul_prod_erase _ (fun p : ℕ => p) hmem,hx,← Finset.prod_sdiff hs]
        ac_rfl
  have hs : shortQuintetPairs S N ⊆ (S.erase b).powersetCard 2 := by
    intro t ht
    obtain ⟨hs,hw⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_powersetCard.mpr
      ⟨fun p hp => Finset.mem_erase.mpr ⟨fun heq => hex t ht (heq ▸ hp),hs hp⟩,hw⟩
  have hpair := Finset.card_le_card hs
  rw [Finset.card_powersetCard,Finset.card_erase_of_mem hb] at hpair
  have hsm : (S.card-1).choose 2 + 1 ≤ S.card := by
    interval_cases S.card <;> norm_num [Nat.choose]
  have hlarge := (cubic_caps (N:=N) (Z:=Z) ⟨b,hb⟩).2.1
  simp only [cubicPairCredit,hfs,hfu,Finset.card_empty]
  linarith


private theorem short_only_cap {S : Finset ℕ} {N Z : ℕ} (hs : S.Nonempty)
    (hu : upperPartnerSources N S = ∅) (he : (shortQuintetPairs S N).card+1 ≤ S.card) :
    5+cubicPairCredit N Z S ≤ 5*S.card := by
  have hc := (cubic_caps (N:=N) (Z:=Z) hs).2.2
  rw [hu,Finset.card_empty] at hc
  linarith

private theorem cubic_small_rank {S : Finset ℕ} {N Z : ℕ} (hs : S.Nonempty)
    (hp : ∀ s ∈ S, s ≤ N) (hr : S.card ≤ 2) :
    5+cubicPairCredit N Z S ≤ 5*S.card := by
  rcases (shortQuintetPairs S N).eq_empty_or_nonempty with he|⟨t,ht⟩
  · exact cubic_empty_short hs he
  obtain ⟨ht',hw⟩ := Finset.mem_filter.mp ht
  obtain ⟨hts,hk⟩ := Finset.mem_powersetCard.mp ht'
  have he : t = S := Finset.eq_of_subset_of_card_le hts (hr.trans_eq hk.symm)
  subst t
  have hu : upperPartnerSources N S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨ha',b,hb,hab,hh⟩ := Finset.mem_filter.mp ha
    have hsub : ({a,b} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,ha',hb]
    have he' := Finset.eq_of_subset_of_card_le hsub (by simp [hk,hab.ne])
    rw [← he',Finset.prod_pair hab.ne] at hw
    exact hh.not_ge (Nat.mul_le_mul hw (hp b hb))
  apply short_only_cap hs hu
  have he' := (cubic_caps (N:=N) (Z:=Z) hs).1
  rw [hk] at he' ⊢
  norm_num at he' ⊢
  linarith

private theorem cubic_three_basic {S : Finset ℕ} {N Z x : ℕ}
    (hL : N*N < x) (hp : ∀ s ∈ S, s ≤ N) (hr : S.card = 3)
    (hx : x = ∏ s ∈ S, s) : 5+cubicPairCredit N Z S ≤ 5*S.card := by
  apply cubic_empty_short (Finset.card_pos.mp (by rw [hr]; norm_num))
  apply Finset.eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨ht',hw⟩ := Finset.mem_filter.mp ht
  obtain ⟨hs,hk⟩ := Finset.mem_powersetCard.mp ht'
  have he : (S \ t).card = 1 := by
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hs,hk,hr]
  obtain ⟨p,hp'⟩ := Finset.card_eq_one.mp he
  have hm : p ∈ S := (Finset.mem_sdiff.mp (show p ∈ S \ t by rw [hp']; simp)).1
  rw [hx,← Finset.prod_sdiff hs,hp',Finset.prod_singleton] at hL
  exact hL.not_ge (Nat.mul_le_mul (hp p hm) hw)

private theorem cubic_three_repeat {S : Finset ℕ} {N Z x c : ℕ}
    (hL : N*N < x) (hr : S.card = 3)
    (hx : x = c*(∏ s ∈ S, s)) (hc : c ∈ S) (hu : upperPartnerSources N S = ∅) :
    5+cubicPairCredit N Z S ≤ 5*S.card := by
  apply short_only_cap ⟨c,hc⟩ hu
  have he : (S.erase c).card = 2 := by rw [Finset.card_erase_of_mem hc,hr]
  obtain ⟨a,b,hab,hw⟩ := Finset.card_eq_two.mp he
  have ha := Finset.mem_erase.mp (show a ∈ S.erase c by rw [hw]; simp)
  have hb := Finset.mem_erase.mp (show b ∈ S.erase c by rw [hw]; simp)
  have hex : ∃ s ∈ S, c ≠ s ∧ N < c*s := by
    by_cases hca : N < c*a
    · exact ⟨a,ha.2,ha.1.symm,hca⟩
    refine ⟨b,hb.2,hb.1.symm,lt_of_not_ge fun hcb => ?_⟩
    apply hL.not_ge
    rw [hx,← Finset.mul_prod_erase _ (fun p : ℕ => p) hc,hw,Finset.prod_pair hab]
    rw [show c*(c*(a*b))=c*a*(c*b) by ring]
    exact Nat.mul_le_mul (le_of_not_gt hca) hcb
  obtain ⟨s,hs,hne,hgt⟩ := hex
  have ht : ({c,s} : Finset ℕ) ∈ S.powersetCard 2 := by
    simp [Finset.mem_powersetCard,Finset.insert_subset_iff,hc,hs,hne]
  have hlt : (shortQuintetPairs S N).card < (S.powersetCard 2).card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    have hbad := (Finset.mem_filter.mp (h ht)).2
    rw [Finset.prod_pair hne] at hbad
    exact hgt.not_ge hbad
  rw [Finset.card_powersetCard,hr,show (3:ℕ).choose 2 = 3 from rfl] at hlt
  rw [hr]
  exact hlt

private theorem cubic_four_basic {S : Finset ℕ} {N Z x : ℕ}
    (hN : 1 ≤ N) (hL : N*N < x) (hU : x < (N+1)*(N+1)) (hn : N < Z^3)
    (h : ∀ s ∈ S, Z ≤ s) (hp : ∀ s ∈ S, s ≤ N)
    (hr : S.card = 4) (hx : x = ∏ s ∈ S, s)
    (hu : upperPartnerSources N S = ∅) :
    5+cubicPairCredit N Z S ≤ 5*S.card := by
  have hs : S.Nonempty := Finset.card_pos.mp (by rw [hr]; norm_num)
  apply short_only_cap hs hu
  have he := even_full_shadow_square_midpoint hs
    (show Even S.card by rw [hr]; exact ⟨2,rfl⟩) (hL.trans_eq hx) (hx.symm.trans_lt hU)
  have hpos : 0 < Z := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hn
  have hg := fifth_frontier_pair_expansion (S:=S) (z:=Z-1) hN
    (by rw [Nat.sub_add_cancel hpos]; exact hn)
    (fun s hs => lt_of_lt_of_le (Nat.sub_lt hpos (by norm_num)) (h s hs)) hp
  rw [hg] at he
  have hi : ((shortQuintetPairs S N).card : ℚ)+1 ≤ (S.card : ℚ) := by linarith
  exact_mod_cast hi


/-- Rank and repetition use a common budget. At each actual strike the
prime and its depth survive until the complementary product is bounded. -/
theorem cubic_pair_budget {x N z : ℕ} (h2 : 2 ≤ z) (hz : z ≤ N)
    (hn : N < (z+1)^3) (hL : N*N < x) (hU : x < (N+1)*(N+1))
    (hclear : ∀ p ∈ sharpFrontierSources N x, z < p)
    (hs : (sharpFrontierSources N x).Nonempty) :
    5+cubicPairCredit N (z+1) (sharpFrontierSources N x) ≤ 5*(sharpFrontierSources N x).card := by
  let S := sharpFrontierSources N x
  let Z := z+1
  change 5+cubicPairCredit N Z S ≤ 5*S.card
  have hZ : 1 ≤ Z := Nat.succ_pos _
  have hx0 := Nat.zero_lt_of_lt hL
  have hf : S = x.primeFactors.filter (fun p => p ≤ N) := (full_fold_proper_support hx0 hL.le).symm
  have hp : ∀ p ∈ S, p ≤ N := by
    rw [hf]
    exact fun _ h => (Finset.mem_filter.mp h).2
  have hall : ∀ p : ℕ, p.Prime → p ∣ x → Z ≤ p := by
    intro p hprime hdiv
    rcases le_or_gt p N with h|h
    · apply hclear p
      change p ∈ S
      rw [hf]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hdiv,hx0.ne'⟩,h⟩
    · exact hz.trans_lt h
  have hodd : ¬ 2 ∣ x := fun hd => h2.not_gt (hall 2 Nat.prime_two hd)
  have h : ∀ s ∈ S, Z ≤ s := hclear
  rcases lt_or_ge S.card 3 with hk|hk
  · exact cubic_small_rank hs hp (Nat.le_of_lt_succ hk)
  have hr : (∏ p ∈ S, p) ∣ x := by
    rw [hf]
    exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
  obtain ⟨c,hx⟩ := hr
  rw [mul_comm] at hx
  have hpos : 0 < c := Nat.pos_of_mul_pos_right (hx0.trans_eq hx)
  have hc0 : Z^0 ≤ c := by rw [pow_zero]; exact hpos
  have cap : S.card ≤ 5 := by
    by_contra! hgt
    have hu := Nat.mul_le_mul (show N+1 ≤ Z^3 from hn) (show N+1 ≤ Z^3 from hn)
    rw [← pow_add] at hu
    have hh := (Nat.pow_le_pow_right (show 0 < Z from hZ) hgt).trans (panel_product h)
    exact hU.not_ge (hu.trans (hh.trans ((Nat.le_mul_of_pos_left _ hpos).trans_eq hx.symm)))
  have hU' : x ≤ N*(N+2) := by nlinarith
  have hmin : c ≠ 1 → Z ≤ c := by
    intro hc
    exact (hall c.minFac (Nat.minFac_prime hc)
      ((Nat.minFac_dvd c).trans ⟨_,hx⟩)).trans (Nat.minFac_le hpos)
  rcases lt_or_ge S.card 5 with h4|h5
  · rcases lt_or_ge S.card 4 with h3|h3
    · have hr3 : S.card = 3 := by linarith
      by_cases hc : c = 1
      · exact cubic_three_basic hL hp hr3 (by simpa [hc] using hx)
      rcases le_or_gt (Z^2) c with hc2|hc2
      · exact cubic_all_discounted hZ h hn hp hx hU' hc2 hs cap (by rw [hr3])
      have hprime : c.Prime := by
        by_contra hnot
        have he := hall c.minFac (Nat.minFac_prime hc) ((Nat.minFac_dvd c).trans ⟨_,hx⟩)
        exact hc2.not_ge ((Nat.pow_le_pow_left he 2).trans (Nat.minFac_sq_le_self hpos hnot))
      have hmem : c ∈ S := by
        rw [hf]
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,⟨_,hx⟩,hx0.ne'⟩,?_⟩
        by_contra! hbig
        have hge : N+1 ≤ ∏ s ∈ S, s := hn.trans_le
          ((Nat.pow_le_pow_right (show 0 < Z from hZ) hk).trans (panel_product h))
        exact hU.not_ge ((Nat.mul_le_mul hbig hge).trans_eq hx.symm)
      rcases (upperPartnerSources N S).eq_empty_or_nonempty with hu|hu
      · exact cubic_three_repeat hL hr3 hx hmem hu
      · exact cubic_mixed_pair_cut hZ h hn hp hx hU'
          (show Z^1 ≤ c by simpa using hmin hc) hk (by linarith) (by rw [hr3]) hodd hu
    · have hr4 : S.card = 4 := by linarith
      by_cases hc : c = 1
      · rcases (upperPartnerSources N S).eq_empty_or_nonempty with hu|hu
        · exact cubic_four_basic (by linarith) hL hU hn h hp hr4 (by simpa [hc] using hx) hu
        · exact cubic_mixed_pair_cut hZ h hn hp hx hU' hc0 hk hr4.le (by rw [hr4]) hodd hu
      · exact cubic_all_discounted hZ h hn hp hx hU'
          (show Z^1 ≤ c by simpa using hmin hc) hs cap (by rw [hr4])
  · exact cubic_all_discounted hZ h hn hp hx hU' hc0 hs cap (by rw [le_antisymm cap h5])


/-- Read the same physical marks from the ordered, depth-bearing signature. -/
def cubicWaveMarks (n t r : ℕ) : Finset ℕ :=
  let F := nativeFullFlickerRead n t r
  ((F.lpfRows.filter (fun row => row.prime*row.prime ≤ F.physical)).map
    (fun row => row.prime)).toFinset

theorem cubic_wave_marks_eq {N n t r : ℕ}
    (hL : N*N < (nativeFullFlickerRead n t r).physical)
    (hU : (nativeFullFlickerRead n t r).physical < (N+1)*(N+1)) :
    cubicWaveMarks n t r = sharpFrontierSources N (nativeFullFlickerRead n t r).physical := by
  let x := (nativeFullFlickerRead n t r).physical
  have hx : 1 ≤ x := Nat.zero_lt_of_lt hL
  have he : cubicWaveMarks n t r = nativeProperShadowSources x := by
    ext p
    refine Iff.trans ?_ (native_shadow_source_iff_full_row n t r p).symm
    simp [cubicWaveMarks]
    constructor
    · rintro ⟨row,⟨hm,hc⟩,rfl⟩
      exact ⟨row,hm,rfl,hc⟩
    · rintro ⟨row,hm,rfl,hc⟩
      exact ⟨row,⟨hm,hc⟩,rfl⟩
  rw [he]
  change nativeProperShadowSources x = sharpFrontierSources N x
  ext p
  rw [nativeProperShadowSources,Finset.mem_filter,
    ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset,
    Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx,
    sharpFrontierSources,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp,hd⟩,hs⟩
    refine ⟨⟨hp.two_le,?_⟩,hp,hd,hs⟩
    by_contra! h
    exact hU.not_ge ((Nat.mul_le_mul h h).trans hs)
  · rintro ⟨_,hp,hd,hs⟩
    exact ⟨⟨hp,hd⟩,hs⟩

def cubicTransferScore (N z : ℕ) (S : Finset ℕ) : ℤ :=
  if ∀ p ∈ S, z < p then 5 - 5*(S.card : ℤ) + cubicPairCredit N (z+1) S else 0

theorem cubic_transfer_prime_lower {N z x : ℕ} (h2 : 2 ≤ z) (hz : z ≤ N)
    (hn : N < (z+1)^3) (hL : N*N < x) (hU : x < (N+1)*(N+1)) :
    cubicTransferScore N z (sharpFrontierSources N x) ≤ if x.Prime then 5 else 0 := by
  unfold cubicTransferScore
  split
  next hc =>
    rcases (sharpFrontierSources N x).eq_empty_or_nonempty with he|hs
    · have hp : x.Prime := by
        by_contra hnp
        have hnx : 1 < x := by nlinarith
        have hmin := Nat.minFac_prime hnx.ne'
        have hsq := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hnx) hnp
        rw [sq] at hsq
        have ht : x.minFac ≤ N := by
          by_contra! h
          exact hU.not_ge ((Nat.mul_le_mul h h).trans hsq)
        have hm : x.minFac ∈ sharpFrontierSources N x :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmin.two_le,ht⟩,
            hmin,Nat.minFac_dvd _,hsq⟩
        exact Finset.notMem_empty _ (he ▸ hm)
      have hnil : (∅ : Finset ℕ).powersetCard 2 = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [Finset.card_powersetCard, Finset.card_empty]
        rfl
      simp [he,hp,cubicPairCredit,cubicFullShort,cubicFullUpper,shortQuintetPairs,hnil,
        upperPartnerSources]
    · have h := cubic_pair_budget h2 hz hn hL hU hc hs
      have h' : (5:ℤ) + cubicPairCredit N (z+1) (sharpFrontierSources N x) ≤
          5*((sharpFrontierSources N x).card : ℤ) := by exact_mod_cast h
      split <;> linarith
  next => split <;> norm_num

/-- Lower estimate in fifths from the actual full signature at every
generated lane. The complete interval, including nonunit positions,
lies strictly between the squares. -/
theorem cubic_transfer_native_wave {N z n t : ℕ} (h2 : 2 ≤ z) (hz : z ≤ N)
    (hn : N < (z+1)^3) (ht : 1 ≤ t)
    (hL : N*N < t*(generatedStage n).primorial)
    (hU : (t+1)*(generatedStage n).primorial ≤ (N+1)*(N+1)) :
    ∑ r ∈ (generatedStage n).rawUnitCoset, cubicTransferScore N z (cubicWaveMarks n t r) ≤
      5*((nativePAWaveLanes n t).card : ℤ) := by
  rw [native_pa_lanes_eq_prime_filter n t ht]
  calc
    _ ≤ ∑ r ∈ (generatedStage n).rawUnitCoset,
        if Nat.Prime ((generatedStage n).primorial*t+r) then (5:ℤ) else 0 := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hraw := (generatedStage_invariant n).2.2.2.1
      have hW := (generatedStage_invariant n).2.2.1
      have hr' : r < (generatedStage n).primorial := by
        rw [hraw] at hr
        rw [hW]
        exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hl : N*N < (nativeFullFlickerRead n t r).physical := by
        simp only [nativeFullFlickerRead,mul_comm _ t]
        exact hL.trans_le (Nat.le_add_right _ _)
      have hu : (nativeFullFlickerRead n t r).physical < (N+1)*(N+1) := by
        simp only [nativeFullFlickerRead,mul_comm _ t]
        rw [add_mul,one_mul] at hU
        exact (Nat.add_lt_add_left hr' _).trans_le hU
      rw [cubic_wave_marks_eq hl hu]
      exact cubic_transfer_prime_lower h2 hz hn hl hu
    _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
