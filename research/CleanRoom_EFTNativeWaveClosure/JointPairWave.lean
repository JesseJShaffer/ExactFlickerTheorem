module

public import ComplementaryPairWave

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion

@[expose] public section

/-- A price on a two-element face uses only the pair pulse.
The square in the test is a label cutoff. -/
def upperPairEdges (N : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (S.powersetCard 2).filter (fun t => ∃ b ∈ t, N*N < (∏ i ∈ t, i)*b)

def jointPairEdges (N x : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  complementaryEdgeSet N x S ∪ upperPairEdges N S

private theorem joint_data {N x : ℕ} {S t : Finset ℕ}
    (ht : t ∈ jointPairEdges N x S) : t ⊆ S ∧ t.card = 2 := by
  apply Finset.mem_powersetCard.mp
  rcases Finset.mem_union.mp ht with h|h
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  · exact (Finset.mem_filter.mp h).1

private theorem pair_mem {N x : ℕ} {S : Finset ℕ} {a b : ℕ}
    (h : ({a,b} : Finset ℕ) ∈ jointPairEdges N x S) :
    a ∈ S ∧ b ∈ S := by
  have ht := (joint_data h).1
  exact ⟨ht (by simp),ht (by simp)⟩

private theorem pair_at {N x a : ℕ} {S t : Finset ℕ}
    (ht : t ∈ jointPairEdges N x S) (ha : a ∈ t) :
    ∃ b ∈ S, a ≠ b ∧ t = {a,b} := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (joint_data ht).2
  rcases (show a = i ∨ a = j by simpa using ha) with rfl|rfl
  · exact ⟨j,(pair_mem ht).2,hij,rfl⟩
  · exact ⟨i,(pair_mem ht).1,hij.symm,Finset.pair_comm _ _⟩

private theorem common_label_edges {N x a : ℕ} {S : Finset ℕ} (ha : a ∈ S)
    (hall : ∀ t ∈ jointPairEdges N x S, a ∈ t) :
    (jointPairEdges N x S).card+1 ≤ S.card := by
  have hmap : jointPairEdges N x S ⊆
      (S.erase a).image (fun b => ({a,b} : Finset ℕ)) := by
    intro t ht
    obtain ⟨b,hb,hab,he⟩ := pair_at ht (hall t ht)
    exact Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨hab.symm,hb⟩,he.symm⟩
  exact (Nat.add_le_add_right ((Finset.card_le_card hmap).trans Finset.card_image_le) 1).trans_eq
    (Finset.card_erase_add_one ha)

private theorem pair_touch {t : Finset ℕ} {a b : ℕ}
    (h : ¬ Disjoint t ({a,b} : Finset ℕ)) : a ∈ t ∨ b ∈ t := by
  by_contra! hno
  exact h (Finset.disjoint_left.mpr fun c hc hmem => by
    rcases (show c = a ∨ c = b by simpa using hmem) with rfl|rfl
    · exact hno.1 hc
    · exact hno.2 hc)

private theorem three_edges_only {N x a b c : ℕ} {S : Finset ℕ}
    (ht : ∀ t ∈ jointPairEdges N x S, ∀ u ∈ jointPairEdges N x S, ¬ Disjoint t u)
    (hab : ({a,b} : Finset ℕ) ∈ jointPairEdges N x S)
    (hac : ({a,c} : Finset ℕ) ∈ jointPairEdges N x S)
    (hbc : ({b,c} : Finset ℕ) ∈ jointPairEdges N x S)
    (hne : a ≠ b) (hnc : a ≠ c) (hnd : b ≠ c) :
    (jointPairEdges N x S).card ≤ 3 := by
  let T : Finset ℕ := {a,b,c}
  have he : T.card = 3 := by simp [T,hne,hnc,hnd]
  have hsub : jointPairEdges N x S ⊆ T.powersetCard 2 := by
    intro t hm
    have h1 := pair_touch (ht t hm _ hab)
    have h2 := pair_touch (ht t hm _ hac)
    have h3 := pair_touch (ht t hm _ hbc)
    have h := (joint_data hm).2
    have sub {i j : ℕ} (hi : i ∈ t) (hj : j ∈ t) (hij : i ≠ j)
        (hi' : i ∈ T) (hj' : j ∈ T) : t ⊆ T := by
      have he' : ({i,j} : Finset ℕ) = t :=
        Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,hi,hj])
          (by simp [h,hij])
      rw [← he']
      simp [Finset.insert_subset_iff,hi',hj']
    refine Finset.mem_powersetCard.mpr ⟨?_,h⟩
    by_cases ha : a ∈ t
    · rcases h3 with hb|hc
      · exact sub ha hb hne (by simp [T]) (by simp [T])
      · exact sub ha hc hnc (by simp [T]) (by simp [T])
    · exact sub (h1.resolve_left ha) (h2.resolve_left ha) hnd (by simp [T]) (by simp [T])
  have hc := Finset.card_le_card hsub
  rw [Finset.card_powersetCard,he] at hc
  exact hc

private theorem joint_count {x N : ℕ} {S : Finset ℕ} (hs : S.Nonempty)
    (ht : ∀ t ∈ jointPairEdges N x S, ∀ u ∈ jointPairEdges N x S, ¬ Disjoint t u)
    (hne : S.card = 3 → jointPairEdges N x S ≠ S.powersetCard 2) :
    (jointPairEdges N x S).card+1 ≤ S.card := by
  let E := jointPairEdges N x S
  rcases E.eq_empty_or_nonempty with he|⟨t,hm⟩
  · change E.card+1 ≤ S.card
    rw [he,Finset.card_empty,zero_add]
    exact Finset.card_pos.mpr hs
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (joint_data hm).2
  obtain ⟨ha,hb⟩ := pair_mem hm
  by_cases hh : ∀ u ∈ E, a ∈ u
  · exact common_label_edges ha hh
  by_cases hi : ∀ u ∈ E, b ∈ u
  · exact common_label_edges hb hi
  push Not at hh hi
  obtain ⟨s,hs',hna⟩ := hh
  obtain ⟨u,hu,hnb⟩ := hi
  obtain ⟨c,hc,hbc,rfl⟩ := pair_at hs' ((pair_touch (ht _ hs' _ hm)).resolve_left hna)
  obtain ⟨d,_,had,rfl⟩ := pair_at hu ((pair_touch (ht _ hu _ hm)).resolve_right hnb)
  have hcd : c = d := by
    have hcd' := (pair_touch (ht _ hs' _ hu)).resolve_left hna
    exact (show d = b ∨ d = c by simpa using hcd').resolve_left
      (by rintro rfl; exact hnb (by simp)) |>.symm
  subst d
  have hl : 3 ≤ S.card := by
    have hsub : ({a,b,c} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,ha,hb,hc]
    simpa [hab,had,hbc] using Finset.card_le_card hsub
  have hcard := three_edges_only ht hm hu hs' hab had hbc
  rcases hl.eq_or_lt with he|he
  · have hsub : E ⊆ S.powersetCard 2 := fun _ h =>
      Finset.mem_powersetCard.mpr ⟨(joint_data h).1,(joint_data h).2⟩
    have hc' := Finset.card_lt_card (show E ⊂ S.powersetCard 2 from
      ⟨hsub,fun h => hne he.symm (Finset.Subset.antisymm hsub h)⟩)
    rw [Finset.card_powersetCard,← he,show (3:ℕ).choose 2 = 3 from rfl] at hc'
    exact hc'.trans_le he.le
  · exact Nat.add_le_add_right hcard 1 |>.trans he


private theorem physical_mark {N x p : ℕ} (hp : p ∈ sharpFrontierSources N x) :
    p.Prime ∧ p ∣ x ∧ p ≤ N :=
  ⟨(Finset.mem_filter.mp hp).2.1,(Finset.mem_filter.mp hp).2.2.1,
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩

private theorem mark_product_dvd {N x : ℕ} {s : Finset ℕ}
    (hl : N*N < x) (hs : s ⊆ sharpFrontierSources N x) :
    (∏ p ∈ s, p) ∣ x := by
  have he : sharpFrontierSources N x = x.primeFactors.filter (fun p => p ≤ N) :=
    (full_fold_proper_support (Nat.zero_lt_of_lt hl) hl.le).symm
  rw [he] at hs
  exact (Finset.prod_dvd_prod_of_subset _ _ id (hs.trans (Finset.filter_subset _ _))).trans
    (Nat.prod_primeFactors_dvd _)


private theorem upper_order {N : ℕ} {S t : Finset ℕ}
    (ht : t ∈ upperPairEdges N S) : ∃ a ∈ S, ∃ b ∈ S, a < b ∧
      t = {a,b} ∧ N*N < a*b*b := by
  obtain ⟨he,d,hd,hh⟩ := Finset.mem_filter.mp ht
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
  rw [Finset.prod_pair hab] at hh
  have ha := hs (show a ∈ ({a,b} : Finset ℕ) by simp)
  have hb := hs (show b ∈ ({a,b} : Finset ℕ) by simp)
  have hd' : d = a ∨ d = b := by simpa using hd
  rcases lt_or_gt_of_ne hab with h|h
  · refine ⟨a,ha,b,hb,h,rfl,hh.trans_le (Nat.mul_le_mul_left _ ?_)⟩
    rcases hd' with rfl|rfl
    · exact h.le
    · exact le_rfl
  · exact ⟨b,hb,a,ha,h,Finset.pair_comm _ _,by
      rw [mul_comm b a]
      apply hh.trans_le
      apply Nat.mul_le_mul_left
      rcases hd' with rfl|rfl
      · exact le_rfl
      · exact h.le⟩

private theorem upper_axis {x N : ℕ} (hl : N*N < x) (he : ¬ 2 ∣ x) (hu : x < (N+1)*(N+1))
    {a b : ℕ} (ha : a ∈ sharpFrontierSources N x) (hb : b ∈ sharpFrontierSources N x)
    (hab : a < b) (hh : N*N < a*b*b) :
    N < a*b ∧ ∀ s ∈ sharpFrontierSources N x, s ≤ b := by
  obtain ⟨ha',had,_⟩ := physical_mark ha
  obtain ⟨hb',hbd,hbn⟩ := physical_mark hb
  obtain ⟨v,hx⟩ := ((Nat.coprime_primes ha' hb').mpr hab.ne).mul_dvd_of_dvd_of_dvd had hbd
  obtain ⟨hbig,hv⟩ := upper_pair_square_cut he hx hbn hu hh
  refine ⟨hbig,fun s hs => ?_⟩
  obtain ⟨hp,hd,_⟩ := physical_mark hs
  rw [hx] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hp ha').mp h).le.trans hab.le
    · exact ((Nat.prime_dvd_prime_iff_eq hp hb').mp h).le
  · have hv0 : 0 < v := Nat.pos_of_mul_pos_left ((Nat.zero_lt_of_lt hl).trans_eq hx)
    exact (Nat.le_of_dvd hv0 h).trans hv


theorem short_upper_edges_touch {N x : ℕ} (hl : N*N < x)
    (hu : x < (N+1)*(N+1)) (he : ¬ 2 ∣ x) {s t : Finset ℕ}
    (hs : s ∈ complementaryEdgeSet N x (sharpFrontierSources N x))
    (ht : t ∈ upperPairEdges N (sharpFrontierSources N x)) : ¬ Disjoint s t := by
  intro hd
  obtain ⟨a,ha,b,hb,hab,rfl,hh⟩ := upper_order ht
  have hsub := (joint_data (x:=x) (N:=N) (t:=s) (S:=sharpFrontierSources N x)
    (Finset.mem_union.mpr (Or.inl hs))).1
  have hdiv := mark_product_dvd hl (Finset.union_subset hsub
    (show ({a,b} : Finset ℕ) ⊆ sharpFrontierSources N x from by
      simp [Finset.insert_subset_iff,ha,hb]))
  rw [Finset.prod_union hd,Finset.prod_pair hab.ne] at hdiv
  obtain ⟨v,hv⟩ := hdiv
  let d := ∏ i ∈ s, i
  have hx : x = a*b*(d*v) := by rw [hv]; dsimp [d]; ac_rfl
  have hv' : 0 < v := Nat.pos_of_mul_pos_left ((Nat.zero_lt_of_lt hl).trans_eq hv)
  have hdle := (Nat.le_mul_of_pos_right d hv').trans
    (upper_pair_square_cut he hx (physical_mark hb).2.2 hu hh).2
  have hb1 := (physical_mark hb).1.one_lt
  rw [mul_assoc] at hv
  have hbad := complementary_proper_bound hu hs hv
    (show b ∣ a*b*v from dvd_mul_of_dvd_left (dvd_mul_left b a) v) hb1
    (lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_right (physical_mark ha).1.one_lt (physical_mark hb).1.pos) (Nat.le_mul_of_pos_right (a*b) hv'))
  exact hbad.not_ge hdle

theorem joint_edges_touch {N x : ℕ} (hl : N*N < x)
    (hu : x < (N+1)*(N+1)) (he : ¬ 2 ∣ x) {s t : Finset ℕ}
    (hs : s ∈ jointPairEdges N x (sharpFrontierSources N x))
    (ht : t ∈ jointPairEdges N x (sharpFrontierSources N x)) : ¬ Disjoint s t := by
  rcases Finset.mem_union.mp hs with h|h <;> rcases Finset.mem_union.mp ht with g|g
  · exact complementary_edges_touch hl hu h g
  · exact short_upper_edges_touch hl hu he h g
  · exact fun hd => short_upper_edges_touch hl hu he g h hd.symm
  obtain ⟨a,ha,b,hb,hab,rfl,hh⟩ := upper_order h
  obtain ⟨c,hc,d,hd,hcd,rfl,hk⟩ := upper_order g
  have heq := le_antisymm ((upper_axis hl he hu hc hd hcd hk).2 b hb)
    ((upper_axis hl he hu ha hb hab hh).2 d hd)
  subst d
  exact fun hn => Finset.disjoint_left.mp hn (show b ∈ ({a,b} : Finset ℕ) by simp) (by simp)

private theorem joint_pair_cases {N x : ℕ} (hu : x < (N+1)*(N+1)) (he : ¬ 2 ∣ x)
    {a b v : ℕ} (ha : a < b) (hb : b ≤ N) (hx : x = a*b*v)
    (ht : ({a,b} : Finset ℕ) ∈ jointPairEdges N x (sharpFrontierSources N x)) :
    a*b ≤ N ∨ v ≤ b := by
  rcases Finset.mem_union.mp ht with hs|hs
  · left
    simpa only [Finset.prod_pair ha.ne] using (Finset.mem_filter.mp
      (Finset.mem_filter.mp hs).1).2
  obtain ⟨p,hp,hp'⟩ := (Finset.mem_filter.mp hs).2
  rw [Finset.prod_pair ha.ne] at hp'
  have hle : p ≤ b := by
    rcases (show p = a ∨ p = b by simpa using hp) with rfl|rfl
    · exact ha.le
    · exact le_rfl
  exact Or.inr (upper_pair_square_cut he hx hb hu (hp'.trans_le
    (Nat.mul_le_mul_left _ hle))).2


/-- At three labels even a mixed triangle is impossible. The edge
opposite the greatest prime forces a single residual prime. -/
theorem joint_triangle_extra {x N : ℕ} (hl : N*N < x)
    (hu : x < (N+1)*(N+1)) (ho : ¬ 2 ∣ x)
    (h3 : (sharpFrontierSources N x).card = 3) :
    jointPairEdges N x (sharpFrontierSources N x) ≠
      (sharpFrontierSources N x).powersetCard 2 := by
  let S := sharpFrontierSources N x
  intro he
  have hs : S.Nonempty := Finset.card_pos.mp (by change S.card = 3 at h3; linarith)
  let c := S.max' hs
  have hc : c ∈ S := S.max'_mem hs
  have hc1 := (physical_mark hc).1.one_lt
  have hmax : ∀ p ∈ S, p ≤ c := fun p hp => Finset.le_max' S p hp
  have hcard : (S.erase c).card = 2 := by
    rw [Finset.card_erase_of_mem hc,show S.card = 3 from h3]
  obtain ⟨a,b,hab,her⟩ := Finset.card_eq_two.mp hcard
  have ha := Finset.mem_erase.mp (show a ∈ S.erase c by rw [her]; simp)
  have hb := Finset.mem_erase.mp (show b ∈ S.erase c by rw [her]; simp)
  have hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ({i,j} : Finset ℕ) ∈ jointPairEdges N x S := by
    intro i hi j hj hij
    change jointPairEdges N x S = S.powersetCard 2 at he
    rw [he]
    simp [Finset.mem_powersetCard,Finset.insert_subset_iff,hi,hj,hij]
  have hac := lt_of_le_of_ne (hmax _ ha.2) ha.1
  have hbc := lt_of_le_of_ne (hmax _ hb.2) hb.1
  have habs : ({a,b} : Finset ℕ) ∈ complementaryEdgeSet N x S := by
    rcases Finset.mem_union.mp (hpair _ ha.2 _ hb.2 hab) with h|h
    · exact h
    obtain ⟨i,hi,j,hj,hij,hset,hbound⟩ := upper_order h
    have hj' := (upper_axis hl ho hu hi hj hij hbound).2 _ hc
    have hm : j ∈ ({a,b} : Finset ℕ) := by rw [hset]; simp
    rcases (show j = a ∨ j = b by simpa using hm) with hja|hjb
    · exact (hac.not_ge (hj'.trans_eq hja)).elim
    · exact (hbc.not_ge (hj'.trans_eq hjb)).elim
  have habN : a*b ≤ N := by
    simpa only [Finset.prod_pair hab] using (Finset.mem_filter.mp
      (Finset.mem_filter.mp habs).1).2
  have hcN := (physical_mark hc).2.2
  obtain ⟨u,hx⟩ := mark_product_dvd hl (show S ⊆ sharpFrontierSources N x from Finset.Subset.refl _)
  rw [← Finset.mul_prod_erase _ (fun p : ℕ => p) hc,her,Finset.prod_pair hab] at hx
  have h1 : 1 < u := by
    by_contra! h
    apply hl.not_ge
    rw [hx]
    simpa using Nat.mul_le_mul (Nat.mul_le_mul hcN habN) h
  have hv : x = (∏ i ∈ ({a,b} : Finset ℕ), i)*(c*u) := by
    rw [hx,Finset.prod_pair hab]
    ac_rfl
  have htest {m : ℕ} (hm : m ∣ c*u) (hm1 : 1 < m) (hm2 : m < c*u) : m < a*b := by
    simpa only [Finset.prod_pair hab] using
      complementary_proper_bound hu habs hv hm hm1 hm2
  have hsmall := htest (dvd_mul_left u c) h1 (by
    simpa using Nat.mul_lt_mul_of_pos_right hc1 (Nat.zero_lt_of_lt h1))
  have hn : u ≤ N := hsmall.le.trans habN
  have hcab := htest (dvd_mul_right c u) hc1
    (by simpa using Nat.mul_lt_mul_of_pos_left h1 (Nat.zero_lt_of_lt hc1))
  have hp := Nat.minFac_prime h1.ne'
  have hle := (Nat.minFac_le (Nat.zero_lt_of_lt h1)).trans hn
  have hmem : u.minFac ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hle⟩,hp,(Nat.minFac_dvd _).trans (hx ▸ dvd_mul_left _ _),
      (Nat.mul_le_mul hle hle).trans hl.le⟩
  have hset : S = insert c ({a,b} : Finset ℕ) := by rw [← her,Finset.insert_erase hc]
  have hcase : u.minFac = c ∨ u.minFac = a ∨ u.minFac = b := by simpa [hset] using hmem
  have hprime : u.minFac = u := by
    by_contra hne
    have hu' := lt_of_le_of_ne (Nat.minFac_le (Nat.zero_lt_of_lt h1)) hne
    have hbad := htest (Nat.mul_dvd_mul_left c (Nat.minFac_dvd u))
      (hc1.trans_le (Nat.le_mul_of_pos_right c hp.pos))
      (Nat.mul_lt_mul_of_pos_left hu' (Nat.zero_lt_of_lt hc1))
    apply hbad.not_ge
    rcases hcase with h|h|h
    · rw [h]; exact Nat.mul_le_mul (hmax _ ha.2) (hmax _ hb.2)
    · rw [h,mul_comm a]; exact Nat.mul_le_mul_right _ (hmax _ hb.2)
    · rw [h]; exact Nat.mul_le_mul_right _ (hmax _ ha.2)
  rw [hprime] at hcase
  have hax : x = a*c*(b*u) := by rw [hx]; ac_rfl
  have hbx : x = b*c*(a*u) := by rw [hx]; ac_rfl
  have ha' := joint_pair_cases hu ho hac hcN hax (hpair a ha.2 c hc ha.1)
  have hb' := joint_pair_cases hu ho hbc hcN hbx (hpair b hb.2 c hc hb.1)
  rcases hcase with hc'|ha''|hb''
  · rw [hc'] at ha' hb' hax
    have ha1 := (physical_mark ha.2).1.one_lt
    have hb1 := (physical_mark hb.2).1.one_lt
    have hc0 := (physical_mark hc).1.pos
    have hca : c < a*c := by simpa using Nat.mul_lt_mul_of_pos_right ha1 hc0
    have hcb : c < b*c := by simpa using Nat.mul_lt_mul_of_pos_right hb1 hc0
    exact hl.not_ge (hax.trans_le (Nat.mul_le_mul (ha'.resolve_right hcb.not_ge)
      (hb'.resolve_right hca.not_ge)))
  · rw [ha'',mul_comm b a] at ha' hax
    exact hl.not_ge (hax.trans_le (Nat.mul_le_mul (ha'.resolve_right hcab.not_ge) habN))
  · rw [hb''] at hb' hbx
    exact hl.not_ge (hbx.trans_le (Nat.mul_le_mul (hb'.resolve_right hcab.not_ge) habN))


theorem joint_pair_budget {x N : ℕ} (hl : N*N < x)
    (hu : x < (N+1)*(N+1)) (ho : ¬ 2 ∣ x)
    (hs : (sharpFrontierSources N x).Nonempty) :
    (complementaryEdgeSet N x (sharpFrontierSources N x)).card +
      (upperPairEdges N (sharpFrontierSources N x)).card + 1 ≤
        (sharpFrontierSources N x).card := by
  have hd : Disjoint (complementaryEdgeSet N x (sharpFrontierSources N x))
      (upperPairEdges N (sharpFrontierSources N x)) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨a,ha,b,hb,hab,rfl,hh⟩ := upper_order ht'
    have hn := (upper_axis hl ho hu ha hb hab hh).1
    apply hn.not_ge
    simpa only [Finset.prod_pair hab.ne] using (Finset.mem_filter.mp
      (Finset.mem_filter.mp ht).1).2
  rw [← Finset.card_union_of_disjoint hd]
  exact joint_count hs (fun _ ht _ ht' => joint_edges_touch hl hu ho ht ht')
    (joint_triangle_extra hl hu ho)

/-- The full price keeps exact quotient tests on the short faces. -/
def jointPairPrice (N z x : ℕ) (S : Finset ℕ) : ℤ :=
  if ∀ p ∈ S, z < p then
    1 - (S.card : ℤ) + ((complementaryEdgeSet N x S).card : ℤ) + ((upperPairEdges N S).card : ℤ)
  else 0

/-- For a shorter source list one can cut the upper moduli at any
squared budget B and use the linear price on the short faces. -/
def jointLinearPrice (N z R B x : ℕ) (S : Finset ℕ) : ℤ :=
  linearEdgeScore N z R x S +
    if ∀ p ∈ S, z < p then
      (((upperPairEdges N S).filter (fun t => (∏ p ∈ t, p)*(∏ p ∈ t, p) ≤ B)).card : ℤ)
    else 0

theorem joint_linear_le_full {N x : ℕ} (z R B : ℕ) (hu : x < (N+1)*(N+1)) (S : Finset ℕ) :
    jointLinearPrice N z R B x S ≤ jointPairPrice N z x S := by
  unfold jointLinearPrice linearEdgeScore jointPairPrice
  split
  · refine add_le_add (add_le_add le_rfl ?_) ?_
    · exact complementary_linear_price (show x ≤ N*(N+2) by nlinarith) S
    · exact_mod_cast Finset.card_filter_le _ _
  · simp

theorem joint_pair_prime_floor {N z x : ℕ} (hN : 2 ≤ N) (hz : 2 ≤ z)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    jointPairPrice N z x (sharpFrontierSources N x) ≤ if x.Prime then 1 else 0 := by
  let S := sharpFrontierSources N x
  unfold jointPairPrice
  split
  next hclear =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · have hnil : (∅ : Finset ℕ).powersetCard 2 = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [Finset.card_powersetCard, Finset.card_empty]
        rfl
      have hf := linear_edge_prime_floor z 0 (show 1 ≤ N by linarith) hl hu
      change sharpFrontierSources N x = ∅ at hs
      simpa [linearEdgeScore,linearEdgeCredit,hs,shortQuintetPairs,complementaryEdgeSet,
        upperPairEdges,hnil] using hf
    · have ho : ¬ 2 ∣ x := fun h => hz.not_gt (hclear 2 (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl,hN⟩,Nat.prime_two,h,(Nat.mul_le_mul hN hN).trans hl.le⟩))
      have hc : ((complementaryEdgeSet N x S).card : ℤ)+((upperPairEdges N S).card : ℤ)+1 ≤
          (S.card : ℤ) := by exact_mod_cast joint_pair_budget hl hu ho hs
      dsimp [S] at hc
      split <;> linarith
  next => split <;> norm_num

theorem joint_price_native_wave {N n t z : ℕ}
    (hn : 2 ≤ N) (hz : 2 ≤ z) (ht : 1 ≤ t)
    (hL : N*N < t*(generatedStage n).primorial)
    (hU : (t+1)*(generatedStage n).primorial ≤ (N+1)*(N+1)) :
    ∑ r ∈ (generatedStage n).rawUnitCoset, jointPairPrice N z
        (nativeFullFlickerRead n t r).physical (cubicWaveMarks n t r) ≤
      ((nativePAWaveLanes n t).card : ℤ) := by
  rw [native_pa_lanes_eq_prime_filter n t ht]
  calc
    _ ≤ ∑ r ∈ (generatedStage n).rawUnitCoset,
        if Nat.Prime ((generatedStage n).primorial*t+r) then (1:ℤ) else 0 := by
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
      exact joint_pair_prime_floor hn hz hl hu
    _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]




end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
