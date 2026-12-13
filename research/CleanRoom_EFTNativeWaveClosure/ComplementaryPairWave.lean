module

public import CubicPairTransfer

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion

@[expose] public section

/-- Test only sources from the physical row, now at the exact cofactor.
This condition also reads labels that divide the pair itself. -/
def complementaryEdgeSet (N x : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (shortQuintetPairs S N).filter (fun t =>
    let d := ∏ a ∈ t, a
    ∀ p ∈ S, p ∣ x/d → x/d < p*d)

private theorem edge_data {N x : ℕ} {S t : Finset ℕ}
    (ht : t ∈ complementaryEdgeSet N x S) :
    t ⊆ S ∧ t.card = 2 ∧ (∏ a ∈ t, a) ≤ N := by
  obtain ⟨ht',hu⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
  exact ⟨(Finset.mem_powersetCard.mp ht').1,(Finset.mem_powersetCard.mp ht').2,hu⟩

private theorem pair_mem {N x : ℕ} {S : Finset ℕ} {a b : ℕ}
    (h : ({a,b} : Finset ℕ) ∈ complementaryEdgeSet N x S) :
    a ∈ S ∧ b ∈ S := by
  have ht := (edge_data h).1
  exact ⟨ht (by simp),ht (by simp)⟩

private theorem pair_at {N x a : ℕ} {S t : Finset ℕ}
    (ht : t ∈ complementaryEdgeSet N x S) (ha : a ∈ t) :
    ∃ b ∈ S, a ≠ b ∧ t = {a,b} := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (edge_data ht).2.1
  rcases (show a = i ∨ a = j by simpa using ha) with rfl|rfl
  · exact ⟨j,(pair_mem ht).2,hij,rfl⟩
  · exact ⟨i,(pair_mem ht).1,hij.symm,Finset.pair_comm _ _⟩

private theorem common_label_edges {N x a : ℕ} {S : Finset ℕ} (ha : a ∈ S)
    (hall : ∀ t ∈ complementaryEdgeSet N x S, a ∈ t) :
    (complementaryEdgeSet N x S).card+1 ≤ S.card := by
  have hmap : complementaryEdgeSet N x S ⊆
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
    (ht : ∀ t ∈ complementaryEdgeSet N x S, ∀ u ∈ complementaryEdgeSet N x S, ¬ Disjoint t u)
    (hab : ({a,b} : Finset ℕ) ∈ complementaryEdgeSet N x S)
    (hac : ({a,c} : Finset ℕ) ∈ complementaryEdgeSet N x S)
    (hbc : ({b,c} : Finset ℕ) ∈ complementaryEdgeSet N x S)
    (hne : a ≠ b) (hnc : a ≠ c) (hnd : b ≠ c) :
    (complementaryEdgeSet N x S).card ≤ 3 := by
  let T : Finset ℕ := {a,b,c}
  have he : T.card = 3 := by simp [T,hne,hnc,hnd]
  have hsub : complementaryEdgeSet N x S ⊆ T.powersetCard 2 := by
    intro t hm
    have h1 := pair_touch (ht t hm _ hab)
    have h2 := pair_touch (ht t hm _ hac)
    have h3 := pair_touch (ht t hm _ hbc)
    have h := (edge_data hm).2.1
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

private theorem edge_count {x N : ℕ} {S : Finset ℕ} (hs : S.Nonempty)
    (ht : ∀ t ∈ complementaryEdgeSet N x S, ∀ u ∈ complementaryEdgeSet N x S, ¬ Disjoint t u)
    (hne : S.card = 3 → complementaryEdgeSet N x S ≠ S.powersetCard 2) :
    (complementaryEdgeSet N x S).card+1 ≤ S.card := by
  let E := complementaryEdgeSet N x S
  rcases E.eq_empty_or_nonempty with he|⟨t,hm⟩
  · change E.card+1 ≤ S.card
    rw [he,Finset.card_empty,zero_add]
    exact Finset.card_pos.mpr hs
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (edge_data hm).2.1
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
      Finset.mem_powersetCard.mpr ⟨(edge_data h).1,(edge_data h).2.1⟩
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

/-- The complementary quotient can be large. A prime blocking the
edge at that quotient can always be detected in the original bank. -/
theorem complementary_proper_bound {x N v m : ℕ} {t : Finset ℕ}
    (hu : x < (N+1)*(N+1))
    (ht : t ∈ complementaryEdgeSet N x (sharpFrontierSources N x))
    (hv : x = (∏ a ∈ t, a)*v)
    (hm : m ∣ v) (hm1 : 1 < m) (hmv : m < v) : m < ∏ a ∈ t, a := by
  let d := ∏ a ∈ t, a
  have hd : 0 < d := Finset.prod_pos fun p hp =>
    (physical_mark ((edge_data ht).1 hp)).1.pos
  have hvx : v ≤ x := (Nat.le_mul_of_pos_left v hd).trans_eq hv.symm
  have hv1 := hm1.trans hmv
  have hvp : ¬ v.Prime := fun h =>
    (h.eq_one_or_self_of_dvd m hm).elim hm1.ne' hmv.ne
  have hp := Nat.minFac_prime hv1.ne'
  have hsq := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hv1) hvp
  rw [sq] at hsq
  have hn : v.minFac ≤ N := by
    by_contra! h
    exact hu.not_ge ((Nat.mul_le_mul h h).trans (hsq.trans hvx))
  have hh : v.minFac ∈ sharpFrontierSources N x :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hn⟩,hp,
      (Nat.minFac_dvd v).trans (hv ▸ dvd_mul_left _ _),hsq.trans hvx⟩
  have hcost : v < v.minFac*d := by
    have htest : ∀ p ∈ sharpFrontierSources N x, p ∣ x/d → x/d < p*d :=
      (Finset.mem_filter.mp ht).2
    have he : x/d = v := by rw [hv,Nat.mul_div_cancel_left _ hd]
    rw [he] at htest
    exact htest _ hh (Nat.minFac_dvd _)
  obtain ⟨w,hw⟩ := hm
  have hw1 : 1 < w := by
    by_contra! h
    exact hmv.not_ge (hw.trans_le ((Nat.mul_le_mul_left m h).trans_eq (mul_one m)))
  have hw' := Nat.minFac_le_of_dvd hw1 (show w ∣ v by rw [hw]; exact dvd_mul_left _ _)
  by_contra! hg
  have hprod := Nat.mul_le_mul hw' hg
  rw [mul_comm w,← hw] at hprod
  exact hcost.not_ge hprod

/-- Two separated short faces would have to be strictly smaller
than each other under the physical complementary tests. -/
theorem complementary_edges_touch {x N : ℕ} (hl : N*N < x)
    (hu : x < (N+1)*(N+1))
    {s t : Finset ℕ} (hs : s ∈ complementaryEdgeSet N x (sharpFrontierSources N x))
    (ht : t ∈ complementaryEdgeSet N x (sharpFrontierSources N x)) :
    ¬ Disjoint s t := by
  have smaller {a b : Finset ℕ}
      (ha : a ∈ complementaryEdgeSet N x (sharpFrontierSources N x))
      (hb : b ∈ complementaryEdgeSet N x (sharpFrontierSources N x)) (hd : Disjoint a b) :
      (∏ p ∈ b, p) < ∏ p ∈ a, p := by
    have hdiv := mark_product_dvd hl (Finset.union_subset (edge_data ha).1 (edge_data hb).1)
    rw [Finset.prod_union hd] at hdiv
    obtain ⟨v,hv⟩ := hdiv
    rw [mul_assoc] at hv
    have hw : N < (∏ p ∈ b, p)*v := lt_of_not_ge fun h =>
      hl.not_ge (hv.trans_le (Nat.mul_le_mul (edge_data ha).2.2 h))
    have h1 : 1 < ∏ p ∈ b, p := by
      have he : (2:ℕ)^b.card ≤ ∏ p ∈ b, p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun p hp => (physical_mark ((edge_data hb).1 hp)).1.two_le
      rw [(edge_data hb).2.1] at he
      exact lt_of_lt_of_le (by norm_num) he
    exact complementary_proper_bound hu ha hv (dvd_mul_right _ _) h1
      ((edge_data hb).2.2.trans_lt hw)
  intro hd
  exact (smaller hs ht hd).not_ge (smaller ht hs hd.symm).le


/-- A triangle needs a fourth source. If there are only three,
take the pair opposite the greatest. The residual behind all three
is larger than that greatest prime. The complementary test would make
both the residual and a proper multiple of its least factor too small. -/
theorem complementary_triangle_extra {x N : ℕ} (hl : N*N < x)
    (hu : x < (N+1)*(N+1)) (h3 : (sharpFrontierSources N x).card = 3) :
    complementaryEdgeSet N x (sharpFrontierSources N x) ≠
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
      ({i,j} : Finset ℕ) ∈ complementaryEdgeSet N x S := by
    intro i hi j hj hij
    change complementaryEdgeSet N x S = S.powersetCard 2 at he
    rw [he]
    simp [Finset.mem_powersetCard,Finset.insert_subset_iff,hi,hj,hij]
  have hac := (edge_data (hpair a ha.2 c hc ha.1)).2.2
  have hbc := (edge_data (hpair b hb.2 c hc hb.1)).2.2
  rw [Finset.prod_pair ha.1] at hac
  rw [Finset.prod_pair hb.1] at hbc
  obtain ⟨u,hx⟩ := mark_product_dvd hl (show S ⊆ sharpFrontierSources N x from Finset.Subset.refl _)
  rw [← Finset.mul_prod_erase _ (fun p : ℕ => p) hc,her,Finset.prod_pair hab] at hx
  have hcu : c < u := by
    by_contra! h
    apply hl.not_ge
    calc
      x = c*(a*b)*u := hx
      _ ≤ c*(a*b)*c := Nat.mul_le_mul_left _ h
      _ = a*c*(b*c) := by ring
      _ ≤ N*N := Nat.mul_le_mul hac hbc
  have h1 := hc1.trans hcu
  have hv : x = (∏ i ∈ ({a,b} : Finset ℕ), i)*(c*u) := by
    rw [hx,Finset.prod_pair hab]
    ac_rfl
  have htest {m : ℕ} (hm : m ∣ c*u) (hm1 : 1 < m) (hm2 : m < c*u) : m < a*b := by
    simpa only [Finset.prod_pair hab] using
      complementary_proper_bound hu (hpair a ha.2 b hb.2 hab) hv hm hm1 hm2
  have hsmall := htest (dvd_mul_left u c) h1 (by
    simpa using Nat.mul_lt_mul_of_pos_right hc1 (Nat.zero_lt_of_lt h1))
  have hn : u ≤ N := by
    have hm := (edge_data (hpair a ha.2 b hb.2 hab)).2.2
    rw [Finset.prod_pair hab] at hm
    exact hsmall.le.trans hm
  have hp := Nat.minFac_prime h1.ne'
  have hle := (Nat.minFac_le (Nat.zero_lt_of_lt h1)).trans hn
  have hmem : u.minFac ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hle⟩,hp,(Nat.minFac_dvd _).trans (hx ▸ dvd_mul_left _ _),
      (Nat.mul_le_mul hle hle).trans hl.le⟩
  have hu' := (hmax _ hmem).trans_lt hcu
  have hbad := htest (Nat.mul_dvd_mul_left c (Nat.minFac_dvd u))
    (hc1.trans_le (Nat.le_mul_of_pos_right c hp.pos))
    (Nat.mul_lt_mul_of_pos_left hu' (Nat.zero_lt_of_lt hc1))
  have hset : S = insert c ({a,b} : Finset ℕ) := by rw [← her,Finset.insert_erase hc]
  have hcase : u.minFac = c ∨ u.minFac = a ∨ u.minFac = b := by simpa [hset] using hmem
  apply hbad.not_ge
  rcases hcase with h|h|h
  · rw [h]; exact Nat.mul_le_mul (hmax _ ha.2) (hmax _ hb.2)
  · rw [h,mul_comm a]; exact Nat.mul_le_mul_right _ (hmax _ hb.2)
  · rw [h]; exact Nat.mul_le_mul_right _ (hmax _ ha.2)

/-- The complete short-pair credit has no rank or least-prime cut.
There is room for the unpaid first strike on every composite. -/
theorem complementary_pair_budget {x N : ℕ} (hl : N*N < x)
    (hu : x < (N+1)*(N+1)) (hs : (sharpFrontierSources N x).Nonempty) :
    (complementaryEdgeSet N x (sharpFrontierSources N x)).card+1 ≤
      (sharpFrontierSources N x).card :=
  edge_count hs (fun _ ht _ hs' => complementary_edges_touch hl hu ht hs')
    (complementary_triangle_extra hl hu)


/-- Keep the head and both physical quotient tests together. A repeated
prime on the residual is still a blocking source. -/
def edgeDebits (S : Finset ℕ) (U x d : ℕ) : Finset ℕ :=
  S.filter (fun p => d*d*p ≤ U ∧ p ∣ x/d)

def linearEdgeCredit (N U R x : ℕ) (S : Finset ℕ) : ℤ :=
  ∑ t ∈ shortQuintetPairs S N,
    let d := ∏ a ∈ t, a
    if U < d*d*(R+1) then 1 - ((edgeDebits S U x d).card : ℤ) else 0

def linearEdgeScore (N z R x : ℕ) (S : Finset ℕ) : ℤ :=
  if ∀ p ∈ S, z < p then 1 - (S.card : ℤ) + linearEdgeCredit N (N*(N+2)) R x S else 0

theorem complementary_linear_price {N U R x : ℕ} (hu : x ≤ U) (S : Finset ℕ) :
    linearEdgeCredit N U R x S ≤ ((complementaryEdgeSet N x S).card : ℤ) := by
  rw [linearEdgeCredit,complementaryEdgeSet,← Finset.sum_boole]
  refine Finset.sum_le_sum fun t ht => ?_
  let d := ∏ a ∈ t, a
  change (if U < d*d*(R+1) then 1 - ((edgeDebits S U x d).card : ℤ) else 0) ≤
    if ∀ p ∈ S, p ∣ x/d → x/d < p*d then 1 else 0
  by_cases hgood : ∀ p ∈ S, p ∣ x/d → x/d < p*d
  · rw [ite_eq_left hgood]
    split <;> simp
  rw [ite_eq_right hgood]
  push Not at hgood
  obtain ⟨p,hp,hd,hge⟩ := hgood
  have hv : d*d*p ≤ U := by
    calc
      _ = d*(p*d) := by ring
      _ ≤ d*(x/d) := Nat.mul_le_mul_left d hge
      _ ≤ _ := (Nat.mul_div_le x d).trans hu
  have he : (edgeDebits S U x d).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,hv,hd⟩⟩
  have hcard : (1:ℤ) ≤ ((edgeDebits S U x d).card : ℤ) := by
    exact_mod_cast (show 1 ≤ (edgeDebits S U x d).card from Finset.card_pos.mpr he)
  split <;> linarith

/-- The extra source on a retained pair has a uniform horizon.
The lifted modulus is below the square root of U times R. -/
theorem linear_edge_lift {U R x d p : ℕ} {S : Finset ℕ}
    (hg : U < d*d*(R+1)) (hd : d ∣ x) (hp : p ∈ edgeDebits S U x d) :
    p ≤ R ∧ (d*p)*(d*p) ≤ U*R ∧ d*p ∣ x ∧ x%(d*p) = 0 := by
  obtain ⟨_,hsize,hdiv⟩ := Finset.mem_filter.mp hp
  have hle : p ≤ R := by
    by_contra! h
    exact hg.not_ge ((Nat.mul_le_mul_left (d*d) h).trans hsize)
  have hsq : (d*p)*(d*p) ≤ U*R := by
    rw [show (d*p)*(d*p) = (d*d*p)*p by ring]
    exact Nat.mul_le_mul hsize hle
  have hv : d*p ∣ x := by
    simpa only [Nat.mul_div_cancel' hd] using Nat.mul_dvd_mul_left d hdiv
  exact ⟨hle,hsq,hv,Nat.mod_eq_zero_of_dvd hv⟩

private theorem edge_support_empty {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hs : sharpFrontierSources N x = ∅) : x.Prime := by
  by_contra hnp
  have hnx : 1 < x := by nlinarith
  have hm := Nat.minFac_prime hnx.ne'
  have hsq := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hnx) hnp
  rw [sq] at hsq
  have ht : x.minFac ≤ N := by
    by_contra! h
    exact hu.not_ge ((Nat.mul_le_mul h h).trans hsq)
  have hmem : x.minFac ∈ sharpFrontierSources N x :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.two_le,ht⟩,hm,Nat.minFac_dvd _,hsq⟩
  exact Finset.notMem_empty _ (hs ▸ hmem)

/-- A lower price at arbitrary head depth and arbitrary lift cutoff.
The two exponents in a chosen policy are not hypotheses here. -/
theorem linear_edge_prime_floor {N x : ℕ} (z R : ℕ)
    (hn : 1 ≤ N) (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    linearEdgeScore N z R x (sharpFrontierSources N x) ≤ if x.Prime then 1 else 0 := by
  unfold linearEdgeScore
  split
  next =>
    have hb := complementary_linear_price (N:=N) (R:=R) (show x ≤ N*(N+2) by nlinarith)
      (sharpFrontierSources N x)
    rcases (sharpFrontierSources N x).eq_empty_or_nonempty with he|hs
    · have hp := edge_support_empty hn hl hu he
      have hnil : (∅ : Finset ℕ).powersetCard 2 = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [Finset.card_powersetCard, Finset.card_empty]
        rfl
      simp [he,hp,linearEdgeCredit,shortQuintetPairs,hnil]
    · have hk : ((complementaryEdgeSet N x (sharpFrontierSources N x)).card : ℤ) + 1 ≤
          ((sharpFrontierSources N x).card : ℤ) := by
        exact_mod_cast complementary_pair_budget hl hu hs
      split <;> linarith
  next => split <;> norm_num

theorem linear_edge_native_wave {N n t : ℕ} (z R : ℕ)
    (hn : 1 ≤ N) (ht : 1 ≤ t)
    (hL : N*N < t*(generatedStage n).primorial)
    (hU : (t+1)*(generatedStage n).primorial ≤ (N+1)*(N+1)) :
    ∑ r ∈ (generatedStage n).rawUnitCoset, linearEdgeScore N z R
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
      exact linear_edge_prime_floor z R hn hl hu
    _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]



open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

theorem positive_edge_wave_handoff {N n t z R : ℕ} (hn : 1 ≤ N) (ht : 1 ≤ t)
    (hL : N*N < t*(generatedStage n).primorial)
    (hU : (t+1)*(generatedStage n).primorial ≤ (N+1)*(N+1))
    (hpos : 0 < ∑ r ∈ (generatedStage n).rawUnitCoset, linearEdgeScore N z R
        (nativeFullFlickerRead n t r).physical (cubicWaveMarks n t r)) :
    (¬ waveIsDead (generatedStage n).primorial 0 t) ∧
      ∃ p : ℕ, Nat.Prime p ∧ N*N < p ∧ p < (N+1)*(N+1) := by
  have hh := hpos.trans_le (linear_edge_native_wave z R hn ht hL hU)
  have hne : (nativePAWaveLanes n t).Nonempty := Finset.card_pos.mp (by exact_mod_cast hh)
  have hw := native_pa_quota_makes_wave_live n t ht hne
  exact ⟨hw,live_frame_to_legendre (by simpa using hL) (by simpa using hU) hw⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
