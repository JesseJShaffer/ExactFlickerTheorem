module

public import JointPairWave

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

private theorem pair_sum_insert (f : Finset ℕ → ℕ) {A : Finset ℕ} {p : ℕ}
    (hp : p ∉ A) :
    (∑ t ∈ (insert p A).powersetCard 2, f t) =
      (∑ t ∈ A.powersetCard 2, f t) + ∑ q ∈ A, f {p,q} := by
  have hno : ∀ t ∈ A.powersetCard 1, p ∉ t :=
    fun _ ht h => hp ((Finset.mem_powersetCard.mp ht).1 h)
  have hdis : Disjoint (A.powersetCard 2) ((A.powersetCard 1).image (insert p)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hi
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hi
    exact hp ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (insert p) (↑(A.powersetCard 1) : Set (Finset ℕ)) := by
    intro s hs t ht he
    simpa only [Finset.erase_insert (hno _ hs), Finset.erase_insert (hno _ ht)] using
      congrArg (fun u : Finset ℕ => u.erase p) he
  rw [Finset.powersetCard_succ_insert hp 1,Finset.sum_union hdis,
    Finset.sum_image hinj,Finset.powersetCard_one,Finset.sum_map]
  rfl

/-- Once a five-label row has cleared the cubic cut, every two labels
are short. No upper pulse is eligible. -/
theorem quintet_all_short {N x z : ℕ} {S : Finset ℕ}
    (hx : x = ∏ p ∈ S, p) (hU : x < (N+1)*(N+1))
    (hz : N < (z+1)^3) (hs : S.card = 5) (hc : ∀ p ∈ S, z < p)
    (hp : ∀ p ∈ S, p ≤ N) :
    shortQuintetPairs S N = S.powersetCard 2 ∧ upperPairEdges N S = ∅ := by
  have ha (t : Finset ℕ) (ht : t ∈ S.powersetCard 2) : (∏ p ∈ t, p) ≤ N := by
    obtain ⟨hsub,hr⟩ := Finset.mem_powersetCard.mp ht
    have he : (S \ t).card = 3 := by
      rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,hs,hr]
    have hw : (z+1)^(S \ t).card ≤ ∏ p ∈ S \ t, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun p h => Nat.succ_le_of_lt (hc p (Finset.mem_sdiff.mp h).1)
    rw [he] at hw
    by_contra! h
    apply hU.not_ge
    rw [hx,← Finset.prod_sdiff hsub]
    exact Nat.mul_le_mul (hz.trans_le hw) h
  refine ⟨Finset.filter_eq_self.mpr ha,Finset.eq_empty_of_forall_notMem ?_⟩
  intro t ht
  obtain ⟨hm,b,hb,hb'⟩ := Finset.mem_filter.mp ht
  exact hb'.not_ge (Nat.mul_le_mul (ha t hm) (hp _ ((Finset.mem_powersetCard.mp hm).1 hb)))

private def quotientVote (x : ℕ) (S t : Finset ℕ) : ℕ :=
  let d := ∏ a ∈ t, a
  if ∀ p ∈ S, p ∣ x/d → x/d < p*d then 1 else 0

private theorem quotient_vote_three {i j u v w x : ℕ} {S : Finset ℕ}
    (h : ∀ p ∈ S, p.Prime) (hi : i ∈ S) (hj : j ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (hij : i < j)
    (huv : u < v) (hvw : v < w) (hx : x = i*j*(u*(v*w))) :
    quotientVote x S {i,j} = if v*w < i*j then 1 else 0 := by
  have hd := Nat.mul_pos (h i hi).pos (h j hj).pos
  have hup := (h u hu).pos
  unfold quotientVote
  simp only [Finset.prod_pair hij.ne,hx,Nat.mul_div_cancel_left _ hd]
  have he : (∀ p ∈ S, p ∣ u*(v*w) → u*(v*w) < p*(i*j)) ↔ v*w < i*j := by
    refine ⟨fun ht => lt_of_mul_lt_mul_left (ht _ hu (dvd_mul_right _ _)) (Nat.zero_le _),?_⟩
    intro ht p hp hd'
    have hle : u ≤ p := by
      have pm := h p hp
      rcases pm.dvd_mul.mp hd' with hd'|hd'
      · exact ((Nat.prime_dvd_prime_iff_eq pm (h u hu)).mp hd').symm.le
      rcases pm.dvd_mul.mp hd' with hd'|hd'
      · exact huv.le.trans_eq ((Nat.prime_dvd_prime_iff_eq pm (h v hv)).mp hd').symm
      · exact (huv.trans hvw).le.trans_eq ((Nat.prime_dvd_prime_iff_eq pm (h w hw)).mp hd').symm
    exact (Nat.mul_lt_mul_of_pos_left ht hup).trans_le (Nat.mul_le_mul_right _ hle)
  simp only [he]


private theorem five_votes {x a b c d e : ℕ} {S : Finset ℕ}
    (hs : S = {a,b,c,d,e}) (hp : ∀ p ∈ S, p.Prime)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hx : x = a*b*c*d*e) :
    (∑ t ∈ S.powersetCard 2, quotientVote x S t) =
      3 + if c*d < a*e then 1 else 0 := by
  have hce := hcd.trans hde
  have hbe := hbc.trans hce
  have hbd := hbc.trans hcd
  have hae := hab.trans hbe
  have had := hab.trans hbd
  have hac := hab.trans hbc
  have ma : a ∈ S := by rw [hs]; simp
  have mb : b ∈ S := by rw [hs]; simp
  have mc : c ∈ S := by rw [hs]; simp
  have md : d ∈ S := by rw [hs]; simp
  have me : e ∈ S := by rw [hs]; simp
  have na : a ∉ ({b,c,d,e} : Finset ℕ) := by simp [hab.ne,hac.ne,had.ne,hae.ne]
  have nb : b ∉ ({c,d,e} : Finset ℕ) := by simp [hbc.ne,hbd.ne,hbe.ne]
  have nc : c ∉ ({d,e} : Finset ℕ) := by simp [hcd.ne,hce.ne]
  have nd : d ∉ ({e} : Finset ℕ) := by simp [hde.ne]
  have expand (f : Finset ℕ → ℕ) : (∑ t ∈ S.powersetCard 2, f t) =
      (f {d,e}) + (f {c,d} + f {c,e}) + (f {b,c} + f {b,d} + f {b,e}) + (f {a,b} + f {a,c} + f {a,d} + f {a,e}) := by
    rw [hs,pair_sum_insert f na,
      pair_sum_insert f nb,
      pair_sum_insert f nc,
      pair_sum_insert f nd]
    have hh : ({e} : Finset ℕ).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp only [hh,Finset.sum_empty,Finset.sum_insert nb,Finset.sum_insert nc,
      Finset.sum_insert nd,Finset.sum_singleton]
    ring
  rw [expand]
  rw [quotient_vote_three hp ma mb mc md me hab hcd hde (by rw [hx]; ac_rfl)]
  rw [quotient_vote_three hp ma mc mb md me hac hbd hde (by rw [hx]; ac_rfl)]
  rw [quotient_vote_three hp ma md mb mc me had hbc hce (by rw [hx]; ac_rfl)]
  rw [quotient_vote_three hp ma me mb mc md hae hbc hcd (by rw [hx]; ac_rfl)]
  rw [quotient_vote_three hp mb mc ma md me hbc had hde (by rw [hx]; ac_rfl)]
  rw [quotient_vote_three hp mb md ma mc me hbd hac hce (by rw [hx]; ac_rfl)]
  rw [quotient_vote_three hp mb me ma mc md hbe hac hcd (by rw [hx]; ac_rfl)]
  rw [quotient_vote_three hp mc md ma mb me hcd hab hbe (by rw [hx]; ac_rfl)]
  rw [quotient_vote_three hp mc me ma mb md hce hab hbd (by rw [hx]; ac_rfl)]
  rw [quotient_vote_three hp md me ma mb mc hde hab hbc (by rw [hx]; ac_rfl)]
  have bad : b*e ≠ c*d := by
    intro he
    have hv : e ∣ c*d := he ▸ dvd_mul_left e b
    rcases (hp e me).dvd_mul.mp hv with h|h
    · exact hce.ne ((Nat.prime_dvd_prime_iff_eq (hp e me) (hp c mc)).mp h).symm
    · exact hde.ne ((Nat.prime_dvd_prime_iff_eq (hp e me) (hp d md)).mp h).symm
  have h1 : a*b < d*e := Nat.mul_lt_mul_of_lt_of_lt had hbe
  have h2 : a*c < d*e := Nat.mul_lt_mul_of_lt_of_lt had hce
  have h3 : a*d < c*e := Nat.mul_lt_mul_of_lt_of_lt hac hde
  have h4 : b*c < d*e := Nat.mul_lt_mul_of_lt_of_lt hbd hce
  have h5 : b*d < c*e := Nat.mul_lt_mul_of_lt_of_lt hbc hde
  simp only [ite_eq_right h1.not_gt,ite_eq_right h2.not_gt,ite_eq_right h3.not_gt,
    ite_eq_right h4.not_gt,ite_eq_right h5.not_gt,ite_eq_left h4,ite_eq_left h5]
  rcases lt_or_gt_of_ne bad with h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt]; ring
  · rw [ite_eq_left h,ite_eq_right h.not_gt]; ring


/-- Five proper labels above the cubic cut automatically exhaust the
entire address. This removes a separate squarefree assumption. -/
theorem quintet_exhausts_address {N z x : ℕ}
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hz : N < (z+1)^3)
    (hc : ∀ p ∈ sharpFrontierSources N x, z < p)
    (hs : (sharpFrontierSources N x).card = 5) :
    x = ∏ p ∈ sharpFrontierSources N x, p := by
  let S := sharpFrontierSources N x
  have hx := Nat.zero_lt_of_lt hl
  have he : S = x.primeFactors.filter (fun p => p ≤ N) :=
    (full_fold_proper_support hx hl.le).symm
  have hd : (∏ p ∈ S, p) ∣ x := (Finset.prod_dvd_prod_of_subset S x.primeFactors id
    (by rw [he]; exact Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  obtain ⟨v,hv⟩ := hd
  have hpos : 0 < v := Nat.pos_of_mul_pos_left (hx.trans_eq hv)
  have ha : z < N := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by
      change S.card = 5 at hs
      rw [hs]; norm_num)
    exact (hc p hp).trans_le (Finset.mem_filter.mp (he ▸ hp :
      p ∈ x.primeFactors.filter (fun p => p ≤ N))).2
  by_cases h : v=1
  · simpa only [h,mul_one] using hv
  have hvz : z < v := by
    by_contra! hle
    have hp := Nat.minFac_prime h
    have hle' := (Nat.minFac_le hpos).trans hle
    have hmem : v.minFac ∈ S := by
      rw [he]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp,(Nat.minFac_dvd _).trans (hv ▸ dvd_mul_left _ _),hx.ne'⟩,hle'.trans ha.le⟩
    exact hle'.not_gt (hc _ hmem)
  have hh : (z+1)^5 ≤ ∏ p ∈ S, p := by
    change S.card = 5 at hs
    rw [← hs,← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => Nat.succ_le_of_lt (hc p hp)
  apply (hu.not_ge ?_).elim
  calc
    _ ≤ (z+1)^3*(z+1)^3 := Nat.mul_le_mul hz hz
    _ = (z+1)^5*(z+1) := by ring
    _ ≤ x := (Nat.mul_le_mul hh hvz).trans_eq hv.symm

/-- Read both ledgers at exactly the same physical five-label row. -/
theorem quintet_edge_loss {N z x a b c d e : ℕ}
    (hN : 1 ≤ N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hz : N < (z+1)^3) (ha : z < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e)
    (hs : sharpFrontierSources N x = {a,b,c,d,e}) :
    fullShadowLow (sharpFrontierSources N x) N = 6 ∧
    jointPairPrice N z x (sharpFrontierSources N x) = (if a*e < c*d then -1 else 0) ∧
    x = (a*e)*(b*(c*d)) := by
  let S := sharpFrontierSources N x
  change S = {a,b,c,d,e} at hs
  have hce := hcd.trans hde
  have hbe := hbc.trans hce
  have hbd := hbc.trans hcd
  have hae := hab.trans hbe
  have had := hab.trans hbd
  have hac := hab.trans hbc
  have hcard : S.card = 5 := by
    rw [hs]
    simp [hab.ne,hac.ne,had.ne,hae.ne,hbc.ne,hbd.ne,hbe.ne,hcd.ne,hce.ne,hde.ne]
  have hp : ∀ p ∈ S, p.Prime := fun _ hm => (Finset.mem_filter.mp hm).2.1
  have hn : ∀ p ∈ S, p ≤ N :=
    fun _ hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hc : ∀ p ∈ S, z < p := by
    intro p hm
    rw [hs] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with h|h|h|h|h <;> rw [h] <;> linarith
  have hx : x = ∏ p ∈ S, p := quintet_exhausts_address hl hu hz hc hcard
  obtain ⟨hshort,hupper⟩ := quintet_all_short hx hu hz hcard hc hn
  have hx' : x = a*b*c*d*e := by
    rw [hx,hs]
    simp [hab.ne,hac.ne,had.ne,hae.ne,hbc.ne,hbd.ne,hbe.ne,hcd.ne,hce.ne,hde.ne,mul_assoc]
  refine ⟨?_,?_,by rw [hx']; ac_rfl⟩
  · change fullShadowLow S N = 6
    rw [fifth_frontier_pair_expansion hN hz hc hn,hshort,Finset.card_powersetCard,hcard]
    norm_num [show Nat.choose 5 2 = 10 from rfl]
  · have hcount : (complementaryEdgeSet N x S).card =
        3 + if c*d < a*e then 1 else 0 := by
      rw [← five_votes hs hp hab hbc hcd hde hx',complementaryEdgeSet,hshort]
      simp [quotientVote,Finset.sum_boole]
    have hne : a*e ≠ c*d := by
      have pe := hp e (by rw [hs]; simp)
      intro he
      have hv : e ∣ c*d := he ▸ dvd_mul_left e a
      rcases pe.dvd_mul.mp hv with h|h
      · exact hce.ne ((Nat.prime_dvd_prime_iff_eq pe (hp c (by rw [hs]; simp))).mp h).symm
      · exact hde.ne ((Nat.prime_dvd_prime_iff_eq pe (hp d (by rw [hs]; simp))).mp h).symm
    change jointPairPrice N z x S = _
    rw [jointPairPrice,ite_eq_left hc,hcount,hupper,hcard]
    rcases lt_or_gt_of_ne hne with h|h <;> norm_num [h,h.not_gt]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
