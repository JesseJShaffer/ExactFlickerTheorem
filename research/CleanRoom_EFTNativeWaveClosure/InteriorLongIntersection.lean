module

public import InteriorEvenFaces

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- B contains the already selected labels. S is the remaining alphabet. -/
def longFaces (N B j : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (S.powersetCard j).filter fun t => N < B * ∏ p ∈ t, p

def longOverlap (N B j : ℕ) (S : Finset ℕ) : Prop :=
  ∀ t ∈ longFaces N B j S, ∀ u ∈ longFaces N B j S, ¬Disjoint t u

theorem shell_long_overlap {N : ℕ} {S : Finset ℕ} (j : ℕ)
    (hp : ∀ p ∈ S, 0 < p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    longOverlap N 1 j S := by
  intro t ht u hv he
  obtain ⟨ht,ha⟩ := Finset.mem_filter.mp ht
  obtain ⟨hv,hb⟩ := Finset.mem_filter.mp hv
  rw [one_mul] at ha hb
  have h : t ∪ u ⊆ S :=
    Finset.union_subset (Finset.mem_powersetCard.mp ht).1 (Finset.mem_powersetCard.mp hv).1
  have hle : (∏ p ∈ t ∪ u, p) ≤ ∏ p ∈ S, p :=
    Finset.prod_le_prod_of_subset_of_one_le h fun p h _ => hp p h
  rw [Finset.prod_union he] at hle
  exact hu.not_ge ((Nat.mul_le_mul ha hb).trans hle)

/-- If the least remaining label has been used twice in two disjoint
children, replace one copy by any unused greater label. -/
theorem long_overlap_strip {S : Finset ℕ} {p B j N : ℕ} (hp : p ∈ S)
    (hmin : ∀ t ∈ S, p ≤ t) (hc : 2*(j+1) < S.card)
    (hi : longOverlap N B (j+1) S) :
    longOverlap N (B*p) j (S.erase p) := by
  intro t ht u hv hd
  obtain ⟨ht,ha⟩ := Finset.mem_filter.mp ht
  obtain ⟨hv,hb⟩ := Finset.mem_filter.mp hv
  obtain ⟨ht,htj⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨hv,hvj⟩ := Finset.mem_powersetCard.mp hv
  obtain ⟨b,hy⟩ : (S.erase p \ (t ∪ u)).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro h
    have hg := Finset.card_le_card h
    rw [Finset.card_erase_of_mem hp,Finset.card_union_of_disjoint hd,htj,hvj] at hg
    have := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p,hp⟩ : 1 ≤ S.card)
    linarith
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hbp,hbS⟩ := Finset.mem_erase.mp hs
  have hbt : b ∉ t := fun h => hn (Finset.mem_union_left _ h)
  have hbu : b ∉ u := fun h => hn (Finset.mem_union_right _ h)
  have hpt : p ∉ t := fun h => Finset.notMem_erase _ _ (ht h)
  have hpu : p ∉ u := fun h => Finset.notMem_erase _ _ (hv h)
  apply hi (insert p t) _ (insert b u) _
  · rw [Finset.disjoint_insert_left,Finset.disjoint_insert_right]
    exact ⟨by simp [hbp.symm,hpu],hbt,hd⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hp (ht.trans (Finset.erase_subset _ _)),by rw [Finset.card_insert_of_notMem hpt,htj]⟩,?_⟩
    rwa [Finset.prod_insert hpt,← mul_assoc]
  · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hbS (hv.trans (Finset.erase_subset _ _)),by rw [Finset.card_insert_of_notMem hbu,hvj]⟩,?_⟩
    rw [Finset.prod_insert hbu,← mul_assoc]
    exact hb.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B (hmin b hbS)))

theorem long_faces_split {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (N B j : ℕ) :
    (longFaces N B (j+1) S).card ≤
      (longFaces N B (j+1) (S.erase p)).card + (longFaces N (B*p) j (S.erase p)).card := by
  let a := longFaces N B (j+1) (S.erase p)
  let b := longFaces N (B*p) j (S.erase p)
  have hs : longFaces N B (j+1) S ⊆ a ∪ b.image (insert p) := by
    intro t ht
    obtain ⟨ht,hx⟩ := Finset.mem_filter.mp ht
    rw [← Finset.insert_erase hp,Finset.powersetCard_succ_insert (Finset.notMem_erase _ _)] at ht
    rcases Finset.mem_union.mp ht with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hx⟩)
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    have hn : p ∉ u := fun h => Finset.notMem_erase _ _ ((Finset.mem_powersetCard.mp hu).1 h)
    rw [Finset.prod_insert hn,← mul_assoc] at hx
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hx⟩,rfl⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

private theorem long_equal_half {S : Finset ℕ} {N B j : ℕ}
    (hc : S.card = 2*(j+1)) (hi : longOverlap N B (j+1) S) :
    (longFaces N B (j+1) S).card ≤ (S.card-1).choose j := by
  let g := fun t : Finset ℕ => N < B * ∏ p ∈ t, p
  have h : (longFaces N B (j+1) S).card ≤
      ((S.powersetCard (j+1)).filter (fun t => ¬ g t)).card := by
    refine Finset.card_le_card_of_injOn (fun t => S \ t) ?_ ?_
    · intro t ht
      have he := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1
      have hb : S \ t ∈ S.powersetCard (j+1) := by
        apply Finset.mem_powersetCard.mpr
        rw [Finset.card_sdiff_of_subset he.1,hc,he.2,two_mul,Nat.add_sub_cancel]
        exact ⟨Finset.sdiff_subset,rfl⟩
      exact Finset.mem_filter.mpr ⟨hb,fun h => hi _ ht _ (Finset.mem_filter.mpr ⟨hb,h⟩)
        (Finset.disjoint_left.mpr fun _ ht hu => (Finset.mem_sdiff.mp hu).2 ht)⟩
    · intro t ht u hu he
      simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp ht).1).1, Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp hu).1).1] using congrArg (fun w => S \ w) he
  have hs := Finset.card_filter_add_card_filter_not (s := S.powersetCard (j+1)) g
  rw [Finset.card_powersetCard] at hs
  change (longFaces N B (j+1) S).card + _ = _ at hs
  have hchoose : (S.card).choose (j+1) = 2*(S.card-1).choose j := by
    rw [show S.card = (2*j+1)+1 by linarith,Nat.add_sub_cancel,Nat.choose_succ_succ',
      Nat.choose_symm_half,← two_mul]
  rw [hchoose] at hs
  linarith only [hs,h]

/-- Count long products by removing the smallest source. Only the branch
which takes that source needs a new multiplier. -/
theorem long_overlap_limit {N B j : ℕ} {S : Finset ℕ}
    (hc : 2*(j+1) ≤ S.card) (hi : longOverlap N B (j+1) S) :
    (longFaces N B (j+1) S).card ≤ (S.card-1).choose j := by
  induction S using Finset.strongInductionOn generalizing B j with
  | _ S ih =>
    rcases hc.eq_or_lt with he | he
    · exact long_equal_half he.symm hi
    have hs : S.Nonempty := Finset.card_pos.mp (by linarith)
    let p := S.min' hs
    have hp : p ∈ S := Finset.min'_mem S hs
    have hl : (S.erase p).card+1 = S.card := by
      rw [Finset.card_erase_of_mem hp,Nat.sub_add_cancel (Finset.card_pos.mpr hs)]
    have hsub : S.erase p ⊂ S := Finset.erase_ssubset hp
    have hskip : longOverlap N B (j+1) (S.erase p) := by
      have h : longFaces N B (j+1) (S.erase p) ⊆ longFaces N B (j+1) S := by
        intro t ht
        obtain ⟨ht,hg⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht,hy⟩ := Finset.mem_powersetCard.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨ht.trans (Finset.erase_subset _ _),hy⟩,hg⟩
      exact fun _ ht _ hu => hi _ (h ht) _ (h hu)
    have htake := long_overlap_strip hp (fun t ht => Finset.min'_le S t ht) he hi
    have hz := ih _ hsub (by linarith : 2*(j+1) ≤ (S.erase p).card) hskip
    apply (long_faces_split hp N B j).trans
    cases j with
    | zero =>
      have hem : longFaces N (B*p) 0 (S.erase p) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun t ht => ?_
        have h0 := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
        subst t
        exact htake _ ht _ ht (by simp)
      rw [hem,Finset.card_empty,Nat.add_zero]
      simpa using hz
    | succ k =>
      have hw := ih _ hsub (by linarith : 2*(k+1) ≤ (S.erase p).card) htake
      have hh : S.card-1 = ((S.erase p).card-1)+1 := by
        rw [← hl,Nat.add_sub_cancel, Nat.sub_add_cancel (by linarith : 1 ≤ (S.erase p).card)]
      rw [hh,Nat.choose_succ_succ',Nat.add_comm]
      exact Nat.add_le_add hw hz

/-- A short (j+1)-face corresponds to a long j-face on a shell of rank 2j+1. -/
theorem shell_long_limit {N j : ℕ} {S : Finset ℕ} (hc : S.card = 2*j+1)
    (hp : ∀ p ∈ S, 0 < p) (hl : N*N < ∏ p ∈ S, p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) (hj : 1 ≤ j) :
    (j:ℚ)*((2*j).choose j : ℚ) ≥ ((j:ℚ)+1)*shortLayer N (j+1) S := by
  have he := short_layer_mirror (N := N) (S := S) (i := j) (j := j+1) (by linarith) hl hu
  have hb := Finset.card_filter_add_card_filter_not (s := S.powersetCard j)
    (fun t => (∏ p ∈ t, p) ≤ N)
  rw [Finset.card_powersetCard] at hb
  simp only [not_le] at hb
  have h : (interiorMiddle N j S).card + (longFaces N 1 j S).card = S.card.choose j := by
    simpa only [interiorMiddle,longFaces,one_mul] using hb
  have h' : shortLayer N j S + ((longFaces N 1 j S).card:ℚ) = (S.card.choose j : ℚ) := by
    unfold shortLayer
    exact_mod_cast h
  have ht : shortLayer N (j+1) S = ((longFaces N 1 j S).card:ℚ) := by linarith only [he,h']
  rw [ht]
  cases j with
  | zero => nomatch hj
  | succ k =>
    have hb' := long_overlap_limit (by linarith : 2*(k+1) ≤ S.card) (shell_long_overlap (k+1) hp hu)
    rw [hc,Nat.add_sub_cancel] at hb'
    have hc' := Nat.choose_succ_right_eq (2*(k+1)) k
    rw [show 2*(k+1)-k = (k+1)+1 by exact Nat.sub_eq_of_eq_add (by ring)] at hc'
    have z : ((k+1)+1) * (longFaces N 1 (k+1) S).card ≤ (k+1)*(2*(k+1)).choose (k+1) := by
      rw [Nat.mul_comm (k+1), hc',Nat.mul_comm _ (k+1+1)]
      exact Nat.mul_le_mul_left _ hb'
    exact_mod_cast z

theorem shared_lower_strike {N j : ℕ} {S : Finset ℕ} (hc : S.card = 2*j+1)
    (hp : ∀ p ∈ S, 0 < p) (hl : N*N < ∏ p ∈ S, p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) (hj : Odd j) :
    (j:ℚ) * fullShadowLow S N ≤ (j-1:ℚ) * shortLayer N (j+1) S := by
  have hpj : 1 ≤ j := by obtain ⟨m,hm⟩ := hj; linarith
  have hi := shell_long_limit hc hp hl hu hpj
  have ht := (interior_lower_neighbor hc hp hl hu hj).1
  linarith only [hi,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℚ) j)]

private theorem shared_upper_estimates {N j : ℕ} {S : Finset ℕ} (hc : S.card = 2*j+1)
    (hp : ∀ p ∈ S, 0 < p) (hl : N*N < ∏ p ∈ S, p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) (hj : Even j) :
    let a := shortLayer N j S
    let b := shortLayer N (j+1) S
    let z : ℚ := (2*j).choose j
    0 ≤ b ∧ b ≤ a ∧ (2*(j:ℚ)+1)*z=(j+1)*(a+b) ∧
    ((j:ℚ)+2)*fullShadowLow S N ≤ (j+2)*z-4*b := by
  have he := interior_upper_split hc hl hu
  have hs : (-1:ℚ)^j = 1 := by
    obtain ⟨m,hm⟩ := hj
    rw [hm,← two_mul,pow_mul]
    norm_num
  rw [hs,one_mul] at he
  have ht := (interior_upper_control N hc hp).1
  have hd := interior_layer_pivots (i := j+1) N hp
  rw [hc,show j+1+1 = j+2 by ring] at hd
  push_cast at hd
  have hm := short_layer_mirror (N := N) (S := S) (i := j) (j := j+1) (by linarith) hl hu
  have hmid := interior_odd_middle hc hp hu
  rw [Finset.card_powersetCard] at hmid
  change (S.card.choose j : ℚ) ≤ 2*shortLayer N j S at hmid
  refine ⟨Nat.cast_nonneg _,by linarith only [hm,hmid],?_,?_⟩
  · rw [hm,hc]
    have hw := Nat.choose_mul_succ_eq (2*j) j
    have hu' : 2*j+1-j = j+1 := Nat.sub_eq_of_eq_add (by ring)
    rw [hu',Nat.mul_comm _ (2*j+1), Nat.mul_comm _ (j+1)] at hw
    exact_mod_cast hw
  · rw [he]
    linarith only [hd,mul_le_mul_of_nonneg_left ht (by positivity : (0:ℚ) ≤ j+2)]

private theorem shared_upper_cost {j a b z w : ℚ} (hj : 4 ≤ j) (hb : 0 ≤ b)
    (ha : b ≤ a) (he : (2*j+1)*z=(j+1)*(a+b))
    (ht : (j+2)*w ≤ (j+2)*z-4*b) :
    (j-1)*w ≤ (j-2)*a := by
  have h1 : 0 ≤ (j+2)*(j*j-3*j-1)*(a-b) :=
    mul_nonneg (mul_nonneg (by linarith) (by nlinarith only [hj])) (sub_nonneg.mpr ha)
  have h2 : 0 ≤ (5*j*j-10*j-4)*b := mul_nonneg (by nlinarith only [hj]) hb
  have h3 := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (j-1)*(2*j+1) from mul_nonneg (by linarith) (by linarith))
  have h4 := congrArg (fun t => (j-1)*(j+2)*t) he
  apply le_of_mul_le_mul_left _ (show 0 < (2*j+1)*(j+2) from mul_pos (by linarith) (by linarith))
  linarith only [h1,h2,h3,h4]

theorem shared_even_strike {N h : ℕ} {S : Finset ℕ} (he : Even h) (hh : 4 ≤ h)
    (hc : S.card+1 = 2*h ∨ S.card = 2*h+1)
    (hp : ∀ p ∈ S, 0 < p) (hl : N*N < ∏ p ∈ S, p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    ((h:ℚ)-1)*fullShadowLow S N ≤ (h-2)*shortLayer N h S := by
  rcases hc with hc | hc
  · cases h with
    | zero => nomatch hh
    | succ j =>
      have hj : Odd j := by
        obtain ⟨m,hm⟩ := he
        cases m with
        | zero => simp at hm
        | succ l => exact ⟨l,by linarith⟩
      have ht := shared_lower_strike (j := j) (by linarith) hp hl hu hj
      push_cast
      linarith only [ht]
  · obtain ⟨hb,ha,hr,ht⟩ := shared_upper_estimates hc hp hl hu he
    exact shared_upper_cost (by exact_mod_cast hh) hb ha hr ht

theorem shared_pair_strike {N : ℕ} {S : Finset ℕ} (hc : S.card = 3 ∨ S.card = 5)
    (hp : ∀ p ∈ S, 0 < p) (hl : N*N < ∏ p ∈ S, p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    5*fullShadowLow S N ≤ 3*shortLayer N 2 S := by
  rcases hc with hc | hc
  · have ht := shared_lower_strike (j := 1) hc hp hl hu (by exact ⟨0,rfl⟩)
    have hb : 0 ≤ shortLayer N 2 S := Nat.cast_nonneg _
    norm_num at ht
    linarith
  · obtain ⟨hb,_,hr,ht⟩ := shared_upper_estimates (j := 2) hc hp hl hu (by exact ⟨1,rfl⟩)
    norm_num at hb hr ht
    linarith only [hb,hr,ht]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
