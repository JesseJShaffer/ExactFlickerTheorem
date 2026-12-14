module

public import InteriorReciprocalEdges
public import Mathlib.Data.Nat.Choose.Central

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

def interiorMiddle (N j : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (S.powersetCard j).filter fun T => (∏ p ∈ T, p) ≤ N

/-- The complementary label of any oversized middle face is short. -/
theorem interior_half_middle {N j : ℕ} {S : Finset ℕ}
    (hc : S.card = 2*j) (h : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    (2*j).choose j ≤ 2 * (interiorMiddle N j S).card := by
  let large := (S.powersetCard j).filter fun T => ¬ (∏ p ∈ T, p) ≤ N
  have hi : large.card ≤ (interiorMiddle N j S).card := by
    apply Finset.card_le_card_of_injOn (fun t => S \ t)
    · intro t ht
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
      obtain ⟨hs,hj⟩ := Finset.mem_powersetCard.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,?_⟩,?_⟩
      · rw [Finset.card_sdiff_of_subset hs,hc,hj,two_mul,Nat.add_sub_cancel]
      · by_contra hf
        exact h.not_ge ((Nat.mul_le_mul (Nat.lt_of_not_ge hf)
          (Nat.lt_of_not_ge he)).trans_eq (Finset.prod_sdiff hs))
    · intro t ht u hu he
      have hs := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
      have hr := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).1
      simpa only [Finset.sdiff_sdiff_eq_self hs,Finset.sdiff_sdiff_eq_self hr] using
        congrArg (fun t => S \ t) he
  rw [← hc, ← Finset.card_powersetCard, two_mul]
  exact (Finset.card_filter_add_card_filter_not (s := S.powersetCard j)
    (p := fun T => (∏ p ∈ T, p) ≤ N)).symm.le.trans (Nat.add_le_add_left hi _)

/-- Keep 2j distinct sources. An extra source can cost only a factor two. -/
theorem interior_middle_mass {N x j : ℕ} (hx : 0 < x) (hu : x < (N+1)*(N+1))
    (hl : 2*j ≤ x.primeFactors.card) (hr : x.primeFactors.card ≤ 2*j+1) :
    2 ^ x.primeFactors.card ≤ 4*(2*j+1)*(interiorMiddle N j x.primeFactors).card := by
  obtain ⟨S,hs,hc⟩ := Finset.exists_subset_card_eq hl
  have hd : (∏ p ∈ S, p) ∣ x :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd x)
  have h := interior_half_middle hc ((Nat.le_of_dvd hx hd).trans_lt hu)
  have hi : interiorMiddle N j S ⊆ interiorMiddle N j x.primeFactors := by
    intro T ht
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨hT,hj⟩ := Finset.mem_powersetCard.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hT.trans hs,hj⟩,he⟩
  calc
    _ ≤ 2 ^ (2*j+1) := Nat.pow_le_pow_right (by norm_num) hr
    _ = 4 ^ j * 2 := by rw [pow_succ,pow_mul]; rfl
    _ ≤ (2*j+1) * (2*(interiorMiddle N j x.primeFactors).card) * 2 := by
      exact Nat.mul_le_mul_right _ ((Nat.four_pow_le_two_mul_add_one_mul_centralBinom j).trans
        (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hi)))))
    _ = _ := by ring

theorem interior_mark_rank {x p : ℕ} (N C : ℕ) (hx : 0 < x) (hp : 0 < p) (hd : p ∣ x) :
    |(interiorMark N C x p : ℚ)| ≤ (2:ℚ) ^ x.primeFactors.card := by
  obtain ⟨v,rfl⟩ := hd
  have hv := Nat.pos_of_dvd_of_pos (dvd_mul_left v p) hx
  rw [interior_mark_shadow N C v hp hv,shadowDivisorWeight]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ v.primeFactors.powerset, (1:ℚ) := by
      apply Finset.sum_le_sum
      intro T _
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,interiorBand]
      split <;> norm_num
    _ = (2:ℚ) ^ v.primeFactors.card := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_powerset]
      norm_cast
    _ ≤ _ := by
      exact pow_le_pow_right₀ (by norm_num)
        (Finset.card_le_card (Nat.primeFactors_mono (dvd_mul_left v p) hx.ne'))

theorem interior_row_middle {N x j : ℕ} (C : ℕ) (a : ℕ → ℤ)
    (hx : 0 < x) (hu : x < (N+1)*(N+1))
    (hl : 2*j ≤ x.primeFactors.card) (hr : x.primeFactors.card ≤ 2*j+1) :
    |(interiorRow N C a x : ℚ)| ≤
      (∑ p ∈ sharpFrontierSources N x, |(a p : ℚ)|) *
        (4*(2*(j:ℚ)+1)*(interiorMiddle N j x.primeFactors).card) := by
  have ht : (2:ℚ) ^ x.primeFactors.card ≤
      4*(2*(j:ℚ)+1)*(interiorMiddle N j x.primeFactors).card := by
    exact_mod_cast interior_middle_mass hx hu hl hr
  rw [interiorRow,Int.cast_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  obtain ⟨_,h,hd,_⟩ := Finset.mem_filter.mp hp
  rw [Int.cast_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left ((interior_mark_rank N C hx h.pos hd).trans ht) (abs_nonneg _)

/-- Each marked face gives a different ordered head and remainder.
Dropping the exclusion of the head from the remainder enlarges the sum. -/
theorem interior_face_step (S : Finset ℕ) (a : ℕ → ℚ) (ha : ∀ p, 0 ≤ a p) (j : ℕ) :
    ((j:ℚ)+1) * (∑ t ∈ S.powersetCard (j+1), ∏ p ∈ t, a p) ≤
      (∑ p ∈ S, a p) * ∑ t ∈ S.powersetCard j, ∏ p ∈ t, a p := by
  calc
    _ = ∑ t ∈ S.powersetCard (j+1), ∑ p ∈ S,
        if p ∈ t then ∏ r ∈ t, a r else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht
      have he : S.filter (fun p => p ∈ t) = t := by
        ext p
        exact Finset.mem_filter.trans ⟨fun h => h.2,fun h => ⟨hs h,h⟩⟩
      rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul,hc]
      push_cast
      rfl
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      let F := (S.powersetCard (j+1)).filter fun t => p ∈ t
      let f := fun t : Finset ℕ => t.erase p
      have h1 : F.image f ⊆ S.powersetCard j := by
        intro u hu
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨ht,hp⟩ := Finset.mem_filter.mp ht
        obtain ⟨hs,hj⟩ := Finset.mem_powersetCard.mp ht
        exact Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hs, by
          rw [show f t = t.erase p from rfl,Finset.card_erase_of_mem hp,hj,Nat.add_sub_cancel]⟩
      have hi : Set.InjOn f (F : Set (Finset ℕ)) := by
        intro t ht u hu he
        simpa only [f,Finset.insert_erase (Finset.mem_filter.mp ht).2,
          Finset.insert_erase (Finset.mem_filter.mp hu).2] using congrArg (insert p) he
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h1 fun t _ _ =>
        mul_nonneg (ha p) (Finset.prod_nonneg fun r _ => ha r))
      rw [Finset.sum_image hi]
      exact le_of_eq (Finset.sum_congr rfl fun t ht =>
        (Finset.mul_prod_erase t a (Finset.mem_filter.mp ht).2).symm)

theorem interior_face_factorial (S : Finset ℕ) (a : ℕ → ℚ) (ha : ∀ p, 0 ≤ a p) (j : ℕ) :
    (j.factorial : ℚ) * (∑ t ∈ S.powersetCard j, ∏ p ∈ t, a p) ≤
      (∑ p ∈ S, a p) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm _ (j.factorial:ℚ),
      mul_assoc,pow_succ']
    apply (mul_le_mul_of_nonneg_left (interior_face_step S a ha j)
      (Nat.cast_nonneg j.factorial)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun p _ => ha p)

theorem interior_short_hits {A B m : ℕ} (hab : A ≤ B) (hm : 0 < m)
    (h : m ≤ 2*(B-A)) :
    (((Finset.Ioc A B).filter (fun x => m ∣ x)).card : ℚ) ≤ 3*((B-A:ℕ):ℚ) * (m:ℚ)⁻¹ := by
  rw [interior_count_pulse A B hm,← div_eq_mul_inv]
  apply (le_div_iff₀ (show (0:ℚ) < m from by exact_mod_cast hm)).mpr
  have h1 := Nat.mod_add_div A m
  have h2 := Nat.mul_div_le B m
  have h3 := Nat.mod_lt A hm
  have he := Nat.sub_add_cancel (show A/m ≤ B/m from Nat.div_le_div_right hab)
  have ht : (B/m-A/m)*m ≤ 3*(B-A) := by
    nlinarith [Nat.sub_add_cancel hab, congrArg (m*·) he]
  exact_mod_cast ht

theorem interior_middle_source {S : Finset ℕ} {N j x : ℕ} (hx : 0 < x)
    (h : S ∈ interiorMiddle N j x.primeFactors) :
    S ∈ interiorMiddle N j ((Finset.Icc 2 N).filter Nat.Prime) ∧ (∏ p ∈ S, p) ∣ x := by
  obtain ⟨ht,hn⟩ := Finset.mem_filter.mp h
  obtain ⟨hs,hj⟩ := Finset.mem_powersetCard.mp ht
  have hd := (Finset.prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd x)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,hj⟩,hn⟩,hd⟩
  intro p hp
  have he := Nat.prime_of_mem_primeFactors (hs hp)
  have h1 : p ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem id hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he.two_le,
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hx) h1).trans hn⟩,he⟩

/-- Price each distinct short label using the actual interval, including
the partial waves at the ends. -/
theorem interior_middle_volume {A B N : ℕ} (j : ℕ) (hab : A ≤ B) (h : N ≤ 2*(B-A)) :
    (∑ x ∈ Finset.Ioc A B, ((interiorMiddle N j x.primeFactors).card : ℚ)) ≤
      3*((B-A:ℕ):ℚ) * ∑ t ∈ ((Finset.Icc 2 N).filter Nat.Prime).powersetCard j,
          ∏ p ∈ t, (p:ℚ)⁻¹ := by
  let P := (Finset.Icc 2 N).filter Nat.Prime
  let M := interiorMiddle N j P
  calc
    _ ≤ ∑ x ∈ Finset.Ioc A B, ∑ t ∈ M, if (∏ p ∈ t, p) ∣ x then (1:ℚ) else 0 := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hi : interiorMiddle N j x.primeFactors ⊆ M.filter (fun t => (∏ p ∈ t, p) ∣ x) :=
        fun t ht => Finset.mem_filter.mpr
          (interior_middle_source (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hx).1) ht)
      rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast Finset.card_le_card hi
    _ ≤ 3*((B-A:ℕ):ℚ) * ∑ t ∈ M, ∏ p ∈ t, (p:ℚ)⁻¹ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp ht
      have hs := (Finset.mem_powersetCard.mp hm).1
      have hp : 0 < ∏ p ∈ t, p :=
        Finset.prod_pos fun p h1 => (Finset.mem_filter.mp (hs h1)).2.pos
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.prod_inv_distrib,
        ← Nat.cast_prod]
      exact interior_short_hits hab hp (hn.trans h)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
       (Finset.filter_subset _ _) (fun t _ _ => Finset.prod_nonneg fun p _ => by positivity))
       (by positivity)

/-- On any subcollection in the two adjacent ranks, bound the full
absolute interior marks by a factorial moment. -/
theorem interior_rank_price {A B N : ℕ} (C j : ℕ) (a : ℕ → ℤ) (X : Finset ℕ) {M : ℚ}
    (hab : A ≤ B) (hh : N ≤ 2*(B-A)) (hu : B < (N+1)*(N+1))
    (hi : X ⊆ Finset.Ioc A B) (hm : 0 ≤ M)
    (hprice : ∀ x ∈ X, (∑ p ∈ sharpFrontierSources N x, |(a p : ℚ)|) ≤ M)
    (hrank : ∀ x ∈ X, 2*j ≤ x.primeFactors.card ∧ x.primeFactors.card ≤ 2*j+1) :
    (j.factorial : ℚ) * ∑ x ∈ X, |(interiorRow N C a x : ℚ)| ≤
      12*(2*(j:ℚ)+1)*M*((B-A:ℕ):ℚ) *
        (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (p:ℚ)⁻¹)^j := by
  let K := M * (4*(2*(j:ℚ)+1))
  have hk : 0 ≤ K := by unfold K; positivity
  let P := (Finset.Icc 2 N).filter Nat.Prime
  let H := ((B-A:ℕ):ℚ)
  let D := ∑ t ∈ P.powersetCard j, ∏ p ∈ t, (p:ℚ)⁻¹
  have ht : (∑ x ∈ X, |(interiorRow N C a x : ℚ)|) ≤ K*(3*H*D) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (interior_middle_volume j hab hh) hk)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      hi (fun x _ _ => Nat.cast_nonneg _)) hk)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hl,hr⟩ := hrank x hx
    obtain ⟨hx1,hx2⟩ := Finset.mem_Ioc.mp (hi hx)
    apply (interior_row_middle C a (Nat.zero_lt_of_lt hx1) (hx2.trans_lt hu) hl hr).trans
    unfold K
    rw [mul_assoc M]
    exact mul_le_mul_of_nonneg_right (hprice x hx) (by positivity)
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
  have hf : (j.factorial:ℚ)*D ≤ (∑ p ∈ P, (p:ℚ)⁻¹)^j :=
    interior_face_factorial P (fun p => (p:ℚ)⁻¹) (fun p => by positivity) j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (show 0 ≤ 12*(2*(j:ℚ)+1)*M*((B-A:ℕ):ℚ)
    from by positivity))
  unfold K H
  exact le_of_eq (by ring)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
