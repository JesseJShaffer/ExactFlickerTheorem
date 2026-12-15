import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

/-- Each index is a distinct set of prime sources on the physical row. -/
def shortFaces (S : Finset ℕ) (R N : ℕ) :=
  S.powerset.filter (fun T => R * (∏ p ∈ T, p) ≤ N)

variable {N R k x r : ℕ} {S : Finset ℕ}

theorem short_face_pairs (hc : R*R*(∏ p ∈ S, p) ≤ N*N) :
    2^S.card ≤ 2*(shortFaces S R N).card := by
  let bad := S.powerset.filter (fun T => ¬ R * (∏ p ∈ T, p) ≤ N)
  have hs (T : Finset ℕ) (h : T ∈ bad) : T ⊆ S := mem_powerset.mp (mem_filter.mp h).1
  have hh : bad.card ≤ (shortFaces S R N).card := by
    apply card_le_card_of_injOn (fun T => S \ T)
    · intro T h
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
      by_contra! hb
      have hg := lt_of_not_ge (mem_filter.mp h).2
      have hu := Nat.mul_lt_mul_of_lt_of_lt hb hg
      rw [mul_mul_mul_comm,prod_sdiff (hs T h)] at hu
      exact hu.not_ge hc
    intro T h U g he
    dsimp only at he
    rw [←Finset.sdiff_sdiff_eq_self (hs T h),←Finset.sdiff_sdiff_eq_self (hs U g),he]
  have he : (shortFaces S R N).card + bad.card = 2^S.card :=
    (card_filter_add_card_filter_not _).trans (card_powerset S)
  linarith only [he,hh]

theorem remove_heaviest_source (hx : x ∈ shellSet N) (hn : 2 ≤ N)
    (h : k+2 ≤ x.primeFactors.card) (hw : R*(2*R*R)^(k+1) ≤ N) :
    ∃ T ⊆ x.primeFactors, T.card = k+1 ∧ (∀ p ∈ T, p ≤ N) ∧
      R*R*(∏ p ∈ T, p) ≤ N*N := by
  have h1 : x.primeFactors.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) h)
  let a := x.primeFactors.max' h1
  have ha : a ∈ x.primeFactors := max'_mem _ _
  have hh : k+1 ≤ (x.primeFactors.erase a).card := by
    rw [card_erase_of_mem ha]
    exact Nat.le_sub_of_add_le h
  obtain ⟨T,ht,hk⟩ := exists_subset_card_eq hh
  have hs := ht.trans (erase_subset a x.primeFactors)
  have hd : a*(∏ p ∈ T, p) ∣ x := by
    rw [←prod_insert (f := fun p : ℕ => p) (show a ∉ T from fun h => (mem_erase.mp (ht h)).1 rfl)]
    exact (prod_dvd_prod_of_subset _ _ (fun p => p)
      (insert_subset ha hs)).trans (Nat.prod_primeFactors_dvd x)
  have h2 := mem_Ioc.mp hx
  have h3 := (Nat.le_of_dvd ((Nat.zero_le _).trans_lt h2.1) hd).trans h2.2
  refine ⟨T,hs,hk,?_,?_⟩
  · intro p hp
    have hp' := hs hp
    have hpa : p ≤ a := le_max' _ p hp'
    have hd' : a*p ∣ x := dvd_trans (mul_dvd_mul_left _ (dvd_prod_of_mem (fun p => p) hp)) hd
    have he := (Nat.le_of_dvd ((Nat.zero_le _).trans_lt h2.1) hd').trans h2.2
    by_contra! hv
    have hg := Nat.mul_le_mul ((hv.trans_le hpa) : N+1 ≤ a) (show N+1 ≤ p from hv)
    nlinarith only [he,hg]
  by_cases hh' : 2*R*R ≤ a
  · have hu := (Nat.mul_le_mul_right _ hh').trans h3
    nlinarith only [hu,Nat.mul_le_mul_right N hn]
  have hb := prod_le_pow_card T (fun p => p) (2*R*R)
    (fun p hp => (le_max' _ p (hs hp)).trans (le_of_not_ge hh'))
  rw [hk] at hb
  have hg := (Nat.mul_le_mul_left R hb).trans hw
  rcases Nat.eq_zero_or_pos R with hr | hr
  · simp [hr]
  have hf : 1 ≤ (2*R*R)^(k+1) := by exact pow_pos (by positivity : 0 < 2*R*R) _
  have hu := (Nat.le_mul_of_pos_right R hf).trans hw
  rw [mul_assoc]
  exact Nat.mul_le_mul hu hg

theorem row_faces_lower (hx : x ∈ shellSet N) (hn : 2 ≤ N) (hc : isZRough r x)
    (h : k+2 ≤ x.primeFactors.card) (hw : R*(2*R*R)^(k+1) ≤ N) :
    2^k ≤ ((shortFaces ((Ioc r N).filter Nat.Prime) R N).filter
      (fun T => (∏ p ∈ T, p) ∣ x)).card := by
  obtain ⟨T,ht,hk,hp,hv⟩ := remove_heaviest_source hx hn h hw
  have hh := short_face_pairs hv
  rw [hk,pow_succ'] at hh
  refine le_trans (Nat.le_of_mul_le_mul_left hh (by norm_num)) (card_le_card ?_)
  intro U hU
  obtain ⟨hi,hw'⟩ := mem_filter.mp hU
  have hu := mem_powerset.mp hi
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,hw'⟩,
    (prod_dvd_prod_of_subset _ _ (fun p => p) (hu.trans ht)).trans (Nat.prod_primeFactors_dvd x)⟩
  intro p h
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp (ht (hu h))
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨above_bank_iff.mp hc p h1 h2,hp p (hu h)⟩,h1⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
