module

public import MatchedClear

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_repeat_price {N D x : ℕ} (hn : 0 < N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hk : x.primeFactors.card ≤ 3) (hf : ¬Squarefree x)
    (hm : ∀ p : ℕ, p.Prime → p*p ∣ x → p ≤ 2^32 → matchedMask D p x) :
    taperedDebit N N.factorial x ≤ (↑N.factorial:ℚ)*N*matchedLow N D x := by
  have hx := Nat.zero_lt_of_lt hl
  rw [Nat.squarefree_iff_prime_squarefree] at hf
  push Not at hf
  obtain ⟨p,hp,hd⟩ := hf
  have he := (dvd_mul_right p p).trans hd
  have hq : slotCenter N x.minFac ≤ matchedPower D x + repHeight N 32 x := by
    rcases le_or_gt p (2^32) with h|h
    · have hj : p ∈ rungPrimes (2^32) := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hp.pos,h⟩,hp⟩
      have hb : slotH p ≤ matchedPower D x := by
        refine le_trans ?_ (Finset.single_le_sum ?_ hj)
        · rw [ite_eq_left (hm p hp hd h)]
        intro r _
        split
        · exact Finset.sum_nonneg fun _ _ => by positivity
        exact le_rfl
      exact ((slot_center_mono N (Nat.minFac_le_of_dvd hp.two_le he)).trans
        ((cube_center_H hn hp.pos).trans hb)).trans (le_add_of_nonneg_right (rep_height_pos _ _ _))
    have hv : repLarge (2^32) x := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,he,hx.ne'⟩,h,hd⟩
    rw [repHeight,ite_eq_left hv]
    exact le_add_of_nonneg_left (matched_power_pos _ _)
  refine (le_abs_self _).trans ((rep_row_price hn hl hu hk).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  unfold matchedLow
  split <;> linarith only [hq]

theorem matched_repeat_rank {x : ℕ} (hx : 0 < x) (hk : x.primeFactorsList.length ≤ 4)
    (hf : ¬Squarefree x) : x.primeFactors.card ≤ 3 := by
  have h := List.toFinset_card_le x.primeFactorsList
  rw [Nat.toFinset_factors] at h
  by_contra! he
  have hd : x.primeFactorsList.dedup.length = x.primeFactorsList.length := by
    rw [← List.card_toFinset,Nat.toFinset_factors]
    linarith
  exact hf ((Nat.squarefree_iff_nodup_primeFactorsList hx.ne').mpr
    (List.dedup_eq_self.mp (x.primeFactorsList.dedup_sublist.eq_of_length hd)))

theorem matched_last {x v N : ℕ} (hn : 0 < N) (hx : 0 < x) (hv : v ∣ x)
    (hk : v.primeFactorsList.length ≤ 1)
    (hp : ∀ p ∈ x.primeFactors,p ≤ N) : v ≤ N := by
  have hv' : 0 < v := Nat.pos_of_dvd_of_pos hv hx
  have he := Nat.prod_primeFactorsList hv'.ne'
  cases h : v.primeFactorsList with
  | nil => rw [h,List.prod_nil] at he; exact he ▸ hn
  | cons p t =>
    have hf : p ∈ v.primeFactorsList := by simp [h]
    obtain ⟨hp',hd⟩ := (Nat.mem_primeFactorsList hv'.ne').mp hf
    have hh := hp p (Nat.mem_primeFactors.mpr ⟨hp',hd.trans hv,hx.ne'⟩)
    rw [h,List.length_cons] at hk
    have ht : t=[] := List.eq_nil_of_length_eq_zero (by linarith)
    rw [h,ht,List.prod_singleton] at he
    exact he ▸ hh

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
