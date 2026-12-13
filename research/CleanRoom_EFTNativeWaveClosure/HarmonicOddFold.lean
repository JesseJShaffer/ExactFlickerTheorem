module

public import HarmonicMirror

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem harmonic_odd_read {N q : ℕ} {S : Finset ℕ} (hq : q ∈ S) (hqN : q ≤ N)
    (hp : ∀ p ∈ S, 0 < p) (hk : 3 ≤ S.card) (ho : Odd S.card)
    (hl : N*N < ∏ p ∈ S,p) (hu : (∏ p ∈ S,p) < (N+1)*(N+1)) :
    |shadowDivisorWeight S (slotG N)| ≤ (2:ℚ)^(S.card-3) := by
  let T := S.erase q
  have ht : T.card = S.card-1 := Finset.card_erase_of_mem hq
  have ht' : T.card = S.card-3+2 := by linarith [Nat.sub_add_cancel hk, Nat.sub_add_cancel (show 1 ≤ S.card by linarith)]
  have hn : T.Nonempty := Finset.card_pos.mp (by rw [ht']; exact Nat.succ_pos _)
  have he : Even T.card := by
    obtain ⟨m,hm⟩ := ho
    rw [ht,hm,Nat.add_sub_cancel]
    exact even_two_mul m
  let g := slotBond N q
  let c := slotCenter N q - 1/2
  have hz := shadow_constant_zero hn c
  have hr := shadow_divisor_reverse T g
  rw [he.neg_one_pow,one_mul] at hr
  have hx : 2*shadowDivisorWeight S (slotG N) =
      ∑ t ∈ T.powerset, (-1:ℚ)^t.card *
        (g (∏ p ∈ t,p) + g (∏ p ∈ T \ t,p) - c) := by
    rw [shadow_divisor_weight_pivot hq]
    change 2*shadowDivisorWeight T g = _
    simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    unfold shadowDivisorWeight at hz hr ⊢
    linarith only [hz,hr]
  have hu' : |2*shadowDivisorWeight S (slotG N)| ≤ ∑ _t ∈ T.powerset,(1:ℚ)/2 := by
    rw [hx]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t h => ?_)
    have hsub := Finset.mem_powerset.mp h
    have htpos : 0 < ∏ p ∈ t,p :=
      Finset.prod_pos fun p hp' => hp p (Finset.mem_of_mem_erase (hsub hp'))
    have hvpos : 0 < ∏ p ∈ T \ t,p :=
      Finset.prod_pos fun p hp' => hp p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp').1)
    have hh : q*(∏ p ∈ t,p)*(∏ p ∈ T \ t,p) = ∏ p ∈ S,p := by
      rw [mul_assoc,mul_comm (∏ p ∈ t,p),Finset.prod_sdiff hsub]
      exact Finset.mul_prod_erase S id hq
    have hb := slot_mirror_pair (hp _ hq) htpos hvpos hqN (hl.trans_eq hh.symm) (hh.trans_lt hu)
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    unfold g c
    exact abs_le.mpr ⟨by linarith only [hb.2],by linarith only [hb.1]⟩
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2),Finset.sum_const,nsmul_eq_mul,
    Finset.card_powerset,ht',Nat.cast_pow,Nat.cast_ofNat,pow_add] at hu'
  linarith only [hu']

/-- The sole potentially positive term for four ordered sources
is the intersection of the two smallest labels. -/
theorem harmonic_quartet_read {N q r s t : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hl : N*N < q*r*(s*t)) (hu : q*r*(s*t) < (N+1)*(N+1)) :
    shadowDivisorWeight {q,r,s,t} (slotG N) ≤ min (1/2) (((q:ℚ)-1)*r/N) := by
  have hr := hq.trans hqr
  have hs := hr.trans hrs
  have ht := hs.trans hst
  have h1 : q*r ≤ s*t := Nat.mul_le_mul (hqr.trans hrs).le (hrs.trans hst).le
  have h2 : q*r ≤ N := by
    by_contra! h
    exact hu.not_ge (Nat.mul_le_mul h (h.trans_le h1))
  have h3 : N < s*t := by
    by_contra! h
    exact hl.not_ge (Nat.mul_le_mul h2 h)
  have h4 : q ≤ N := (Nat.le_mul_of_pos_right q hr).trans h2
  have hb := slot_center_range hn hq hr h2
  have ha := slot_center_range hn hq (show 0<1 by norm_num) (by simpa using h4)
  let F := fun d => slotBond N q d - slotBond N q (r*d)
  have hz : F (s*t) = 0 := by
    unfold F
    rw [slot_bond_off hq h3,slot_bond_off hq (h3.trans_le (Nat.le_mul_of_pos_left _ hr)),sub_self]
  have he : shadowDivisorWeight {q,r,s,t} (slotG N) = shadowDivisorWeight {s,t} F := by
    have hqn : q ∉ ({r,s,t} : Finset ℕ) := by
      simp [hqr.ne,(hqr.trans hrs).ne,((hqr.trans hrs).trans hst).ne]
    have hrn : r ∉ ({s,t} : Finset ℕ) := by simp [hrs.ne,(hrs.trans hst).ne]
    rw [shadow_divisor_weight_pivot (Finset.mem_insert_self q {r,s,t}),Finset.erase_insert hqn,
      shadow_divisor_weight_pivot (Finset.mem_insert_self r {s,t}),Finset.erase_insert hrn]
    rfl
  rw [he,shadow_divisor_weight_double_hit hst.ne.symm,hz,add_zero]
  have hf : 0 ≤ F s := sub_nonneg.mpr (slot_bond_stride hn hq hs hr)
  have hg : 0 ≤ F t := sub_nonneg.mpr (slot_bond_stride hn hq ht hr)
  have hh : F 1 ≤ slotCenter N q-slotBond N q r := by
    unfold F
    rw [mul_one]
    linarith only [ha.1]
  exact (show F 1-F s-F t ≤ F 1 by linarith only [hf,hg]).trans
    (hh.trans (le_min hb.2.1 hb.2.2))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
