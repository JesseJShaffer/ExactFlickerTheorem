module

public import AdjacentWaveSquareCap

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

@[expose] public section

private def scaledPrefix (Y d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Y/(d*d))).image (fun u => d*d*u)

private theorem scaled_prefix_card (Y d : ℕ) : (scaledPrefix Y d).card ≤ Y/(d*d) :=
  Finset.card_image_le.trans_eq (by simp)

private theorem scaled_mem {Y x d : ℕ} (hx : 1 ≤ x) (hy : x ≤ Y) (hd : d*d ∣ x) :
    x ∈ scaledPrefix Y d := by
  obtain ⟨u,hu⟩ := hd
  have hpos : 0 < d*d := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at hu
    linarith
  have h1 : 1 ≤ u := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h,mul_zero] at hu
    linarith
  exact Finset.mem_image.mpr ⟨u,Finset.mem_Icc.mpr ⟨h1,(Nat.le_div_iff_mul_le hpos).mpr
    (by rwa [mul_comm, ← hu])⟩,hu.symm⟩

private theorem scaled_tail_cap (Y : ℕ) :
    2*((Finset.range Y).biUnion fun i => scaledPrefix Y (i+3)).card ≤ Y := by
  let T := fun i : ℕ => (Y : ℚ)/(i+2)
  have hbound (i : ℕ) : ((scaledPrefix Y (i+3)).card : ℚ) ≤ T i-T (i+1) := by
    have hc : (scaledPrefix Y (i+3)).card * ((i+3)*(i+3)) ≤ Y :=
      (Nat.mul_le_mul_right _ (scaled_prefix_card _ _)).trans (Nat.div_mul_le_self _ _)
    have hh : ((scaledPrefix Y (i+3)).card : ℚ) * ((i+3)*(i+3)) ≤ Y := by exact_mod_cast hc
    unfold T
    push_cast
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (scaledPrefix Y (i+3)).card)
      (by positivity : (0 : ℚ) ≤ i+3)]
  have ht : (((Finset.range Y).biUnion fun i => scaledPrefix Y (i+3)).card : ℚ) ≤
      ∑ i ∈ Finset.range Y, (T i - T (i+1)) := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => hbound i)
    exact_mod_cast (Finset.card_biUnion_le (s := Finset.range Y) (t := fun i => scaledPrefix Y (i+3)))
  rw [Finset.sum_range_sub'] at ht
  have h0 : T 0 = (Y : ℚ)/2 := by simp [T]
  have hq : 0 ≤ T Y := by unfold T; positivity
  have hh : (2 : ℚ)*((Finset.range Y).biUnion fun i => scaledPrefix Y (i+3)).card ≤ Y := by
    linarith
  exact_mod_cast hh

theorem squarefree_prefix_quarter (Y : ℕ) :
    Y ≤ 4*((Finset.Icc 1 Y).filter Squarefree).card := by
  let H := (Finset.Icc 1 Y).filter Squarefree
  let B := (Finset.range Y).biUnion fun i => scaledPrefix Y (i+3)
  have hsub : Finset.Icc 1 Y ⊆ H ∪ (scaledPrefix Y 2 ∪ B) := by
    intro x hx
    by_cases hs : Squarefree x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hs⟩)
    obtain ⟨hx1,hy⟩ := Finset.mem_Icc.mp hx
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hd⟩ := hs
    have hmem := scaled_mem hx1 hy hd
    apply Finset.mem_union_right
    rcases eq_or_ne p 2 with h|h
    · subst p
      exact Finset.mem_union_left _ hmem
    have h3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le h.symm)
    have hpy := (Nat.le_of_dvd hx1 ((dvd_mul_right p p).trans hd)).trans hy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p-3, Finset.mem_range.mpr (by linarith [Nat.sub_add_cancel h3]),
       by rwa [Nat.sub_add_cancel h3]⟩)
  have hu := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hu
  have ht : 2*B.card ≤ Y := scaled_tail_cap Y
  have hd : (scaledPrefix Y 2).card * (2*2) ≤ Y :=
    (Nat.mul_le_mul_right _ (scaled_prefix_card _ _)).trans (Nat.div_mul_le_self _ _)
  change Y ≤ 4*H.card
  linarith

private theorem in_head_below_next (n : ℕ) {p : ℕ} (hp : p.Prime)
    (hl : p < genPrimeAt (n+1)) : p ∈ (generatedStage n).head := by
  rw [(generatedStage_invariant n).2.2.2.2.1 p]
  induction n with
  | zero =>
    have h3 : genPrimeAt (0+1) = 3 := rfl
    exact ⟨0,le_rfl,show p=2 by linarith [hp.two_le,Nat.le_of_lt_succ (h3 ▸ hl : p < 3)]⟩
  | succ n ih =>
    rcases lt_or_ge p (genPrimeAt (n+1)) with h|h
    · obtain ⟨k,hk,he⟩ := ih h
      exact ⟨k,Nat.le_succ_of_le hk,he⟩
    · exact ⟨n+1,le_rfl,le_antisymm (le_of_not_gt fun h' =>
        (genPrimeAt_and_genPrimorial_spec (n+1)).2.2.2.2.2 p h' hl hp) h⟩

/-- The zero-wave head contains the complete support of every positive
squarefree integer below the next prime. Distinct integers give distinct
masks, hence an upper bound without any prime-gap estimate. -/
theorem next_prime_from_squarefree_prefix (n : ℕ) :
    genPrimeAt (n+1) ≤ 2^(n+4) := by
  let q := genPrimeAt (n+1)
  let B := (generatedStage n).head
  let S := (Finset.Icc 1 (q-1)).filter Squarefree
  have hsub : S.card ≤ B.powerset.card := by
    refine Finset.card_le_card_of_injOn Nat.primeFactors ?_ ?_
    · intro x hx
      have hh := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      refine Finset.mem_powerset.mpr fun p hp => in_head_below_next n
        (Nat.prime_of_mem_primeFactors hp) ?_
      have hle := (Nat.le_of_dvd hh.1 (Nat.dvd_of_mem_primeFactors hp)).trans hh.2
      exact hle.trans_lt (Nat.sub_lt (genPrimeAt_prime (n+1)).pos (by norm_num))
    · intro x hx y hy he
      have h1 := Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hx).2
      have h2 := Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hy).2
      rw [he] at h1
      exact h1.symm.trans h2
  have hb : B.card = n+1 := (generatedStage_invariant n).2.2.2.2.2.1
  rw [Finset.card_powerset,hb] at hsub
  have hs : q-1 ≤ 4*S.card := squarefree_prefix_quarter (q-1)
  change q ≤ 2^(n+4)
  rw [show n+4=n+1+3 by ring,pow_add]
  have hq : 1 ≤ q := (genPrimeAt_prime (n+1)).pos
  linarith [Nat.sub_add_cancel hq,Nat.one_le_pow (n+1) 2 (by norm_num)]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
