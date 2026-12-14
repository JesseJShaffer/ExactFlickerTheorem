module

public import OccurrenceFlickerSignature

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- A strict refund among three occurrences forces three different primes. -/
theorem extremal_nodup {N U A a b c : ℕ} (hl : N*N < a*b*c)
    (hu : a*b*c ≤ U) (h : extremalPair N U A a b) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have he := extremal_between hl hu h
  rcases le_total a b with hh|hh
  · rw [min_eq_left hh,max_eq_right hh] at he
    exact ⟨(he.1.trans he.2).ne,he.1.ne,he.2.ne'⟩
  · rw [min_eq_right hh,max_eq_left hh] at he
    exact ⟨(he.1.trans he.2).ne',he.2.ne',he.1.ne⟩

theorem extremal_repeat_zero {N U A Q B C x : ℕ} {l : List ℕ}
    (hl : N*N < x) (hx : x ≤ U) (hs : l.length = 3)
    (he : l.prod = x) (hr : ¬ l.Nodup) :
    occurrencePairSum (extremalRefund N U Q B C A) l = 0 := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;> simp at hs
  have h : a*b*c = x := by simpa [mul_assoc] using he
  have h' : a*c*b = x := by rw [mul_right_comm,h]
  have h'' : b*c*a = x := by rw [← h]; ac_rfl
  have hab : ¬ extremalPair N U A a b := by
    intro g
    obtain ⟨h1,h2,h3⟩ := extremal_nodup (hl.trans_eq h.symm) (h.le.trans hx) g
    exact hr (by simp [h1,h2,h3])
  have hac : ¬ extremalPair N U A a c := by
    intro g
    obtain ⟨h1,h2,h3⟩ := extremal_nodup (hl.trans_eq h'.symm) (h'.le.trans hx) g
    exact hr (by simp [h1,h2,Ne.symm h3])
  have hbc : ¬ extremalPair N U A b c := by
    intro g
    obtain ⟨h1,h2,h3⟩ := extremal_nodup (hl.trans_eq h''.symm) (h''.le.trans hx) g
    exact hr (by simp [h1,Ne.symm h2,Ne.symm h3])
  simp [occurrencePairSum,extremal_zero hab,extremal_zero hac,extremal_zero hbc]

/-- The lower face of the retained read includes the zero price on repeated rows. -/
theorem occurrence_retained_min {N J x : ℕ} {S : Finset ℕ}
    (hj : 3 ≤ J) (hn : 1 ≤ N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hs : ∀ p ∈ S, 0 < p ∧ p ≤ N) (hk : S.card ≤ 5) :
    (if S.card = 5 then (-6:ℚ) else 0) ≤ placedInsideRead N J x S := by
  unfold placedInsideRead
  by_cases h : (∏ p ∈ S, p) = x
  · rw [ite_eq_left h]
    have hh : S.Nonempty := by
      by_contra! h0
      rw [h0, Finset.prod_empty] at h
      nlinarith
    have hx := hl.trans_eq h.symm
    have hu' := h.trans_lt hu
    rcases Nat.even_or_odd S.card with hv|ho
    · rw [inside_rank_projection J hh hx hu',even_full_shadow_square_midpoint hh hv hx hu']
      split <;> simp
    obtain ⟨k,he⟩ := ho
    have hd : S.card = 1 ∨ S.card = 3 ∨ S.card = 5 := by
      by_cases h0 : k = 0
      · left; linarith
      by_cases h1 : k = 1
      · right; left; linarith
      have : 2 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero h0) (Ne.symm h1))
      right; right; linarith
    rcases hd with h1|h3|h5
    · rw [inside_rank_projection J hh hx hu']
      norm_num [insideTarget,h1]
    · rw [inside_triprime_credit hj h3 hn (fun p hp => (hs p hp).2) hx hu']
      norm_num [h3]
    · rw [(inside_quintet_credit hj h5 hn hs hx hu').1,ite_eq_left h5]
      have h0 : 0 ≤ shortLayer N 3 S := by unfold shortLayer; positivity
      linarith only [h0]
  · rw [ite_eq_right h]
    split <;> norm_num

def occurrenceAdjustment (N U Q B C A : ℕ) (l : List ℕ) : ℤ :=
  occurrencePairSum (extremalRefund N U Q B C A) l -
  occurrencePairSum (shortCharge N U Q B C) l

theorem occurrence_adjustment_cap {N U x Q B C A : ℕ}
    (hn : 1 ≤ N) (hl : N*N < x) (hx : x ≤ U) (hu : U < (N+1)*(N+1))
    (hq : N < Q^3) (hc : Q ≤ x.minFac) (hm : 0 ≤ rungUnit B C) :
    let l := shellOccurrences N x
    occurrenceAdjustment N U Q B C A l ≤
      rungUnit B C * ((if l.length = 3 then 2 else 0) - (if l.length = 5 then 6 else 0)) := by
  have hh := occurrence_price_bound (A := A) hn hl hx hu hq hc hm
  rw [occurrencePrice,occurrence_shadow_identity hn hl (hx.trans_lt hu) hq hc] at hh
  dsimp only [occurrenceAdjustment]
  linarith only [hh]



/-- A lower price on the original retained read, even when the full signature
has repeated labels or an exterior factor. -/
theorem extremal_retained_bound {N U x Q B C A J : ℕ}
    (hj : 3 ≤ J) (hn : 1 ≤ N) (hl : N*N < x) (hx : x ≤ U) (hu : U < (N+1)*(N+1))
    (hq : N < Q^3) (hc : Q ≤ x.minFac) (hm : 0 ≤ rungUnit B C) :
    (occurrenceAdjustment N U Q B C A (shellOccurrences N x) : ℚ) ≤
      (rungUnit B C : ℚ) * placedInsideRead N J x (sharpFrontierSources N x) := by
  have hU := hx.trans_lt hu
  obtain ⟨bounds,hlen,full,_⟩ := occurrence_shape hn hl hU hq hc
  let l := shellOccurrences N x
  have h : ∀ p ∈ l.toFinset, 0 < p ∧ p ≤ N := by
    intro p hp
    have hp' := List.mem_toFinset.mp hp
    exact ⟨(Finset.mem_filter.mp ((occurrence_source_iff hl).mp hp')).2.1.pos,(bounds p hp').2⟩
  have ha : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  have hg := occurrence_retained_min hj hn hl hU h (ha.trans hlen)
  have ham : (0:ℚ) ≤ rungUnit B C := by exact_mod_cast hm
  have hcap : occurrenceAdjustment N U Q B C A l ≤
      rungUnit B C * ((if l.length = 3 then 2 else 0) - (if l.length = 5 then 6 else 0)) :=
    occurrence_adjustment_cap hn hl hx hu hq hc hm
  rw [← occurrence_to_bank hl]
  change (occurrenceAdjustment N U Q B C A l : ℚ) ≤
    (rungUnit B C : ℚ) * placedInsideRead N J x l.toFinset
  change l.length ≤ 5 at hlen
  by_cases h3 : l.length = 3
  · have he : l.prod = x := full (by change 2 < l.length; rw [h3]; norm_num)
    by_cases ht : l.Nodup
    · have hp : (∏ p ∈ l.toFinset, p) = x := by
        rw [List.prod_toFinset _ ht]
        change (l.map id).prod = x
        rw [List.map_id,he]
      have hk := (List.toFinset_card_of_nodup ht).trans h3
      rw [placedInsideRead,ite_eq_left hp,inside_triprime_credit hj hk hn
        (fun p h0 => (h p h0).2) (hl.trans_eq hp.symm) (hp.trans_lt hU)]
      norm_num [h3] at hcap
      exact_mod_cast hcap
    have hz : l.toFinset.card ≠ 5 := by linarith only [ha,h3]
    rw [ite_eq_right hz] at hg
    refine le_trans ?_ (mul_nonneg ham hg)
    have hh : occurrenceAdjustment N U Q B C A l ≤ 0 := by
      rw [occurrenceAdjustment,extremal_repeat_zero hl hx h3 he ht]
      exact sub_nonpos.mpr (occurrence_pair_nonneg (shortCharge_nonneg N U Q B C) l)
    exact_mod_cast hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg ham)
  by_cases h5 : l.length = 5
  · norm_num [h5] at hcap
    have hh : (occurrenceAdjustment N U Q B C A l : ℚ) ≤ (rungUnit B C : ℚ) * -6 := by
      rw [mul_neg]
      exact_mod_cast hcap
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ ham
    split <;> norm_num
  · have hz : l.toFinset.card ≠ 5 := by
      intro hh
      exact h5 (Nat.le_antisymm hlen (hh ▸ ha))
    rw [ite_eq_right hz,mul_zero]
    norm_num [h3,h5] at hcap
    exact_mod_cast hcap


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
