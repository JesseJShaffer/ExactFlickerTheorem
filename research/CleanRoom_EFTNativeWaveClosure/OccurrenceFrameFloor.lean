module

public import OccurrenceExtremalPair

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem occurrence_pair_nonneg {w : ℕ → ℕ → ℤ} (hw : ∀ a b, 0 ≤ w a b)
    (l : List ℕ) : 0 ≤ occurrencePairSum w l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [occurrencePairSum]
    apply add_nonneg _ ih
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact hw _ _

theorem extremal_short {N U Q B C A a b : ℕ} (h : a*b ≤ N) :
    extremalRefund N U Q B C A a b = 0 :=
  extremal_zero fun he => h.not_gt he.1

theorem extremal_five {N U Q B C A a b c d e : ℕ}
    (hu : U < (N+1)*(N+1)) (hq : N < Q^3)
    (ha : Q ≤ a) (hb : Q ≤ b) (hc : Q ≤ c) (hd : Q ≤ d) (he : Q ≤ e)
    (hx : a*b*c*d*e ≤ U) :
    occurrencePairSum (extremalRefund N U Q B C A) [a,b,c,d,e] = 0 := by
  have hab := extremal_short (U := U) (Q := Q) (B := B) (C := C) (A := A)
    (occurrence_short_five (hx.trans_lt hu) hq (a := a) (b := b)
      (by ac_rfl) hc hd he).1
  have hac := extremal_short (U := U) (Q := Q) (B := B) (C := C) (A := A)
    (occurrence_short_five (hx.trans_lt hu) hq (a := a) (b := c)
      (by ac_rfl) hb hd he).1
  have had := extremal_short (U := U) (Q := Q) (B := B) (C := C) (A := A)
    (occurrence_short_five (hx.trans_lt hu) hq (a := a) (b := d)
      (by ac_rfl) hb hc he).1
  have hae := extremal_short (U := U) (Q := Q) (B := B) (C := C) (A := A)
    (occurrence_short_five (hx.trans_lt hu) hq (a := a) (b := e)
      (by ac_rfl) hb hc hd).1
  have hbc := extremal_short (U := U) (Q := Q) (B := B) (C := C) (A := A)
    (occurrence_short_five (hx.trans_lt hu) hq (a := b) (b := c)
      (by ac_rfl) ha hd he).1
  have hbd := extremal_short (U := U) (Q := Q) (B := B) (C := C) (A := A)
    (occurrence_short_five (hx.trans_lt hu) hq (a := b) (b := d)
      (by ac_rfl) ha hc he).1
  have hbe := extremal_short (U := U) (Q := Q) (B := B) (C := C) (A := A)
    (occurrence_short_five (hx.trans_lt hu) hq (a := b) (b := e)
      (by ac_rfl) ha hc hd).1
  have hcd := extremal_short (U := U) (Q := Q) (B := B) (C := C) (A := A)
    (occurrence_short_five (hx.trans_lt hu) hq (a := c) (b := d)
      (by ac_rfl) ha hb he).1
  have hce := extremal_short (U := U) (Q := Q) (B := B) (C := C) (A := A)
    (occurrence_short_five (hx.trans_lt hu) hq (a := c) (b := e)
      (by ac_rfl) ha hb hd).1
  have hde := extremal_short (U := U) (Q := Q) (B := B) (C := C) (A := A)
    (occurrence_short_five (hx.trans_lt hu) hq (a := d) (b := e)
      (by ac_rfl) ha hb hc).1
  simp [occurrencePairSum,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]

/-- A lower price with integer ticks. The pair cutoff A is arbitrary. -/
def occurrencePrice (N U Q B C A : ℕ) (l : List ℕ) : ℤ :=
  rungUnit B C * occurrenceShadow N l -
    occurrencePairSum (shortCharge N U Q B C) l +
    occurrencePairSum (extremalRefund N U Q B C A) l

theorem occurrence_price_bound {N U x Q B C A : ℕ}
    (hn : 1 ≤ N) (hl : N*N < x) (hx : x ≤ U) (hu : U < (N+1)*(N+1))
    (hq : N < Q^3) (hc : Q ≤ x.minFac) (hm : 0 ≤ rungUnit B C) :
    occurrencePrice N U Q B C A (shellOccurrences N x) ≤
      rungUnit B C * (if x.Prime then 1 else 0) := by
  have hd := occurrence_shape hn hl (hx.trans_lt hu) hq hc
  have hs := occurrence_shadow_identity hn hl (hx.trans_lt hu) hq hc
  dsimp only at hd hs
  unfold occurrencePrice
  rw [hs]
  generalize shellOccurrences N x = l at hd ⊢
  obtain ⟨bounds,hlen,full,two⟩ := hd
  have hcost := occurrence_pair_nonneg (shortCharge_nonneg N U Q B C) l
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,l⟩⟩⟩⟩⟩⟩
  · simp [occurrencePairSum]
  · simp [occurrencePairSum]
  · have he : a*b ≤ N := by simpa using two (by simp)
    simp only [List.length_cons,List.length_nil,occurrencePairSum,List.map_cons,List.map_nil,
      List.sum_nil,List.sum_cons,extremal_short he,add_zero] at hcost ⊢
    norm_num
    linarith only [hcost]
  · have he : a*b*c = x := by
      simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc]
        using full (by norm_num)
    rw [← he] at hl hx
    have hh := extremal_three (Q := Q) (A := A) hm hl hx
    by_cases hpr : x.Prime <;> norm_num [hpr] <;> linarith only [hh,hcost]
  · have he : a*b*c*d = x := by
      simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc]
        using full (by norm_num)
    have hh := extremal_four (A := A) (B := B) (C := C)
      (bounds a (by simp)) (bounds b (by simp)) (bounds c (by simp)) (bounds d (by simp))
      (he.le.trans hx)
    norm_num [List.length_cons,List.length_nil]
    linarith only [hh]
  · have he : a*b*c*d*e = x := by
      simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc]
        using full (by norm_num)
    have h1 : 1 < U := by nlinarith
    have hf := five_occurrence_charge (B := B) (C := C) h1 hu hq
      (bounds a (by simp)).1 (bounds b (by simp)).1 (bounds c (by simp)).1
      (bounds d (by simp)).1 (bounds e (by simp)).1
      (he.symm ▸ Nat.zero_lt_of_lt hl) (he.le.trans hx)
    rw [extremal_five hu hq (bounds a (by simp)).1 (bounds b (by simp)).1
      (bounds c (by simp)).1 (bounds d (by simp)).1 (bounds e (by simp)).1 (he.le.trans hx)]
    by_cases hpr : x.Prime <;> norm_num [hpr] <;> linarith only [hf]
  · simp at hlen
    linarith



def frameRungSum (N U Q B C A : ℕ) (X : Finset ℕ) : ℤ :=
  ∑ x ∈ X, if Q ≤ x.minFac then occurrencePrice N U Q B C A (shellOccurrences N x) else 0

theorem frame_rung_floor {N U Q B C A : ℕ} (X : Finset ℕ)
    (hn : 1 ≤ N) (hx : ∀ x ∈ X, N*N < x ∧ x ≤ U) (hu : U < (N+1)*(N+1))
    (hq : N < Q^3) (hm : 0 ≤ rungUnit B C) :
    frameRungSum N U Q B C A X ≤ rungUnit B C * (X.filter Nat.Prime).card := by
  have hh : ((X.filter Nat.Prime).card : ℤ) =
      ∑ x ∈ X, if x.Prime then (1:ℤ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [hh,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x h
  split
  · exact occurrence_price_bound hn (hx x h).1 (hx x h).2 hu hq ‹_› hm
  · split <;> simp [hm]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
