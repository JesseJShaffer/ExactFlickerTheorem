module

public import PivotPrefixSlot
public import MediumOuterQuotient

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- One label per exponent occurrence, restricted to the shell source bank. -/
def shellOccurrences (N x : ℕ) : List ℕ :=
  x.primeFactorsList.filter (fun p => !(Nat.ble (N+1) p))

theorem occurrence_source_iff {N x p : ℕ} (hl : N*N < x) :
    p ∈ shellOccurrences N x ↔ p ∈ sharpFrontierSources N x := by
  have hx := Nat.zero_lt_of_lt hl
  have h0 : p ∈ shellOccurrences N x ↔ p.Prime ∧ p ∣ x ∧ p ≤ N := by
    simp only [shellOccurrences,List.mem_filter,Nat.mem_primeFactorsList hx.ne']
    have hh : (!(Nat.ble (N+1) p)) = true ↔ p ≤ N := by
      rw [Bool.not_eq_true',← Bool.not_eq_true,Nat.ble_eq]
      exact Nat.not_lt
    rw [hh,and_assoc]
  rw [h0]
  constructor
  · rintro ⟨hp,hd,hN⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hN⟩,hp,hd,
      (Nat.mul_le_mul hN hN).trans hl.le⟩
  · intro h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    exact ⟨h2.1,h2.2.1,(Finset.mem_Icc.mp h1).2⟩

theorem occurrence_nil {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    shellOccurrences N x = [] ↔ x.Prime := by
  constructor
  · intro h
    by_contra hp
    have hh := (occurrence_source_iff hl).mpr (port_composite_source hn hl hu hp)
    simp [h] at hh
  · intro hp
    have h : N < x := by nlinarith
    simp [shellOccurrences,Nat.primeFactorsList_prime hp,Nat.ble_eq.mpr h]

theorem occurrence_product {N x : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    (shellOccurrences N x).prod = x ∨ (shellOccurrences N x).prod ≤ N := by
  have hx := Nat.zero_lt_of_lt hl
  have hh := head_future_product (N+1) hx
  change (shellOccurrences N x).prod * futurePart (N+1) x = x at hh
  by_cases he : futurePart (N+1) x = 1
  · exact Or.inl (by simpa only [he,mul_one] using hh)
  have hpos : 0 < futurePart (N+1) x :=
    Nat.pos_of_mul_pos_left (hh.symm ▸ hx : 0 < (shellOccurrences N x).prod * futurePart (N+1) x)
  have hp := Nat.minFac_prime he
  have hm := ((future_part_support hx).mp (Nat.mem_primeFactors.mpr
    ⟨hp,Nat.minFac_dvd _,hpos.ne'⟩ : (futurePart (N+1) x).minFac ∈
      (futurePart (N+1) x).primeFactors)).2.2
  right
  by_contra! h
  exact hu.not_ge ((Nat.mul_le_mul h (hm.trans (Nat.minFac_le hpos))).trans_eq hh)

theorem occurrence_product_floor {Q : ℕ} (l : List ℕ) (h : ∀ p ∈ l, Q ≤ p) :
    Q^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (h p List.mem_cons_self)
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- Only the full product can have three or more occurrences above this head. -/
theorem occurrence_shape {N x Q : ℕ} (_hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hq : N < Q^3) (hc : Q ≤ x.minFac) :
    let l := shellOccurrences N x
    (∀ p ∈ l, Q ≤ p ∧ p ≤ N) ∧ l.length ≤ 5 ∧
      (2 < l.length → l.prod = x) ∧ (l.length = 2 → l.prod ≤ N) := by
  intro l
  have h : ∀ p ∈ l, Q ≤ p ∧ p ≤ N := by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ((occurrence_source_iff hl).mp hp)
    exact ⟨hc.trans (Nat.minFac_le_of_dvd hb.1.two_le hb.2.1),(Finset.mem_Icc.mp ha).2⟩
  have hq1 : 0 < Q := Nat.pos_of_ne_zero (by intro hh; simp [hh] at hq)
  have hs := occurrence_product_floor l (fun p hp => (h p hp).1)
  have hd : l.prod = x ∨ l.prod ≤ N := occurrence_product hl hu
  have hle : l.prod ≤ x := hd.elim (fun h => h.le) (fun h => h.trans (by nlinarith))
  refine ⟨h,?_,?_,?_⟩
  · by_contra! hh
    have he : Q^3*Q^3 ≤ l.prod := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right hq1 hh).trans hs
    exact hu.not_ge ((Nat.mul_le_mul hq hq).trans (he.trans hle))
  · intro hh
    exact hd.resolve_right (not_le_of_gt (hq.trans_le ((Nat.pow_le_pow_right hq1 hh).trans hs)))
  · intro hh
    suffices ∀ t : List ℕ, (∀ p ∈ t, Q ≤ p ∧ p ≤ N) → t.length = 2 →
        (t.prod = x ∨ t.prod ≤ N) → t.prod ≤ N from this l h hh hd
    intro t ht ht' hd'
    rcases t with _|⟨a,_|⟨b,_|⟨c,v⟩⟩⟩ <;> simp at ht'
    have he : a*b ≤ N*N := Nat.mul_le_mul (ht a (by simp)).2 (ht b (by simp)).2
    exact hd'.resolve_left (by simp only [List.prod_cons,List.prod_nil,mul_one]; exact ne_of_lt (he.trans_lt hl))

def occurrencePairSum (w : ℕ → ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | p :: ps => (ps.map (w p)).sum + occurrencePairSum w ps

def occurrenceShort (N a b : ℕ) : ℤ := if a*b ≤ N then 1 else 0

def occurrenceShadow (N : ℕ) (l : List ℕ) : ℤ :=
  1 - (l.length : ℤ) + occurrencePairSum (occurrenceShort N) l

theorem occurrence_short_dual {N a b c d : ℕ}
    (hl : N*N < a*b*(c*d)) (hu : a*b*(c*d) < (N+1)*(N+1)) :
    occurrenceShort N a b + occurrenceShort N c d = 1 := by
  unfold occurrenceShort
  have he : c*d ≤ N ↔ N < a*b := by
    constructor
    · exact fun h => lt_of_not_ge fun h' => hl.not_ge (Nat.mul_le_mul h' h)
    · exact fun h => le_of_not_gt fun h' => hu.not_ge (Nat.mul_le_mul h h')
  simp only [he]
  rcases le_or_gt (a*b) N with hh|hh
  · simp [hh,hh.not_gt]
  · simp [hh,hh.not_ge]



theorem occurrence_short_three {N x a b c : ℕ} (hl : N*N < x)
    (he : a*b*c = x) (hc : c ≤ N) : occurrenceShort N a b = 0 := by
  unfold occurrenceShort
  apply ite_eq_right
  exact fun h => hl.not_ge (he ▸ Nat.mul_le_mul h hc : x ≤ N*N)

theorem occurrence_short_five {N x Q a b c d e : ℕ}
    (hu : x < (N+1)*(N+1)) (hq : N < Q^3)
    (he : a*b*(c*d*e) = x) (hc : Q ≤ c) (hd : Q ≤ d) (hf : Q ≤ e) :
    a*b ≤ N ∧ a*b*Q^3 ≤ x := by
  have h : Q^3 ≤ c*d*e := by
    rw [show Q^3 = Q*Q*Q by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hc hd) hf
  have hh : a*b*Q^3 ≤ x := (Nat.mul_le_mul_left _ h).trans_eq he
  exact ⟨le_of_not_gt fun h' => hu.not_ge ((Nat.mul_le_mul h' hq).trans hh), hh⟩



/-- Even a repeated label has its own complementary slot. -/
theorem occurrence_shadow_identity {N x Q : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hq : N < Q^3) (hc : Q ≤ x.minFac) :
    let l := shellOccurrences N x
    occurrenceShadow N l = (if x.Prime then 1 else 0) -
      (if l.length = 3 then 2 else 0) + (if l.length = 5 then 6 else 0) := by
  have hs := occurrence_shape hn hl hu hq hc
  have hp := occurrence_nil hn hl hu
  dsimp only at hs ⊢
  generalize shellOccurrences N x = l at hp hs ⊢
  obtain ⟨bounds,hlen,full,two⟩ := hs
  simp only [← hp]
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,l⟩⟩⟩⟩⟩⟩
  · norm_num [occurrenceShadow,occurrencePairSum]
  · norm_num [occurrenceShadow,occurrencePairSum]
  · have he : a*b ≤ N := by simpa using two (by simp)
    norm_num [occurrenceShadow,occurrencePairSum,occurrenceShort,he]
  · have he : a*b*c = x := by simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using full (by norm_num)
    have ha := (bounds a (by simp)).2
    have hb := (bounds b (by simp)).2
    have hc := (bounds c (by simp)).2
    have hab := occurrence_short_three hl (a := a) (b := b) he hc
    have hac := occurrence_short_three hl (a := a) (b := c) (by rw [← he]; ac_rfl) hb
    have hbc := occurrence_short_three hl (a := b) (b := c) (by rw [← he]; ac_rfl) ha
    norm_num [occurrenceShadow,occurrencePairSum,hab,hac,hbc]
  · have he : a*b*c*d = x := by simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using full (by norm_num)
    have hab := occurrence_short_dual (N := N) (a := a) (b := b) (c := c) (d := d)
      (by convert hl using 1; rw [← he]; ac_rfl) (by convert hu using 1; rw [← he]; ac_rfl)
    have hac := occurrence_short_dual (N := N) (a := a) (b := c) (c := b) (d := d)
      (by convert hl using 1; rw [← he]; ac_rfl) (by convert hu using 1; rw [← he]; ac_rfl)
    have had := occurrence_short_dual (N := N) (a := a) (b := d) (c := b) (d := c)
      (by convert hl using 1; rw [← he]; ac_rfl) (by convert hu using 1; rw [← he]; ac_rfl)
    norm_num [occurrenceShadow,occurrencePairSum]
    linarith only [hab,hac,had]
  · have hx5 : a*b*c*d*e = x := by simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using full (by norm_num)
    have ha := (bounds a (by simp)).1
    have hb := (bounds b (by simp)).1
    have hc := (bounds c (by simp)).1
    have hd := (bounds d (by simp)).1
    have he := (bounds e (by simp)).1
    have hab : a*b ≤ N := (occurrence_short_five hu hq (a := a) (b := b)
      (by rw [← hx5]; ac_rfl) hc hd he).1
    have hac : a*c ≤ N := (occurrence_short_five hu hq (a := a) (b := c)
      (by rw [← hx5]; ac_rfl) hb hd he).1
    have had : a*d ≤ N := (occurrence_short_five hu hq (a := a) (b := d)
      (by rw [← hx5]; ac_rfl) hb hc he).1
    have hae : a*e ≤ N := (occurrence_short_five hu hq (a := a) (b := e)
      (by rw [← hx5]; ac_rfl) hb hc hd).1
    have hbc : b*c ≤ N := (occurrence_short_five hu hq (a := b) (b := c)
      (by rw [← hx5]; ac_rfl) ha hd he).1
    have hbd : b*d ≤ N := (occurrence_short_five hu hq (a := b) (b := d)
      (by rw [← hx5]; ac_rfl) ha hc he).1
    have hbe : b*e ≤ N := (occurrence_short_five hu hq (a := b) (b := e)
      (by rw [← hx5]; ac_rfl) ha hc hd).1
    have hcd : c*d ≤ N := (occurrence_short_five hu hq (a := c) (b := d)
      (by rw [← hx5]; ac_rfl) ha hb he).1
    have hce : c*e ≤ N := (occurrence_short_five hu hq (a := c) (b := e)
      (by rw [← hx5]; ac_rfl) ha hb hd).1
    have hde : d*e ≤ N := (occurrence_short_five hu hq (a := d) (b := e)
      (by rw [← hx5]; ac_rfl) ha hb hc).1
    norm_num [occurrenceShadow,occurrencePairSum,occurrenceShort,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]
  · simp at hlen
    linarith


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
