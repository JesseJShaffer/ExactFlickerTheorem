module

public import ReciprocalSourceCrossing

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The strict upper square sharpens the rank wall to the next integer
square root. The boundary holds without a product gap estimate. -/
theorem reciprocal_crossing_square_rank_wall {P : Finset ℕ} {N m r k : ℕ}
    (hk : 2 ≤ k) (hr : 0 < r) (hcross : N < m * r)
    (hcount : k ≤ P.card) (hleast : ∀ p ∈ P, r ≤ p)
    (hcap : m * (∏ p ∈ P, p) < (N + 1) ^ 2) :
    (N + 1) ^ (k - 2) < m ^ (k - 1) := by
  have hk1 : 1 ≤ k := (by norm_num : 1 ≤ 2).trans hk
  have hm : 0 < m := by
    by_contra! h
    have he : m = 0 := le_antisymm h (Nat.zero_le _)
    simp [he] at hcross
  have hpower : r ^ k ≤ ∏ p ∈ P, p := by
    apply (Nat.pow_le_pow_right hr hcount).trans
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hleast
  have hbound : (N + 1) ^ k < m ^ (k - 1) * (N + 1) ^ 2 := by
    calc
      (N + 1) ^ k ≤ (m * r) ^ k :=
        Nat.pow_le_pow_left (Nat.succ_le_of_lt hcross) k
      _ = m ^ (k - 1) * (m * r ^ k) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
      _ < m ^ (k - 1) * (N + 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left
          ((Nat.mul_le_mul_left m hpower).trans_lt hcap)
          (pow_pos hm _)
  by_contra! hbad
  have hmul := Nat.mul_le_mul_right ((N + 1) ^ 2) hbad
  rw [← pow_add, Nat.sub_add_cancel hk] at hmul
  exact (not_lt_of_ge hmul) hbound

theorem reciprocal_small_mark_rank_at_most_two {P : Finset ℕ} {N m r : ℕ}
    (hr : 0 < r) (hcross : N < m * r) (hsmall : m * m ≤ N)
    (hleast : ∀ p ∈ P, r ≤ p) (hcap : m * (∏ p ∈ P, p) < (N + 1) ^ 2) :
    P.card ≤ 2 := by
  by_contra! hlarge
  have hwall := reciprocal_crossing_square_rank_wall
    (k := 3) (by norm_num) hr hcross hlarge hleast hcap
  norm_num [pow_two] at hwall
  exact (not_lt_of_ge (hsmall.trans (Nat.le_succ N))) hwall

theorem reciprocal_crossing_composite_mark_wall {N m q d r : ℕ}
    (hq : 0 < q) (hm : m = q * d) (hrd : r ≤ d) (hcross : N < m * r) :
    q * N < m * m := by
  calc
    q * N < q * (m * r) := Nat.mul_lt_mul_of_pos_left hcross hq
    _ = m * (q * r) := by ring
    _ ≤ m * m := Nat.mul_le_mul_left m (hm ▸ Nat.mul_le_mul_left q hrd)

/-- At a small crossing, the mark is the pivot alone. Any additional
label would be at least the least source and puts the mark over the wall. -/
theorem reciprocal_small_mark_is_pivot {A t : Finset ℕ} {N q r : ℕ}
    (ht : t ⊆ A) (hq : 0 < q) (hr : 0 < r) (hleast : ∀ p ∈ A, r ≤ p)
    (hcross : N < (q * ∏ p ∈ t, p) * r)
    (hsmall : (q * ∏ p ∈ t, p) * (q * ∏ p ∈ t, p) ≤ N) :
    t = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  have hpos : 0 < ∏ z ∈ t, z := Finset.prod_pos fun z hz =>
    hr.trans_le (hleast z (ht hz))
  have hp_le := Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hp)
  have hwall := reciprocal_crossing_composite_mark_wall hq rfl
    ((hleast p (ht hp)).trans hp_le) hcross
  have hle : N ≤ q * N := by simpa using Nat.mul_le_mul_right N hq
  exact (not_lt_of_ge (hsmall.trans hle)) hwall

theorem reciprocal_small_mark_sign {P : Finset ℕ} {N m r : ℕ}
    (hr : r ∈ P) (hp : ∀ p ∈ P, Nat.Prime p) (hcross : N < m * r)
    (hsmall : m * m ≤ N) (hleast : ∀ p ∈ P, r ≤ p)
    (hcap : m * (∏ p ∈ P, p) < (N + 1) ^ 2) :
    (-1 : ℚ) ^ P.card =
      1 - 2 * (if Nat.Prime (∏ p ∈ P, p) then 1 else 0) := by
  have hu := reciprocal_small_mark_rank_at_most_two (hp r hr).pos hcross hsmall hleast hcap
  have hn : 1 ≤ P.card := Finset.one_le_card.mpr ⟨r, hr⟩
  by_cases hc : P.card = 1
  · obtain ⟨p, hp'⟩ := Finset.card_eq_one.mp hc
    have hprime := hp p (by simp [hp'])
    norm_num [hp', hprime]
  · have hc' := le_antisymm hu (Nat.succ_le_of_lt (lt_of_le_of_ne hn (Ne.symm hc)))
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hc'
    have ha := hp a (by simp [hset])
    have hb := hp b (by simp [hset])
    have hmul : ¬ Nat.Prime (a * b) := by
      intro h
      rcases (Nat.dvd_prime h).mp (dvd_mul_right a b) with h1 | h2
      · exact ha.ne_one h1
      · exact (ne_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left hb.one_lt ha.pos)) h2
    rw [hc', hset, Finset.prod_insert (by simpa using hab), Finset.prod_singleton]
    norm_num [hmul]

theorem reciprocal_small_mark_joint_sign {P : Finset ℕ} {N m r : ℕ}
    (hr : r ∈ P) (hp : ∀ p ∈ P, Nat.Prime p) (hcross : N < m * r)
    (hsmall : m * m ≤ N) (hleast : ∀ p ∈ P, r ≤ p)
    (hcap : m * (∏ p ∈ P, p) < (N + 1) ^ 2) :
    1 + (-1 : ℚ) ^ P.card = if Nat.Prime (∏ p ∈ P, p) then 0 else 2 := by
  rw [reciprocal_small_mark_sign hr hp hcross hsmall hleast hcap]
  split <;> norm_num

theorem reciprocal_shell_complement_short {a b N : ℕ}
    (hlo : N * N < a * b) (hhi : a * b < (N + 1) * (N + 1)) :
    (a ≤ N ∧ N < b) ∨ (b ≤ N ∧ N < a) := by
  by_cases ha : a ≤ N
  · exact Or.inl ⟨ha, lt_of_not_ge fun hb =>
      (not_lt_of_ge (Nat.mul_le_mul ha hb)) hlo⟩
  · have hn := lt_of_not_ge ha
    exact Or.inr ⟨le_of_not_gt fun hb =>
      (not_lt_of_ge (Nat.mul_le_mul hn hb)) hhi, hn⟩

/-- At four proper labels, the three short pairs are a star or a triangle.
Both multiply to more than the original row. -/
theorem reciprocal_four_source_short_pair_product {a b c d N : ℕ}
    (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ N)
    (hlo : N * N < a * b * c * d) (hhi : a * b * c * d < (N + 1) * (N + 1)) :
    a * b ≤ N ∧ a * c ≤ N ∧ N < b * d ∧ N < c * d ∧
    (a * b) * (a * c) * (if a * d ≤ N then a * d else b * c) > a * b * c * d := by
  have hsplit : ∀ {s t : ℕ}, s * t = a * b * c * d →
      (s ≤ N ∧ N < t) ∨ (t ≤ N ∧ N < s) := by
    intro s t he
    exact reciprocal_shell_complement_short (he ▸ hlo) (he ▸ hhi)
  have habcd := hsplit (s := a * b) (t := c * d) (by ring)
  have hacbd := hsplit (s := a * c) (t := b * d) (by ring)
  have habcd' : a * b ≤ N ∧ N < c * d :=
    habcd.elim id fun h => False.elim
      ((not_lt_of_ge ((Nat.mul_le_mul (hab.trans hbc) (hbc.trans hcd)).trans h.1)) h.2)
  have hacbd' : a * c ≤ N ∧ N < b * d :=
    hacbd.elim id fun h => False.elim
      ((not_lt_of_ge ((Nat.mul_le_mul hab hcd).trans h.1)) h.2)
  refine ⟨habcd'.1, hacbd'.1, hacbd'.2, habcd'.2, ?_⟩
  by_cases h : a * d ≤ N
  · rw [ite_eq_left h]
    calc
      a * b * c * d < a * (a * (a * b * c * d)) := by
        have hx : 0 < a * b * c * d := (Nat.zero_le _).trans_lt hlo
        have ht : a * b * c * d < a * (a * b * c * d) := by
          simpa using Nat.mul_lt_mul_of_pos_right ha hx
        exact ht.trans (by
          simpa using Nat.mul_lt_mul_of_pos_right ha (Nat.mul_pos (lt_trans Nat.zero_lt_one ha) hx))
      _ = a * b * (a * c) * (a * d) := by ring
  · rw [ite_eq_right h]
    have hbig : d < a * b * c := lt_of_not_ge fun hh =>
      (not_lt_of_ge (Nat.mul_le_mul (hh.trans hd) hd)) hlo
    have hcpos : 0 < a * b * c := (Nat.zero_le d).trans_lt hbig
    calc
      a * b * c * d < (a * b * c) * (a * b * c) := Nat.mul_lt_mul_of_pos_left hbig hcpos
      _ = a * b * (a * c) * (b * c) := by ring

theorem reciprocal_shell_five_nearest_sources {P : Finset ℕ} {N a p : ℕ}
    (ha : 2 ≤ a) (hp : p ∈ P) (hap : a < p) (hleast : ∀ q ∈ P, a ≤ q)
    (hcount : 5 ≤ P.card) (hwall : N * N < a ^ 5) :
    N * (N + 2) < ∏ q ∈ P, q := by
  have hsmall : 2 * N < a ^ 4 := by
    by_contra! h
    have hl := Nat.pow_le_pow_left h 2
    have hthree : 4 ≤ a ^ 3 := (by norm_num : 4 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left ha 3)
    have hg : (2 * N) ^ 2 < (a ^ 4) ^ 2 := by
      calc
        (2 * N) ^ 2 = 4 * (N * N) := by ring
        _ < 4 * a ^ 5 := Nat.mul_lt_mul_of_pos_left hwall (by norm_num)
        _ ≤ a ^ 3 * a ^ 5 := Nat.mul_le_mul_right (a ^ 5) hthree
        _ = (a ^ 4) ^ 2 := by rw [← pow_add, ← pow_mul]
    exact (not_lt_of_ge hl) hg
  have hcnt : 4 ≤ (P.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    exact Nat.le_sub_of_add_le hcount
  have hprod : a ^ 4 ≤ ∏ q ∈ P.erase p, q := by
    apply (Nat.pow_le_pow_right ((by norm_num : 0 < 2).trans_le ha) hcnt).trans
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun q hq => hleast q (Finset.mem_of_mem_erase hq)
  calc
    N * (N + 2) = N * N + 2 * N := by ring
    _ < a ^ 5 + a ^ 4 := Nat.add_lt_add hwall hsmall
    _ = (a + 1) * a ^ 4 := by ring
    _ ≤ p * (∏ q ∈ P.erase p, q) := Nat.mul_le_mul (Nat.succ_le_of_lt hap) hprod
    _ = ∏ q ∈ P, q := Finset.mul_prod_erase P id hp

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
