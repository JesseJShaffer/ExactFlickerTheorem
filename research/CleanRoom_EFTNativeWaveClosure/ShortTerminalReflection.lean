module

public import TerminalStrikeBoundary
public import TriprimeWavePayment

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)

@[expose] public section

/-- Additive labels on opposite sides of each short terminal divisor. -/
def shortTerminalContrast (T : Finset ℕ) (B : ℕ) (z : ℕ → ℚ) : ℚ :=
  ∑ t ∈ T.powerset, ((-1 : ℚ)^t.card * (if (∏ p ∈ t, p) ≤ B then 1 else 0)) *
    ((∑ p ∈ T, z p) - 2 * ∑ p ∈ t, z p)

private theorem erase_low_as_mask {T : Finset ℕ} (B p : ℕ) :
    fullShadowLow (T.erase p) B =
      ∑ t ∈ T.powerset, if p ∉ t then
        ((-1 : ℚ)^t.card * (if (∏ a ∈ t, a) ≤ B then 1 else 0)) else 0 := by
  have hf : T.powerset.filter (fun t => p ∉ t) = (T.erase p).powerset := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨hs,hn⟩ a ha
      exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ ha),hs ha⟩
    · intro h
      exact ⟨h.trans (Finset.erase_subset _ _),fun hp => Finset.notMem_erase p T (h hp)⟩
  rw [← Finset.sum_filter,hf]
  rfl

/-- Each physical label sees twice its erased face minus the full read. -/
theorem short_terminal_label_swap (T : Finset ℕ) (B : ℕ) (z : ℕ → ℚ) :
    shortTerminalContrast T B z =
      ∑ p ∈ T, z p * (2 * fullShadowLow (T.erase p) B - fullShadowLow T B) := by
  unfold shortTerminalContrast
  simp only [erase_low_as_mask]
  simp only [fullShadowLow,shadowDivisorWeight,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hf : T.filter (fun p => p ∈ t) = t := by
    ext p
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun h => Finset.mem_powerset.mp ht h)
  conv_lhs => rhs; rhs; rw [← hf,Finset.sum_filter]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ t <;> simp only [hp,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> ring

private theorem odd_peel_data {T : Finset ℕ} {p : ℕ}
    (hp : p ∈ T) (ht : 1 < T.card) (ho : Odd T.card) :
    (T.erase p).Nonempty ∧ Even (T.erase p).card := by
  obtain ⟨s,hs⟩ := ho
  rw [← Finset.card_pos,Finset.card_erase_of_mem hp]
  exact ⟨Nat.sub_pos_of_lt ht,by rw [hs,Nat.add_sub_cancel_right,two_mul]; exact ⟨s,rfl⟩⟩

/-- All odd composite depths cancel for every price, label by label. -/
theorem odd_terminal_contrast_vanish {T : Finset ℕ} {B : ℕ}
    (ht : 1 < T.card) (ho : Odd T.card)
    (hl : B*B < ∏ p ∈ T, p) (hu : (∏ p ∈ T, p) < (B+1)*(B+1))
    (z : ℕ → ℚ) : shortTerminalContrast T B z = 0 := by
  rw [short_terminal_label_swap]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hn,he⟩ := odd_peel_data hp ht ho
  rw [odd_full_shadow_midpoint_peel hp hn he hl hu,sub_self,mul_zero]

private theorem singleton_short_pair {u B : ℕ} (hb : 1 ≤ B) (hl : B*B < u)
    (z : ℕ → ℚ) :
    fullShadowLow {u} B = 1 ∧ shortTerminalContrast {u} B z = z u := by
  have hn : ¬ u ≤ B := by nlinarith
  rw [short_terminal_label_swap]
  have hu : fullShadowLow {u} B = 1 := by
    rw [fullShadowLow,shadow_divisor_weight_pivot (Finset.mem_singleton_self u)]
    simp [shadowDivisorWeight,hb,hn]
  simp [hu,show fullShadowLow ∅ B = 1 by simp [fullShadowLow,shadowDivisorWeight,hb]]
  ring

private theorem terminal_many {u : ℕ} (hs : Squarefree u) (hu : 1 < u) (hc : ¬ u.Prime) :
    1 < u.primeFactors.card := by
  have hh := Nat.prod_primeFactors_of_squarefree hs
  have hn : 0 < u.primeFactors.card := by
    apply Finset.card_pos.mpr
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.prod_empty] at hh
    exact hu.ne hh
  apply lt_of_le_of_ne hn
  intro he
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp he.symm
  have hp := Nat.prime_of_mem_primeFactors (show a ∈ u.primeFactors by simp [ha])
  rw [ha,Finset.prod_singleton] at hh
  exact hc (hh ▸ hp)

/-- The short contrast and short shadow give a parity-free prime read. -/
theorem short_terminal_prime_projection {u B : ℕ} (hs : Squarefree u)
    (hb : 1 ≤ B) (hl : B*B < u) (hu : u < (B+1)*(B+1))
    (z : ℕ → ℚ) :
    fullShadowLow u.primeFactors B * shortTerminalContrast u.primeFactors B z =
      if u.Prime then z u else 0 := by
  by_cases hp : u.Prime
  · obtain ⟨ha,hb'⟩ := singleton_short_pair hb hl z
    rw [hp.primeFactors,ha,hb',ite_eq_left hp,one_mul]
  rw [ite_eq_right hp]
  have ht := terminal_many hs (by nlinarith) hp
  have he := Nat.prod_primeFactors_of_squarefree hs
  rcases Nat.even_or_odd u.primeFactors.card with hev | ho
  · rw [even_full_shadow_square_midpoint (Finset.card_pos.mp (Nat.zero_lt_of_lt ht))
      hev (hl.trans_eq he.symm) (he.trans_lt hu),zero_mul]
  · rw [odd_terminal_contrast_vanish ht ho (hl.trans_eq he.symm) (he.trans_lt hu),mul_zero]

/-- The masked sum on the near side of p uses only physical products p*d ≤ N. -/
def reciprocalLabelRead (S : Finset ℕ) (N p : ℕ) : ℚ :=
  fullShadowLow (S.erase p) (N/p)

theorem reciprocal_label_split {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (hp0 : 0 < p) (N : ℕ) :
    fullShadowLow S N = fullShadowLow (S.erase p) N - reciprocalLabelRead S N p := by
  rw [fullShadowLow,shadow_divisor_weight_pivot hp,reciprocalLabelRead,
    fullShadowLow,fullShadowLow]
  simp only [shadowDivisorWeight,Nat.le_div_iff_mul_le hp0,
    mul_sub,Finset.sum_sub_distrib,mul_comm p]

theorem odd_reciprocal_label {S : Finset ℕ} {N p : ℕ} (hp : p ∈ S) (hp0 : 0 < p)
    (ht : 1 < S.card) (ho : Odd S.card)
    (hl : N*N < ∏ a ∈ S, a) (hu : (∏ a ∈ S, a) < (N+1)*(N+1)) :
    -fullShadowLow S N / 2 = reciprocalLabelRead S N p := by
  obtain ⟨hn,he⟩ := odd_peel_data hp ht ho
  linarith only [reciprocal_label_split hp hp0 N,odd_full_shadow_midpoint_peel hp hn he hl hu]

theorem reciprocal_clear_read {A : Finset ℕ} {N p : ℕ} (hp : 0 < p) (hpn : p ≤ N)
    (h : ∀ a ∈ A, N < p*a) : fullShadowLow A (N/p) = 1 := by
  have h1 : 1 ≤ N/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hpn)
  rw [fullShadowLow,shadowDivisorWeight,Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · simp [h1]
  intro t ht hne
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hs := Finset.mem_powerset.mp ht
  have hpos : 0 < ∏ i ∈ t, i := Finset.prod_pos fun i hi => by
    by_contra! hn
    have hh := h i (hs hi)
    simp [Nat.eq_zero_of_le_zero hn] at hh
  have hle := Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id ha)
  have hgt : ¬ (∏ i ∈ t, i) ≤ N/p := by
    intro hq
    have hk := (Nat.le_div_iff_mul_le hp).mp (hle.trans hq)
    exact (h a (hs ha)).not_ge (by rwa [mul_comm])
  rw [ite_eq_right hgt,mul_zero]

/-- On both banks every fixed prime times a prime terminal is long.
The ambient shadow performs the even-rank cancellation for free. -/
theorem bank_contrast_projection {A : Finset ℕ} {N B u : ℕ}
    (ha : A.Nonempty) (he : Even A.card) (hd : Disjoint A u.primeFactors)
    (hs : Squarefree u) (hb : 1 ≤ B) (hl : B*B < u) (hu : u < (B+1)*(B+1))
    (hn : u ≤ N) (hpair : ∀ a ∈ A, N < u*a)
    (hL : N*N < ∏ p ∈ A ∪ u.primeFactors, p)
    (hU : (∏ p ∈ A ∪ u.primeFactors, p) < (N+1)*(N+1)) (z : ℕ → ℚ) :
    (-fullShadowLow (A ∪ u.primeFactors) N / 2) * shortTerminalContrast u.primeFactors B z =
      if u.Prime then z u else 0 := by
  have hc := Finset.card_union_of_disjoint hd
  have hm : (A ∪ u.primeFactors).Nonempty := ha.mono Finset.subset_union_left
  by_cases hp : u.Prime
  · have hm' : u ∈ A ∪ u.primeFactors := Finset.mem_union_right _ (by simp [hp.primeFactors])
    have he' : Odd (A ∪ u.primeFactors).card := by
      rw [hc,hp.primeFactors,Finset.card_singleton]
      obtain ⟨k,hk⟩ := he
      exact ⟨k,by rw [two_mul,hk]⟩
    have hs' : 1 < (A ∪ u.primeFactors).card := by
      rw [hc,hp.primeFactors,Finset.card_singleton]; exact Nat.succ_lt_succ (Finset.card_pos.mpr ha)
    have hn' : u ∉ A := fun h => Finset.disjoint_left.mp hd h (by simp [hp.primeFactors])
    have her : (A ∪ u.primeFactors).erase u = A := by
      rw [hp.primeFactors,Finset.union_comm,Finset.singleton_union,Finset.erase_insert hn']
    rw [odd_reciprocal_label hm' hp.pos hs' he' hL hU,reciprocalLabelRead,her,
      reciprocal_clear_read hp.pos hn hpair,hp.primeFactors,(singleton_short_pair hb hl z).2,
      one_mul,ite_eq_left hp]
  rw [ite_eq_right hp]
  rcases Nat.even_or_odd u.primeFactors.card with hev|ho
  · have hh : Even (A ∪ u.primeFactors).card := hc.symm ▸ he.add hev
    rw [even_full_shadow_square_midpoint hm hh hL hU,neg_zero,zero_div,zero_mul]
  · have ht := terminal_many hs (by nlinarith) hp
    have hx := Nat.prod_primeFactors_of_squarefree hs
    rw [odd_terminal_contrast_vanish ht ho (hl.trans_eq hx.symm) (hx.trans_lt hu),mul_zero]

/-- Lift a short terminal product to the original wave and its exact quotient. -/
theorem terminal_contrast_grid {W t r K d v B : ℕ}
    (hk : 1 ≤ K) (hd : 1 ≤ d) (hx : W*t+r = K*(d*v))
    (hc : d ≤ B) (hl : B*B < d*v) :
    bPulse (K*d) (W*t) r = 1 ∧ (W*t+r)/(K*d) = v ∧ (W*t+r)%(K*d) = 0 ∧
    B < v ∧ K*d*(K*d) < K*(W*t+r) := by
  have h0 : B < v := lt_of_not_ge (fun hn => hl.not_ge (Nat.mul_le_mul hc hn))
  have hm := Nat.mul_pos hk hd
  rw [← mul_assoc] at hx
  have h1 : 1 ≤ W*t+r := hx.symm ▸ Nat.mul_pos hm (Nat.zero_lt_of_lt h0)
  rw [bPulse_eq_one_iff_dvd hm h1,hx]
  refine ⟨dvd_mul_right _ _,Nat.mul_div_cancel_left _ hm,Nat.mul_mod_right _ _,h0,?_⟩
  rw [show K*(K*d*v) = K*d*(K*v) by ring]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (hc.trans_lt h0) hk) hm

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
