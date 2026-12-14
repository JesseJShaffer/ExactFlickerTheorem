module

public import ReciprocalPairCollar

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Read the complement's sign at each short divisor of the placed cofactor. -/
def shortReciprocalRead (A : Finset ℕ) (B : ℕ) : ℚ :=
  ∑ t ∈ A.powerset, (-1 : ℚ) ^ (A \ t).card * (if (∏ p ∈ t, p) ≤ B then 1 else 0)

theorem short_reciprocal_read_sign (A : Finset ℕ) (B : ℕ) :
    shortReciprocalRead A B = (-1 : ℚ) ^ A.card * fullShadowLow A B := by
  unfold shortReciprocalRead fullShadowLow shadowDivisorWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hc : (A \ t).card + t.card = A.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht)
  have hsq : (-1 : ℚ) ^ t.card * (-1 : ℚ) ^ t.card = 1 := by
    rw [← mul_pow]
    norm_num
  have hsign : (-1 : ℚ) ^ A.card * (-1 : ℚ) ^ t.card = (-1 : ℚ) ^ (A \ t).card := by
    calc
      _ = (-1 : ℚ) ^ (A \ t).card * ((-1 : ℚ) ^ t.card * (-1 : ℚ) ^ t.card) := by
        rw [← hc, pow_add, mul_assoc]
      _ = _ := by rw [hsq, mul_one]
  rw [← mul_assoc, hsign]

/-- The two short reads keep the marked divisor and its reciprocal sign
on the same physical pivot. -/
theorem paired_read_eq_neg_short_reads {A : Finset ℕ} {q N : ℕ}
    (hA : A.Nonempty) (hq : 0 < q)
    (hlo : N * N < q * (∏ p ∈ A, p))
    (hhi : q * (∏ p ∈ A, p) < (N + 1) * (N + 1)) :
    pairedFrontierRead A N = -fullShadowLow A (N / q) - shortReciprocalRead A (N / q) := by
  rw [reciprocal_pivot_short_fold hA hq hlo hhi, short_reciprocal_read_sign]
  ring

theorem paired_read_zero_with_large_cofactor_source {A : Finset ℕ} {N p : ℕ}
    (hp : p ∈ A) (hbig : N < p) (hpos : ∀ r ∈ A, 1 ≤ r) :
    pairedFrontierRead A N = 0 := by
  have hlarge {t : Finset ℕ} (hsub : t ⊆ A) (hpt : p ∈ t) :
      N < ∏ r ∈ t, r := by
    apply hbig.trans_le
    simpa using Finset.prod_le_prod_of_subset_of_one_le
      (f := fun r : ℕ => r) (Finset.singleton_subset_iff.mpr hpt)
      (fun r hr _ => hpos r (hsub hr))
  unfold pairedFrontierRead
  refine Finset.sum_eq_zero fun t ht => ?_
  by_cases hpt : p ∈ t
  · simp [not_le_of_gt (hlarge (Finset.mem_powerset.mp ht) hpt)]
  · have hr : p ∈ A \ t := Finset.mem_sdiff.mpr ⟨hp, hpt⟩
    simp [not_le_of_gt (hlarge Finset.sdiff_subset hr)]

/-- A short divisor carries its exact complementary factor above the cut. -/
theorem short_read_cofactor_at_address {A t : Finset ℕ} {q N x : ℕ}
    (ht : t ⊆ A) (hq : 0 < q) (hpos : ∀ p ∈ A, 0 < p)
    (hx : x = q * (∏ p ∈ A, p)) (hlo : N * N < x)
    (hshort : (∏ p ∈ t, p) ≤ N / q) :
    let m := q * (∏ p ∈ t, p)
    x / m = (∏ p ∈ A \ t, p) ∧ x % m = 0 ∧ N < x / m := by
  let d := ∏ p ∈ t, p
  let e := ∏ p ∈ A \ t, p
  have hprod : q * d * e = x := by
    rw [hx, mul_assoc, mul_comm d e, Finset.prod_sdiff ht]
  have hd : 0 < d := Finset.prod_pos fun p hp => hpos p (ht hp)
  have hmark : 0 < q * d := Nat.mul_pos hq hd
  have hfloor : x / (q * d) = e := by
    rw [← hprod, Nat.mul_div_cancel_left _ hmark]
  have hrem : x % (q * d) = 0 :=
    Nat.mod_eq_zero_of_dvd (hprod ▸ dvd_mul_right (q * d) e)
  change d ≤ N / q at hshort
  have hclip : q * d ≤ N := (mul_comm d q) ▸ (Nat.le_div_iff_mul_le hq).mp hshort
  have hlong : N < e := by
    by_contra! h
    exact (not_le_of_gt hlo) (hprod ▸ Nat.mul_le_mul hclip h)
  exact ⟨hfloor, hrem, hfloor.symm ▸ hlong⟩

/-- The marked larger prime of a short divisor is unique. -/
theorem short_divisor_large_prime_unique {N m q r : ℕ}
    (hm : 0 < m) (hshort : m ≤ N) (hq : q.Prime) (hr : r.Prime)
    (hqbig : N < q * q) (hrbig : N < r * r) (hqd : q ∣ m) (hrd : r ∣ m) :
    q = r := by
  by_contra hne
  have hco : q.Coprime r := hq.coprime_iff_not_dvd.mpr
    fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)
  have hcap := (Nat.le_of_dvd hm (hco.mul_dvd_of_dvd_of_dvd hqd hrd)).trans hshort
  rcases le_total q r with h | h
  · exact (not_lt_of_ge hcap) (hqbig.trans_le (Nat.mul_le_mul_left q h))
  · exact (not_lt_of_ge hcap) (hrbig.trans_le (Nat.mul_le_mul_right r h))

/-- The sign of a marked short divisor factors through its full support. -/
theorem short_mark_sign_factors {S T : Finset ℕ} (hsub : T ⊆ S) (w : ℕ → ℚ) :
    (∑ q ∈ T, w q * (-1 : ℚ) ^ (S.erase q).card) =
      -((-1 : ℚ) ^ S.card) * ∑ q ∈ T, w q := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hcard : (S.erase q).card + 1 = S.card := by
    rw [Finset.card_erase_of_mem (hsub hq), Nat.sub_add_cancel]
    exact Finset.one_le_card.mpr ⟨q, hsub hq⟩
  rw [← hcard, pow_succ]
  ring

/-- The exact quotient threshold for a cofactor whose smallest source
can be different at each pivot. -/
theorem cofactor_terminal_cutoff {q N Z : ℕ} (hq : 0 < q) :
    N + 2 ≤ q * (max Z ((N + 1) / q) + 1) := by
  have hstep : N + 2 ≤ q * ((N + 1) / q + 1) := by
    have hmod := Nat.mod_lt (N + 1) hq
    have hdecomp := Nat.div_add_mod (N + 1) q
    apply Nat.succ_le_of_lt
    simpa only [Nat.mul_add, mul_one, hdecomp] using
      Nat.add_lt_add_left hmod (q * ((N + 1) / q))
  exact hstep.trans (Nat.mul_le_mul_left q
    (Nat.succ_le_succ (le_max_right Z ((N + 1) / q))))

theorem adaptive_terminal_paired_read {A : Finset ℕ} {q N Z : ℕ}
    (hA : A.Nonempty) (hq : 0 < q) (hqN : q ≤ N)
    (hbank : ∀ p ∈ A, max Z ((N + 1) / q) < p)
    (hlo : N * N < q * (∏ p ∈ A, p)) (hhi : q * (∏ p ∈ A, p) ≤ N * (N + 2)) :
    pairedFrontierRead A N = -(1 + (-1 : ℚ) ^ A.card) :=
  terminal_pivot_paired_score hA hqN hbank (cofactor_terminal_cutoff hq) hlo hhi

/-- At least two cofactor labels keep every one of them below the square cut. -/
theorem adaptive_terminal_proper_labels {A : Finset ℕ} {q N Z : ℕ} (hq : 0 < q)
    (hcard : 1 < A.card) (hbank : ∀ p ∈ A, max Z ((N + 1) / q) < p)
    (hhi : q * (∏ p ∈ A, p) ≤ N * (N + 2)) :
    ∀ p ∈ A, p ≤ N := by
  intro p hp
  have hmore : (A.erase p).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hp]
    exact Nat.sub_pos_of_lt hcard
  obtain ⟨r, hr⟩ := hmore
  have hd : {p, r} ⊆ A := Finset.insert_subset hp
    (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hr))
  have hpr : p * r ≤ ∏ t ∈ A, t := by
    simpa only [Finset.prod_pair (Finset.ne_of_mem_erase hr).symm] using
      (Finset.prod_le_prod_of_subset_of_one_le (f := fun t : ℕ => t) hd (fun t ht _ =>
        Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hbank t ht))))
  have hqr : N + 2 ≤ q * r := (cofactor_terminal_cutoff (Z := Z) hq).trans
    (Nat.mul_le_mul_left q (Nat.succ_le_of_lt (hbank r (Finset.mem_of_mem_erase hr))))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < N + 2)
  calc
    (N + 2) * p ≤ q * r * p := Nat.mul_le_mul_right p hqr
    _ = q * (p * r) := by ring
    _ ≤ N * (N + 2) := (Nat.mul_le_mul_left q hpr).trans hhi
    _ = (N + 2) * N := Nat.mul_comm _ _

/-- Choosing the larger of the two marked coordinates leaves level
above twice the common head throughout the short-product triangle. -/
theorem short_read_two_axis_level {g d : ℚ} (hshort : g + d ≤ 1) :
    (123 : ℚ) / 1000 ≤ (499 : ℚ) / 500 + max g d / 4 - (g + d) := by
  have hg : g ≤ max g d := le_max_left _ _
  have hd : d ≤ max g d := le_max_right _ _
  linarith

/-- The harmonic cut at the three-quarter power of the selected
axis controls both the tail and the four low frequency terms. -/
theorem short_read_adaptive_frequency_reserves {p c : ℚ}
    (hp : 0 < p) (hP : p < 1) (hc : c ≤ (499 : ℚ) / 500 + p / 4) :
    3 * p / 4 < p ∧ 2 * c - 2 - 3 * p / 4 < 0 ∧
      1 / 3 + 2 * c / 3 - p / 6 < 1 ∧ c - p / 2 < 1 ∧
      (1 + p) / 2 < 1 ∧ c - 1 / 2 < 1 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
