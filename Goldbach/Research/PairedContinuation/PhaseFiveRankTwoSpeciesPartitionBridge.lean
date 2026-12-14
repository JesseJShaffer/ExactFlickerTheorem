module
public import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.NormNum.Prime
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseFiveRankTwoSpeciesPartitionBridge
set_option autoImplicit false
open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
  (actualProperSources repeatedTriprimePred mem_actualProperSources_iff
   actualProperSources_two_factors actual_rank_two_iff_repeated_triprime)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (primeDivisorSupport mem_primeDivisorSupport_iff)
@[expose] public section
/-!
# `29-M1c1` — Phase 5 Multi-Face Binomial Shift & `Q₂` Physical Species Partition Bridge
Pure discrete `ℕ / ℤ` bridge (`LAW-4` / `LAW-5` clean) promoting `geodeFaceCount`, `geodeMoment`,
`multiFaceCoeff`, `multi_face_row`, the constructive `Q₂` physical species partition
(`geode_Q2_physical_species_partition`), and the `106913` fourth-root horizon distinction.
-/
/-! ## Section 1 — Geode Moments, Face Counts & Multi-Face Binomial Shift Engine -/
def geodeFaceCount {α : Type*} (C : Finset α) (rank : α → ℕ) (j : ℕ) : ℤ := ∑ x ∈ C, if rank x = j then (1 : ℤ) else 0
def geodeMoment {α : Type*} (C : Finset α) (rank : α → ℕ) (k : ℕ) : ℤ := ∑ x ∈ C, ((rank x).choose k : ℤ)
def multiFaceCoeff (d h k : ℕ) : ℤ := ((d - k).choose (h + 1) : ℤ) + (k : ℤ) * ((d - k).choose h : ℤ)
def geodeShiftTransform (d m r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((d - k).choose m : ℤ)
private theorem sub_succ_eq {d k : ℕ} (h : k + 1 ≤ d) : d - (k + 1) = d - 1 - k := by
  linarith [Nat.sub_add_cancel h, Nat.sub_add_cancel (Nat.le_sub_one_of_lt (by linarith : k < d)), Nat.sub_add_cancel (by linarith : 1 ≤ d)]
private theorem sub_eq_sub_succ_add_one {a b : ℕ} (h : b + 1 ≤ a) : a - b = a - (b + 1) + 1 := by
  linarith [Nat.sub_add_cancel (by linarith : b ≤ a), Nat.sub_add_cancel h]

/-- One-step Pascal recurrence for the finite signed binomial shift transform. -/
theorem geode_shift_transform_succ (d m r : ℕ) (hdr : r + 1 ≤ d) :
    geodeShiftTransform d m (r + 1) = geodeShiftTransform d m r - geodeShiftTransform (d - 1) m r := by
  unfold geodeShiftTransform
  rw [Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, Nat.sub_zero]
  have hsplit : (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (k + 1) * ((r + 1).choose (k + 1) : ℤ) * ((d - (k + 1)).choose m : ℤ)) =
      (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (k + 1) * (r.choose (k + 1) : ℤ) * ((d - (k + 1)).choose m : ℤ)) -
      (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((d - 1 - k).choose m : ℤ)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk => ?_
    have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [Nat.choose_succ_succ, Nat.cast_add, sub_succ_eq (by linarith : k + 1 ≤ d), pow_succ]; ring
  have htail : (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (k + 1) * (r.choose (k + 1) : ℤ) * ((d - (k + 1)).choose m : ℤ)) +
      (d.choose m : ℤ) = ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((d - k).choose m : ℤ) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hc := (Finset.sum_range_succ' (fun k => (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((d - k).choose m : ℤ)) r).symm
    simpa only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] using hc
  rw [hsplit]; linarith [htail]

/-- Closed form of the finite signed binomial shift transform. -/
theorem geode_shift_transform_closed (m r : ℕ) :
    ∀ d, r ≤ d → geodeShiftTransform d m r = if r ≤ m then ((d - r).choose (m - r) : ℤ) else 0 := by
  induction r with
  | zero => intro d _; simp [geodeShiftTransform]
  | succ r ih =>
    intro d hdr; have hd1 : r ≤ d - 1 := Nat.le_sub_one_of_lt (by linarith : r < d)
    rw [geode_shift_transform_succ d m r hdr, ih d (by linarith), ih (d - 1) hd1]
    by_cases hsm : r + 1 ≤ m
    · have hm : r ≤ m := by linarith
      simp only [hsm, hm, ↓reduceIte]
      have e2 : d - (r + 1) = d - 1 - r := sub_succ_eq hdr
      have e0 : d - r = d - 1 - r + 1 := by rw [← e2]; exact sub_eq_sub_succ_add_one hdr
      rw [e0, sub_eq_sub_succ_add_one hsm, Nat.choose_succ_succ]; simp only [e2, Nat.cast_add]; ring
    · by_cases hm : r ≤ m
      · have hmr : r = m := by linarith
        subst m; simp
      · simp [hm, hsm]

/-- Weighted finite signed binomial shift transform. -/
theorem geode_weighted_shift_transform (d h r : ℕ) (hdr : r ≤ d) :
    (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (r.choose k : ℤ) * (k : ℤ) * ((d - k).choose h : ℤ)) =
      if 1 ≤ r ∧ r ≤ h + 1 then -(r : ℤ) * ((d - r).choose (h + 1 - r) : ℤ) else 0 := by
  cases r with
  | zero => simp
  | succ n =>
    have hn : n ≤ d - 1 := Nat.le_sub_one_of_lt (by linarith : n < d)
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    have terms : (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ) *
        ((k : ℤ) + 1) * ((d - (k + 1)).choose h : ℤ)) = -((n : ℤ) + 1) * geodeShiftTransform (d - 1) h n := by
      unfold geodeShiftTransform; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      have kr : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hm := Nat.choose_mul (n := n + 1) (k := k + 1) (s := 1) (by linarith : 1 ≤ k + 1)
      simp only [Nat.choose_one_right, Nat.add_sub_cancel_right] at hm
      have casted : ((n + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1) = ((n : ℤ) + 1) * (n.choose k : ℤ) := by exact_mod_cast hm
      rw [sub_succ_eq (by linarith : k + 1 ≤ d), pow_succ]
      calc _ = -((-1 : ℤ) ^ k) * (((n + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1)) * ((d - 1 - k).choose h : ℤ) := by ring
        _ = _ := by rw [casted]; ring
    rw [terms, geode_shift_transform_closed h n (d - 1) hn]
    by_cases hrh : n + 1 ≤ h + 1
    · have nh : n ≤ h := by linarith
      simp [hrh, nh, sub_succ_eq hdr, show h + 1 - (n + 1) = h - n by linarith [Nat.sub_add_cancel hrh, Nat.sub_add_cancel nh]]
    · simp [hrh, show ¬ n ≤ h by linarith]

/-- Combined multi-face binomial transform identity. -/
theorem multi_face_transform (d h r : ℕ) (hdr : r ≤ d) :
    (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (r.choose k : ℤ) * multiFaceCoeff d h k) =
    if r = 0 then (d.choose (h + 1) : ℤ)
    else if r ≤ h + 1 then -((r - 1 : ℕ) : ℤ) * ((d - r).choose (h + 1 - r) : ℤ) else 0 := by
  have split : (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (r.choose k : ℤ) * multiFaceCoeff d h k) =
      geodeShiftTransform d (h + 1) r +
      (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (r.choose k : ℤ) * (k : ℤ) * ((d - k).choose h : ℤ)) := by
    unfold geodeShiftTransform; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [multiFaceCoeff]; ring
  rw [split, geode_shift_transform_closed (h + 1) r d hdr, geode_weighted_shift_transform d h r hdr]
  by_cases r0 : r = 0
  · subst r; simp
  · by_cases rh : r ≤ h + 1
    · have rp : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr r0
      simp only [r0, rh, rp, and_self, ↓reduceIte]
      have cast : (r : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast (Nat.sub_add_cancel rp).symm
      rw [cast]; ring
    · simp [r0, rh]
/-- Vanishing of `multiFaceCoeff d h k` above the moment cutoff `k > d - h`. -/
theorem multi_face_coeff_vanishes (d h k : ℕ) (hhd : h ≤ d) (hk : d - h < k) (hkd : k ≤ d) : multiFaceCoeff d h k = 0 := by
  have hsub : d - k < h := by linarith [Nat.sub_add_cancel hkd, Nat.sub_add_cancel hhd]
  simp [multiFaceCoeff, Nat.choose_eq_zero_of_lt hsub, Nat.choose_eq_zero_of_lt (by linarith : d - k < h + 1)]
private theorem truncated_rank_sum {d r : ℕ} (hdr : r ≤ d) (f : ℕ → ℤ) (zero : ∀ k, r < k → f k = 0) :
    (∑ k ∈ Finset.range (d + 1), f k) = ∑ k ∈ Finset.range (r + 1), f k := by
  have hsplit := Finset.sum_range_add_sum_Ico f (Nat.succ_le_succ hdr)
  have htail : (∑ k ∈ Finset.Ico (r + 1) (d + 1), f k) = 0 :=
    Finset.sum_eq_zero fun k hk => zero k (lt_of_lt_of_le (Nat.lt_succ_self r) (Finset.mem_Ico.mp hk).1)
  rw [htail, add_zero] at hsplit; exact hsplit.symm

/-- Universal multi-face row identity eliminating the top `h` moments. -/
theorem multi_face_row (d h r : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h) (hhd : h < d) (hr : r ≤ d) :
    (d.choose (h + 1) : ℤ) * (if r = 0 then 1 else 0) =
      (∑ k ∈ Finset.range (d - h + 1), (-1 : ℤ) ^ k * multiFaceCoeff d h k * (r.choose k : ℤ)) +
      (∑ j ∈ Finset.Icc 2 (h + 1), ((j - 1 : ℕ) : ℤ) * ((d - j).choose (h + 1 - j) : ℤ) * (if r = j then 1 else 0)) := by
  have _ := hd; have _ := hh
  let f : ℕ → ℤ := fun k => (-1 : ℤ) ^ k * multiFaceCoeff d h k * (r.choose k : ℤ)
  have hsplit := Finset.sum_range_add_sum_Ico f (by linarith [Nat.sub_le d h] : d - h + 1 ≤ d + 1)
  have htail : (∑ k ∈ Finset.Ico (d - h + 1) (d + 1), f k) = 0 := Finset.sum_eq_zero fun k hk => by
    simp [f, multi_face_coeff_vanishes d h k (by linarith)
      (by linarith [(Finset.mem_Ico.mp hk).1]) (Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2)]
  have hfull : (∑ k ∈ Finset.range (d - h + 1), f k) = ∑ k ∈ Finset.range (r + 1), f k := by
    rw [htail, add_zero] at hsplit
    exact hsplit.trans (truncated_rank_sum hr f fun k hk => by simp [f, Nat.choose_eq_zero_of_lt hk])
  have hface : (∑ j ∈ Finset.Icc 2 (h + 1), ((j - 1 : ℕ) : ℤ) * ((d - j).choose (h + 1 - j) : ℤ) * (if r = j then 1 else 0)) =
      if 2 ≤ r ∧ r ≤ h + 1 then ((r - 1 : ℕ) : ℤ) * ((d - r).choose (h + 1 - r) : ℤ) else 0 := by
    by_cases hrIcc : r ∈ Finset.Icc 2 (h + 1)
    · rw [Finset.sum_eq_single r]
      · simp [Finset.mem_Icc.mp hrIcc]
      · intro j _ jne; simp [Ne.symm jne]
      · intro hnot; exact False.elim (hnot hrIcc)
    · rw [ite_eq_right (fun h' => hrIcc (Finset.mem_Icc.mpr h'))]
      exact Finset.sum_eq_zero fun j hj => by simp [show r ≠ j by intro eq; subst eq; exact hrIcc hj]
  have hsum : (∑ k ∈ Finset.range (r + 1), f k) = if r = 0 then (d.choose (h + 1) : ℤ)
      else if r ≤ h + 1 then -((r - 1 : ℕ) : ℤ) * ((d - r).choose (h + 1 - r) : ℤ) else 0 := by
    simpa only [f, mul_assoc, mul_left_comm, mul_comm] using multi_face_transform d h r hr
  change (d.choose (h + 1) : ℤ) * (if r = 0 then 1 else 0) = (∑ k ∈ Finset.range (d - h + 1), f k) +
    (∑ j ∈ Finset.Icc 2 (h + 1), ((j - 1 : ℕ) : ℤ) * ((d - j).choose (h + 1 - j) : ℤ) * (if r = j then 1 else 0))
  rw [hfull, hsum, hface]
  by_cases r0 : r = 0
  · subst r; simp
  · by_cases r1 : r = 1
    · subst r; simp
    · have r2 : 2 ≤ r := by have pos : 0 < r := Nat.pos_of_ne_zero r0; by_contra! hh'; exact r1 (by linarith)
      by_cases hrh : r ≤ h + 1 <;> simp [r0, r2, hrh]

/-! ## Section 2 — Physical Rank-Two Species Dichotomy & `Q₂` Partition -/
def geodeSquareful (x : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p * p ∣ x
def geodePhysicalTriprime (x : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    p < q ∧ q < r ∧ x = p * q * r ∧ p * p ≤ x ∧ q * q ≤ x ∧ x < r * r

instance decGeodeSquareful (x : ℕ) : Decidable (geodeSquareful x) :=
  decidable_of_iff (x = 0 ∨ 0 < ((Finset.Icc 2 x).filter (fun p => p.Prime ∧ p * p ∣ x)).card) (by
    simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro (rfl | ⟨p, _, pp, hdvd⟩)
      · exact ⟨2, Nat.prime_two, dvd_zero _⟩
      · exact ⟨p, pp, hdvd⟩
    · rintro ⟨p, pp, hdvd⟩
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ⟨p, ⟨pp.two_le, (Nat.le_mul_of_pos_right p pp.pos).trans
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hdvd)⟩, pp, hdvd⟩)
instance decGeodePhysicalTriprime (x : ℕ) : Decidable (geodePhysicalTriprime x) :=
  decidable_of_iff (0 < ((Finset.Icc 2 x).filter (fun p => p.Prime ∧ p * p ≤ x ∧
      0 < ((Finset.Icc 2 x).filter (fun q => q.Prime ∧ p < q ∧ q * q ≤ x ∧
        0 < ((Finset.Icc 2 x).filter (fun r => r.Prime ∧ q < r ∧ x = p * q * r ∧ x < r * r)).card)).card)).card) (by
    simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨p, _, pp, hps, q, _, pq, hpq, hqs, r, _, pr, hqr, hxeq, hrs⟩ =>
      ⟨p, q, r, pp, pq, pr, hpq, hqr, hxeq, hps, hqs, hrs⟩,
      fun ⟨p, q, r, pp, pq, pr, hpq, hqr, hxeq, hps, hqs, hrs⟩ =>
      ⟨p, ⟨pp.two_le, ?_⟩, pp, hps, q, ⟨pq.two_le, ?_⟩, pq, hpq, hqs, r, ⟨pr.two_le, ?_⟩, pr, hqr, hxeq, hrs⟩⟩
    · rw [hxeq, mul_assoc]; exact Nat.le_mul_of_pos_right p (Nat.mul_pos pq.pos pr.pos)
    · rw [hxeq, mul_comm p q, mul_assoc]; exact Nat.le_mul_of_pos_right q (Nat.mul_pos pp.pos pr.pos)
    · rw [hxeq]; exact Nat.le_mul_of_pos_left r (Nat.mul_pos pp.pos pq.pos))
theorem geode_squareful_iff_factorization (x : ℕ) : geodeSquareful x ↔ ∃ p t : ℕ, p.Prime ∧ x = p * p * t :=
  ⟨fun ⟨p, pp, ⟨t, ht⟩⟩ => ⟨p, t, pp, ht⟩, fun ⟨p, t, pp, ht⟩ => ⟨p, pp, ⟨t, ht⟩⟩⟩
private theorem geode_nonproper_unique {x p q : ℕ} (hx : 1 ≤ x)
    (pp : p.Prime) (pq : q.Prime) (pd : p ∣ x) (qd : q ∣ x) (pnp : x < p * p) (qnp : x < q * q) : p = q := by
  by_contra different
  obtain ⟨t, hprod⟩ := ((Nat.coprime_primes pp pq).mpr different).mul_dvd_of_dvd_of_dvd pd qd
  have tpos : 0 < t := Nat.pos_of_ne_zero fun eq => by simp [eq] at hprod; linarith
  have prodle : p * q ≤ x := by rw [hprod]; nlinarith [pp.two_le, pq.two_le, tpos]
  rcases le_total p q with order | order <;> nlinarith [Nat.mul_le_mul_left p order, Nat.mul_le_mul_left q order]
private theorem geode_squarefree_rank_two_ordered_factors {x : ℕ}
    (hx : 2 ≤ x) (sq : Squarefree x) (rank : (actualProperSources x).card = 2) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ x = p * q * r := by
  have hx1 : 1 ≤ x := by linarith
  have support : primeDivisorSupport x = x.primeFactors := by
    ext p; rw [mem_primeDivisorSupport_iff hx1]; simp [Nat.mem_primeFactors, show x ≠ 0 by linarith]
  have card3 : x.primeFactors.card = 3 := by
    let bad := (primeDivisorSupport x).filter (fun p => ¬ p * p ≤ x)
    have cardbad : bad.card ≤ 1 := Finset.card_le_one_iff.mpr fun {p q} hp hq => by
      dsimp only [bad] at hp hq; obtain ⟨hps, hpn⟩ := Finset.mem_filter.mp hp; obtain ⟨hqs, hqn⟩ := Finset.mem_filter.mp hq
      obtain ⟨pp, pd⟩ := (mem_primeDivisorSupport_iff hx1).mp hps; obtain ⟨pq, qd⟩ := (mem_primeDivisorSupport_iff hx1).mp hqs
      exact geode_nonproper_unique hx1 pp pq pd qd (lt_of_not_ge hpn) (lt_of_not_ge hqn)
    have part := Finset.card_filter_add_card_filter_not (s := primeDivisorSupport x) (p := fun p => p * p ≤ x)
    change (actualProperSources x).card + bad.card = (primeDivisorSupport x).card at part
    have lower : 2 ≤ x.primeFactors.card := by rw [← support, ← rank]; exact Finset.card_filter_le _ _
    have upper : x.primeFactors.card ≤ 3 := by rw [← support]; linarith
    by_cases h2 : x.primeFactors.card = 2
    · obtain ⟨p, q, pq, pp, pr, prod⟩ := (Nat.squarefree_and_primeFactors_card_eq_two_iff x).mp ⟨sq, h2⟩
      have one : (actualProperSources x).card = 1 := by rw [← prod, actualProperSources_two_factors pp pr (Nat.le_of_lt pq)]; simp
      linarith
    · linarith [lt_of_le_of_ne lower (Ne.symm h2)]
  obtain ⟨a, b, c, ab, ac, bc, S⟩ := Finset.card_eq_three.mp card3
  have pa : a.Prime := Nat.prime_of_mem_primeFactors (n := x) (by rw [S]; simp)
  have pb : b.Prime := Nat.prime_of_mem_primeFactors (n := x) (by rw [S]; simp)
  have pc : c.Prime := Nat.prime_of_mem_primeFactors (n := x) (by rw [S]; simp)
  have prod : x = a * b * c := by rw [← Nat.prod_primeFactors_of_squarefree sq, S]; simp [ab, ac, bc, mul_assoc]
  rcases lt_or_gt_of_ne ab with hab | hba
  · rcases lt_or_gt_of_ne bc with hbc | hcb
    · exact ⟨a, b, c, pa, pb, pc, hab, hbc, prod⟩
    · rcases lt_or_gt_of_ne ac with hac | hca
      · exact ⟨a, c, b, pa, pc, pb, hac, hcb, by simpa [mul_comm, mul_left_comm, mul_assoc] using prod⟩
      · exact ⟨c, a, b, pc, pa, pb, hca, hab, by simpa [mul_comm, mul_left_comm, mul_assoc] using prod⟩
  · rcases lt_or_gt_of_ne ac with hac | hca
    · exact ⟨b, a, c, pb, pa, pc, hba, hac, by simpa [mul_comm, mul_left_comm, mul_assoc] using prod⟩
    · rcases lt_or_gt_of_ne bc with hbc | hcb
      · exact ⟨b, c, a, pb, pc, pa, hbc, hca, by simpa [mul_comm, mul_left_comm, mul_assoc] using prod⟩
      · exact ⟨c, b, a, pc, pb, pa, hcb, hba, by simpa [mul_comm, mul_left_comm, mul_assoc] using prod⟩

/-- Every physical rank-two row belongs to either the squareful or physical-triprime bank. -/
theorem geode_rank_two_squareful_or_triprime {x : ℕ}
    (hx : 2 ≤ x) (rank : (actualProperSources x).card = 2) : geodeSquareful x ∨ geodePhysicalTriprime x := by
  by_cases sq : Squarefree x
  · right
    obtain ⟨p, q, r, pp, pq, pr, hpq, hqr, prod⟩ := geode_squarefree_rank_two_ordered_factors hx sq rank
    have hx1 : 1 ≤ x := by linarith
    have qpr : q ≤ p * r := by nlinarith [Nat.mul_le_mul_right r (by linarith [pp.two_le] : 1 ≤ p)]
    have qs : q * q ≤ x := by rw [prod]; nlinarith [Nat.mul_le_mul_left q qpr]
    have ps : p * p ≤ x := by nlinarith [Nat.mul_le_mul hpq.le hpq.le]
    have rs : x < r * r := by
      by_contra! bad
      have subset : ({p, q, r} : Finset ℕ) ⊆ actualProperSources x := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact (mem_actualProperSources_iff hx1).mpr ⟨pp, ps, ⟨q * r, by rw [prod]; ring⟩⟩
        · exact (mem_actualProperSources_iff hx1).mpr ⟨pq, qs, ⟨p * r, by rw [prod]; ring⟩⟩
        · exact (mem_actualProperSources_iff hx1).mpr ⟨pr, bad, ⟨p * q, by rw [prod]; ring⟩⟩
      have card : ({p, q, r} : Finset ℕ).card = 3 := by simp [ne_of_lt hpq, ne_of_lt hqr, ne_of_lt (lt_trans hpq hqr)]
      have hc := Finset.card_le_card subset; rw [card, rank] at hc; linarith
    exact ⟨p, q, r, pp, pq, pr, hpq, hqr, prod, ps, qs, rs⟩
  · left; rw [Nat.squarefree_iff_prime_squarefree] at sq; by_contra hno; exact sq fun p pp hdvd => hno ⟨p, pp, hdvd⟩

/-- Every physical rank-two triprime is squarefree. -/
theorem geode_physical_triprime_squarefree {x : ℕ} (h : geodePhysicalTriprime x) : Squarefree x := by
  obtain ⟨p, q, r, pp, pq, pr, hpq, hqr, prod, _, _, _⟩ := h; rw [prod]
  have sqpq := Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes pp pq).mpr (ne_of_lt hpq), pp.squarefree, pq.squarefree⟩
  have cop := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes pp pr).mpr (ne_of_lt (lt_trans hpq hqr)), (Nat.coprime_primes pq pr).mpr (ne_of_lt hqr)⟩
  exact Nat.squarefree_mul_iff.mpr ⟨cop, sqpq, pr.squarefree⟩
/-- The squareful and physical-triprime rank-two species banks are strictly disjoint. -/
theorem geode_rank_two_species_disjoint (x : ℕ) : ¬ (geodeSquareful x ∧ geodePhysicalTriprime x) :=
  fun ⟨⟨p, pp, div⟩, trip⟩ => (Nat.squarefree_iff_prime_squarefree.mp (geode_physical_triprime_squarefree trip) p pp) div
/-- Exact `Q₂` physical species partition on any finite carrier `C` of rows `x ≥ 2`. -/
theorem geode_Q2_physical_species_partition (C : Finset ℕ) (carrier : ∀ x ∈ C, 2 ≤ x) :
    (C.filter (fun x => (actualProperSources x).card = 2)).card =
      (C.filter (fun x => (actualProperSources x).card = 2 ∧ geodeSquareful x)).card +
      (C.filter (fun x => (actualProperSources x).card = 2 ∧ geodePhysicalTriprime x)).card := by
  let A := C.filter (fun x => (actualProperSources x).card = 2 ∧ geodeSquareful x)
  let B := C.filter (fun x => (actualProperSources x).card = 2 ∧ geodePhysicalTriprime x)
  have cover : C.filter (fun x => (actualProperSources x).card = 2) = A ∪ B := by
    ext x; simp only [A, B, Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hx, hr⟩ => (geode_rank_two_squareful_or_triprime (carrier x hx) hr).elim
      (fun hs => Or.inl ⟨hx, hr, hs⟩) (fun ht => Or.inr ⟨hx, hr, ht⟩), ?_⟩
    rintro (⟨hx, hr, _⟩ | ⟨hx, hr, _⟩) <;> exact ⟨hx, hr⟩
  have disjoint : Disjoint A B := Finset.disjoint_left.mpr fun x ha hb => by
    dsimp only [A] at ha; dsimp only [B] at hb
    exact geode_rank_two_species_disjoint x ⟨(Finset.mem_filter.mp ha).2.2, (Finset.mem_filter.mp hb).2.2⟩
  rw [cover, Finset.card_union_of_disjoint disjoint]

/-! ## Section 3 — Physical Witness `106913`, Horizon Distinction & Master Bundle -/
theorem geode_106913_squarefree_rank_two :
    106913 = 17 * 19 * 331 ∧ (17 : ℕ).Prime ∧ (19 : ℕ).Prime ∧ (331 : ℕ).Prime ∧
    17 < 19 ∧ 19 < 331 ∧ 17 * 17 ≤ 106913 ∧ 19 * 19 ≤ 106913 ∧ 106913 < 331 * 331 := by norm_num
theorem geode_106913_proper_sources : actualProperSources 106913 = {17, 19} := by
  obtain ⟨hfac, h17, h19, h331, _, _, h17sq, h19sq, h331gt⟩ := geode_106913_squarefree_rank_two
  ext p; rw [mem_actualProperSources_iff (by norm_num : 1 ≤ 106913), Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨pp, proper, divides⟩; rw [hfac] at divides
    rcases (Nat.Prime.dvd_mul pp).mp divides with left | right
    · rcases (Nat.Prime.dvd_mul pp).mp left with hp17 | hp19
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pp h17).mp hp17)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pp h19).mp hp19)
    · have hp331 : p = 331 := (Nat.prime_dvd_prime_iff_eq pp h331).mp right; rw [hp331] at proper; linarith
  · rintro (rfl | rfl)
    · exact ⟨h17, h17sq, ⟨19 * 331, by norm_num⟩⟩
    · exact ⟨h19, h19sq, ⟨17 * 331, by norm_num⟩⟩
theorem geode_106913_rank_two : (actualProperSources 106913).card = 2 := by
  rw [geode_106913_proper_sources]; exact Finset.card_pair (by norm_num : (17 : ℕ) ≠ 19)

/-- Horizon distinction: below `u ^ 4`, rank `2` forces squareful `repeatedTriprimePred`;
    beyond `17 ^ 4 = 83521`, `106913 = 17 * 19 * 331` is squarefree rank `2` with `¬ repeatedTriprimePred 106913`. -/
theorem fourth_root_repeated_triprime_vs_physical_triprime :
    (∀ {x B z u : ℕ}, 2 ≤ x → x ≤ B → z < u → (∀ p : ℕ, p.Prime → z < p → p < u → False) →
      headClearPred z x → B < u ^ 4 → (actualProperSources x).card = 2 →
      repeatedTriprimePred x ∧ geodeSquareful x ∧ ¬ geodePhysicalTriprime x) ∧
    (17 ^ 4 < 106913 ∧ (actualProperSources 106913).card = 2 ∧ geodePhysicalTriprime 106913 ∧
      Squarefree 106913 ∧ ¬ geodeSquareful 106913 ∧ ¬ repeatedTriprimePred 106913) := by
  have htrip : geodePhysicalTriprime 106913 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := geode_106913_squarefree_rank_two
    exact ⟨17, 19, 331, h2, h3, h4, h5, h6, h1, h7, h8, h9⟩
  refine ⟨?_, ⟨by norm_num, geode_106913_rank_two, htrip, geode_physical_triprime_squarefree htrip,
    fun hsq => geode_rank_two_species_disjoint 106913 ⟨hsq, htrip⟩,
    fun ⟨p, r, pp, _, _, eq⟩ => geode_rank_two_species_disjoint 106913 ⟨⟨p, pp, ⟨r, eq⟩⟩, htrip⟩⟩⟩
  intro x B z u hx hB zu next clear window rank
  obtain ⟨p, r, pp, pr, _, _, hne, eq⟩ := (actual_rank_two_iff_repeated_triprime hx hB zu next clear window).mp rank
  have hsq : geodeSquareful x := ⟨p, pp, ⟨r, eq⟩⟩
  exact ⟨⟨p, r, pp, pr, hne, eq⟩, hsq, fun ht => geode_rank_two_species_disjoint x ⟨hsq, ht⟩⟩

def PhaseFiveRankTwoSpeciesPartitionBundle : Prop :=
  (∀ m r d : ℕ, r ≤ d → geodeShiftTransform d m r = if r ≤ m then ((d - r).choose (m - r) : ℤ) else 0) ∧
  (∀ d h r : ℕ, r ≤ d → (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (r.choose k : ℤ) * (k : ℤ) * ((d - k).choose h : ℤ)) =
    if 1 ≤ r ∧ r ≤ h + 1 then -(r : ℤ) * ((d - r).choose (h + 1 - r) : ℤ) else 0) ∧
  (∀ d h r : ℕ, 2 ≤ d → 1 ≤ h → h < d → r ≤ d → (d.choose (h + 1) : ℤ) * (if r = 0 then 1 else 0) =
    (∑ k ∈ Finset.range (d - h + 1), (-1 : ℤ) ^ k * multiFaceCoeff d h k * (r.choose k : ℤ)) +
    (∑ j ∈ Finset.Icc 2 (h + 1), ((j - 1 : ℕ) : ℤ) * ((d - j).choose (h + 1 - j) : ℤ) * (if r = j then 1 else 0))) ∧
  (∀ x : ℕ, 2 ≤ x → (actualProperSources x).card = 2 → geodeSquareful x ∨ geodePhysicalTriprime x) ∧
  (∀ x : ℕ, ¬ (geodeSquareful x ∧ geodePhysicalTriprime x)) ∧
  (∀ C : Finset ℕ, (∀ x ∈ C, 2 ≤ x) → (C.filter (fun x => (actualProperSources x).card = 2)).card =
    (C.filter (fun x => (actualProperSources x).card = 2 ∧ geodeSquareful x)).card +
    (C.filter (fun x => (actualProperSources x).card = 2 ∧ geodePhysicalTriprime x)).card) ∧
  (actualProperSources 106913 = {17, 19} ∧ (actualProperSources 106913).card = 2) ∧
  ((∀ {x B z u : ℕ}, 2 ≤ x → x ≤ B → z < u → (∀ p : ℕ, p.Prime → z < p → p < u → False) →
      headClearPred z x → B < u ^ 4 → (actualProperSources x).card = 2 →
      repeatedTriprimePred x ∧ geodeSquareful x ∧ ¬ geodePhysicalTriprime x) ∧
    (17 ^ 4 < 106913 ∧ (actualProperSources 106913).card = 2 ∧ geodePhysicalTriprime 106913 ∧
      Squarefree 106913 ∧ ¬ geodeSquareful 106913 ∧ ¬ repeatedTriprimePred 106913))
theorem phase_five_rank_two_species_partition_bundle : PhaseFiveRankTwoSpeciesPartitionBundle :=
  ⟨geode_shift_transform_closed, geode_weighted_shift_transform, multi_face_row,
   fun _ hx hr => geode_rank_two_squareful_or_triprime hx hr, geode_rank_two_species_disjoint,
   geode_Q2_physical_species_partition, ⟨geode_106913_proper_sources, geode_106913_rank_two⟩,
   fourth_root_repeated_triprime_vs_physical_triprime⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseFiveRankTwoSpeciesPartitionBridge
