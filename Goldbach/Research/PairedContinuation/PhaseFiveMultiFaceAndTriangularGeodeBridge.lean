module

public import Goldbach.Research.PairedContinuation.PhaseFiveRankTwoSpeciesPartitionBridge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseFiveMultiFaceAndTriangularGeodeBridge

open scoped BigOperators
open PhaseFiveRankTwoSpeciesPartitionBridge
  (geodeFaceCount geodeMoment multiFaceCoeff multi_face_row)

set_option autoImplicit false
@[expose] public section

/-!
# `29-M1c2` — Phase 5 Multi-Face & Universal Triangular Geode Bridge

Pure discrete (`ℕ / ℤ`, zero continuous imports, `LAW-4` / `LAW-5` clean) promotion of Astra's
sealed `research/LegendreLMT/PhaseFiveMultiFaceAndTriangularGeode.lean` (lines `1–325`):
1. Multi-arm & paired Goldbach/twin rank-sum clear laws (`geode_all_arms_clear_iff`,
   `geode_two_arms_clear_iff`);
2. Universal triangular Geode `triangularGeode d r` (`G_d(r)`), alternating prefix collapse
   (`triangular_prefix_at_succ`), nonnegative core `triangularCore d r`, all-degree odd minorant &
   even majorant, and named degree locks `d ∈ {3, 5, 7}` & `{4, 6}`;
3. Multi-face Geode gem cutter (`multi_face_geode_gem_cutter`, `d ≥ 2`, `1 ≤ h < d`) plus concrete
   depth-`4` `(4, 2)` and depth-`8` `(8, 3)` specializations and summary bundle.
-/

/-! ## Section 1 — Multi-Arm & Paired Rank-Sum Clear Laws -/

/-- A finite family of physical arms is simultaneously clear precisely when its nonnegative rank sum vanishes. -/
theorem geode_all_arms_clear_iff {α : Type*} (I : Finset α) (rank : α → ℕ) :
    (∀ i ∈ I, rank i = 0) ↔ (∑ i ∈ I, rank i) = 0 :=
  ⟨fun h => Finset.sum_eq_zero (fun i hi => h i hi),
   fun h i hi => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (rank j))).mp h i hi⟩

/-- Paired Goldbach/twin two-arm rank-sum clear law. -/
theorem geode_two_arms_clear_iff (left right : ℕ) :
    (left = 0 ∧ right = 0) ↔ left + right = 0 := by
  simp

/-! ## Section 2 — Universal Triangular Geode `G_d(r)` & All-Degree Sign Laws -/

/-- Triangular normalization constant `T_d = C(d + 1, 2)` in `ℤ`. -/
def triangularGeodeSize (d : ℕ) : ℤ := (Nat.choose (d + 1) 2 : ℤ)

/-- Universal triangular Geode polynomial `G_d(r)` in `ℤ`. -/
def triangularGeode (d r : ℕ) : ℤ :=
  triangularGeodeSize d *
    (∑ k ∈ Finset.range (d - 1), ((-1 : ℤ) ^ k) * (r.choose k : ℤ)) +
  (-1 : ℤ) ^ (d - 1) * (triangularGeodeSize d - 1) * (r.choose (d - 1) : ℤ) +
  (-1 : ℤ) ^ d * triangularGeodeSize (d - 1) * (r.choose d : ℤ)

private theorem sub_two_add_one {d : ℕ} (hd : 2 ≤ d) : d - 2 + 1 = d - 1 := by
  have h0 : d - 2 + 2 = d := Nat.sub_add_cancel hd
  have h1 : d - 1 + 1 = d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
  linarith

private theorem alternating_prefix_choose_succ (m n : ℕ) :
    (∑ k ∈ Finset.range (m + 1), ((-1 : ℤ) ^ k) * ((n + 1).choose k : ℤ)) =
      (-1 : ℤ) ^ m * (n.choose m : ℤ) := by
  induction m with
  | zero => rw [Finset.sum_range_succ, Finset.sum_range_zero]; simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- The alternating prefix collapses to one binomial coefficient at every positive rank. -/
theorem triangular_prefix_at_succ (d n : ℕ) (hd : 2 ≤ d) :
    (∑ k ∈ Finset.range (d - 1), ((-1 : ℤ) ^ k) * ((n + 1).choose k : ℤ)) =
      (-1 : ℤ) ^ (d - 2) * (n.choose (d - 2) : ℤ) := by
  rw [← sub_two_add_one hd]
  exact alternating_prefix_choose_succ (d - 2) n

/-- Sign-stripped triangular Geode core `C_d(r)` satisfying `G_d(r + 1) = (-1)^(d - 2) * C_d(r)`. -/
def triangularCore (d r : ℕ) : ℤ :=
  triangularGeodeSize d * (r.choose (d - 2) : ℤ) -
  (triangularGeodeSize d - 1) * ((r + 1).choose (d - 1) : ℤ) +
  triangularGeodeSize (d - 1) * ((r + 1).choose d : ℤ)

private theorem triangular_size_step (d : ℕ) :
    triangularGeodeSize d = d + triangularGeodeSize (d - 1) := by
  cases d with
  | zero => simp [triangularGeodeSize]
  | succ n =>
    simp only [triangularGeodeSize, Nat.add_sub_cancel]
    rw [show (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 from
      Nat.choose_succ_succ (n + 1) 1]
    simp

private theorem triangular_twice_prev (d : ℕ) :
    2 * triangularGeodeSize (d - 1) = (d : ℤ) * ((d - 1 : ℕ) : ℤ) := by
  cases d with
  | zero => simp [triangularGeodeSize]
  | succ n =>
    have h := Nat.choose_succ_right_eq (n + 1) 1
    simp only [Nat.choose_one_right] at h
    have hc : ((n + 1).choose 2 : ℤ) * 2 = (n + 1 : ℤ) * (n : ℤ) := by exact_mod_cast h
    simpa only [triangularGeodeSize, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      (show 2 * ((n + 1).choose 2 : ℤ) = (n + 1 : ℤ) * (n : ℤ) by nlinarith [hc])

private theorem triangular_core_expand (d n : ℕ) (hd : 2 ≤ d) :
    triangularCore d n =
      (n.choose (d - 2) : ℤ) -
      ((d - 1 : ℕ) : ℤ) * (n.choose (d - 1) : ℤ) +
      triangularGeodeSize (d - 1) * (n.choose d : ℤ) := by
  have h0 := sub_two_add_one hd
  have h1 : d - 1 + 1 = d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
  have c0 : ((n + 1).choose (d - 1) : ℤ) = (n.choose (d - 2) : ℤ) + (n.choose (d - 1) : ℤ) := by
    rw [← h0, Nat.choose_succ_succ]; simp
  have c1 : ((n + 1).choose d : ℤ) = (n.choose (d - 1) : ℤ) + (n.choose d : ℤ) := by
    rw [← h1, Nat.choose_succ_succ]; simp
  have hcast : (d : ℤ) = ((d - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast h1.symm
  rw [triangularCore, c0, c1, triangular_size_step d, hcast]
  ring

private theorem triangular_core_nonneg_large (d n : ℕ)
    (hd : 2 ≤ d) (hn : d ≤ n) : 0 ≤ triangularCore d n := by
  have h0 := sub_two_add_one hd
  have h1 : d - 1 + 1 = d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
  have sub0 : n - (d - 2) = n - d + 2 := by
    have a : n - d + d = n := Nat.sub_add_cancel hn
    have b : d - 2 + 2 = d := Nat.sub_add_cancel hd
    have c : n - (d - 2) + (d - 2) = n := Nat.sub_add_cancel (by nlinarith : d - 2 ≤ n)
    nlinarith
  have sub1 : n - (d - 1) = n - d + 1 := by
    have a : n - d + d = n := Nat.sub_add_cancel hn
    have c : n - (d - 1) + (d - 1) = n := Nat.sub_add_cancel (by nlinarith : d - 1 ≤ n)
    nlinarith
  let a : ℤ := (n.choose (d - 2) : ℤ)
  let b : ℤ := (n.choose (d - 1) : ℤ)
  let c : ℤ := (n.choose d : ℤ)
  let dd : ℤ := ((d - 1 : ℕ) : ℤ)
  let tt : ℤ := ((n - d : ℕ) : ℤ)
  let tprev : ℤ := triangularGeodeSize (d - 1)
  have hb : dd * b = (tt + 2) * a := by
    have h := Nat.choose_succ_right_eq n (d - 2)
    rw [h0, sub0] at h
    have hh : (n.choose (d - 1) : ℤ) * ((d - 1 : ℕ) : ℤ) =
        (n.choose (d - 2) : ℤ) * (((n - d : ℕ) : ℤ) + 2) := by exact_mod_cast h
    dsimp [dd, b, tt, a]; nlinarith [hh]
  have hc : (dd + 1) * c = (tt + 1) * b := by
    have h := Nat.choose_succ_right_eq n (d - 1)
    rw [h1, sub1] at h
    have castd : (d : ℤ) = dd + 1 := by
      change (d : ℤ) = ((d - 1 : ℕ) : ℤ) + 1; exact_mod_cast h1.symm
    have hh : c * (d : ℤ) = b * (tt + 1) := by
      change (n.choose d : ℤ) * (d : ℤ) = (n.choose (d - 1) : ℤ) * (((n - d : ℕ) : ℤ) + 1)
      exact_mod_cast h
    rw [castd] at hh; nlinarith [hh]
  have ht : 2 * tprev = (dd + 1) * dd := by
    have h := triangular_twice_prev d
    have castd : (d : ℤ) = dd + 1 := by
      change (d : ℤ) = ((d - 1 : ℕ) : ℤ) + 1; exact_mod_cast h1.symm
    simpa only [tprev, dd, castd] using h
  have hbh := congrArg (fun z : ℤ => (tt + 1) * z) hb
  have hbc := congrArg (fun z : ℤ => dd * z) hc
  have htc := congrArg (fun z : ℤ => c * z) ht
  have core : triangularCore d n = a - dd * b + tprev * c := by
    simpa only [a, b, c, dd, tprev] using triangular_core_expand d n hd
  have identity : 2 * (a - dd * b + tprev * c) = tt * (tt + 1) * a := by
    nlinarith [hb, hbh, hbc, htc]
  have nonneg : 0 ≤ tt * (tt + 1) * a := by
    have htpos : 0 ≤ tt := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg htpos (by linarith)) (Nat.cast_nonneg _)
  rw [core]; nlinarith

private theorem triangular_core_nonneg (d n : ℕ) (hd : 2 ≤ d) :
    0 ≤ triangularCore d n := by
  by_cases hn : d ≤ n
  · exact triangular_core_nonneg_large d n hd hn
  have h0 := sub_two_add_one hd
  have h1 : d - 2 + 2 = d := Nat.sub_add_cancel hd
  by_cases hsmall : n < d - 2
  · have h01 : n < d - 1 := by nlinarith
    have h02 : n < d := by nlinarith
    simp [triangular_core_expand d n hd, Nat.choose_eq_zero_of_lt hsmall,
      Nat.choose_eq_zero_of_lt h01, Nat.choose_eq_zero_of_lt h02]
  by_cases heq : n = d - 2
  · subst n
    rw [triangular_core_expand d (d - 2) hd, ← h0, ← h1]
    have hlt : d - 2 < d - 2 + 2 := by nlinarith
    simp [Nat.choose_eq_zero_of_lt hlt]
  · have hle : n ≤ d - 2 + 1 := by nlinarith
    have hge : d - 2 ≤ n := Nat.le_of_not_gt hsmall
    have hn1 : n = d - 2 + 1 := by
      have hlt : d - 2 < n := lt_of_le_of_ne hge (Ne.symm heq); nlinarith
    subst n
    rw [triangular_core_expand d (d - 2 + 1) hd, ← h0, ← h1]; simp

/-- Exact positive-rank factorization `G_d(n + 1) = (-1)^(d - 2) * C_d(n)`. -/
theorem triangular_geode_at_succ (d n : ℕ) (hd : 2 ≤ d) :
    triangularGeode d (n + 1) = (-1 : ℤ) ^ (d - 2) * triangularCore d n := by
  have h0 := sub_two_add_one hd
  have h1 : d - 2 + 2 = d := Nat.sub_add_cancel hd
  have power1 : (-1 : ℤ) ^ (d - 1) = -(-1 : ℤ) ^ (d - 2) := by rw [← h0, pow_succ]; ring
  have power2 : (-1 : ℤ) ^ d = (-1 : ℤ) ^ (d - 2) := by rw [← h1, pow_add]; norm_num
  rw [triangularGeode, triangular_prefix_at_succ d n hd, power1, power2]
  unfold triangularCore; ring

/-- Normalization value at zero rank: `G_d(0) = T_d`. -/
theorem triangular_geode_at_zero (d : ℕ) (hd : 2 ≤ d) :
    triangularGeode d 0 = triangularGeodeSize d := by
  have hpos : 0 < d - 1 := Nat.sub_pos_iff_lt.mpr (by linarith)
  have hs : (∑ k ∈ Finset.range (d - 1), ((-1 : ℤ) ^ k) * (Nat.choose 0 k : ℤ)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hne; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hne)]
    · simp [hpos]
  simp [triangularGeode, hs, Nat.choose_eq_zero_of_lt hpos,
    Nat.choose_eq_zero_of_lt (by linarith : 0 < d)]

private theorem neg_one_pow_sub_two_of_odd {d : ℕ} (hd : 3 ≤ d) (odd : Odd d) :
    (-1 : ℤ) ^ (d - 2) = -1 := by
  rcases odd with ⟨k, rfl⟩
  have hsub : 2 * k + 1 - 2 = 2 * (k - 1) + 1 := by
    have h1 : k - 1 + 1 = k := Nat.sub_add_cancel (by linarith : 1 ≤ k)
    have h2 : 2 * k + 1 - 2 + 2 = 2 * k + 1 := Nat.sub_add_cancel (by linarith : 2 ≤ 2 * k + 1)
    linarith
  rw [hsub, pow_succ, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]

private theorem neg_one_pow_sub_two_of_even {d : ℕ} (hd : 2 ≤ d) (even : Even d) :
    (-1 : ℤ) ^ (d - 2) = 1 := by
  rcases even with ⟨k, rfl⟩
  have hsub : k + k - 2 = 2 * (k - 1) := by
    have h1 : k - 1 + 1 = k := Nat.sub_add_cancel (by linarith : 1 ≤ k)
    have h2 : k + k - 2 + 2 = k + k := Nat.sub_add_cancel hd
    linarith
  rw [hsub, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]

/-- Universal odd-degree triangular Geode minorant (`∀ d ≥ 3` odd, zero rank cap). -/
theorem triangular_geode_odd_minorant (d r : ℕ) (hd : 3 ≤ d) (odd : Odd d) :
    triangularGeode d r ≤ triangularGeodeSize d * (if r = 0 then 1 else 0) := by
  cases r with
  | zero => simp [triangular_geode_at_zero d (by linarith : 2 ≤ d)]
  | succ n =>
    rw [triangular_geode_at_succ d n (by linarith : 2 ≤ d), neg_one_pow_sub_two_of_odd hd odd]
    simp; exact triangular_core_nonneg d n (by linarith : 2 ≤ d)

/-- Universal even-degree triangular Geode majorant (`∀ d ≥ 2` even, zero rank cap). -/
theorem triangular_geode_even_majorant (d r : ℕ) (hd : 2 ≤ d) (even : Even d) :
    triangularGeodeSize d * (if r = 0 then 1 else 0) ≤ triangularGeode d r := by
  cases r with
  | zero => simp [triangular_geode_at_zero d hd]
  | succ n =>
    rw [triangular_geode_at_succ d n hd, neg_one_pow_sub_two_of_even hd even]
    simpa using triangular_core_nonneg d n hd

/-- Concrete named degree bounds for odd minorants `d ∈ {3, 5, 7}` and even majorants `d ∈ {4, 6}`. -/
theorem triangular_geode_named_degrees (r : ℕ) :
    triangularGeode 3 r ≤ 6 * (if r = 0 then 1 else 0) ∧
    triangularGeode 5 r ≤ 15 * (if r = 0 then 1 else 0) ∧
    triangularGeode 7 r ≤ 28 * (if r = 0 then 1 else 0) ∧
    10 * (if r = 0 then 1 else 0) ≤ triangularGeode 4 r ∧
    21 * (if r = 0 then 1 else 0) ≤ triangularGeode 6 r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [triangularGeodeSize, Nat.choose] using
      triangular_geode_odd_minorant 3 r (by norm_num) ⟨1, by norm_num⟩
  · simpa [triangularGeodeSize, Nat.choose] using
      triangular_geode_odd_minorant 5 r (by norm_num) ⟨2, by norm_num⟩
  · simpa [triangularGeodeSize, Nat.choose] using
      triangular_geode_odd_minorant 7 r (by norm_num) ⟨3, by norm_num⟩
  · simpa [triangularGeodeSize, Nat.choose] using
      triangular_geode_even_majorant 4 r (by norm_num) ⟨2, by norm_num⟩
  · simpa [triangularGeodeSize, Nat.choose] using
      triangular_geode_even_majorant 6 r (by norm_num) ⟨3, by norm_num⟩

/-! ## Section 3 — Multi-Face Geode Gem Cutter & Depth `(4, 2)` / `(8, 3)` Locks -/

/-- Simultaneously positive rank faces remove all top intersection moments on the finite carrier. -/
theorem multi_face_geode_gem_cutter {α : Type*}
    (C : Finset α) (rank : α → ℕ) (d h : ℕ)
    (hd : 2 ≤ d) (hh : 1 ≤ h) (hhd : h < d) (cap : ∀ x ∈ C, rank x ≤ d) :
    (d.choose (h + 1) : ℤ) * geodeFaceCount C rank 0 =
      (∑ k ∈ Finset.range (d - h + 1),
        (-1 : ℤ) ^ k * multiFaceCoeff d h k * geodeMoment C rank k) +
      (∑ j ∈ Finset.Icc 2 (h + 1),
        ((j - 1 : ℕ) : ℤ) * ((d - j).choose (h + 1 - j) : ℤ) * geodeFaceCount C rank j) := by
  unfold geodeFaceCount geodeMoment
  rw [Finset.mul_sum]
  have rows : (∑ x ∈ C, (d.choose (h + 1) : ℤ) * (if rank x = 0 then 1 else 0)) =
      ∑ x ∈ C, ((∑ k ∈ Finset.range (d - h + 1),
          (-1 : ℤ) ^ k * multiFaceCoeff d h k * ((rank x).choose k : ℤ)) +
        (∑ j ∈ Finset.Icc 2 (h + 1),
          ((j - 1 : ℕ) : ℤ) * ((d - j).choose (h + 1 - j) : ℤ) * (if rank x = j then 1 else 0))) :=
    Finset.sum_congr rfl fun x hx => multi_face_row d h (rank x) hd hh hhd (cap x hx)
  rw [rows, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]

/-- Concrete depth-`4` (`h = 2`) multi-face Geode identity eliminating moments `M_3, M_4`. -/
theorem multi_face_depth_four (C : Finset ℕ) (rank : ℕ → ℕ) (cap : ∀ x ∈ C, rank x ≤ 4) :
    2 * geodeFaceCount C rank 0 =
      2 * geodeMoment C rank 0 - 2 * geodeMoment C rank 1 +
      geodeMoment C rank 2 + geodeFaceCount C rank 2 + geodeFaceCount C rank 3 := by
  have h := multi_face_geode_gem_cutter C rank 4 2 (by norm_num) (by norm_num) (by norm_num) cap
  norm_num [multiFaceCoeff, Finset.sum_range_succ, Finset.sum_Icc_succ_top] at h
  linarith

/-- Concrete depth-`8` (`h = 3`) multi-face Geode identity eliminating moments `M_6, M_7, M_8`. -/
theorem multi_face_depth_eight (C : Finset ℕ) (rank : ℕ → ℕ) (cap : ∀ x ∈ C, rank x ≤ 8) :
    70 * geodeFaceCount C rank 0 =
      70 * (geodeMoment C rank 0 - geodeMoment C rank 1) +
      55 * geodeMoment C rank 2 - 35 * geodeMoment C rank 3 +
      17 * geodeMoment C rank 4 - 5 * geodeMoment C rank 5 +
      15 * geodeFaceCount C rank 2 + 10 * geodeFaceCount C rank 3 +
      3 * geodeFaceCount C rank 4 := by
  have h := multi_face_geode_gem_cutter C rank 8 3 (by norm_num) (by norm_num) (by norm_num) cap
  norm_num [multiFaceCoeff, Finset.sum_range_succ, Finset.sum_Icc_succ_top] at h
  norm_num [Nat.choose] at h
  linarith

/-! ## Section 4 — `29-M1c2` Master Summary Bundle -/

/-- Compact summary bundle (`def`, not `abbrev`) for `29-M1c2`: all-arm & two-arm clear laws,
universal triangular Geode identities & sign bounds (`d ≥ 2`), named degrees `3..7`, and the
multi-face Geode gem cutter with concrete `(4, 2)` and `(8, 3)` specializations. -/
def PhaseFiveMultiFaceAndTriangularGeodeBundle : Prop :=
  (∀ (I : Finset ℕ) (rank : ℕ → ℕ), (∀ i ∈ I, rank i = 0) ↔ (∑ i ∈ I, rank i) = 0) ∧
  (∀ left right : ℕ, (left = 0 ∧ right = 0) ↔ left + right = 0) ∧
  (∀ d n : ℕ, 2 ≤ d →
    (∑ k ∈ Finset.range (d - 1), ((-1 : ℤ) ^ k) * ((n + 1).choose k : ℤ)) =
      (-1 : ℤ) ^ (d - 2) * (n.choose (d - 2) : ℤ)) ∧
  (∀ d : ℕ, 2 ≤ d → triangularGeode d 0 = triangularGeodeSize d) ∧
  (∀ d n : ℕ, 2 ≤ d → triangularGeode d (n + 1) = (-1 : ℤ) ^ (d - 2) * triangularCore d n) ∧
  (∀ d r : ℕ, 3 ≤ d → Odd d →
    triangularGeode d r ≤ triangularGeodeSize d * (if r = 0 then 1 else 0)) ∧
  (∀ d r : ℕ, 2 ≤ d → Even d →
    triangularGeodeSize d * (if r = 0 then 1 else 0) ≤ triangularGeode d r) ∧
  (∀ r : ℕ,
    triangularGeode 3 r ≤ 6 * (if r = 0 then 1 else 0) ∧
    triangularGeode 5 r ≤ 15 * (if r = 0 then 1 else 0) ∧
    triangularGeode 7 r ≤ 28 * (if r = 0 then 1 else 0) ∧
    10 * (if r = 0 then 1 else 0) ≤ triangularGeode 4 r ∧
    21 * (if r = 0 then 1 else 0) ≤ triangularGeode 6 r) ∧
  (∀ (C : Finset ℕ) (rank : ℕ → ℕ) (d h : ℕ), 2 ≤ d → 1 ≤ h → h < d →
    (∀ x ∈ C, rank x ≤ d) →
    (d.choose (h + 1) : ℤ) * geodeFaceCount C rank 0 =
      (∑ k ∈ Finset.range (d - h + 1),
        (-1 : ℤ) ^ k * multiFaceCoeff d h k * geodeMoment C rank k) +
      (∑ j ∈ Finset.Icc 2 (h + 1),
        ((j - 1 : ℕ) : ℤ) * ((d - j).choose (h + 1 - j) : ℤ) * geodeFaceCount C rank j)) ∧
  (∀ (C : Finset ℕ) (rank : ℕ → ℕ), (∀ x ∈ C, rank x ≤ 4) →
    2 * geodeFaceCount C rank 0 =
      2 * geodeMoment C rank 0 - 2 * geodeMoment C rank 1 +
      geodeMoment C rank 2 + geodeFaceCount C rank 2 + geodeFaceCount C rank 3) ∧
  (∀ (C : Finset ℕ) (rank : ℕ → ℕ), (∀ x ∈ C, rank x ≤ 8) →
    70 * geodeFaceCount C rank 0 =
      70 * (geodeMoment C rank 0 - geodeMoment C rank 1) +
      55 * geodeMoment C rank 2 - 35 * geodeMoment C rank 3 +
      17 * geodeMoment C rank 4 - 5 * geodeMoment C rank 5 +
      15 * geodeFaceCount C rank 2 + 10 * geodeFaceCount C rank 3 +
      3 * geodeFaceCount C rank 4)

/-- Unconditional proof of `PhaseFiveMultiFaceAndTriangularGeodeBundle`. -/
theorem phase_five_multi_face_and_triangular_geode_bundle :
    PhaseFiveMultiFaceAndTriangularGeodeBundle :=
  ⟨fun I rank => geode_all_arms_clear_iff I rank,
   geode_two_arms_clear_iff,
   triangular_prefix_at_succ,
   triangular_geode_at_zero,
   triangular_geode_at_succ,
   triangular_geode_odd_minorant,
   triangular_geode_even_majorant,
   triangular_geode_named_degrees,
   fun C rank d h hd hh hhd cap => multi_face_geode_gem_cutter C rank d h hd hh hhd cap,
   multi_face_depth_four,
   multi_face_depth_eight⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseFiveMultiFaceAndTriangularGeodeBridge
