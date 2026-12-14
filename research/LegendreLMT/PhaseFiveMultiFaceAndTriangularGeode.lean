module

public import PhaseThreeRankTwoSpecies

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

/-- A finite family of physical arms is simultaneously clear precisely when
its nonnegative rank sum vanishes. -/
theorem geode_all_arms_clear_iff {α : Type*} (I : Finset α) (rank : α → ℕ) :
    (∀ i ∈ I, rank i = 0) ↔ (∑ i ∈ I, rank i) = 0 := by
  constructor
  · intro h
    exact Finset.sum_eq_zero (fun i hi => h i hi)
  · intro h i hi
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => Nat.zero_le (rank j))).mp h i hi

theorem geode_two_arms_clear_iff (left right : ℕ) :
    (left = 0 ∧ right = 0) ↔ left + right = 0 := by
  simp

def triangularGeodeSize (d : ℕ) : ℤ := (Nat.choose (d+1) 2 : ℤ)

def triangularGeode (d r : ℕ) : ℤ :=
  triangularGeodeSize d *
    (∑ k ∈ Finset.range (d-1), ((-1 : ℤ)^k) * (r.choose k : ℤ)) +
  (-1 : ℤ)^(d-1) * (triangularGeodeSize d - 1) *
    (r.choose (d-1) : ℤ) +
  (-1 : ℤ)^d * triangularGeodeSize (d-1) * (r.choose d : ℤ)

/-- The alternating prefix collapses to one binomial coefficient at every
positive rank. This is the finite-difference form of the additive geode. -/
theorem triangular_prefix_at_succ (d n : ℕ) (hd : 2 ≤ d) :
    (∑ k ∈ Finset.range (d-1),
      ((-1 : ℤ)^k) * ((n+1).choose k : ℤ)) =
      (-1 : ℤ)^(d-2) * (n.choose (d-2) : ℤ) := by
  have h : d-2+1=d-1 := by
    have h0 : d-2+2=d := Nat.sub_add_cancel hd
    have h1 : d-1+1=d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
    nlinarith
  rw [← h]
  exact Int.alternating_sum_range_choose_eq_choose

def triangularCore (d r : ℕ) : ℤ :=
  triangularGeodeSize d * (r.choose (d-2) : ℤ) -
  (triangularGeodeSize d - 1) * (r+1).choose (d-1) +
  triangularGeodeSize (d-1) * (r+1).choose d

private theorem triangular_size_step (d : ℕ) :
    triangularGeodeSize d = d + triangularGeodeSize (d-1) := by
  cases d with
  | zero => simp [triangularGeodeSize]
  | succ n =>
    simp only [triangularGeodeSize, Nat.add_sub_cancel]
    rw [show n+1+1 = n+2 by ring]
    rw [show n+1 = n+1 by rfl]
    rw [Nat.choose_succ_succ]
    simp

private theorem triangular_twice_prev (d : ℕ) :
    2 * triangularGeodeSize (d-1) =
      (d : ℤ) * ((d-1 : ℕ) : ℤ) := by
  cases d with
  | zero => simp [triangularGeodeSize]
  | succ n =>
    have h := Nat.choose_succ_right_eq (n+1) 1
    simp only [Nat.choose_one_right] at h
    have hc : ((n+1).choose 2 : ℤ) * 2 =
        (n+1 : ℤ) * (n : ℤ) := by exact_mod_cast h
    simpa only [triangularGeodeSize, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      (show 2 * ((n+1).choose 2 : ℤ) = (n+1 : ℤ) * (n : ℤ) by nlinarith [hc])

private theorem triangular_core_expand (d n : ℕ) (hd : 2 ≤ d) :
    triangularCore d n =
      (n.choose (d-2) : ℤ) -
      ((d-1 : ℕ) : ℤ) * (n.choose (d-1) : ℤ) +
      triangularGeodeSize (d-1) * (n.choose d : ℤ) := by
  have h0 : d-2+1=d-1 := by
    have a : d-2+2=d := Nat.sub_add_cancel hd
    have b : d-1+1=d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
    nlinarith
  have h1 : d-1+1=d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
  have c0 : ((n+1).choose (d-1) : ℤ) =
      (n.choose (d-2) : ℤ) + (n.choose (d-1) : ℤ) := by
    rw [← h0, Nat.choose_succ_succ]
    simp
  have c1 : ((n+1).choose d : ℤ) =
      (n.choose (d-1) : ℤ) + (n.choose d : ℤ) := by
    rw [← h1, Nat.choose_succ_succ]
    simp
  rw [triangularCore, c0, c1, triangular_size_step d]
  have hcast : (d : ℤ) = ((d-1 : ℕ) : ℤ) + 1 := by exact_mod_cast h1.symm
  rw [hcast]
  ring

private theorem triangular_core_nonneg_large (d n : ℕ)
    (hd : 2 ≤ d) (hn : d ≤ n) : 0 ≤ triangularCore d n := by
  have h0 : d-2+1=d-1 := by
    have a : d-2+2=d := Nat.sub_add_cancel hd
    have b : d-1+1=d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
    nlinarith
  have h1 : d-1+1=d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
  have sub0 : n-(d-2)=n-d+2 := by
    have a : n-d+d=n := Nat.sub_add_cancel hn
    have b : d-2+2=d := Nat.sub_add_cancel hd
    have c : n-(d-2)+(d-2)=n := Nat.sub_add_cancel (by nlinarith : d-2 ≤ n)
    nlinarith
  have sub1 : n-(d-1)=n-d+1 := by
    have a : n-d+d=n := Nat.sub_add_cancel hn
    have b : d-1+1=d := h1
    have c : n-(d-1)+(d-1)=n := Nat.sub_add_cancel (by nlinarith : d-1 ≤ n)
    nlinarith
  let a : ℤ := (n.choose (d-2) : ℤ)
  let b : ℤ := (n.choose (d-1) : ℤ)
  let c : ℤ := (n.choose d : ℤ)
  let dd : ℤ := ((d-1 : ℕ) : ℤ)
  let tt : ℤ := ((n-d : ℕ) : ℤ)
  let tprev : ℤ := triangularGeodeSize (d-1)
  have hb : dd*b=(tt+2)*a := by
    have h := Nat.choose_succ_right_eq n (d-2)
    rw [h0, sub0] at h
    have hh : (n.choose (d-1) : ℤ) * ((d-1 : ℕ) : ℤ) =
        (n.choose (d-2) : ℤ) * (((n-d : ℕ) : ℤ)+2) := by exact_mod_cast h
    dsimp [dd,b,tt,a]
    nlinarith [hh]
  have hc : (dd+1)*c=(tt+1)*b := by
    have h := Nat.choose_succ_right_eq n (d-1)
    rw [h1, sub1] at h
    have castd : (d : ℤ) = dd+1 := by
      change (d : ℤ) = ((d-1 : ℕ) : ℤ)+1
      exact_mod_cast h1.symm
    have hh : c * (d : ℤ) = b * (tt+1) := by
      change (n.choose d : ℤ) * (d : ℤ) =
        (n.choose (d-1) : ℤ) * (((n-d : ℕ) : ℤ)+1)
      exact_mod_cast h
    rw [castd] at hh
    nlinarith [hh]
  have ht : 2*tprev=(dd+1)*dd := by
    have h := triangular_twice_prev d
    have castd : (d : ℤ) = dd+1 := by
      change (d : ℤ) = ((d-1 : ℕ) : ℤ)+1
      exact_mod_cast h1.symm
    simpa only [tprev, dd, castd] using h
  have hbh := congrArg (fun z : ℤ => (tt+1)*z) hb
  have hbc := congrArg (fun z : ℤ => dd*z) hc
  have htc := congrArg (fun z : ℤ => c*z) ht
  have core : triangularCore d n = a-dd*b+tprev*c := by
    simpa only [a,b,c,dd,tprev] using triangular_core_expand d n hd
  have identity : 2*(a-dd*b+tprev*c)=tt*(tt+1)*a := by
    nlinarith [hb,hbh,hbc,htc]
  have nonneg : 0 ≤ tt*(tt+1)*a := by
    apply mul_nonneg
    · have htpos : 0 ≤ tt := Nat.cast_nonneg _
      exact mul_nonneg htpos (by nlinarith)
    · exact Nat.cast_nonneg _
  rw [core]
  nlinarith

private theorem triangular_core_nonneg (d n : ℕ) (hd : 2 ≤ d) :
    0 ≤ triangularCore d n := by
  by_cases hn : d ≤ n
  · exact triangular_core_nonneg_large d n hd hn
  have h0 : d-2+1=d-1 := by
    have a : d-2+2=d := Nat.sub_add_cancel hd
    have b : d-1+1=d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
    nlinarith
  have h1 : d-2+2=d := Nat.sub_add_cancel hd
  by_cases hsmall : n < d-2
  · have h01 : n < d-1 := by nlinarith
    have h02 : n < d := by nlinarith
    simp [triangular_core_expand d n hd, Nat.choose_eq_zero_of_lt hsmall,
      Nat.choose_eq_zero_of_lt h01, Nat.choose_eq_zero_of_lt h02]
  have hle : n ≤ d-2+1 := by nlinarith
  have hge : d-2 ≤ n := Nat.le_of_not_gt hsmall
  by_cases heq : n=d-2
  · subst n
    rw [triangular_core_expand d (d-2) hd, ← h0, ← h1]
    have hlt : d-2 < d-2+2 := by nlinarith
    simp [Nat.choose_eq_zero_of_lt hlt]
  · have hn1 : n=d-2+1 := by
      have hlt : d-2<n := lt_of_le_of_ne hge (Ne.symm heq)
      nlinarith
    subst n
    rw [triangular_core_expand d (d-2+1) hd, ← h0, ← h1]
    simp

theorem triangular_geode_at_succ (d n : ℕ) (hd : 2 ≤ d) :
    triangularGeode d (n+1) = (-1 : ℤ)^(d-2) * triangularCore d n := by
  have h0 : d-2+1=d-1 := by
    have a : d-2+2=d := Nat.sub_add_cancel hd
    have b : d-1+1=d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
    nlinarith
  have h1 : d-2+2=d := Nat.sub_add_cancel hd
  have power1 : (-1 : ℤ)^(d-1) = -(-1 : ℤ)^(d-2) := by
    rw [← h0, pow_succ]
    ring
  have power2 : (-1 : ℤ)^d = (-1 : ℤ)^(d-2) := by
    rw [← h1, pow_add]
    norm_num
  rw [triangularGeode, triangular_prefix_at_succ d n hd,
    power1, power2]
  unfold triangularCore
  ring

theorem triangular_geode_at_zero (d : ℕ) (hd : 2 ≤ d) :
    triangularGeode d 0 = triangularGeodeSize d := by
  have hpos : 0 < d-1 := Nat.sub_pos_iff_lt.mpr (by linarith)
  have hs : (∑ k ∈ Finset.range (d-1),
      ((-1 : ℤ)^k) * (Nat.choose 0 k : ℤ)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hne
      have hp : 0<k := Nat.pos_of_ne_zero hne
      simp [Nat.choose_eq_zero_of_lt hp]
    · simp [hpos]
  simp [triangularGeode, hs, Nat.choose_eq_zero_of_lt (by nlinarith : 0<d-1),
    Nat.choose_eq_zero_of_lt (by nlinarith : 0<d)]

theorem triangular_geode_odd_minorant (d r : ℕ)
    (hd : 3 ≤ d) (odd : Odd d) :
    triangularGeode d r ≤
      triangularGeodeSize d * (if r=0 then 1 else 0) := by
  cases r with
  | zero => simp [triangular_geode_at_zero d (by linarith : 2≤d)]
  | succ n =>
    have parity : Odd (d-2) := Nat.Odd.sub_even (by linarith : 2≤d) odd (by norm_num)
    rw [triangular_geode_at_succ d n (by linarith : 2≤d), Odd.neg_one_pow parity]
    simp
    exact triangular_core_nonneg d n (by linarith : 2≤d)

theorem triangular_geode_even_majorant (d r : ℕ)
    (hd : 2 ≤ d) (even : Even d) :
    triangularGeodeSize d * (if r=0 then 1 else 0) ≤ triangularGeode d r := by
  cases r with
  | zero => simp [triangular_geode_at_zero d hd]
  | succ n =>
    have parity : Even (d-2) := (Nat.even_sub hd).mpr (by simpa using even)
    rw [triangular_geode_at_succ d n hd, Even.neg_one_pow parity]
    simpa using triangular_core_nonneg d n hd

theorem triangular_geode_named_degrees (r : ℕ) :
    triangularGeode 3 r ≤ 6 * (if r=0 then 1 else 0) ∧
    triangularGeode 5 r ≤ 15 * (if r=0 then 1 else 0) ∧
    triangularGeode 7 r ≤ 28 * (if r=0 then 1 else 0) ∧
    10 * (if r=0 then 1 else 0) ≤ triangularGeode 4 r ∧
    21 * (if r=0 then 1 else 0) ≤ triangularGeode 6 r := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [triangularGeodeSize, Nat.choose] using
      triangular_geode_odd_minorant 3 r (by norm_num) ⟨1,by norm_num⟩
  · simpa [triangularGeodeSize, Nat.choose] using
      triangular_geode_odd_minorant 5 r (by norm_num) ⟨2,by norm_num⟩
  · simpa [triangularGeodeSize, Nat.choose] using
      triangular_geode_odd_minorant 7 r (by norm_num) ⟨3,by norm_num⟩
  · simpa [triangularGeodeSize, Nat.choose] using
      triangular_geode_even_majorant 4 r (by norm_num) ⟨2,by norm_num⟩
  · simpa [triangularGeodeSize, Nat.choose] using
      triangular_geode_even_majorant 6 r (by norm_num) ⟨3,by norm_num⟩
/-- Simultaneously positive rank faces remove all top intersection moments on
the actual finite physical carrier. -/
theorem multi_face_geode_gem_cutter {α : Type*}
    (C : Finset α) (rank : α → ℕ) (d h : ℕ)
    (hd : 2≤d) (hh : 1≤h) (hhd : h<d)
    (cap : ∀ x ∈ C, rank x≤d) :
    (d.choose (h+1) : ℤ) * geodeFaceCount C rank 0 =
      (∑ k ∈ Finset.range (d-h+1),
        (-1 : ℤ)^k * multiFaceCoeff d h k * geodeMoment C rank k) +
      (∑ j ∈ Finset.Icc 2 (h+1),
        ((j-1 : ℕ) : ℤ) * ((d-j).choose (h+1-j) : ℤ) *
          geodeFaceCount C rank j) := by
  classical
  unfold geodeFaceCount geodeMoment
  rw [Finset.mul_sum]
  have rows : (∑ x ∈ C,
      (d.choose (h+1) : ℤ) * (if rank x=0 then 1 else 0)) =
      ∑ x ∈ C,
        ((∑ k ∈ Finset.range (d-h+1),
          (-1 : ℤ)^k * multiFaceCoeff d h k * ((rank x).choose k : ℤ)) +
          (∑ j ∈ Finset.Icc 2 (h+1),
            ((j-1 : ℕ) : ℤ) * ((d-j).choose (h+1-j) : ℤ) *
              (if rank x=j then 1 else 0))) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact multi_face_row d h (rank x) hd hh hhd (cap x hx)
  rw [rows, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]

theorem multi_face_depth_four (C : Finset ℕ) (rank : ℕ → ℕ)
    (cap : ∀ x ∈ C, rank x ≤ 4) :
    2 * geodeFaceCount C rank 0 =
      2 * geodeMoment C rank 0 - 2 * geodeMoment C rank 1 +
      geodeMoment C rank 2 + geodeFaceCount C rank 2 +
      geodeFaceCount C rank 3 := by
  have h := multi_face_geode_gem_cutter C rank 4 2
    (by norm_num) (by norm_num) (by norm_num) cap
  norm_num [multiFaceCoeff, Finset.sum_range_succ,
    Finset.sum_Icc_succ_top] at h
  linarith

theorem multi_face_depth_eight (C : Finset ℕ) (rank : ℕ → ℕ)
    (cap : ∀ x ∈ C, rank x ≤ 8) :
    70 * geodeFaceCount C rank 0 =
      70 * (geodeMoment C rank 0 - geodeMoment C rank 1) +
      55 * geodeMoment C rank 2 - 35 * geodeMoment C rank 3 +
      17 * geodeMoment C rank 4 - 5 * geodeMoment C rank 5 +
      15 * geodeFaceCount C rank 2 +
      10 * geodeFaceCount C rank 3 +
      3 * geodeFaceCount C rank 4 := by
  have h := multi_face_geode_gem_cutter C rank 8 3
    (by norm_num) (by norm_num) (by norm_num) cap
  norm_num [multiFaceCoeff, Finset.sum_range_succ,
    Finset.sum_Icc_succ_top] at h
  norm_num [Nat.choose] at h
  linarith

/-- Every physical rank-two row belongs to exactly one species bank. The
squarefree bank has the ordered three-prime representation with its third
square beyond the actual address. -/
theorem geode_Q2_physical_species_partition (C : Finset ℕ)
    (carrier : ∀ x ∈ C, 2≤x) :
    (C.filter (fun x => (actualProperSources x).card=2)).card =
      (C.filter (fun x => (actualProperSources x).card=2 ∧
        geodeSquareful x)).card +
      (C.filter (fun x => (actualProperSources x).card=2 ∧
        geodePhysicalTriprime x)).card := by
  classical
  let A := C.filter (fun x => (actualProperSources x).card=2 ∧ geodeSquareful x)
  let B := C.filter (fun x => (actualProperSources x).card=2 ∧ geodePhysicalTriprime x)
  have cover : C.filter (fun x => (actualProperSources x).card=2) = A ∪ B := by
    ext x
    simp only [A, B, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx,hr⟩
      rcases geode_rank_two_squareful_or_triprime (carrier x hx) hr with hs | ht
      · exact Or.inl ⟨hx,hr,hs⟩
      · exact Or.inr ⟨hx,hr,ht⟩
    · rintro (⟨hx,hr,_⟩ | ⟨hx,hr,_⟩) <;> exact ⟨hx,hr⟩
  have disjoint : Disjoint A B := Finset.disjoint_left.mpr (by
    intro x ha hb
    have ha' : x ∈ C.filter (fun x => (actualProperSources x).card=2 ∧
        geodeSquareful x) := ha
    have hb' : x ∈ C.filter (fun x => (actualProperSources x).card=2 ∧
        geodePhysicalTriprime x) := hb
    obtain ⟨_,_,hs⟩ := Finset.mem_filter.mp ha'
    obtain ⟨_,_,ht⟩ := Finset.mem_filter.mp hb'
    exact geode_rank_two_species_disjoint x ⟨hs,ht⟩)
  rw [cover, Finset.card_union_of_disjoint disjoint]
/-- A strictly physical squarefree rank-two row: the third source has not
reached its own square onset. -/
theorem geode_106913_squarefree_rank_two :
    106913 = 17*19*331 ∧
    (17 : ℕ).Prime ∧ (19 : ℕ).Prime ∧ (331 : ℕ).Prime ∧
    17 < 19 ∧ 19 < 331 ∧
    17*17 ≤ 106913 ∧ 19*19 ≤ 106913 ∧ 106913 < 331*331 := by
  norm_num

theorem geode_106913_proper_sources :
    actualProperSources 106913 = {17,19} := by
  have factors := geode_106913_squarefree_rank_two
  ext p
  constructor
  · intro hit
    obtain ⟨pp, proper, divides⟩ :=
      (mem_actualProperSources_iff (by norm_num : 1 ≤ 106913)).mp hit
    rw [factors.1] at divides
    rcases (Nat.Prime.dvd_mul pp).mp divides with left | right
    · rcases (Nat.Prime.dvd_mul pp).mp left with left | right
      · have eq := (Nat.prime_dvd_prime_iff_eq pp factors.2.1).mp left
        simp [eq]
      · have eq := (Nat.prime_dvd_prime_iff_eq pp factors.2.2.1).mp right
        simp [eq]
    · have eq := (Nat.prime_dvd_prime_iff_eq pp factors.2.2.2.1).mp right
      subst p
      norm_num at proper
  · intro hit
    simp only [Finset.mem_insert, Finset.mem_singleton] at hit
    rcases hit with rfl | rfl
    · exact (mem_actualProperSources_iff (by norm_num : 1 ≤ 106913)).mpr
        ⟨factors.2.1, by norm_num, ⟨19*331, by norm_num⟩⟩
    · exact (mem_actualProperSources_iff (by norm_num : 1 ≤ 106913)).mpr
        ⟨factors.2.2.1, by norm_num, ⟨17*331, by norm_num⟩⟩

theorem geode_106913_rank_two :
    (actualProperSources 106913).card = 2 := by
  rw [geode_106913_proper_sources]
  norm_num

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
