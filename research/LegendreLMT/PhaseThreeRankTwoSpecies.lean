module

public import PhaseThreeGeodeFaces

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred)

set_option autoImplicit false
@[expose] public section

/-- The repeated-triprime species on the local physical carrier. -/
def repeatedTriprimePred (x : ℕ) : Prop :=
  ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ x = p * p * r

noncomputable instance (x : ℕ) : Decidable (repeatedTriprimePred x) :=
  Classical.propDecidable _

/-- Two proper square-onset prime labels on a fourth-root-clear row force a
repeated triprime. The quotient argument retains the actual physical row. -/
theorem actual_rank_two_repeated_triprime {x B z u : ℕ}
    (hx : 2≤x) (hB : x≤B) (zu : z<u) (uprime : u.Prime)
    (next : ∀ p : ℕ, p.Prime → z<p → p<u → False)
    (clear : headClearPred z x) (window : B<u^4)
    (rank : (actualProperSources x).card=2) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ u≤p ∧ u≤r ∧
      p≠r ∧ x=p*p*r := by
  have nextClear := fourth_root_next_prime_clear clear zu next
  obtain ⟨p,r,different,sourceEq⟩ := Finset.card_eq_two.mp rank
  have pHit : p ∈ actualProperSources x := by rw [sourceEq]; simp
  have rHit : r ∈ actualProperSources x := by rw [sourceEq]; simp
  have h1 : 1≤x := by linarith
  obtain ⟨pp,ps,pd⟩ := (mem_actualProperSources_iff h1).mp pHit
  obtain ⟨pr,rs,rd⟩ := (mem_actualProperSources_iff h1).mp rHit
  have lower (s : ℕ) (sp : s.Prime) (sd : s ∣ x) : u≤s := by
    by_contra! below
    have small : s≤u-1 := Nat.le_sub_one_of_lt below
    exact nextClear s sp small sd
  have pge := lower p pp pd
  have rge := lower r pr rd
  obtain ⟨t,product⟩ := ((Nat.coprime_primes pp pr).mpr different).mul_dvd_of_dvd_of_dvd pd rd
  have tpos : 0<t := by
    by_contra! zero
    have zt : t=0 := Nat.eq_zero_of_le_zero zero
    simp [zt] at product
    linarith
  have tne1 : t≠1 := by
    intro one
    have xpr : x=p*r := by simpa [one] using product
    rcases lt_or_gt_of_ne different with plt | rlt
    · have h := Nat.mul_le_mul_right r (Nat.succ_le_of_lt plt)
      nlinarith [rs, pr.two_le]
    · have h := Nat.mul_le_mul_right p (Nat.succ_le_of_lt rlt)
      nlinarith [ps, pp.two_le]
  have t2 : 2≤t := by
    have := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt tpos)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne this (Ne.symm tne1))
  have prbound : u*u≤p*r := Nat.mul_le_mul pge rge
  have tbound : t<u*u := by
    by_contra! tooLarge
    have h := Nat.mul_le_mul prbound tooLarge
    nlinarith [product]
  have tdiv : t∣x := ⟨p*r,by simpa [mul_comm] using product⟩
  have tprime : t.Prime := by
    by_contra composite
    obtain ⟨s,sp,root,sd⟩ := (cofactor_first_strike_iff t2).mpr composite
    have sx : s∣x := dvd_trans sd tdiv
    have sge := lower s sp sx
    have squared := Nat.mul_le_mul sge sge
    have root2 := Nat.le_sqrt.mp root
    nlinarith [squared]
  have tge := lower t tprime tdiv
  have short : p*r*t<u^4 := by
    rw [← product]
    exact lt_of_le_of_lt hB window
  have three := actualProperSources_three_factors uprime.pos pp pr tprime
    pge rge tge short
  have tHit : t ∈ actualProperSources x := by
    rw [product, three]
    simp
  rw [sourceEq] at tHit
  simp only [Finset.mem_insert, Finset.mem_singleton] at tHit
  rcases tHit with tp | tr
  · refine ⟨p,r,pp,pr,pge,rge,different,?_⟩
    simpa [tp,mul_assoc,mul_comm,mul_left_comm] using product
  · refine ⟨r,p,pr,pp,rge,pge,Ne.symm different,?_⟩
    simpa [tr,mul_assoc,mul_comm,mul_left_comm] using product

/-- Rank two is precisely the repeated triprime face on the physical
fourth-root-clear carrier. -/
theorem actual_rank_two_iff_repeated_triprime {x B z u : ℕ}
    (hx : 2 ≤ x) (hB : x ≤ B) (zu : z < u) (uprime : u.Prime)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (clear : headClearPred z x) (window : B < u^4) :
    (actualProperSources x).card = 2 ↔ repeatedTriprimePred x := by
  constructor
  · intro h
    obtain ⟨p, r, pp, pr, _, _, different, eq⟩ :=
      actual_rank_two_repeated_triprime hx hB zu uprime next clear window h
    exact ⟨p, r, pp, pr, different, eq⟩
  · rintro ⟨p, r, pp, pr, different, eq⟩
    have nextClear := fourth_root_next_prime_clear clear zu next
    have pdiv : p ∣ x := by rw [eq]; exact ⟨p*r, by ring⟩
    have rdiv : r ∣ x := by rw [eq]; exact ⟨p*p, by ring⟩
    have lower (s : ℕ) (sp : s.Prime) (sd : s ∣ x) : u ≤ s := by
      by_contra! below
      exact nextClear s sp (Nat.le_sub_one_of_lt below) sd
    have short : p*p*r < u^4 := by rw [← eq]; exact lt_of_le_of_lt hB window
    simpa only [eq] using
      (actualProperSources_repeated_triprime_rank uprime.pos pp pr different
        (lower p pp pdiv) (lower r pr rdiv) short)

/-- The actual face-two count is the exact repeated-square species count.
The result keeps each physical quotient and all pair moments. -/
theorem actual_Qrank2_eq_Qsq (C : Finset ℕ) (B z u : ℕ)
    (window : B < u^4) (zu : z < u) (uprime : u.Prime)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (carrier : ∀ x ∈ C, 2 ≤ x ∧ x ≤ B ∧ headClearPred z x) :
    (∑ x ∈ C, faceSquareFlag (actualProperSources x).card) =
      (C.filter repeatedTriprimePred).card := by
  classical
  have row : ∀ x ∈ C,
      faceSquareFlag (actualProperSources x).card =
        (if repeatedTriprimePred x then 1 else 0) := by
    intro x hx
    simp only [faceSquareFlag]
    have equiv := actual_rank_two_iff_repeated_triprime
      (carrier x hx).1 (carrier x hx).2.1 zu uprime next
      (carrier x hx).2.2 window
    by_cases h : (actualProperSources x).card = 2
    · simp [h, equiv.mp h]
    · simp [h, (not_congr equiv).mp h]
  calc
    _ = ∑ x ∈ C, (if repeatedTriprimePred x then 1 else 0) :=
      Finset.sum_congr rfl row
    _ = (C.filter repeatedTriprimePred).card := by simp

/-- Exact species equation with `Qsq`, on the finite physical carrier. -/
theorem fourth_root_actual_Qsq_face_sum (C : Finset ℕ) (B z u : ℕ)
    (window : B < u^4) (zu : z < u) (uprime : u.Prime)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (carrier : ∀ x ∈ C, 2 ≤ x ∧ x ≤ B ∧ headClearPred z x) :
    3 * (∑ x ∈ C, facePrimeFlag (actualProperSources x).card) +
      3 * (∑ x ∈ C, (actualProperSources x).card) =
      3 * C.card +
      2 * (∑ x ∈ C, facePairMoment (actualProperSources x).card) +
      (C.filter repeatedTriprimePred).card := by
  rw [← actual_Qrank2_eq_Qsq C B z u window zu uprime next carrier]
  exact fourth_root_actual_face_sum C B z u window zu next carrier

/-- The signed binomial transform of a face incidence is supported only
at the matching rank. -/
theorem alternating_choose_face (r m : ℕ) :
    (∑ k ∈ Finset.range (r+1),
      ((-1 : ℤ)^k) * (r.choose k : ℤ) * (k.choose m : ℤ)) =
      if r = m then (-1 : ℤ)^m else 0 := by
  by_cases hmr : m ≤ r
  · have head : (∑ k ∈ Finset.range m,
        ((-1 : ℤ)^k) * (r.choose k : ℤ) * (k.choose m : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
    have hend : r-m+1+m=r+1 := by
      calc
        r-m+1+m = (r-m)+m+1 := by ring
        _ = r+1 := by rw [Nat.sub_add_cancel hmr]
    have split := Finset.sum_range_add_sum_Ico
      (fun k => ((-1 : ℤ)^k) * (r.choose k : ℤ) * (k.choose m : ℤ))
      (Nat.le_succ_of_le hmr)
    rw [← split, head, zero_add]
    have shift := Finset.sum_Ico_add'
      (fun k => ((-1 : ℤ)^k) * (r.choose k : ℤ) * (k.choose m : ℤ))
      0 (r-m+1) m
    simp only [Nat.Ico_zero_eq_range, zero_add, hend] at shift
    rw [← shift]
    have point (j : ℕ) :
        ((-1 : ℤ)^(j+m)) * (r.choose (j+m) : ℤ) * ((j+m).choose m : ℤ) =
          (-1 : ℤ)^m * (r.choose m : ℤ) *
            (((-1 : ℤ)^j) * ((r-m).choose j : ℤ)) := by
      have hchoose := Nat.choose_mul (n := r) (k := j+m) (s := m)
        (Nat.le_add_left m j)
      simp only [Nat.add_sub_cancel_right] at hchoose
      have casted : (r.choose (j+m) : ℤ) * ((j+m).choose m : ℤ) =
          (r.choose m : ℤ) * ((r-m).choose j : ℤ) := by exact_mod_cast hchoose
      calc
        _ = ((-1 : ℤ)^(j+m)) *
            ((r.choose (j+m) : ℤ) * ((j+m).choose m : ℤ)) := by ring
        _ = ((-1 : ℤ)^(j+m)) *
            ((r.choose m : ℤ) * ((r-m).choose j : ℤ)) := by rw [casted]
        _ = _ := by rw [pow_add]; ring
    rw [Finset.sum_congr rfl (fun j _ => point j)]
    rw [← Finset.mul_sum]
    rw [Int.alternating_sum_range_choose]
    by_cases hrm : r=m
    · subst r
      simp
    · have hd : r-m ≠ 0 := by
        intro hz
        have := Nat.sub_eq_zero_iff_le.mp hz
        exact hrm (Nat.le_antisymm this hmr)
      simp [hrm, hd]
  · have hlt : r < m := Nat.lt_of_not_ge hmr
    have hz : (∑ k ∈ Finset.range (r+1),
        ((-1 : ℤ)^k) * (r.choose k : ℤ) * (k.choose m : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkm : k < m := lt_of_le_of_lt
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hlt
      simp [Nat.choose_eq_zero_of_lt hkm]
    have hrm : r ≠ m := Nat.ne_of_lt hlt
    simp [hz, hrm]

/-- Adding zero binomial rows beyond the actual face rank does not change a
finite signed ledger. -/
theorem truncated_rank_sum {d r : ℕ} (hdr : r ≤ d)
    (f : ℕ → ℤ) (zero : ∀ k, r < k → f k = 0) :
    (∑ k ∈ Finset.range (d+1), f k) =
      ∑ k ∈ Finset.range (r+1), f k := by
  have hle : r+1 ≤ d+1 := Nat.succ_le_succ hdr
  have hsplit := Finset.sum_range_add_sum_Ico f hle
  have htail : (∑ k ∈ Finset.Ico (r+1) (d+1), f k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact zero k (lt_of_lt_of_le (Nat.lt_succ_self r)
      (Finset.mem_Ico.mp hk).1)
  rw [htail, add_zero] at hsplit
  exact hsplit.symm

theorem alternating_choose_to_depth (d r : ℕ) (hdr : r ≤ d) :
    (∑ k ∈ Finset.range (d+1),
      ((-1 : ℤ)^k) * (r.choose k : ℤ)) =
      if r = 0 then 1 else 0 := by
  rw [truncated_rank_sum hdr
    (fun k => ((-1 : ℤ)^k) * (r.choose k : ℤ))
    (fun k hk => by simp [Nat.choose_eq_zero_of_lt hk])]
  exact Int.alternating_sum_range_choose

theorem alternating_choose_face_to_depth (d r m : ℕ) (hdr : r ≤ d) :
    (∑ k ∈ Finset.range (d+1),
      ((-1 : ℤ)^k) * (r.choose k : ℤ) * (k.choose m : ℤ)) =
      if r = m then (-1 : ℤ)^m else 0 := by
  rw [truncated_rank_sum hdr
    (fun k => ((-1 : ℤ)^k) * (r.choose k : ℤ) * (k.choose m : ℤ))
    (fun k hk => by simp [Nat.choose_eq_zero_of_lt hk])]
  exact alternating_choose_face r m

/-- Universal finite face cutter in integer arithmetic. The top moment has
coefficient zero at every depth; the residual has sign determined by `m`. -/
theorem all_depth_geode_face_row (d m r : ℕ) (hdr : r ≤ d)
    (_hmd : m < d) :
    (d.choose m : ℤ) * (if r = 0 then 1 else 0) =
      (∑ k ∈ Finset.range d,
        ((-1 : ℤ)^k) *
          ((d.choose m : ℤ) - (k.choose m : ℤ)) *
          (r.choose k : ℤ)) +
        (-1 : ℤ)^m * (if r = m then 1 else 0) := by
  let c : ℤ := d.choose m
  let f : ℕ → ℤ := fun k => ((-1 : ℤ)^k) *
      (c - (k.choose m : ℤ)) * (r.choose k : ℤ)
  have hlast : f d = 0 := by simp [f, c]
  have hfull : (∑ k ∈ Finset.range d, f k) =
      ∑ k ∈ Finset.range (d+1), f k := by
    rw [Finset.sum_range_succ, hlast, add_zero]
  have hfactor : (∑ k ∈ Finset.range (d+1), f k) =
      c * (∑ k ∈ Finset.range (d+1),
        ((-1 : ℤ)^k) * (r.choose k : ℤ)) -
      (∑ k ∈ Finset.range (d+1),
        ((-1 : ℤ)^k) * (r.choose k : ℤ) * (k.choose m : ℤ)) := by
    calc
      _ = ∑ k ∈ Finset.range (d+1),
          (c * (((-1 : ℤ)^k) * (r.choose k : ℤ)) -
            (((-1 : ℤ)^k) * (r.choose k : ℤ) * (k.choose m : ℤ))) := by
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [f]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
  change c * (if r=0 then 1 else 0) =
    (∑ k ∈ Finset.range d, f k) +
      (-1 : ℤ)^m * (if r=m then 1 else 0)
  rw [hfull, hfactor,
    alternating_choose_to_depth d r hdr,
    alternating_choose_face_to_depth d r m hdr]
  dsimp [c]
  by_cases hr0 : r = 0 <;> by_cases hrm : r = m
  all_goals simp [hr0, hrm] at *

/-- The rank-k intersection moment and exact-rank face count on one finite
physical carrier. -/
def geodeMoment {α : Type*} (C : Finset α) (rank : α → ℕ)
    (k : ℕ) : ℤ :=
  ∑ x ∈ C, ((rank x).choose k : ℤ)

def geodeFaceCount {α : Type*} (C : Finset α) (rank : α → ℕ)
    (m : ℕ) : ℤ :=
  ∑ x ∈ C, if rank x = m then (1 : ℤ) else 0

/-- Every depth has the same exact face-cutter. The coefficient of the
highest intersection moment is identically zero. -/
theorem all_depth_geode_gem_cutter {α : Type*}
    (C : Finset α) (rank : α → ℕ) (d m : ℕ)
    (_hd : 2 ≤ d) (hm : m < d)
    (cap : ∀ x ∈ C, rank x ≤ d) :
    (d.choose m : ℤ) * geodeFaceCount C rank 0 =
      (∑ k ∈ Finset.range d,
        ((-1 : ℤ)^k) *
          ((d.choose m : ℤ) - (k.choose m : ℤ)) *
          geodeMoment C rank k) +
      (-1 : ℤ)^m * geodeFaceCount C rank m := by
  classical
  unfold geodeFaceCount geodeMoment
  rw [Finset.mul_sum]
  have row : (∑ x ∈ C,
      (d.choose m : ℤ) * (if rank x = 0 then 1 else 0)) =
      ∑ x ∈ C,
        ((∑ k ∈ Finset.range d,
          ((-1 : ℤ)^k) *
            ((d.choose m : ℤ) - (k.choose m : ℤ)) *
            ((rank x).choose k : ℤ)) +
          (-1 : ℤ)^m * (if rank x = m then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact all_depth_geode_face_row d m (rank x) (cap x hx) hm
  rw [row, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
  · rw [Finset.mul_sum]

/-- The actual next-prime head gives the all-depth rank cap at its own
power frontier, with no replacement by a composite root. -/
theorem all_depth_actual_rank_cap {x B z u d : ℕ}
    (hx : 2 ≤ x) (hB : x ≤ B) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (clear : headClearPred z x) (window : B < u^(d+1)) :
    (actualProperSources x).card ≤ d := by
  have nextClear := fourth_root_next_prime_clear clear zu next
  have upos : 0 < u := lt_of_le_of_lt (Nat.zero_le z) zu
  have depth := (common_cutoff_residual_allK (by linarith : 1 ≤ x)
    hB (by simp : 1*x=x) nextClear
    (show B < (u-1+1)^(d+1) by simpa only [Nat.sub_add_cancel upos] using window)).1
  exact (actualProperSources_card_le_bigOmega (by linarith : 1 ≤ x)).trans
    (Nat.le_of_lt_succ depth)

theorem all_depth_actual_geode_gem_cutter
    (C : Finset ℕ) (B z u d m : ℕ)
    (hd : 2 ≤ d) (hm : m < d) (window : B < u^(d+1))
    (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (carrier : ∀ x ∈ C, 2 ≤ x ∧ x ≤ B ∧ headClearPred z x) :
    (d.choose m : ℤ) *
        geodeFaceCount C (fun x => (actualProperSources x).card) 0 =
      (∑ k ∈ Finset.range d,
        ((-1 : ℤ)^k) *
          ((d.choose m : ℤ) - (k.choose m : ℤ)) *
          geodeMoment C (fun x => (actualProperSources x).card) k) +
      (-1 : ℤ)^m *
        geodeFaceCount C (fun x => (actualProperSources x).card) m := by
  exact all_depth_geode_gem_cutter C
    (fun x => (actualProperSources x).card) d m hd hm
    (fun x hx => all_depth_actual_rank_cap (carrier x hx).1
      (carrier x hx).2.1 zu next (carrier x hx).2.2 window)

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
