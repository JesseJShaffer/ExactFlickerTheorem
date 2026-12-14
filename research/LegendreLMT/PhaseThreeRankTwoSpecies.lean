module

public import PhaseThreeGeodeFaces
public import Mathlib.Data.Nat.Squarefree

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred)
open Topologies.Domains.ExactExponentDomains_PrimeEx
  (primeDivisorSupport mem_primeDivisorSupport_iff)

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

/-- The finite signed binomial transform of a backwards shifted face. -/
def geodeShiftTransform (d m r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (r+1),
    (-1 : ℤ)^k * (r.choose k : ℤ) * ((d-k).choose m : ℤ)

theorem geode_shift_transform_succ (d m r : ℕ) (hdr : r+1 ≤ d) :
    geodeShiftTransform d m (r+1) =
      geodeShiftTransform d m r - geodeShiftTransform (d-1) m r := by
  have h := Finset.sum_choose_succ_mul
    (R := ℤ) (fun k _ => (-1 : ℤ)^k * ((d-k).choose m : ℤ)) r
  have hs (k : ℕ) (hk : k ∈ Finset.range (r+1)) :
      d-(k+1) = d-1-k := by
    have kr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have h0 : d-(k+1)+(k+1)=d := Nat.sub_add_cancel (by linarith : k+1 ≤ d)
    have h1 : d-1-k+k=d-1 := Nat.sub_add_cancel
      (Nat.le_sub_one_of_lt (by linarith : k < d))
    have h2 : d-1+1=d := Nat.sub_add_cancel (by linarith : 1 ≤ d)
    nlinarith
  unfold geodeShiftTransform
  calc
    (∑ k ∈ Finset.range (r+1+1),
        (-1 : ℤ)^k * ((r+1).choose k : ℤ) * ((d-k).choose m : ℤ)) =
      ∑ k ∈ Finset.range (r+1+1),
        ((r+1).choose k : ℤ) * ((-1 : ℤ)^k * ((d-k).choose m : ℤ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
    _ = (∑ k ∈ Finset.range (r+1),
          (r.choose k : ℤ) * ((-1 : ℤ)^k * ((d-k).choose m : ℤ))) +
        ∑ k ∈ Finset.range (r+1),
          (r.choose k : ℤ) * ((-1 : ℤ)^(k+1) * ((d-(k+1)).choose m : ℤ)) := h
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hs k hk, pow_succ]
      ring

theorem geode_shift_transform_closed (m r : ℕ) :
    ∀ d, r ≤ d → geodeShiftTransform d m r =
      if r ≤ m then ((d-r).choose (m-r) : ℤ) else 0 := by
  induction r with
  | zero =>
    intro d hdr
    simp [geodeShiftTransform]
  | succ r ih =>
    intro d hdr
    have hd : r+1 ≤ d := hdr
    have hd0 : r ≤ d := by linarith
    have hd1 : r ≤ d-1 := Nat.le_sub_one_of_lt (by linarith : r < d)
    rw [geode_shift_transform_succ d m r hd, ih d hd0, ih (d-1) hd1]
    by_cases hsm : r+1 ≤ m
    · have hm : r ≤ m := by linarith
      simp only [hsm, hm, ↓reduceIte]
      have e0 : d-r = d-1-r+1 := by
        have a : d-r+r=d := Nat.sub_add_cancel hd0
        have b : d-1-r+r=d-1 := Nat.sub_add_cancel hd1
        have c : d-1+1=d := Nat.sub_add_cancel (by linarith : 1≤d)
        nlinarith
      have e1 : m-r = m-(r+1)+1 := by
        have a : m-r+r=m := Nat.sub_add_cancel hm
        have b : m-(r+1)+(r+1)=m := Nat.sub_add_cancel hsm
        nlinarith
      have e2 : d-(r+1)=d-1-r := by
        have a : d-(r+1)+(r+1)=d := Nat.sub_add_cancel hd
        have b : d-1-r+r=d-1 := Nat.sub_add_cancel hd1
        have c : d-1+1=d := Nat.sub_add_cancel (by linarith : 1≤d)
        nlinarith
      rw [e0, e1, Nat.choose_succ_succ]
      simp only [e2, Nat.cast_add]
      ring
    · by_cases hm : r ≤ m
      · have hmr : r=m := by nlinarith
        subst m
        simp
      · simp [hm, hsm]

theorem geode_weighted_shift_transform (d h r : ℕ) (hdr : r ≤ d) :
    (∑ k ∈ Finset.range (r+1),
      (-1 : ℤ)^k * (r.choose k : ℤ) * (k : ℤ) *
        ((d-k).choose h : ℤ)) =
      if 1 ≤ r ∧ r ≤ h+1 then
        -(r : ℤ) * ((d-r).choose (h+1-r) : ℤ) else 0 := by
  cases r with
  | zero => simp
  | succ n =>
    have hn : n ≤ d-1 := Nat.le_sub_one_of_lt (by linarith : n < d)
    have hsub (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        d-(k+1)=d-1-k := by
      have kr : k≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have a : d-(k+1)+(k+1)=d := Nat.sub_add_cancel (by linarith : k+1≤d)
      have b : d-1-k+k=d-1 := Nat.sub_add_cancel
        (Nat.le_sub_one_of_lt (by linarith : k<d))
      have c : d-1+1=d := Nat.sub_add_cancel (by linarith : 1≤d)
      nlinarith
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.cast_zero, mul_zero]
    have terms : (∑ k ∈ Finset.range (n+1),
        (-1 : ℤ)^(k+1) * ((n+1).choose (k+1) : ℤ) * (k+1 : ℤ) *
          ((d-(k+1)).choose h : ℤ)) =
        -(n+1 : ℤ) * geodeShiftTransform (d-1) h n := by
      unfold geodeShiftTransform
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hm := Nat.choose_mul (n := n+1) (k := k+1) (s := 1) (by linarith : 1≤k+1)
      simp only [Nat.choose_one_right, Nat.add_sub_cancel_right] at hm
      have casted : ((n+1).choose (k+1) : ℤ) * (k+1 : ℤ) =
          (n+1 : ℤ) * (n.choose k : ℤ) := by exact_mod_cast hm
      rw [hsub k hk, pow_succ]
      calc
        _ = -((-1 : ℤ)^k) *
            (((n+1).choose (k+1) : ℤ) * (k+1 : ℤ)) *
            ((d-1-k).choose h : ℤ) := by ring
        _ = _ := by rw [casted]; ring
    simp only [zero_mul, add_zero]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [terms, geode_shift_transform_closed h n (d-1) hn]
    by_cases hrh : n+1 ≤ h+1
    · have nh : n ≤ h := by linarith
      have sub : d-(n+1)=d-1-n := by
        have a : d-(n+1)+(n+1)=d := Nat.sub_add_cancel hdr
        have b : d-1-n+n=d-1 := Nat.sub_add_cancel hn
        have c : d-1+1=d := Nat.sub_add_cancel (by linarith : 1≤d)
        nlinarith
      have subh : h+1-(n+1)=h-n := by
        have a : h+1-(n+1)+(n+1)=h+1 := Nat.sub_add_cancel hrh
        have b : h-n+n=h := Nat.sub_add_cancel nh
        nlinarith
      simp [hrh, nh, sub, subh]
    · simp [hrh, show ¬n≤h by nlinarith]

def multiFaceCoeff (d h k : ℕ) : ℤ :=
  ((d-k).choose (h+1) : ℤ) +
    (k : ℤ) * ((d-k).choose h : ℤ)

theorem multi_face_transform (d h r : ℕ) (hdr : r ≤ d) :
    (∑ k ∈ Finset.range (r+1),
      (-1 : ℤ)^k * (r.choose k : ℤ) * multiFaceCoeff d h k) =
    if r=0 then (d.choose (h+1) : ℤ)
    else if r≤h+1 then -((r-1 : ℕ) : ℤ) *
      ((d-r).choose (h+1-r) : ℤ) else 0 := by
  have first := geode_shift_transform_closed (h+1) r d hdr
  have second := geode_weighted_shift_transform d h r hdr
  have split : (∑ k ∈ Finset.range (r+1),
      (-1 : ℤ)^k * (r.choose k : ℤ) * multiFaceCoeff d h k) =
      geodeShiftTransform d (h+1) r +
      (∑ k ∈ Finset.range (r+1),
        (-1 : ℤ)^k * (r.choose k : ℤ) * (k : ℤ) *
          ((d-k).choose h : ℤ)) := by
    unfold geodeShiftTransform
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [multiFaceCoeff]
    ring
  rw [split, first, second]
  by_cases r0 : r=0
  · subst r
    simp
  · by_cases rh : r≤h+1
    · have rp : 1≤r := Nat.one_le_iff_ne_zero.mpr r0
      simp only [r0, rh, rp, and_self, ↓reduceIte]
      have cast : (r : ℤ) = ((r-1 : ℕ) : ℤ)+1 := by
        have hr : r-1+1=r := Nat.sub_add_cancel rp
        exact_mod_cast hr.symm
      rw [cast]
      ring
    · simp [r0, rh]

theorem multi_face_coeff_vanishes (d h k : ℕ)
    (hhd : h ≤ d) (hk : d-h < k) (hkd : k ≤ d) :
    multiFaceCoeff d h k = 0 := by
  have hsub : d-k < h := by
    have a : d-k+k=d := Nat.sub_add_cancel hkd
    have b : d-h+h=d := Nat.sub_add_cancel hhd
    nlinarith
  have hsub1 : d-k < h+1 := by linarith
  simp [multiFaceCoeff, Nat.choose_eq_zero_of_lt hsub,
    Nat.choose_eq_zero_of_lt hsub1]

theorem multi_face_row (d h r : ℕ)
    (_hd : 2≤d) (_hh : 1≤h) (hhd : h<d) (hdr : r≤d) :
    (d.choose (h+1) : ℤ) * (if r=0 then 1 else 0) =
      (∑ k ∈ Finset.range (d-h+1),
        (-1 : ℤ)^k * multiFaceCoeff d h k * (r.choose k : ℤ)) +
      (∑ j ∈ Finset.Icc 2 (h+1),
        ((j-1 : ℕ) : ℤ) * ((d-j).choose (h+1-j) : ℤ) *
          (if r=j then 1 else 0)) := by
  let f : ℕ → ℤ := fun k => (-1 : ℤ)^k * multiFaceCoeff d h k *
      (r.choose k : ℤ)
  have hle : d-h+1 ≤ d+1 := by
    have hs := Nat.sub_le d h
    nlinarith
  have hsplit := Finset.sum_range_add_sum_Ico f hle
  have htail : (∑ k ∈ Finset.Ico (d-h+1) (d+1), f k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hlow : d-h < k := by have := (Finset.mem_Ico.mp hk).1; nlinarith
    have hup : k≤d := Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2
    simp [f, multi_face_coeff_vanishes d h k (by linarith : h≤d) hlow hup]
  have hfull : (∑ k ∈ Finset.range (d-h+1), f k) =
      ∑ k ∈ Finset.range (r+1), f k := by
    have hall : (∑ k ∈ Finset.range (d-h+1), f k) =
        ∑ k ∈ Finset.range (d+1), f k := by
      rw [htail, add_zero] at hsplit
      exact hsplit
    exact hall.trans (truncated_rank_sum hdr f
      (fun k hk => by simp [f, Nat.choose_eq_zero_of_lt hk]))
  have hface : (∑ j ∈ Finset.Icc 2 (h+1),
        ((j-1 : ℕ) : ℤ) * ((d-j).choose (h+1-j) : ℤ) *
          (if r=j then 1 else 0)) =
      if 2≤r ∧ r≤h+1 then
        ((r-1 : ℕ) : ℤ) * ((d-r).choose (h+1-r) : ℤ) else 0 := by
    by_cases hr : r ∈ Finset.Icc 2 (h+1)
    · rw [Finset.sum_eq_single r]
      · simp [Finset.mem_Icc.mp hr]
      · intro j hj jne
        simp [Ne.symm jne]
      · intro hnot
        exact False.elim (hnot hr)
    · have hz : (∑ j ∈ Finset.Icc 2 (h+1),
          ((j-1 : ℕ) : ℤ) * ((d-j).choose (h+1-j) : ℤ) *
            (if r=j then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have jne : r≠j := by
          intro eq
          subst j
          exact hr hj
        simp [jne]
      have notrange : ¬(2≤r ∧ r≤h+1) := by
        intro hh
        exact hr (Finset.mem_Icc.mpr hh)
      simp [notrange]
  have htransform := multi_face_transform d h r hdr
  have hsum : (∑ k ∈ Finset.range (r+1), f k) =
      if r=0 then (d.choose (h+1) : ℤ)
      else if r≤h+1 then -((r-1 : ℕ) : ℤ) *
        ((d-r).choose (h+1-r) : ℤ) else 0 := by
    simpa only [f, mul_assoc, mul_left_comm, mul_comm] using htransform
  change (d.choose (h+1) : ℤ) * (if r=0 then 1 else 0) =
    (∑ k ∈ Finset.range (d-h+1), f k) +
    (∑ j ∈ Finset.Icc 2 (h+1),
      ((j-1 : ℕ) : ℤ) * ((d-j).choose (h+1-j) : ℤ) *
        (if r=j then 1 else 0))
  rw [hfull, hsum, hface]
  by_cases r0 : r=0
  · subst r
    simp
  by_cases r1 : r=1
  · subst r
    simp
  have r2 : 2≤r := by
    by_contra! hh
    have eq : r=1 := by
      have pos : 0<r := Nat.pos_of_ne_zero r0
      nlinarith
    exact r1 eq
  by_cases hr : r≤h+1 <;> simp [r0, r2, hr]

theorem geode_support_eq_primeFactors {x : ℕ} (hx : 1 ≤ x) :
    primeDivisorSupport x = x.primeFactors := by
  ext p
  rw [mem_primeDivisorSupport_iff hx]
  have hn : x ≠ 0 := by linarith
  simp [Nat.mem_primeFactors, hn]

theorem geode_nonproper_unique {x p q : ℕ} (hx : 1 ≤ x)
    (pp : p.Prime) (pq : q.Prime)
    (pd : p ∣ x) (qd : q ∣ x)
    (pnp : x < p*p) (qnp : x < q*q) : p=q := by
  by_contra different
  have cop := (Nat.coprime_primes pp pq).mpr different
  obtain ⟨t, hprod⟩ := cop.mul_dvd_of_dvd_of_dvd pd qd
  have tpos : 0 < t := by
    by_contra! hz
    have eq : t=0 := Nat.eq_zero_of_le_zero hz
    simp [eq] at hprod
    linarith
  have prodle : p*q ≤ x := by
    rw [hprod]
    nlinarith [pp.two_le, pq.two_le]
  rcases le_total p q with order | order
  · have h := Nat.mul_le_mul_left p order
    nlinarith
  · have h := Nat.mul_le_mul_left q order
    nlinarith

theorem geode_support_card_le_rank_add_one {x : ℕ} (hx : 1 ≤ x) :
    (primeDivisorSupport x).card ≤ (actualProperSources x).card+1 := by
  classical
  let bad := (primeDivisorSupport x).filter (fun p => ¬p*p≤x)
  have cardbad : bad.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro p q hp hq
    obtain ⟨hps,hpn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqs,hqn⟩ := Finset.mem_filter.mp hq
    obtain ⟨pp,pd⟩ := (mem_primeDivisorSupport_iff hx).mp hps
    obtain ⟨pq,qd⟩ := (mem_primeDivisorSupport_iff hx).mp hqs
    exact geode_nonproper_unique hx pp pq pd qd
      (lt_of_not_ge hpn) (lt_of_not_ge hqn)
  have partition := Finset.card_filter_add_card_filter_not
    (s := primeDivisorSupport x) (p := fun p => p*p≤x)
  change (actualProperSources x).card + bad.card =
    (primeDivisorSupport x).card at partition
  nlinarith

theorem geode_squarefree_rank_two_support_three {x : ℕ}
    (hx : 2≤x) (sq : Squarefree x)
    (rank : (actualProperSources x).card=2) :
    x.primeFactors.card=3 := by
  have hx1 : 1≤x := by linarith
  have support := geode_support_eq_primeFactors hx1
  have lower : 2≤x.primeFactors.card := by
    rw [← support]
    rw [← rank]
    exact Finset.card_filter_le _ _
  have upper : x.primeFactors.card≤3 := by
    have h := geode_support_card_le_rank_add_one hx1
    rw [rank] at h
    simpa [support] using h
  by_cases h2 : x.primeFactors.card=2
  · obtain ⟨p,q,pq,pp,pr,prod⟩ :=
      (Nat.squarefree_and_primeFactors_card_eq_two_iff x).mp ⟨sq,h2⟩
    have one : (actualProperSources x).card=1 := by
      rw [← prod, actualProperSources_two_factors pp pr (Nat.le_of_lt pq)]
      simp
    linarith
  · have more : 2 < x.primeFactors.card :=
      lt_of_le_of_ne lower (Ne.symm h2)
    nlinarith

theorem geode_squarefree_rank_two_three_factors {x : ℕ}
    (hx : 2≤x) (sq : Squarefree x)
    (rank : (actualProperSources x).card=2) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧
      a≠b ∧ a≠c ∧ b≠c ∧ x=a*b*c := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,S⟩ :=
    Finset.card_eq_three.mp (geode_squarefree_rank_two_support_three hx sq rank)
  have pa : a.Prime := Nat.prime_of_mem_primeFactors (n := x) (by rw [S]; simp)
  have pb : b.Prime := Nat.prime_of_mem_primeFactors (n := x) (by rw [S]; simp)
  have pc : c.Prime := Nat.prime_of_mem_primeFactors (n := x) (by rw [S]; simp)
  have prod : x=a*b*c := by
    rw [← Nat.prod_primeFactors_of_squarefree sq, S]
    simp [ab, ac, bc, mul_assoc]
  exact ⟨a,b,c,pa,pb,pc,ab,ac,bc,prod⟩

theorem geode_squarefree_rank_two_ordered_factors {x : ℕ}
    (hx : 2≤x) (sq : Squarefree x)
    (rank : (actualProperSources x).card=2) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p<q ∧ q<r ∧ x=p*q*r := by
  obtain ⟨a,b,c,pa,pb,pc,ab,ac,bc,prod⟩ :=
    geode_squarefree_rank_two_three_factors hx sq rank
  rcases lt_or_gt_of_ne ab with hab | hba
  · rcases lt_or_gt_of_ne bc with hbc | hcb
    · exact ⟨a,b,c,pa,pb,pc,hab,hbc,prod⟩
    · rcases lt_or_gt_of_ne ac with hac | hca
      · refine ⟨a,c,b,pa,pc,pb,hac,hcb,?_⟩
        simpa [mul_comm,mul_left_comm,mul_assoc] using prod
      · refine ⟨c,a,b,pc,pa,pb,hca,hab,?_⟩
        simpa [mul_comm,mul_left_comm,mul_assoc] using prod
  · rcases lt_or_gt_of_ne ac with hac | hca
    · refine ⟨b,a,c,pb,pa,pc,hba,hac,?_⟩
      simpa [mul_comm,mul_left_comm,mul_assoc] using prod
    · rcases lt_or_gt_of_ne bc with hbc | hcb
      · refine ⟨b,c,a,pb,pc,pa,hbc,hca,?_⟩
        simpa [mul_comm,mul_left_comm,mul_assoc] using prod
      · refine ⟨c,b,a,pc,pb,pa,hcb,hba,?_⟩
        simpa [mul_comm,mul_left_comm,mul_assoc] using prod

theorem geode_squarefree_rank_two_physical {x : ℕ}
    (hx : 2≤x) (sq : Squarefree x)
    (rank : (actualProperSources x).card=2) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p<q ∧ q<r ∧ x=p*q*r ∧
      p*p≤x ∧ q*q≤x ∧ x<r*r := by
  obtain ⟨p,q,r,pp,pq,pr,hpq,hqr,prod⟩ :=
    geode_squarefree_rank_two_ordered_factors hx sq rank
  have hx1 : 1≤x := by linarith
  have qpr : q≤p*r := by
    have hp1 : 1≤p := by linarith [pp.two_le]
    have hmul := Nat.mul_le_mul_right r hp1
    nlinarith
  have qs : q*q≤x := by
    rw [prod]
    nlinarith [Nat.mul_le_mul_left q qpr]
  have ps : p*p≤x := by
    nlinarith [Nat.mul_le_mul hpq.le hpq.le]
  have rs : x<r*r := by
    by_contra! bad
    have subset : ({p,q,r} : Finset ℕ) ⊆ actualProperSources x := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact (mem_actualProperSources_iff hx1).mpr
          ⟨pp,ps,⟨q*r,by rw [prod]; ring⟩⟩
      · exact (mem_actualProperSources_iff hx1).mpr
          ⟨pq,qs,⟨p*r,by rw [prod]; ring⟩⟩
      · exact (mem_actualProperSources_iff hx1).mpr
          ⟨pr,bad,⟨p*q,by rw [prod]; ring⟩⟩
    have card : ({p,q,r} : Finset ℕ).card=3 := by
      have pqr : p<r := lt_trans hpq hqr
      simp [ne_of_lt hpq, ne_of_lt hqr, ne_of_lt pqr]
    have hc := Finset.card_le_card subset
    rw [card, rank] at hc
    norm_num at hc
  exact ⟨p,q,r,pp,pq,pr,hpq,hqr,prod,ps,qs,rs⟩

def geodeSquareful (x : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p*p ∣ x

def geodePhysicalTriprime (x : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    p<q ∧ q<r ∧ x=p*q*r ∧ p*p≤x ∧ q*q≤x ∧ x<r*r

theorem geode_squareful_iff_factorization (x : ℕ) :
    geodeSquareful x ↔ ∃ p t : ℕ, p.Prime ∧ x=p*p*t := by
  constructor
  · rintro ⟨p,pp,⟨t,ht⟩⟩
    exact ⟨p,t,pp,ht⟩
  · rintro ⟨p,t,pp,ht⟩
    exact ⟨p,pp,⟨t,ht⟩⟩

noncomputable instance (x : ℕ) : Decidable (geodeSquareful x) :=
  Classical.propDecidable _

noncomputable instance (x : ℕ) : Decidable (geodePhysicalTriprime x) :=
  Classical.propDecidable _

theorem geode_rank_two_squareful_or_triprime {x : ℕ}
    (hx : 2≤x) (rank : (actualProperSources x).card=2) :
    geodeSquareful x ∨ geodePhysicalTriprime x := by
  by_cases sq : Squarefree x
  · exact Or.inr (geode_squarefree_rank_two_physical hx sq rank)
  · left
    rw [Nat.squarefree_iff_prime_squarefree] at sq
    push Not at sq
    exact sq

theorem geode_physical_triprime_squarefree {x : ℕ}
    (h : geodePhysicalTriprime x) : Squarefree x := by
  obtain ⟨p,q,r,pp,pq,pr,hpq,hqr,prod,_,_,_⟩ := h
  rw [prod]
  have pqr : p≠r := ne_of_lt (lt_trans hpq hqr)
  have qrr : q≠r := ne_of_lt hqr
  have sqpq : Squarefree (p*q) :=
    Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes pp pq).mpr (ne_of_lt hpq),pp.squarefree,pq.squarefree⟩
  have cop : (p*q).Coprime r :=
    Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes pp pr).mpr pqr,
        (Nat.coprime_primes pq pr).mpr qrr⟩
  exact Nat.squarefree_mul_iff.mpr ⟨cop,sqpq,pr.squarefree⟩

theorem geode_rank_two_species_disjoint (x : ℕ) :
    ¬(geodeSquareful x ∧ geodePhysicalTriprime x) := by
  rintro ⟨⟨p,pp,div⟩,trip⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp
    (geode_physical_triprime_squarefree trip) p pp) div

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
