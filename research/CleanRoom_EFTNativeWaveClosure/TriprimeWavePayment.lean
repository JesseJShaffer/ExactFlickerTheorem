module

public import MajorityShadowFold
public import IntervalLabelCredit
public import SuccessorBankWeight

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The lower and successor square cuts fix the order of the three factors. -/
theorem triprime_band_order {q r u N : ℕ}
    (hqr : q < r) (hk : N < q*r) (hs : q*r*r ≤ N*N)
    (hl : N*N < q*r*u) (hu : q*r*u < (N+1)*(N+1)) :
    q < r ∧ r < u ∧ u ≤ N ∧ N < q*u := by
  have hru : r < u := by
    by_contra! h
    exact hl.not_ge ((Nat.mul_le_mul_left (q*r) h).trans hs)
  exact ⟨hqr,hru,(square_shell_cofactor_gate hl hu).mpr hk,
    hk.trans_le (Nat.mul_le_mul_left _ hru.le)⟩

/-- The smaller cuts leave room for the entire product of the two
short parameters, also when the least label exceeds the earlier cap. -/
theorem triprime_joint_room {a b t : ℚ} (hl : 54/1000 < a) (hdiag : a+2*b ≤ 2)
    (hcut : (a ≤ 250/1000 ∧ t ≤ 90/1000) ∨
      (a ≤ 300/1000 ∧ t ≤ 58/1000) ∨ (a ≤ 350/1000 ∧ t ≤ 27/1000) ∨
      (4*a+3*b ≤ 3952/1000 ∧ t ≤ 9/1000)) :
    b < 973/1000 ∧ a + t + 3*b/4 ≤ 997/1000 := by
  constructor
  · linarith
  · rcases hcut with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith

theorem triprime_joint_room_full {a b : ℚ} (ha : a ≤ 38/100) (hs : a+2*b ≤ 2) :
    4*a+3*b ≤ 3952/1000 := by
  linarith

private theorem triangle_pair_long {q r c i j N : ℕ} (hqr : q < r) (hrc : r < c)
    (hN : N < q*r) (hi : i ∈ ({q,r,c} : Finset ℕ))
    (hj : j ∈ ({q,r,c} : Finset ℕ)) (hne : i ≠ j) : N < i*j := by
  have hqi : q ≤ i := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h|h|h <;> linarith
  have hqj : q ≤ j := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with h|h|h <;> linarith
  rcases le_or_gt r j with h|h
  · exact hN.trans_le (Nat.mul_le_mul hqi h)
  · have he : r ≤ i := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
      rcases hj with eq|eq|eq
      · rcases hi with hh|hh|hh
        · exact False.elim (hne (hh.trans eq.symm))
        · linarith
        · linarith
      · linarith
      · linarith
    rw [mul_comm i]
    exact hN.trans_le (Nat.mul_le_mul hqj he)

/-- A triangle at the long-product threshold isolates its three labels.
The rest of the full shadow cancels even when other sources repeat. -/
theorem triangle_wave_shadow {q r c N : ℕ} {S : Finset ℕ}
    (hqr : q < r) (hrc : r < c) (hk : N < q*r)
    (hsub : ({q,r,c} : Finset ℕ) ⊆ S)
    (hpos : ∀ p ∈ S, 1 ≤ p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    fullShadowLow S N = if {q,r,c} = S then -2 else 0 := by
  have hcard : ({q,r,c} : Finset ℕ).card = 2*1+1 := by
    simp [hqr.ne, hrc.ne, (hqr.trans hrc).ne]
  have hh : ∀ v ⊆ S, 1 < (({q,r,c} : Finset ℕ) ∩ v).card → N < ∏ p ∈ v, p := by
    intro v hv h
    obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp h
    obtain ⟨hiB,hiv⟩ := Finset.mem_inter.mp hi
    obtain ⟨hjB,hjv⟩ := Finset.mem_inter.mp hj
    have hpair : ({i,j} : Finset ℕ) ⊆ v := by simp [Finset.insert_subset_iff, hiv, hjv]
    have hle : (∏ p ∈ ({i,j} : Finset ℕ), p) ≤ ∏ p ∈ v, p :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hpair (fun _ _ => Nat.zero_le _)
        (fun p hp _ => hpos p (hv hp))
    simp only [Finset.prod_pair hne] at hle
    exact (triangle_pair_long hqr hrc hk hiB hjB hne).trans_le hle
  rw [dominant_majority_shadow hsub hcard hu hh]
  norm_num

private theorem triprime_bank_sep {q r u : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q < r) (hru : r < u) (p : ℕ) (hp : p ∈ (q*r).primeFactors) :
    p < u := by
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  rcases hp'.dvd_mul.mp hd with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hp' hq).mp h]
    exact hqr.trans hru
  · rw [(Nat.prime_dvd_prime_iff_eq hp' hr).mp h]
    exact hru

/-- An additional source larger than r gives a triangle. Its remaining
cofactor is either the unit or contains a prime strictly smaller than q. -/
theorem triprime_triangle_detection {q r c N u : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hc : c ∈ u.primeFactors)
    (hqr : q < r) (hrc : r < c) (hk : N < q*r)
    (hu : q*r*u < (N+1)*(N+1)) :
    fullShadowLow (q*r*u).primeFactors N = if u.Prime then -2 else 0 := by
  obtain ⟨hpc,hcu,hu0⟩ := Nat.mem_primeFactors.mp hc
  have hx := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) (Nat.pos_of_ne_zero hu0)
  have hsub : ({q,r,c} : Finset ℕ) ⊆ (q*r*u).primeFactors := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,hx.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,hx.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hpc,dvd_mul_of_dvd_right hcu _,hx.ne'⟩
  have hprod := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd (q*r*u))
  have hp (p : ℕ) (h : p ∈ (q*r*u).primeFactors) := (Nat.mem_primeFactors.mp h).1.one_lt.le
  rw [triangle_wave_shadow hqr hrc hk hsub hp (hprod.trans_lt hu)]
  by_cases h : u.Prime
  · have ec := (Nat.prime_dvd_prime_iff_eq hpc h).mp hcu
    have ht : ({q,r,c} : Finset ℕ) = (q*r*u).primeFactors := by
      refine Finset.Subset.antisymm hsub fun p hm => ?_
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
      rcases hpr.dvd_mul.mp hd with hs | hs
      · rcases hpr.dvd_mul.mp hs with hd|hd
        · simp [(Nat.prime_dvd_prime_iff_eq hpr hq).mp hd]
        · simp [(Nat.prime_dvd_prime_iff_eq hpr hr).mp hd]
      · simp [(Nat.prime_dvd_prime_iff_eq hpr h).mp hs,ec]
    rw [ite_eq_left ht,ite_eq_left h]
  · have hne : ({q,r,c} : Finset ℕ) ≠ (q*r*u).primeFactors := by
      intro he
      obtain ⟨v,hv⟩ := hcu
      have hnov : v ≠ 1 := fun hv1 => h (by simpa [hv,hv1] using hpc)
      have hv0 : 0 < v := Nat.pos_of_ne_zero fun hz => hu0 (by simp [hv,hz])
      have hcq : v < q := by
        by_contra! hh
        have hb : N+1 ≤ c*v := by
          rw [mul_comm]
          exact hk.trans_le (Nat.mul_le_mul hh hrc.le)
        rw [hv] at hu
        exact hu.not_ge (Nat.mul_le_mul hk hb)
      have hpm : v.minFac ∈ (q*r*u).primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hnov, dvd_mul_of_dvd_right (hv ▸ dvd_mul_of_dvd_right
          (Nat.minFac_dvd v) c) _,hx.ne'⟩
      rw [← he] at hpm
      have hs := (Nat.minFac_le hv0).trans_lt hcq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hpm
      rcases hpm with hh|hh|hh <;> linarith
    rw [ite_eq_right hne,ite_eq_right h]

/-- At a marked triangle, the two directed reads exactly pay the shadow.
Without a label above r the terminal bank is empty. -/
theorem triprime_marked_triangle {q r u N C : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (hk : N < q*r) (hs : q*r*r ≤ N*N)
    (hl : N*N < q*r*u) (hu : q*r*u < (N+1)*(N+1)) (hC : C ≤ r)
    (w : ℕ → ℚ) (A : ℕ) (d : ℕ → ℕ) :
    (∑ c ∈ singlePrimeMarks (q*r) u C, w c * markedLow (u/c) A (d c)) +
    (∑ c ∈ singlePrimeMarks (q*r) u C, w c * markedHigh (u/c) A (d c)) =
      if ∃ c ∈ u.primeFactors, r < c then
        (-w u / 2) * fullShadowLow (q*r*u).primeFactors N else 0 := by
  have hru := (triprime_band_order hqr hk hs hl hu).2.1
  rw [marked_terminal_prime_read (Nat.mul_pos hq.pos hr.pos) (hC.trans_lt hru)
    (triprime_bank_sep hq hr hqr hru)]
  by_cases he : ∃ c ∈ u.primeFactors, r < c
  · rw [ite_eq_left he]
    obtain ⟨c,hc,hcr⟩ := he
    rw [triprime_triangle_detection hq hr hc hqr hcr hk hu]
    by_cases h : u.Prime
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · have hnp : ¬ u.Prime := fun h => he ⟨u, by rw [h.primeFactors]; simp, hru⟩
    rw [ite_eq_right he,ite_eq_right hnp]

/-- A least source within the twenty-fifth power cut may be omitted
from the weight at a uniform discount of one part in twenty-five. -/
theorem triprime_discount {q r u N D : ℕ} (hN : 1 ≤ N) (hk : N < q*r)
    (hl : N*N < q*r*u) (hu : q*r*u < (N+1)^2)
    (hq : q^25 ≤ N*N) (hD : 0 < D) :
    u ^ (2*D*24) ≤ (r*u) ^ (25*(2*D - successorBankTick N (q*r) D)) := by
  have hx := lt_of_le_of_lt (Nat.zero_le _) hl
  have hu' : 1 ≤ u := Nat.pos_of_ne_zero fun hh => hx.ne' (by simp [hh])
  have hd : (q*r*u)^24 ≤ (r*u)^25 := by
    apply le_of_mul_le_mul_left _ hx
    rw [← pow_succ', show (24 : ℕ)+1 = 25 by rfl, mul_assoc q r u, mul_pow]
    exact Nat.mul_le_mul_right _ ((hq.trans hl.le).trans (mul_assoc q r u).le)
  rw [pow_mul, pow_mul (r*u)]
  refine (Nat.pow_le_pow_left (successor_bank_payment hN hk hu' hD hu) _).trans ?_
  rw [← pow_mul, mul_comm _ 24, pow_mul]
  exact Nat.pow_le_pow_left hd _


end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
