module

public import PhaseThreeSharedResidue
public import Mathlib.Algebra.Order.Chebyshev

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

/-- A proper source belongs to the actual quotient, not merely to the
physical product containing that quotient. -/
def properResidualHit (p q : ℕ) : Prop := p.Prime ∧ p*p ≤ q ∧ p ∣ q

/-- Every cofactor index has a canonical physical wave and slot. -/
theorem cofactor_wave_slot (W j : ℕ) : W*(j/W)+j%W=j := by
  simpa only [mul_comm] using Nat.div_add_mod j W

/-- The quotient and remainder are retained on the physical product. -/
theorem pairwise_physical_grid (W j q p : ℕ) :
    j*q = (W*(j/W)+j%W)*q ∧ q=p*(q/p)+q%p := by
  constructor
  · rw [cofactor_wave_slot]
  · exact (Nat.div_add_mod q p).symm

/-- A pairwise proper-owner intersection at the same quotient address. -/
noncomputable def pairHit (p r q : ℕ) : ℤ := by
  classical
  exact if p < r ∧ properResidualHit p q ∧ properResidualHit r q then 1 else 0

noncomputable def singleHit (p q : ℕ) : ℤ := by
  classical
  exact if properResidualHit p q then 1 else 0

/-- The same physical quotient carrier also supports a first-moment swap. -/
theorem single_outer_source_swap (J P : Finset ℕ) (C : ℕ → Finset ℕ)
    (a : ℕ → ℤ) :
    (∑ j ∈ J, a j * (∑ q ∈ C j, ∑ p ∈ P, singleHit p q)) =
      ∑ p ∈ P, ∑ j ∈ J, a j * (∑ q ∈ C j, singleHit p q) := by
  simp only [Finset.mul_sum]
  calc
    (∑ j ∈ J, ∑ q ∈ C j, ∑ p ∈ P, a j*singleHit p q) =
        ∑ j ∈ J, ∑ p ∈ P, ∑ q ∈ C j, a j*singleHit p q := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ p ∈ P, ∑ j ∈ J, ∑ q ∈ C j, a j*singleHit p q := Finset.sum_comm

/-- The exact order swap keeps the physical quotient carrier `C j`. The
outer variables are ordered proper prime sources and the inner variables
are the cofactor wave and its actual address. -/
theorem pairwise_outer_source_swap (J P : Finset ℕ) (C : ℕ → Finset ℕ)
    (a : ℕ → ℤ) :
    (∑ j ∈ J, a j * (∑ q ∈ C j, ∑ p ∈ P, ∑ r ∈ P, pairHit p r q)) =
      ∑ p ∈ P, ∑ r ∈ P, ∑ j ∈ J, a j * (∑ q ∈ C j, pairHit p r q) := by
  simp only [Finset.mul_sum]
  calc
    (∑ j ∈ J, ∑ q ∈ C j, ∑ p ∈ P, ∑ r ∈ P, a j*pairHit p r q) =
        ∑ j ∈ J, ∑ p ∈ P, ∑ r ∈ P, ∑ q ∈ C j, a j*pairHit p r q := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ p ∈ P, ∑ q ∈ C j, ∑ r ∈ P, a j*pairHit p r q := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro p _
          exact Finset.sum_comm
    _ = ∑ p ∈ P, ∑ r ∈ P, ∑ j ∈ J, ∑ q ∈ C j, a j*pairHit p r q := by
      calc
        _ = ∑ p ∈ P, ∑ j ∈ J, ∑ r ∈ P, ∑ q ∈ C j, a j*pairHit p r q := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro p _
          exact Finset.sum_comm

/-- The full integer-scaled `M₀-M₁+(2/3)M₂` carrier is swapped before any
phase estimate. `P` must contain the proper owners of each quotient if the
three terms are to be read as the complete species moments. -/
theorem full_pairwise_moment_swap (J P : Finset ℕ) (C : ℕ → Finset ℕ)
    (a : ℕ → ℤ) :
    3*(∑ j ∈ J, a j*(C j).card) -
      3*(∑ j ∈ J, a j*(∑ q ∈ C j, ∑ p ∈ P, singleHit p q)) +
      2*(∑ j ∈ J, a j*(∑ q ∈ C j, ∑ p ∈ P, ∑ r ∈ P, pairHit p r q)) =
      3*(∑ j ∈ J, a j*(C j).card) -
      3*(∑ p ∈ P, ∑ j ∈ J, a j*(∑ q ∈ C j, singleHit p q)) +
      2*(∑ p ∈ P, ∑ r ∈ P, ∑ j ∈ J,
        a j*(∑ q ∈ C j, pairHit p r q)) := by
  rw [single_outer_source_swap, pairwise_outer_source_swap]

/-- Pointwise proper onset is preserved on every source-pair term. -/
theorem pairHit_onset {p r q : ℕ} (hit : pairHit p r q = 1) :
    p < r ∧ p.Prime ∧ r.Prime ∧ p*p ≤ q ∧ r*r ≤ q ∧ p ∣ q ∧ r ∣ q := by
  classical
  by_cases h : p < r ∧ properResidualHit p q ∧ properResidualHit r q
  · rcases h with ⟨less,⟨pp,ps,pd⟩,⟨rp,rs,rd⟩⟩
    exact ⟨less,pp,rp,ps,rs,pd,rd⟩
  · simp [pairHit,h] at hit

/-- All complete waves remove the constant part of each source-pair
cofactor fiber. The remaining sum keeps every phase and clipped endpoint. -/
theorem pairwise_complete_wave_discrepancy (W : ℕ) (a g : ℕ → ℤ)
    (zeroMean : ∑ r ∈ Finset.range W, a r = 0) (base : ℤ) :
    ∑ r ∈ Finset.range W, a r * g r =
      ∑ r ∈ Finset.range W, a r * (g r-base) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp [zeroMean]

/-- The exact phase discrepancy is additive across any two disjoint
collections of complete or clipped physical cofactor waves. -/
theorem pairwise_discrepancy_partition (A B : Finset ℕ) (a g : ℕ → ℤ)
    (disjoint : Disjoint A B) :
    (∑ j ∈ A ∪ B, a j*g j) =
      (∑ j ∈ A, a j*g j)+(∑ j ∈ B, a j*g j) := by
  exact Finset.sum_union disjoint

/-- A late quotient above twice the shell index has at most one physical
cofactor address. Cancellation across a full period must therefore couple
different quotient fibres on the same global phase. -/
theorem late_single_fibre {N n j₁ j₂ : ℕ}
    (late : 2*N < n) (first : N*N < j₁*n)
    (last : j₂*n ≤ N*N+2*N) : j₂ ≤ j₁ := by
  by_contra! larger
  have next := Nat.mul_le_mul_right n (Nat.succ_le_of_lt larger)
  nlinarith [next]

/-- Exact all-phase variance bound for a zero-mean rational residual.
The physical phase is one member of this finite set. -/
theorem zero_mean_phase_variance (W s : ℕ) (D : ℕ → ℚ)
    (hs : s ∈ Finset.range W)
    (zeroMean : ∑ t ∈ Finset.range W, D t = 0) :
    (W : ℚ)*(D s)^2 ≤ (W-1 : ℚ)*∑ t ∈ Finset.range W, (D t)^2 := by
  let R := Finset.range W
  let T := R.erase s
  have size : T.card = W-1 := by
    rw [Finset.card_erase_of_mem hs, Finset.card_range]
  have split : (∑ t ∈ T, D t)+D s=0 := by
    have h := Finset.sum_erase_add R D hs
    rw [← h] at zeroMean
    exact zeroMean
  have splitSq : (∑ t ∈ T, (D t)^2)+(D s)^2 =
      ∑ t ∈ R, (D t)^2 := Finset.sum_erase_add R (fun t => (D t)^2) hs
  have cauchy := sq_sum_le_card_mul_sum_sq (s := T) (f := D)
  rw [size] at cauchy
  have sizeW : 1 ≤ W :=
    lt_of_le_of_lt (Nat.zero_le s) (Finset.mem_range.mp hs)
  have castSub : ((W-1 : ℕ) : ℚ) = (W : ℚ)-1 := by
    have hcast : ((W-1 : ℕ) : ℚ)+1 = (W : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel sizeW
    linarith
  rw [castSub] at cauchy
  have val : (∑ t ∈ T, D t)^2 = (D s)^2 := by
    have eq : (∑ t ∈ T, D t) = -D s := by linarith [split]
    rw [eq]
    ring
  rw [val] at cauchy
  nlinarith [splitSq]

/-- A residue-class pulse from a physical length-`W` signal. -/
def conductorResidueMass (W v c : ℕ) (H : ℕ → ℤ) : ℤ :=
  ∑ a ∈ Finset.range W, if a%v=c then H a else 0

/-- The rank-one identity behind the Ramanujan-conductor energy formula.
The `v`-residue classes are kept disjoint before assigning conductor signs. -/
theorem conductor_rank_one_energy (W v : ℕ) (H : ℕ → ℤ) :
    (∑ a ∈ Finset.range W, ∑ b ∈ Finset.range W,
      ∑ c ∈ Finset.range v,
        (if a%v=c then H a else 0)*(if b%v=c then H b else 0)) =
      ∑ c ∈ Finset.range v, (conductorResidueMass W v c H)^2 := by
  calc
    _ = ∑ c ∈ Finset.range v, ∑ a ∈ Finset.range W, ∑ b ∈ Finset.range W,
          (if a%v=c then H a else 0)*(if b%v=c then H b else 0) := by
      calc
        _ = ∑ a ∈ Finset.range W, ∑ c ∈ Finset.range v, ∑ b ∈ Finset.range W,
            (if a%v=c then H a else 0)*(if b%v=c then H b else 0) := by
              apply Finset.sum_congr rfl
              intro a _
              exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [conductorResidueMass, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- Exact conductor-energy decomposition for any integer Möbius weight
`mu`. Specializing `mu` to the native Möbius function gives the Ramanujan
energy; this is an identity and supplies no bound on its magnitude. -/
theorem ramanujan_conductor_energy (W d : ℕ) (mu : ℕ → ℤ) (H : ℕ → ℤ) :
    (∑ v ∈ d.divisors, (v:ℤ)*mu (d/v)*
      (∑ a ∈ Finset.range W, ∑ b ∈ Finset.range W,
        ∑ c ∈ Finset.range v,
          (if a%v=c then H a else 0)*(if b%v=c then H b else 0))) =
      ∑ v ∈ d.divisors, (v:ℤ)*mu (d/v)*
        (∑ c ∈ Finset.range v, (conductorResidueMass W v c H)^2) := by
  apply Finset.sum_congr rfl
  intro v _
  rw [conductor_rank_one_energy]

/-- The conductor-six cofactor character keeps the four `gcd(j,6)` faces
on their physical addresses. -/
def c6 (j : ℕ) : ℤ :=
  (1-2*(if 2∣j then 1 else 0))*(1-3*(if 3∣j then 1 else 0))

theorem c6_four_class (j : ℕ) :
    c6 j = if 6∣j then 2 else if 3∣j then -2 else if 2∣j then -1 else 1 := by
  have h6 : 6∣j ↔ 2∣j ∧ 3∣j := by
    constructor
    · intro h
      exact ⟨dvd_trans (by norm_num : 2∣6) h,
        dvd_trans (by norm_num : 3∣6) h⟩
    · rintro ⟨h2,h3⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2 h3
  by_cases h2 : 2∣j <;> by_cases h3 : 3∣j <;>
    simp [c6,h2,h3,h6]

theorem c6_zero_mean : ∑ j ∈ Finset.range 6, c6 j = 0 := by
  norm_num [c6, Finset.sum_range_succ]

/-- Two centered crest channels recover the integer conductor-six face. -/
theorem c6_two_crest_recovery (j : ℕ) :
    2*((1:ℚ)-2*(if 2∣j then 1 else 0)-
      (3/2)*(if 3∣j then 1 else 0)+
      3*(if 6∣j then 1 else 0)) -
      (1-2*(if 2∣j then 1 else 0)) = (c6 j : ℚ) := by
  have h6 : 6∣j ↔ 2∣j ∧ 3∣j := by
    constructor
    · intro h
      exact ⟨dvd_trans (by norm_num : 2∣6) h,
        dvd_trans (by norm_num : 3∣6) h⟩
    · rintro ⟨h2,h3⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2 h3
  by_cases h2 : 2∣j <;> by_cases h3 : 3∣j <;>
    simp [c6,h2,h3,h6] <;> norm_num

theorem b6_four_mass_identity (H1 H2 H3 H6 : ℚ) :
    H2+2*H3-H1-2*H6 =
      -(H1+H2+H3+H6)+2*(H2+H6)+3*(H3+H6)-6*H6 := by ring

/-- Number of actual square-one children of a fixed mod-144 parent. -/
def squareOne1728LiftCount (r : ℕ) : ℕ :=
  ((Finset.range 12).filter
    (fun k => ((r+144*k)*(r+144*k))%1728=1)).card

theorem base12_square_one_parent_lifts :
    squareOne1728LiftCount 1 = 2 ∧
    squareOne1728LiftCount 17 = 2 ∧
    squareOne1728LiftCount 127 = 2 ∧
    squareOne1728LiftCount 143 = 2 ∧
    squareOne1728LiftCount 55 = 0 ∧
    squareOne1728LiftCount 71 = 0 ∧
    squareOne1728LiftCount 73 = 0 ∧
    squareOne1728LiftCount 89 = 0 := by
  norm_num [squareOne1728LiftCount, Finset.range_add_one,
    Finset.filter_insert, Finset.filter_singleton]

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
