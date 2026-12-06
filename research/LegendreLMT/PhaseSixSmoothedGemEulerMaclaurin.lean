module

public import PhaseFiveFTDMDecoderAndBandReversibility

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

def phaseSixGemWeight (N u : ℕ) : ℕ := u * (2*N-u)

def phaseSixGemMass (N : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (2*N+1), phaseSixGemWeight N u

private theorem phaseSix_sum_range_z (k : ℕ) :
    2 * (∑ u ∈ Finset.range k, (u : ℤ)) =
      (k : ℤ)*((k : ℤ)-1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

private theorem phaseSix_sum_range_zsq (k : ℕ) :
    6 * (∑ u ∈ Finset.range k, (u : ℤ)^2) =
      (k : ℤ)*((k : ℤ)-1)*(2*(k : ℤ)-1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem phaseSix_gem_mass_int (N : ℕ) :
    (6 : ℤ) * (phaseSixGemMass N : ℤ) =
      (2*N : ℤ) * ((2*N : ℤ)^2-1) := by
  let H := 2*N
  have hu (u : ℕ) (h : u ∈ Finset.range (H+1)) :
      ((phaseSixGemWeight N u : ℕ) : ℤ) =
        (u : ℤ)*((H : ℤ)-(u : ℤ)) := by
    have hle : u ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
    simp only [phaseSixGemWeight, H]
    rw [Nat.cast_mul, Nat.cast_sub hle]
  have hsum :
      (phaseSixGemMass N : ℤ) =
        ∑ u ∈ Finset.range (H+1),
          (u : ℤ)*((H : ℤ)-(u : ℤ)) := by
    change ((∑ u ∈ Finset.range (H+1), phaseSixGemWeight N u : ℕ) : ℤ) = _
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl hu
  rw [hsum]
  have hlin := phaseSix_sum_range_z (H+1)
  have hsq := phaseSix_sum_range_zsq (H+1)
  have expand :
      (∑ u ∈ Finset.range (H+1),
        (u : ℤ)*((H : ℤ)-(u : ℤ))) =
      (H : ℤ)*(∑ u ∈ Finset.range (H+1), (u : ℤ)) -
        (∑ u ∈ Finset.range (H+1), (u : ℤ)^2) := by
    calc
      _ = ∑ u ∈ Finset.range (H+1),
            ((H : ℤ)*(u : ℤ) - (u : ℤ)^2) := by
          apply Finset.sum_congr rfl
          intro u hu
          ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [expand]
  have hscaled := congrArg (fun x : ℤ => 3*(H : ℤ)*x) hlin
  push_cast at hlin hsq
  dsimp [H] at *
  nlinarith [hscaled, hsq]

/-- The factor six is necessary: at `N=1` the mass is one. -/
theorem phaseSix_gem_mass_nat (N : ℕ) :
    6*phaseSixGemMass N = 2*N*(4*N^2-1) := by
  cases N with
  | zero => norm_num [phaseSixGemMass, phaseSixGemWeight]
  | succ n =>
    have h := phaseSix_gem_mass_int (n+1)
    have hpos : 1 ≤ 4*(n+1)^2 := Nat.succ_le_of_lt (by positivity)
    have hZ : (6 : ℤ)*(phaseSixGemMass (n+1) : ℤ) =
        (2*(n+1) : ℤ)*((4*(n+1)^2-1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpos]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h ⊢
      norm_num only [Nat.cast_ofNat] at *
      nlinarith [h]
    exact_mod_cast hZ

def phaseSixGemProgression (N D a L : ℕ) : ℤ :=
  ∑ j ∈ Finset.range L,
    ((a+j*D : ℕ) : ℤ)*((2*N : ℤ)-((a+j*D : ℕ) : ℤ))

/-- Exact finite progression mass before any endpoint estimate. -/
theorem phaseSix_gem_progression_closed (N D a L : ℕ) :
    6*phaseSixGemProgression N D a L =
      6*(L : ℤ)*(a : ℤ)*((2*N : ℤ)-(a : ℤ)) +
      3*(D : ℤ)*(L : ℤ)*((L : ℤ)-1)*((2*N : ℤ)-2*(a : ℤ)) -
      (D : ℤ)^2*(L : ℤ)*((L : ℤ)-1)*(2*(L : ℤ)-1) := by
  have hlin := phaseSix_sum_range_z L
  have hsq := phaseSix_sum_range_zsq L
  have hform : phaseSixGemProgression N D a L =
      (L : ℤ)*(a : ℤ)*((2*N : ℤ)-(a : ℤ)) +
      (D : ℤ)*((2*N : ℤ)-2*(a : ℤ))*
        (∑ j ∈ Finset.range L, (j : ℤ)) -
      (D : ℤ)^2*(∑ j ∈ Finset.range L, (j : ℤ)^2) := by
    unfold phaseSixGemProgression
    simp only [Nat.cast_add, Nat.cast_mul]
    calc
      _ = ∑ j ∈ Finset.range L,
          ((a : ℤ)*((2*N : ℤ)-(a : ℤ)) +
            (D : ℤ)*((2*N : ℤ)-2*(a : ℤ))*(j : ℤ) -
            (D : ℤ)^2*(j : ℤ)^2) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
        ring
  rw [hform]
  have hlin' := congrArg (fun z : ℤ =>
    3*(D : ℤ)*((2*N : ℤ)-2*(a : ℤ))*z) hlin
  have hsq' := congrArg (fun z : ℤ => (D : ℤ)^2*z) hsq
  nlinarith [hlin', hsq']

def phaseSixGemErrorPoly (H D a b : ℤ) : ℤ :=
  H*(1-D^2+3*D*(a+b)-3*(a^2+b^2)) +
    D^2*(a+b)-3*D*(a^2+b^2)+2*(a^3+b^3)

/-- The exact signed progression error in the two physical endpoint gaps. -/
theorem phaseSix_gem_error_exact (N D a b L : ℕ)
    (hend : (2*N : ℤ) = (a : ℤ)+((L : ℤ)-1)*(D : ℤ)+(b : ℤ)) :
    6*(D : ℤ)*phaseSixGemProgression N D a L -
      6*(phaseSixGemMass N : ℤ) =
      phaseSixGemErrorPoly (2*N : ℤ) (D : ℤ) (a : ℤ) (b : ℤ) := by
  have hsum := phaseSix_gem_progression_closed N D a L
  have hmass := phaseSix_gem_mass_int N
  unfold phaseSixGemErrorPoly
  have hmul := congrArg (fun z : ℤ => (D : ℤ)*z) hsum
  rw [hend] at hmul hmass ⊢
  nlinarith [hmul, hmass]

/-- A sharp, all-phase integer endpoint bound. It is attained when one
progression is the right endpoint of the entire shell. -/
theorem phaseSix_gem_error_poly_bound (H D a b : ℤ)
    (hH : 2 ≤ H) (hD : 1 ≤ D) (hDH : D ≤ H)
    (ha : 1 ≤ a) (haD : a ≤ D) (hb : 0 ≤ b) (hbD : b < D)
    (hcH : a+b ≤ H) :
    -H*(D^2-1) ≤ phaseSixGemErrorPoly H D a b ∧
      phaseSixGemErrorPoly H D a b ≤ H*(D^2-1) := by
  let c := a+b
  have hc : 1 ≤ c := by dsimp [c]; linarith
  have hcD : c ≤ 2*D := by dsimp [c]; linarith
  have hcH' : c ≤ H := hcH
  have hcoef : 0 ≤ H+D-c := by linarith
  by_cases hD1 : D=1
  · have aa : a=1 := by linarith
    have bb : b=0 := by linarith
    subst D
    subst a
    subst b
    simp [phaseSixGemErrorPoly]
  have hD2 : 2 ≤ D := by linarith
  have hDsq : 0 ≤ D^2-4 := by nlinarith
  have hsqd : 0 ≤ (c-D)^2 := sq_nonneg _
  have hdiff : 0 ≤ c^2-4*a*b := by
    dsimp [c]
    nlinarith [sq_nonneg (a-b)]
  have hG :
      0 ≤ H*(4*D^2-6*D*c+3*c^2-4) -
        2*D^2*c+3*D*c^2-c^3 := by
    by_cases hhigh : D ≤ c
    · have hc2 : 0 ≤ 2*D-c := by linarith
      have hcd : 0 ≤ c-D := by linarith
      have hmain : 0 ≤ D^2-4+3*(c-D)^2 := by nlinarith
      have hterm1 : 0 ≤ H*(D^2-4+3*(c-D)^2) :=
        mul_nonneg (by linarith) hmain
      have hterm2 : 0 ≤ c*(c-D)*(2*D-c) := by positivity
      nlinarith [hterm1,hterm2]
    · have hlow : c ≤ D := by linarith
      let x := D-c
      have hx : 0 ≤ x := by dsimp [x]; linarith
      have hx2 : 0 ≤ x^2 := sq_nonneg _
      have hx3 : 0 ≤ x^3 := pow_nonneg hx _
      have hK : 0 ≤ D^2-4+3*x^2 := by nlinarith
      have hterm : 0 ≤ (H-D)*(D^2-4+3*x^2) :=
        mul_nonneg (by linarith) hK
      have hbase : 0 ≤ D^2*c-4*D+3*D*x^2+x^3 := by
        by_cases hc2 : 2 ≤ c
        · have h2 : 0 ≤ 2*D^2-4*D := by nlinarith
          have h3 : 0 ≤ D^2*(c-2) := by positivity
          nlinarith [mul_nonneg (by linarith : 0 ≤ D) hx2]
        · have hc1 : c=1 := by linarith
          have hshift : 0 ≤ D-2 := by linarith
          have eqpoly :
              D^2*c-4*D+3*D*x^2+x^3 =
                4*(D-2)^3+16*(D-2)^2+18*(D-2)+3 := by
            dsimp [x]
            rw [hc1]
            ring
          rw [eqpoly]
          positivity
      have eqG :
          H*(4*D^2-6*D*c+3*c^2-4)-2*D^2*c+3*D*c^2-c^3 =
          (H-D)*(D^2-4+3*x^2)+
            (D^2*c-4*D+3*D*x^2+x^3) := by
        dsimp [x]
        ring
      rw [eqG]
      positivity
  have hupperIdentity :
      2*(H*(D^2-1)-phaseSixGemErrorPoly H D a b) =
        H*(4*D^2-6*D*c+3*c^2-4)-2*D^2*c+3*D*c^2-c^3+
        3*(c^2-4*a*b)*(H+D-c) := by
    dsimp [phaseSixGemErrorPoly,c]
    ring
  have hu : phaseSixGemErrorPoly H D a b ≤ H*(D^2-1) := by
    nlinarith [hupperIdentity,mul_nonneg hdiff hcoef]
  have hl : -H*(D^2-1) ≤ phaseSixGemErrorPoly H D a b := by
    by_cases hlow : c ≤ D
    · have h1 : 0 ≤ D-c := by linarith
      have h2 : 0 ≤ D+3*H-2*c := by linarith
      have hprod : 0 ≤ c*(D-c)*(D+3*H-2*c) := by positivity
      have ht : 0 ≤ 6*a*b*(H+D-c) := by positivity
      have hid :
          phaseSixGemErrorPoly H D a b+H*(D^2-1) =
            c*(D-c)*(D+3*H-2*c)+6*a*b*(H+D-c) := by
        dsimp [phaseSixGemErrorPoly,c]
        ring
      nlinarith [hid,hprod,ht]
    · have hhigh : D ≤ c := by linarith
      have h2D : 0 ≤ 2*D-c := by linarith
      have hcD' : 0 ≤ c-D := by linarith
      have hthird : 0 ≤ 3*D+3*H-2*c := by linarith
      have htmin : 0 ≤ a*b-D*(c-D) := by
        have h := mul_nonneg (by linarith : 0 ≤ D-a)
          (by linarith : 0 ≤ D-b)
        dsimp [c]
        nlinarith
      have hprod : 0 ≤ (2*D-c)*(c-D)*(3*D+3*H-2*c) := by positivity
      have ht : 0 ≤ 6*(a*b-D*(c-D))*(H+D-c) := by positivity
      have hid :
          phaseSixGemErrorPoly H D a b+H*(D^2-1) =
            (2*D-c)*(c-D)*(3*D+3*H-2*c)+
              6*(a*b-D*(c-D))*(H+D-c) := by
        dsimp [phaseSixGemErrorPoly,c]
        ring
      nlinarith [hid,hprod,ht]
  exact ⟨hl,hu⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
