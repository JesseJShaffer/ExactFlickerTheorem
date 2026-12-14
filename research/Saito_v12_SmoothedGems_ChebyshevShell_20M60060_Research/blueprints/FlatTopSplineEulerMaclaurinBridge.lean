import Mathlib

namespace Saito.Run28.FlatTop

/- All polynomial expressions take values in the integers. On the physical ramp
   0 ≤ u ≤ R their values are nonnegative. The function `gem` includes both
   endpoints and its value at the shared endpoint agrees with the plateau. -/

def ramp1 (R u : ℤ) : ℤ := 3 * R * u^2 - 2 * u^3

def ramp2 (R u : ℤ) : ℤ := 10*R^2*u^3 - 15*R*u^4 + 6*u^5

def beta1 (N u : ℤ) : ℤ := u*(2*N-u)

def gem (ramp : ℤ → ℤ → ℤ) (height : ℤ) (N R u : ℤ) : ℤ :=
  if u ≤ R then ramp R u else if 2*N-R < u then ramp R (2*N-u) else height

theorem ramp1_end (R : ℤ) : ramp1 R R = R^3 := by unfold ramp1; ring

theorem ramp2_end (R : ℤ) : ramp2 R R = R^5 := by unfold ramp2; ring

theorem ramp1_start (R : ℤ) : ramp1 R 0 = 0 := by simp [ramp1]

theorem ramp2_start (R : ℤ) : ramp2 R 0 = 0 := by simp [ramp2]

theorem beta1_reflect (N u : ℤ) : beta1 N (2*N-u) = beta1 N u := by
  unfold beta1
  ring

/- A polynomial on an arithmetic progression is represented by its Newton
   coefficients. Summing a row needs one Pascal shift. This finite form also
   applies on a ramp that meets just one physical address. -/

def diff (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n+1) - f n

theorem telescope (f : ℕ → ℤ) (count : ℕ) :
    ∑ i ∈ Finset.range count, diff f i = f count - f 0 := by
  induction count with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; unfold diff; ring

theorem binomial_prefix (h n : ℕ) :
    ∑ i ∈ Finset.range n, (Nat.choose i h : ℤ) = (Nat.choose n (h+1) : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

/-- An arbitrary finite Newton row sums by shifting the binomial index. -/
def newtonRow (coeff : ℕ → ℤ) (degree x : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (degree+1), coeff j * (Nat.choose x j : ℤ)

theorem newtonRow_sum (coeff : ℕ → ℤ) (degree count : ℕ) :
    ∑ i ∈ Finset.range count, newtonRow coeff degree i =
    ∑ j ∈ Finset.range (degree+1), coeff j * (Nat.choose count (j+1) : ℤ) := by
  simp only [newtonRow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, binomial_prefix]

def residueMass (N W D : ℕ) (weight : ℕ → ℤ) : ℤ :=
  ∑ u ∈ Finset.Icc 1 W, if (N^2+u)%D=0 then weight u else 0

def windowMass (W : ℕ) (weight : ℕ → ℤ) : ℤ :=
  ∑ u ∈ Finset.Icc 1 W, weight u

def scaledBound (N D : ℕ) (weight : ℕ → ℤ) : ℤ :=
  |(D:ℤ)*residueMass N (2*N) D weight - windowMass (2*N) weight|

theorem lower_residue (N D : ℕ) (weight : ℕ → ℤ) :
    windowMass (2*N) weight - scaledBound N D weight ≤
    (D:ℤ)*residueMass N (2*N) D weight := by
  unfold scaledBound
  linarith [neg_abs_le ((D:ℤ)*residueMass N (2*N) D weight - windowMass (2*N) weight)]

theorem upper_residue (N D : ℕ) (weight : ℕ → ℤ) :
    (D:ℤ)*residueMass N (2*N) D weight ≤
    windowMass (2*N) weight + scaledBound N D weight := by
  unfold scaledBound
  linarith [le_abs_self ((D:ℤ)*residueMass N (2*N) D weight - windowMass (2*N) weight)]

/- Promotion outline. First rewrite `Nat.choose` on each of the disjoint left,
   plateau and reflected right progressions. Use the finite difference of a
   degree-j polynomial to lower its degree and apply `binomial_prefix` j+1
   times. The progression begins at L+((r-L) mod D) using integer residues.
   The resulting arithmetic expression gives the numerator in `scaledBound`.
   Taking the ceiling after division by D gives an integer bound. Keeping the
   numerator over D yields the scale-invariant exact rational comparison by
   ordinary cross multiplication. The report contains the complete identity,
   including the final short progression and the right endpoint convention. -/

/-- The product-difference step for repeated finite summation by parts.
    With zero boundary values, the two sums in the right side cancel.
    A bounded periodic primitive then bounds each summand. -/
theorem difference_product (f g : ℕ → ℤ) (i : ℕ) :
    f (i+1)*g (i+1)-f i*g i =
    f i*(g (i+1)-g i) + (f (i+1)-f i)*g (i+1) := by ring

theorem finite_parts (f g : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n,
      (f i*(g (i+1)-g i) + (f (i+1)-f i)*g (i+1))) =
      f n*g n-f 0*g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← difference_product]
    ring

end Saito.Run28.FlatTop
