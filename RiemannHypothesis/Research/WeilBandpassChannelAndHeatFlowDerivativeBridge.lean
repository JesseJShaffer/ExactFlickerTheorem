module

public import RiemannHypothesis.Research.Riemann1859RealRootAndMellinChannelBridge
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.WeilBandpassChannelAndHeatFlowDerivativeBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.Riemann1859RealRootAndMellinChannelBridge
  (jensenPoly)

/-!
# Run 20 `21-M3` — Weil Bandpass Channel, Physicists' Hermite Kernels & Heat-Flow Derivative Bridge
Quarantined pure-`ℝ` bridge (`20-M4` reuse): (1) physicists' Hermite polynomials, even 3-term
recurrence, even/odd closed forms & Hermite–Jensen kernels; (2) all-`d` heat derivative factor,
heat 3-term recurrence, Taylor-margin sign preservation & continuum interval roots; (3) disjoint
prime-power depth (`e = 1, 2, 3, ≥ 4`) and Mod-12 chiral (`W+ / W- / 2 / 3`) Weil conservation.
-/

/-! ## Section 1: Exact All-`d` Physicists' Hermite Polynomials & Hermite–Jensen Kernel Identities -/

/-- Physicists' Hermite polynomials `H_n(y)` via the exact three-term recurrence. -/
def hermitePhys : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => 2 * y
  | n + 2, y => 2 * y * hermitePhys (n + 1) y - 2 * ((n : ℝ) + 1) * hermitePhys n y

theorem hermitePhys_zero (y : ℝ) : hermitePhys 0 y = 1 := rfl
theorem hermitePhys_one (y : ℝ) : hermitePhys 1 y = 2 * y := rfl
theorem hermitePhys_succ_succ (n : ℕ) (y : ℝ) :
    hermitePhys (n + 2) y = 2 * y * hermitePhys (n + 1) y - 2 * ((n : ℝ) + 1) * hermitePhys n y := rfl

/-- Even-index three-term recurrence for physicists' Hermite polynomials (`d ≥ 1`). -/
theorem hermitePhys_even_threeTerm (d : ℕ) (hd : 1 ≤ d) (y : ℝ) :
    hermitePhys (2 * d + 2) y =
      (4 * y ^ 2 - 8 * (d : ℝ) - 2) * hermitePhys (2 * d) y -
        8 * (d : ℝ) * (2 * (d : ℝ) - 1) * hermitePhys (2 * d - 2) y := by
  cases d with
  | zero => exact absurd hd (Nat.not_succ_le_zero 0)
  | succ k =>
    rw [show 2 * (k + 1) - 2 = 2 * k by rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel],
      show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]
    have hs4 := hermitePhys_succ_succ (2 * k + 2) y
    have hs3 := hermitePhys_succ_succ (2 * k + 1) y
    have hs2 := hermitePhys_succ_succ (2 * k) y
    have hodd : 2 * y * hermitePhys (2 * k + 1) y =
        hermitePhys (2 * k + 2) y + 2 * ((2 * k : ℕ) + 1 : ℝ) * hermitePhys (2 * k) y := by linarith
    rw [hs4, hs3]; push_cast at hodd ⊢
    linear_combination -2 * (2 * (k : ℝ) + 2) * hodd

private theorem fac_ne (n : ℕ) : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
private theorem fac_succ (n : ℕ) : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring
private noncomputable def hEven (d j : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ (d - j) * ((Nat.factorial (2 * d) : ℝ) / ((Nat.factorial (2 * j) : ℝ) * (Nat.factorial (d - j) : ℝ))) * (2 * y) ^ (2 * j)
private noncomputable def hOdd (d j : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ (d - j) * ((Nat.factorial (2 * d + 1) : ℝ) / ((Nat.factorial (2 * j + 1) : ℝ) * (Nat.factorial (d - j) : ℝ))) * (2 * y) ^ (2 * j + 1)

private theorem hermitePhys_even_odd_eq (d : ℕ) (y : ℝ) :
    hermitePhys (2 * d) y = ∑ j ∈ Finset.range (d + 1), hEven d j y ∧
    hermitePhys (2 * d + 1) y = ∑ j ∈ Finset.range (d + 1), hOdd d j y := by
  induction d with
  | zero => constructor <;> simp [hermitePhys, hEven, hOdd]
  | succ d ih =>
    rcases ih with ⟨ih_even, ih_odd⟩
    have heven_succ :
        hermitePhys (2 * (d + 1)) y = ∑ j ∈ Finset.range (d + 2), hEven (d + 1) j y := by
      rw [show 2 * (d + 1) = 2 * d + 2 by ring, hermitePhys_succ_succ (2 * d) y, ih_odd, ih_even]
      have hT : ∑ j ∈ Finset.range (d + 2), hEven (d + 1) j y =
          (∑ m ∈ Finset.range d, hEven (d + 1) (m + 1) y) +
            hEven (d + 1) (d + 1) y + hEven (d + 1) 0 y := by
        rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ _ d]
      have hmid : (∑ m ∈ Finset.range d, 2 * y * hOdd d m y) -
          (∑ m ∈ Finset.range d, 2 * ((2 * d : ℕ) + 1 : ℝ) * hEven d (m + 1) y) =
          ∑ m ∈ Finset.range d, hEven (d + 1) (m + 1) y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hlt : m < d := Finset.mem_range.mp hm
        have hdm : d - (m + 1) + 1 = d - m := by rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
        have hfdm : (Nat.factorial (d - m) : ℝ) = ((d : ℝ) - (m : ℝ)) * (Nat.factorial (d - (m + 1)) : ℝ) := by
          rw [← hdm, Nat.factorial_succ, Nat.cast_mul, hdm, Nat.cast_sub (le_of_lt hlt)]
        have hne3 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
        have hne4 : (d : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hlt))
        dsimp only [hEven, hOdd]
        rw [Nat.succ_sub_succ_eq_sub, show (-1 : ℝ) ^ (d - m) = -((-1 : ℝ) ^ (d - (m + 1))) by rw [← hdm, pow_succ]; ring,
          hfdm, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, fac_succ (2 * m + 1),
          show 2 * (d + 1) = (2 * d + 1) + 1 by ring, fac_succ (2 * d + 1), fac_succ (2 * d),
          show (2 * y) ^ ((2 * m + 1) + 1) = 2 * y * (2 * y) ^ (2 * m + 1) by ring]
        push_cast; rw [show (2 * (m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 2 by ring]
        field_simp [fac_ne (2 * m + 1), fac_ne (d - (m + 1)), hne3, hne4]; ring
      have htop : 2 * y * hOdd d d y = hEven (d + 1) (d + 1) y := by
        dsimp only [hOdd, hEven]; rw [Nat.sub_self, Nat.sub_self, show 2 * (d + 1) = (2 * d + 1) + 1 by ring]
        simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one,
          div_self (fac_ne (2 * d + 1)), div_self (fac_ne ((2 * d + 1) + 1))]; ring
      have hbot : -(2 * ((2 * d : ℕ) + 1 : ℝ) * hEven d 0 y) = hEven (d + 1) 0 y := by
        dsimp only [hEven]
        simp only [Nat.sub_zero, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one]
        rw [show 2 * (d + 1) = (2 * d + 1) + 1 by ring, fac_succ (2 * d + 1), fac_succ (2 * d), fac_succ d, pow_succ]
        have hne2 : ((d : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [fac_ne d, hne2]; ring
      rw [Finset.sum_range_succ (fun j => hOdd d j y) d, Finset.sum_range_succ' (fun j => hEven d j y) d,
        hT, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]; linarith
    refine ⟨heven_succ, ?_⟩
    rw [show 2 * (d + 1) + 1 = (2 * d + 1) + 2 by ring, hermitePhys_succ_succ (2 * d + 1) y,
      show 2 * d + 1 + 1 = 2 * (d + 1) by ring, heven_succ, ih_odd]
    have hbody : (∑ j ∈ Finset.range (d + 1), 2 * y * hEven (d + 1) j y) -
        (∑ j ∈ Finset.range (d + 1), 2 * ((2 * d + 1 : ℕ) + 1 : ℝ) * hOdd d j y) =
        ∑ j ∈ Finset.range (d + 1), hOdd (d + 1) j y := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdj : d + 1 - j = (d - j) + 1 := Nat.succ_sub hle
      have hfdj : (Nat.factorial (d + 1 - j) : ℝ) = ((d : ℝ) + 1 - (j : ℝ)) * (Nat.factorial (d - j) : ℝ) := by
        rw [hdj, fac_succ, Nat.cast_sub hle]; ring
      have hne3 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      have hne4 : (d : ℝ) + 1 - (j : ℝ) ≠ 0 := by linarith [show (j : ℝ) ≤ (d : ℝ) by exact_mod_cast hle]
      dsimp only [hEven, hOdd]
      rw [show (-1 : ℝ) ^ (d + 1 - j) = -((-1 : ℝ) ^ (d - j)) by rw [hdj, pow_succ]; ring, hfdj,
        fac_succ (2 * j), show 2 * (d + 1) + 1 = (2 * d + 2) + 1 by ring, fac_succ (2 * d + 2),
        show 2 * (d + 1) = (2 * d + 1) + 1 by ring, fac_succ (2 * d + 1),
        show (2 * y) ^ (2 * j + 1) = 2 * y * (2 * y) ^ (2 * j) by ring]
      push_cast; field_simp [fac_ne (2 * j), fac_ne (d - j), hne3, hne4]; ring
    have htop : 2 * y * hEven (d + 1) (d + 1) y = hOdd (d + 1) (d + 1) y := by
      dsimp only [hEven, hOdd]; rw [Nat.sub_self]
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one,
        div_self (fac_ne (2 * (d + 1))), div_self (fac_ne (2 * (d + 1) + 1))]; ring
    rw [Finset.sum_range_succ (fun j => hEven (d + 1) j y) (d + 1),
      Finset.sum_range_succ (fun j => hOdd (d + 1) j y) (d + 1), mul_add, Finset.mul_sum, Finset.mul_sum]; linarith

/-- Closed-form finite sum for even-degree physicists' Hermite polynomials `H_{2d}(y)`. -/
theorem hermitePhys_even_eq (d : ℕ) (y : ℝ) :
    hermitePhys (2 * d) y = ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ (d - j) *
      ((Nat.factorial (2 * d) : ℝ) / ((Nat.factorial (2 * j) : ℝ) * (Nat.factorial (d - j) : ℝ))) *
      (2 * y) ^ (2 * j) := (hermitePhys_even_odd_eq d y).1

/-- Closed-form finite sum for odd-degree physicists' Hermite polynomials `H_{2d+1}(y)`. -/
theorem hermitePhys_odd_eq (d : ℕ) (y : ℝ) :
    hermitePhys (2 * d + 1) y = ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ (d - j) *
      ((Nat.factorial (2 * d + 1) : ℝ) / ((Nat.factorial (2 * j + 1) : ℝ) * (Nat.factorial (d - j) : ℝ))) *
      (2 * y) ^ (2 * j + 1) := (hermitePhys_even_odd_eq d y).2

/-- Gaussian-kernel moment profile `γ_u(k) = (k! / (2k)!) * u^(2k)`. -/
noncomputable def jensenKernelMoment (u : ℝ) (k : ℕ) : ℝ :=
  ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * u ^ (2 * k)

private theorem neg_one_pow_mul_sub {d j : ℕ} (hj : j ≤ d) :
    (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - j) = (-1 : ℝ) ^ j := by
  rw [← pow_add, show d + (d - j) = j + 2 * (d - j) by
    calc d + (d - j) = (d - j + j) + (d - j) := by rw [Nat.sub_add_cancel hj]
      _ = j + 2 * (d - j) := by ring, pow_add, pow_mul]; norm_num

/-- All-`d` exact shift-`0` Hermite–Jensen kernel identity. -/
theorem jensen_shiftZero_hermite_kernel_eq (d : ℕ) (u s : ℝ) :
    jensenPoly (jensenKernelMoment u) d 0 (-(s ^ 2)) =
      (-1 : ℝ) ^ d * ((Nat.factorial d : ℝ) / (Nat.factorial (2 * d) : ℝ)) *
        hermitePhys (2 * d) (s * u / 2) := by
  unfold jensenPoly jensenKernelMoment; rw [hermitePhys_even_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (Nat.choose d j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (d - j) : ℝ) =
      (Nat.factorial d : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  rw [Nat.zero_add, show (-(s ^ 2)) ^ j = (-1 : ℝ) ^ j * s ^ (2 * j) by rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul],
    show (2 * (s * u / 2)) ^ (2 * j) = s ^ (2 * j) * u ^ (2 * j) by rw [show 2 * (s * u / 2) = s * u by ring, mul_pow],
    ← neg_one_pow_mul_sub hle, ← hch]
  field_simp [fac_ne (2 * j), fac_ne (2 * d), fac_ne (d - j)]

/-- All-`d` exact shift-`1` Hermite–Jensen kernel identity (division-free, valid for all `s, u`). -/
theorem jensen_shiftOne_hermite_kernel_eq (d : ℕ) (u s : ℝ) :
    s * jensenPoly (jensenKernelMoment u) d 1 (-(s ^ 2)) =
      (u / 2) * (-1 : ℝ) ^ d * ((Nat.factorial d : ℝ) / (Nat.factorial (2 * d + 1) : ℝ)) *
        hermitePhys (2 * d + 1) (s * u / 2) := by
  unfold jensenPoly jensenKernelMoment; rw [hermitePhys_odd_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (Nat.choose d j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (d - j) : ℝ) =
      (Nat.factorial d : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hne4 : ((j : ℝ) + 1) ≠ 0 := by positivity
  rw [show (-(s ^ 2)) ^ j = (-1 : ℝ) ^ j * s ^ (2 * j) by rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul],
    show (2 * (s * u / 2)) ^ (2 * j + 1) = s ^ (2 * j + 1) * u ^ (2 * j + 1) by
      rw [show 2 * (s * u / 2) = s * u by ring, mul_pow],
    Nat.add_comm 1 j, fac_succ j, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, fac_succ (2 * j + 1),
    show u ^ ((2 * j + 1) + 1) = u * u ^ (2 * j + 1) by ring,
    show s ^ (2 * j + 1) = s * s ^ (2 * j) by ring, ← neg_one_pow_mul_sub hle, ← hch]
  push_cast; rw [show (2 * (j : ℝ) + 1) + 1 = 2 * ((j : ℝ) + 1) by ring]
  field_simp [fac_ne (2 * j + 1), fac_ne (2 * d + 1), fac_ne (d - j), hne4]

/-! ## Section 2: All-`d` Heat-Recurrence Identity, Derivative Factor & Continuum Root Certificate -/

/-- Exact all-`k` heat-moment derivative scaling factor `4 * k + 2`. -/
theorem heat_moment_deriv_factor (k : ℕ) :
    ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
      ((Nat.factorial (2 * (k + 1)) : ℝ) / (Nat.factorial (k + 1) : ℝ)) = 4 * (k : ℝ) + 2 := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, fac_succ (2 * k + 1), fac_succ (2 * k), fac_succ k]
  have hne3 : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [fac_ne k, fac_ne (2 * k), hne3]; ring

/-- Heat-flow derivative polynomial `D_heat J^{d, 0}(x)` associated to moments `γ`. -/
def jensenHeatDeriv (γ : ℕ → ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * ((4 * (j : ℝ) + 2) * γ (j + 1)) * x ^ j

/-- All-`d` exact heat three-term recurrence for shift-`0` Jensen polynomials (`d ≥ 1`). -/
theorem jensenPoly_heat_threeTerm_recurrence (γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    (2 * (d : ℝ) + 1) * jensenPoly γ (d + 1) 0 x =
      (4 * (d : ℝ) + 1) * jensenPoly γ d 0 x -
        2 * (d : ℝ) * jensenPoly γ (d - 1) 0 x + (x / 2) * jensenHeatDeriv γ d x := by
  cases d with
  | zero => exact absurd hd (Nat.not_succ_le_zero 0)
  | succ k =>
    unfold jensenPoly jensenHeatDeriv; simp only [Nat.zero_add, Nat.add_sub_cancel]
    let f : ℕ → ℕ → ℝ := fun n j => (Nat.choose n j : ℝ) * γ j * x ^ j
    let g : ℕ → ℝ := fun j => (Nat.choose (k + 1) j : ℝ) * ((4 * (j : ℝ) + 2) * γ (j + 1)) * x ^ j
    have hpad : ∑ j ∈ Finset.range (k + 1), f k j = ∑ j ∈ Finset.range (k + 2), f k j := by
      symm; rw [Finset.sum_range_succ]; simp [f]
    have hS1 : ∑ j ∈ Finset.range (k + 3), f (k + 2) j =
        (∑ m ∈ Finset.range (k + 1), f (k + 2) (m + 1)) + f (k + 2) (k + 2) + f (k + 2) 0 := by
      rw [Finset.sum_range_succ' _ (k + 2), Finset.sum_range_succ _ (k + 1)]
    have hmid : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (∑ m ∈ Finset.range (k + 1), f (k + 2) (m + 1)) =
        (4 * ((k + 1 : ℕ) : ℝ) + 1) * (∑ m ∈ Finset.range (k + 1), f (k + 1) (m + 1)) -
        2 * ((k + 1 : ℕ) : ℝ) * (∑ m ∈ Finset.range (k + 1), f k (m + 1)) +
        (x / 2) * (∑ m ∈ Finset.range (k + 1), g m) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hpas1 : (Nat.choose (k + 2) (m + 1) : ℝ) = (Nat.choose (k + 1) m : ℝ) + (Nat.choose (k + 1) (m + 1) : ℝ) := by exact_mod_cast Nat.choose_succ_succ (k + 1) m
      have hpas0 : (Nat.choose (k + 1) (m + 1) : ℝ) = (Nat.choose k m : ℝ) + (Nat.choose k (m + 1) : ℝ) := by exact_mod_cast Nat.choose_succ_succ k m
      have habs1 : ((k + 1 : ℕ) : ℝ) * (Nat.choose k m : ℝ) = (Nat.choose (k + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_one_mul_choose_eq k m
      have habs2 : (Nat.choose (k + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) = (Nat.choose (k + 1) m : ℝ) * (((k + 1) - m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq (k + 1) m
      rw [Nat.cast_sub (Nat.le_succ_of_le hle)] at habs2; push_cast at habs1 habs2 ⊢
      have hcoeff : (2 * ((k : ℝ) + 1) + 1) * (Nat.choose (k + 2) (m + 1) : ℝ) =
          (4 * ((k : ℝ) + 1) + 1) * (Nat.choose (k + 1) (m + 1) : ℝ) -
            2 * ((k : ℝ) + 1) * (Nat.choose k (m + 1) : ℝ) + (2 * (m : ℝ) + 1) * (Nat.choose (k + 1) m : ℝ) := by
        linear_combination (2 * ((k : ℝ) + 1) + 1) * hpas1 - 2 * ((k : ℝ) + 1) * hpas0 - 2 * habs1 - 2 * habs2
      dsimp only [f, g]; rw [pow_succ' x m]; linear_combination (γ (m + 1) * (x * x ^ m)) * hcoeff
    change (2 * ((k + 1 : ℕ) : ℝ) + 1) * (∑ j ∈ Finset.range (k + 3), f (k + 2) j) =
      (4 * ((k + 1 : ℕ) : ℝ) + 1) * (∑ j ∈ Finset.range (k + 2), f (k + 1) j) -
        2 * ((k + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (k + 1), f k j) + (x / 2) * (∑ j ∈ Finset.range (k + 2), g j)
    rw [hpad, hS1, Finset.sum_range_succ' (f (k + 1)) (k + 1), Finset.sum_range_succ' (f k) (k + 1),
      Finset.sum_range_succ g (k + 1)]
    dsimp only [f, g]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one]
    rw [show x ^ (k + 2) = x * x ^ (k + 1) by ring]; push_cast at hmid ⊢; linarith

/-- Specialization of `jensenPoly_heat_threeTerm_recurrence` at a root `s` of `J^{d, 0}`. -/
theorem jensenPoly_heat_threeTerm_at_root (γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hroot : jensenPoly γ d 0 s = 0) :
    (2 * (d : ℝ) + 1) * jensenPoly γ (d + 1) 0 s =
      -(2 * (d : ℝ)) * jensenPoly γ (d - 1) 0 s + (s / 2) * jensenHeatDeriv γ d s := by
  have h := jensenPoly_heat_threeTerm_recurrence γ d hd s; rw [hroot] at h; linarith

/-- Taylor-margin sign preservation: `|F - T| ≤ B < |T|` forces `F` to keep the sign of `T`. -/
theorem taylor_margin_sign_preserve {F T B : ℝ} (herr : |F - T| ≤ B) (hmargin : B < |T|) :
    (0 < T → 0 < F) ∧ (T < 0 → F < 0) := by
  have hbounds := abs_sub_le_iff.mp herr
  exact ⟨fun hT => by rw [abs_of_pos hT] at hmargin; linarith, fun hT => by rw [abs_of_neg hT] at hmargin; linarith⟩

/-- Positive-margin form of Taylor sign preservation. -/
theorem taylor_margin_pos_of_gt {F T B : ℝ} (herr : |F - T| ≤ B) (hmargin : B < T) : 0 < F := by
  have hbounds := abs_sub_le_iff.mp herr; linarith

/-- Alternating-sign Taylor-margin preservation for witness checks `0 < (-1)^k * F`. -/
theorem taylor_margin_altSign_pos {F T B : ℝ} (k : ℕ) (herr : |F - T| ≤ B)
    (hmargin : B < (-1 : ℝ) ^ k * T) : 0 < (-1 : ℝ) ^ k * F := by
  refine taylor_margin_pos_of_gt ?_ hmargin
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact herr

/-- Alternating-sign preservation under an order-`m` Taylor remainder bound `M * r^(m+1) / (m+1)!`. -/
theorem taylor_remainder_altSign_pos {F T M r : ℝ} (k m : ℕ)
    (herr : |F - T| ≤ M * r ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
    (hmargin : M * r ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) < (-1 : ℝ) ^ k * T) :
    0 < (-1 : ℝ) ^ k * F := taylor_margin_altSign_pos k herr hmargin

/-- Intermediate-value strict interior root under opposite endpoint signs `f u * f v < 0`. -/
theorem exists_root_Ioo_of_mul_neg {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hf : ContinuousOn f (Set.Icc u v)) (hsign : f u * f v < 0) : ∃ r : ℝ, u < r ∧ r < v ∧ f r = 0 := by
  have ⟨r, ⟨hr1, hr2⟩, hfr⟩ : ∃ r ∈ Set.Icc u v, f r = 0 := by
    rcases mul_neg_iff.mp hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact intermediate_value_Icc' (le_of_lt huv) hf ⟨le_of_lt hv, le_of_lt hu⟩
    · exact intermediate_value_Icc (le_of_lt huv) hf ⟨le_of_lt hu, le_of_lt hv⟩
  exact ⟨r, lt_of_le_of_ne hr1 fun h => by rw [← h] at hfr; rw [hfr, zero_mul] at hsign; exact lt_irrefl 0 hsign,
    lt_of_le_of_ne hr2 fun h => by rw [h] at hfr; rw [hfr, mul_zero] at hsign; exact lt_irrefl 0 hsign, hfr⟩

/-- Continuous `λ`-interval root certificate: uniform alternating witness signs on `[a, b]` force
`d` strictly separated real roots for EVERY `λ ∈ [a, b]`. -/
theorem continuous_param_interval_roots_of_alternating_witnesses
    (F : ℝ → ℝ → ℝ) (a b : ℝ) (d : ℕ) (x : Fin (d + 1) → ℝ) (hx : StrictMono x)
    (hcont : ∀ lam ∈ Set.Icc a b, Continuous (F lam))
    (halt : ∀ lam ∈ Set.Icc a b, ∀ j : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - j.val) * F lam (x j)) :
    ∀ lam ∈ Set.Icc a b, ∃ r : Fin d → ℝ, StrictMono r ∧
        (∀ i : Fin d, x i.castSucc < r i ∧ r i < x i.succ) ∧ (∀ i : Fin d, F lam (r i) = 0) := by
  intro lam hlam
  have hstep : ∀ i : Fin d, ∃ r : ℝ, x i.castSucc < r ∧ r < x i.succ ∧ F lam r = 0 := fun i => by
    have hsub : d - (i.val + 1) + 1 = d - i.val := by rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt i.isLt)]
    have h1' : 0 < -((-1 : ℝ) ^ (d - (i.val + 1))) * F lam (x i.castSucc) := by
      have h1 := halt lam hlam i.castSucc
      rwa [show (-1 : ℝ) ^ (d - i.castSucc.val) = -((-1 : ℝ) ^ (d - (i.val + 1))) by
        simp only [Fin.val_castSucc]; rw [← hsub, pow_succ]; ring] at h1
    have h2' : 0 < (-1 : ℝ) ^ (d - (i.val + 1)) * F lam (x i.succ) := by simpa only [Fin.val_succ] using halt lam hlam i.succ
    have hmul : F lam (x i.castSucc) * F lam (x i.succ) < 0 := by
      have hprod := mul_pos h1' h2'
      have hsq : ((-1 : ℝ) ^ (d - (i.val + 1))) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    exact exists_root_Ioo_of_mul_neg (hx Fin.castSucc_lt_succ) (hcont lam hlam).continuousOn hmul
  choose r hr1 hr2 hr0 using hstep
  exact ⟨r, fun i j hij => lt_trans (hr2 i) (lt_of_le_of_lt (hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)) (hr1 j)),
    fun i => ⟨hr1 i, hr2 i⟩, hr0⟩

/-- Continuum root certificate directly from uniform Taylor-margin approximations on `[a, b]`. -/
theorem continuous_param_interval_roots_of_taylor_margin
    (F T : ℝ → ℝ → ℝ) (a b : ℝ) (d : ℕ) (B : ℝ → Fin (d + 1) → ℝ)
    (x : Fin (d + 1) → ℝ) (hx : StrictMono x) (hcont : ∀ lam ∈ Set.Icc a b, Continuous (F lam))
    (herr : ∀ lam ∈ Set.Icc a b, ∀ j : Fin (d + 1), |F lam (x j) - T lam (x j)| ≤ B lam j)
    (hmargin : ∀ lam ∈ Set.Icc a b, ∀ j : Fin (d + 1), B lam j < (-1 : ℝ) ^ (d - j.val) * T lam (x j)) :
    ∀ lam ∈ Set.Icc a b, ∃ r : Fin d → ℝ, StrictMono r ∧
        (∀ i : Fin d, x i.castSucc < r i ∧ r i < x i.succ) ∧ (∀ i : Fin d, F lam (r i) = 0) :=
  continuous_param_interval_roots_of_alternating_witnesses F a b d x hx hcont fun lam hlam j =>
    taylor_margin_altSign_pos (d - j.val) (herr lam hlam j) (hmargin lam hlam j)

/-! ## Section 3: Disjoint Prime-Power Depth & Chiral Mod-12 Weil Channel Conservation -/

private theorem finset_sum_fourWay_partition {ι : Type*} (S : Finset ι)
    (p₁ p₂ p₃ p₄ : ι → Prop) [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] [DecidablePred p₄]
    (h12 : ∀ i ∈ S, p₂ i → ¬ p₁ i) (h13 : ∀ i ∈ S, p₃ i → ¬ p₁ i ∧ ¬ p₂ i)
    (h4 : ∀ i ∈ S, (¬ p₁ i ∧ ¬ p₂ i ∧ ¬ p₃ i) ↔ p₄ i) (f : ι → ℝ) :
    ∑ i ∈ S, f i = (∑ i ∈ S.filter p₁, f i) + (∑ i ∈ S.filter p₂, f i) +
      (∑ i ∈ S.filter p₃, f i) + (∑ i ∈ S.filter p₄, f i) := by
  have hs1 := (Finset.sum_filter_add_sum_filter_not S p₁ f).symm
  have hs2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun i => ¬ p₁ i)) p₂ f).symm
  have hs3 := (Finset.sum_filter_add_sum_filter_not ((S.filter (fun i => ¬ p₁ i)).filter (fun i => ¬ p₂ i)) p₃ f).symm
  have hf2 : (S.filter (fun i => ¬ p₁ i)).filter p₂ = S.filter p₂ := by
    ext i; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨hi, _⟩, h⟩ => ⟨hi, h⟩, fun ⟨hi, h⟩ => ⟨⟨hi, h12 i hi h⟩, h⟩⟩
  have hf3 : ((S.filter (fun i => ¬ p₁ i)).filter (fun i => ¬ p₂ i)).filter p₃ = S.filter p₃ := by
    ext i; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨⟨hi, _⟩, _⟩, h⟩ => ⟨hi, h⟩, fun ⟨hi, h⟩ => ⟨⟨⟨hi, (h13 i hi h).1⟩, (h13 i hi h).2⟩, h⟩⟩
  have hf4 : ((S.filter (fun i => ¬ p₁ i)).filter (fun i => ¬ p₂ i)).filter (fun i => ¬ p₃ i) = S.filter p₄ := by
    ext i; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨⟨hi, ha⟩, hb⟩, hc⟩ => ⟨hi, (h4 i hi).mp ⟨ha, hb, hc⟩⟩,
      fun ⟨hi, hd⟩ => let ⟨ha, hb, hc⟩ := (h4 i hi).mpr hd; ⟨⟨⟨hi, ha⟩, hb⟩, hc⟩⟩
  rw [hf2] at hs2; rw [hf3, hf4] at hs3; linarith

/-- Exact 4-way prime-power depth conservation (`e = 1, 2, 3, ≥ 4`) over any finite index set. -/
theorem weil_depth_fourWay_partition_sum {ι : Type*}
    (S : Finset ι) (e : ι → ℕ) (he : ∀ i ∈ S, 1 ≤ e i) (f : ι → ℝ) :
    ∑ i ∈ S, f i =
      (∑ i ∈ S.filter (fun i => e i = 1), f i) + (∑ i ∈ S.filter (fun i => e i = 2), f i) +
      (∑ i ∈ S.filter (fun i => e i = 3), f i) + (∑ i ∈ S.filter (fun i => 4 ≤ e i), f i) := by
  refine finset_sum_fourWay_partition S (fun i => e i = 1) (fun i => e i = 2)
    (fun i => e i = 3) (fun i => 4 ≤ e i) (fun _ _ h => by rw [h]; norm_num)
    (fun _ _ h => ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩) (fun i hi => ?_) f
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun h4 => ⟨?_, ?_, ?_⟩⟩
  · have hge := he i hi
    rcases h : e i with _ | _ | _ | _ | k
    · rw [h] at hge; exact absurd hge (Nat.not_succ_le_zero 0)
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
    · exact Nat.le_add_left 4 k
  all_goals intro h; rw [h] at h4; norm_num at h4

/-- Exhaustive Mod-12 chiral classification of every prime into `W+ = {1, 5}`, `W- = {7, 11}`, `2`, or `3`. -/
theorem prime_mod12_cases (p : ℕ) (hp : Nat.Prime p) :
    (p % 12 = 1 ∨ p % 12 = 5) ∨ (p % 12 = 7 ∨ p % 12 = 11) ∨ p = 2 ∨ p = 3 := by
  by_cases hp2 : p = 2; · exact Or.inr (Or.inr (Or.inl hp2))
  by_cases hp3 : p = 3; · exact Or.inr (Or.inr (Or.inr hp3))
  have hmod2 : (p % 12) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 12)]; exact hp.eq_two_or_odd.resolve_left hp2
  have hmod3 : (p % 12) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 12)]
    exact fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hlt : p % 12 < 12 := Nat.mod_lt p (by norm_num)
  generalize hr : p % 12 = r at hmod2 hmod3 hlt
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> first
    | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr rfl)
    | exact Or.inr (Or.inl (Or.inl rfl)) | exact Or.inr (Or.inl (Or.inr rfl))
    | (norm_num at hmod2; done) | (norm_num at hmod3; done)
    | exact absurd hlt (not_lt_of_ge (Nat.le_add_left 12 k))

/-- Exact Mod-12 chiral channel conservation (`W+ = {1, 5}`, `W- = {7, 11}`, `2`, `3`) over primes. -/
theorem weil_mod12_chiral_partition_sum
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℝ) :
    ∑ p ∈ P, f p =
      (∑ p ∈ P.filter (fun p => p % 12 = 1 ∨ p % 12 = 5), f p) +
      (∑ p ∈ P.filter (fun p => p % 12 = 7 ∨ p % 12 = 11), f p) +
      (∑ p ∈ P.filter (fun p => p = 2), f p) + (∑ p ∈ P.filter (fun p => p = 3), f p) := by
  refine finset_sum_fourWay_partition P (fun p => p % 12 = 1 ∨ p % 12 = 5)
    (fun p => p % 12 = 7 ∨ p % 12 = 11) (fun p => p = 2) (fun p => p = 3)
    (fun _ _ h => by rintro (h' | h') <;> rcases h with h | h <;> rw [h'] at h <;> norm_num at h)
    (fun _ _ h => ⟨by rintro (h' | h') <;> rw [h] at h' <;> norm_num at h',
      by rintro (h' | h') <;> rw [h] at h' <;> norm_num at h'⟩) (fun p hp => ?_) f
  refine ⟨fun ⟨h1, h2, hne2⟩ => ?_, fun h3 => ⟨?_, ?_, by rw [h3]; norm_num⟩⟩
  · rcases prime_mod12_cases p (hP p hp) with hc | hc | hc | hc <;>
      first | exact absurd hc h1 | exact absurd hc h2 | exact absurd hc hne2 | exact hc
  all_goals rintro (h' | h') <;> rw [h3] at h' <;> norm_num at h'

/-- Nonnegativity of unweighted squared bandpass amplitudes. -/
theorem weil_squared_amplitude_nonneg {ι : Type*} (s : Finset ι) (h : ι → ℝ) :
    0 ≤ ∑ i ∈ s, (h i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (h i)

/-- Nonnegativity of weighted squared bandpass amplitudes under nonnegative channel weights. -/
theorem weil_weighted_squared_amplitude_nonneg {ι : Type*} (s : Finset ι)
    (w h : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) : 0 ≤ ∑ i ∈ s, w i * (h i) ^ 2 :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg (h i))

end

end ExactFlickerTheorem.RiemannHypothesis.Research.WeilBandpassChannelAndHeatFlowDerivativeBridge
