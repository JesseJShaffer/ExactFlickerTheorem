module

public import RiemannHypothesis.Research.WeilBandpassChannelAndHeatFlowDerivativeBridge
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HermiteLadderOperatorAndGaussianMultiplierBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.Riemann1859RealRootAndMellinChannelBridge
  (jensenPoly)
open ExactFlickerTheorem.RiemannHypothesis.Research.WeilBandpassChannelAndHeatFlowDerivativeBridge
  (hermitePhys hermitePhys_zero hermitePhys_one hermitePhys_succ_succ
   hermitePhys_even_threeTerm hermitePhys_even_eq hermitePhys_odd_eq
   jensen_shiftZero_hermite_kernel_eq)

/-!
# Run 21 `22-M3` — Hermite Ladder Operator, Exact IBP Lower-Vanishing & Gaussian Multiplier Bridge
Quarantined pure-`ℝ` bridge (`21-M3` reuse):
1. Universal `c = -2` difference-of-squares operator factorization, Gaussian annihilation,
   all-`n` physicists' Hermite derivative & even ladder sum, and algebraic odd-Hermite IBP moment
   pairing proving exact lower-ladder vanishing `B ≡ 0` at every Jensen root (`Run 27/28 A2`);
2. Exact `v ≥ 9` theta second-derivative tail bound and eventual operator positivity (`Run 27 A2`);
3. Matched-Gaussian multiplier rescaling, Turán-defect vs. relative-variance identity, and
   pure-real `#085` crescent moment transform with all-degree real-axis obstruction (`Run 27/29 A3`).
-/

private theorem fac_ne (n : ℕ) : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
private theorem fac_succ (n : ℕ) : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring
private theorem neg_one_pow_mul_eq_sub {d j : ℕ} (hj : j ≤ d) : (-1 : ℝ) ^ d * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (d - j) := by
  rw [← pow_add, show d + j = (d - j) + 2 * j by
    calc d + j = ((d - j) + j) + j := by rw [Nat.sub_add_cancel hj]
      _ = (d - j) + 2 * j := by ring, pow_add, pow_mul]; norm_num
private theorem hasDerivAt_pow_real (n : ℕ) (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
  induction n with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have hfun : (fun y : ℝ => y ^ (k + 1)) = fun y => y ^ k * y := funext fun y => pow_succ y k
    have hm : HasDerivAt (fun y : ℝ => y ^ k * y) ((k : ℝ) * x ^ (k - 1) * x + x ^ k * 1) x := ih.mul (hasDerivAt_id x)
    rw [hfun]; convert hm using 1
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; rw [pow_succ]; ring

/-! ## Section 1: Universal `c = -2` Operator Factorization, Hermite Ladder & IBP Pairing -/

/-- Inner derivative for the universal `c = -2` first-order factor `Φ'(x) + (t * x / 2) * Φ(x)`. -/
theorem hasDerivAt_c_neg2_inner_factor (Φ Φ' Φ'' : ℝ → ℝ) (t u : ℝ)
    (hΦ : HasDerivAt Φ (Φ' u) u) (hΦ' : HasDerivAt Φ' (Φ'' u) u) :
    HasDerivAt (fun x => Φ' x + (t * x / 2) * Φ x)
      (Φ'' u + (t * u / 2) * Φ' u + (t / 2) * Φ u) u := by
  have hlin : HasDerivAt (fun x => t * x / 2) (t / 2) u := by
    simpa [mul_one] using (((hasDerivAt_id u).const_mul t).div_const 2)
  convert hΦ'.add (hlin.mul hΦ) using 1; ring

/-- Universal `c = -2` difference-of-squares pointwise operator factorization (`Run 27 A2`). -/
theorem c_neg2_diffOfSquares_operator_factor (Φ Φ' Φ'' : ℝ → ℝ) (t u : ℝ) (ht : t ≠ 0)
    (hΦ : HasDerivAt Φ (Φ' u) u) (hΦ' : HasDerivAt Φ' (Φ'' u) u) :
    (4 / t) * Φ'' u - t * u ^ 2 * Φ u + 2 * Φ u =
      (4 / t) * (deriv (fun x => Φ' x + (t * x / 2) * Φ x) u -
        (t * u / 2) * (Φ' u + (t * u / 2) * Φ u)) := by
  rw [(hasDerivAt_c_neg2_inner_factor Φ Φ' Φ'' t u hΦ hΦ').deriv]; field_simp [ht]; ring

/-- Exact derivative of the matched Gaussian `exp(-t * x^2 / 4)` annihilated by `D_x + t x / 2`. -/
theorem gaussian_annihilated_by_c_neg2_factor (t u : ℝ) :
    HasDerivAt (fun x => Real.exp (-t * x ^ 2 / 4))
      (-(t * u / 2) * Real.exp (-t * u ^ 2 / 4)) u := by
  have harg : HasDerivAt (fun x : ℝ => -t * x ^ 2 / 4) (-(t * u / 2)) u := by
    convert (((hasDerivAt_pow_real 2 u).const_mul (-t)).div_const 4) using 1; ring
  convert harg.exp using 1; ring

/-- Pointwise annihilation `(D_x + t x / 2) exp(-t x^2 / 4) = 0`. -/
theorem gaussian_c_neg2_factor_deriv_eq_zero (t u : ℝ) :
    deriv (fun x => Real.exp (-t * x ^ 2 / 4)) u +
      (t * u / 2) * Real.exp (-t * u ^ 2 / 4) = 0 := by
  rw [(gaussian_annihilated_by_c_neg2_factor t u).deriv]; ring

private theorem hasDerivAt_hermitePhys_pair (n : ℕ) (x : ℝ) :
    HasDerivAt (hermitePhys n) (2 * (n : ℝ) * hermitePhys (n - 1) x) x ∧
    HasDerivAt (hermitePhys (n + 1)) (2 * ((n + 1 : ℕ) : ℝ) * hermitePhys n x) x := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · have h0 : hermitePhys 0 = fun _ => (1 : ℝ) := funext hermitePhys_zero
      rw [h0]; convert hasDerivAt_const x (1 : ℝ) using 1; simp
    · have h1 : hermitePhys 1 = fun y => 2 * y := funext hermitePhys_one
      have hd1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      change HasDerivAt (hermitePhys 1) _ x; rw [h1]; convert hd1 using 1
      simp [hermitePhys_zero]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hfun : hermitePhys (k + 2) =
        fun y => 2 * y * hermitePhys (k + 1) y - 2 * ((k : ℝ) + 1) * hermitePhys k y :=
      funext (hermitePhys_succ_succ k)
    change HasDerivAt (hermitePhys (k + 2)) _ x; rw [hfun]
    have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert (h2y.mul ih.2).sub (ih.1.const_mul (2 * ((k : ℝ) + 1))) using 1
    cases k with
    | zero =>
      rw [show (0 + 1 : ℕ) = 1 from rfl, hermitePhys_zero, hermitePhys_one]; push_cast; ring
    | succ m =>
      have hrec := hermitePhys_succ_succ m x
      rw [show m + 1 + 1 = m + 2 from rfl] at hrec ⊢
      simp only [Nat.add_sub_cancel]; push_cast at hrec ⊢
      linear_combination 2 * ((m : ℝ) + 2) * hrec

/-- All-`n` exact derivative law for physicists' Hermite polynomials `H_n'(x) = 2 n H_{n-1}(x)`. -/
theorem hasDerivAt_hermitePhys (n : ℕ) (x : ℝ) :
    HasDerivAt (hermitePhys n) (2 * (n : ℝ) * hermitePhys (n - 1) x) x :=
  (hasDerivAt_hermitePhys_pair n x).1

/-- Scaled Hermite derivative `d/du H_n(σ u / 2) = σ n H_{n-1}(σ u / 2)`. -/
theorem hasDerivAt_hermitePhys_scaled (n : ℕ) (σ u : ℝ) :
    HasDerivAt (fun x => hermitePhys n (σ * x / 2))
      (σ * (n : ℝ) * hermitePhys (n - 1) (σ * u / 2)) u := by
  have hlin : HasDerivAt (fun x : ℝ => σ * x / 2) (σ / 2) u := by
    simpa using (((hasDerivAt_id u).const_mul σ).div_const 2)
  change HasDerivAt (hermitePhys n ∘ fun x => σ * x / 2) _ u
  convert (hasDerivAt_hermitePhys n (σ * u / 2)).comp u hlin using 1; ring

/-- Exact even Hermite ladder identity (`d ≥ 1`, `Run 27/28 A2`):
`(D_u + σ^2 u / 2) H_{2d}(σ u / 2) = (σ / 2) (H_{2d+1}(σ u / 2) + 8 d H_{2d-1}(σ u / 2))`. -/
theorem hermitePhys_even_ladder_sum (d : ℕ) (hd : 1 ≤ d) (σ u : ℝ) :
    deriv (fun x => hermitePhys (2 * d) (σ * x / 2)) u +
        (σ ^ 2 * u / 2) * hermitePhys (2 * d) (σ * u / 2) =
      (σ / 2) * (hermitePhys (2 * d + 1) (σ * u / 2) +
        8 * (d : ℝ) * hermitePhys (2 * d - 1) (σ * u / 2)) := by
  rw [(hasDerivAt_hermitePhys_scaled (2 * d) σ u).deriv]
  cases d with
  | zero => exact absurd hd (Nat.not_succ_le_zero 0)
  | succ k =>
    have hrec := hermitePhys_succ_succ (2 * k + 1) (σ * u / 2)
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      show (2 * k + 1) + 1 - 1 = 2 * k + 1 by exact Nat.add_sub_cancel (2 * k + 1) 1,
      show (2 * k + 1) + 1 + 1 = (2 * k + 1) + 2 by ring, hrec]
    push_cast; ring

/-- Algebraic even-Hermite moment pairing `⟨Φ, H_{2n}(σ · / 2)⟩` for moments `I k = ∫ u^{2k} Φ`. -/
noncomputable def evenHermiteMomentPairing (I : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - k) *
    ((Nat.factorial (2 * n) : ℝ) / ((Nat.factorial (2 * k) : ℝ) * (Nat.factorial (n - k) : ℝ))) *
    I k * t ^ k

/-- Algebraic odd-Hermite IBP pairing `(1/σ) ⟨Φ' + (t u / 2) Φ, H_{2m+1}(σ · / 2)⟩`
encoding `∫ u^{2j+1} Φ' = -(2j + 1) I_j` purely algebraically (zero measure imports). -/
noncomputable def oddHermiteIBPPairing (I : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) *
    ((Nat.factorial (2 * m + 1) : ℝ) /
      ((Nat.factorial (2 * j + 1) : ℝ) * (Nat.factorial (m - j) : ℝ))) *
    (-(2 * (j : ℝ) + 1) * I j + (t / 2) * I (j + 1)) * t ^ j

/-- Point-mass specialization: `evenHermiteMomentPairing (u^(2k)) n (σ^2) = H_{2n}(σ u / 2)`. -/
theorem evenHermiteMomentPairing_pointMass (u σ : ℝ) (n : ℕ) :
    evenHermiteMomentPairing (fun k => u ^ (2 * k)) n (σ ^ 2) =
      hermitePhys (2 * n) (σ * u / 2) := by
  unfold evenHermiteMomentPairing; rw [hermitePhys_even_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show 2 * (σ * u / 2) = σ * u by ring, mul_pow, ← pow_mul]; ring

private noncomputable def eTerm (I : ℕ → ℝ) (n k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n - k) * ((Nat.factorial (2 * n) : ℝ) / ((Nat.factorial (2 * k) : ℝ) * (Nat.factorial (n - k) : ℝ))) * I k * t ^ k
private noncomputable def oTerm1 (I : ℕ → ℝ) (m j : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (m - j) * ((Nat.factorial (2 * m + 1) : ℝ) / ((Nat.factorial (2 * j + 1) : ℝ) * (Nat.factorial (m - j) : ℝ))) * (-2 * (2 * (j : ℝ) + 1) * I j) * t ^ j
private noncomputable def oTerm2 (I : ℕ → ℝ) (m j : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (m - j) * ((Nat.factorial (2 * m + 1) : ℝ) / ((Nat.factorial (2 * j + 1) : ℝ) * (Nat.factorial (m - j) : ℝ))) * I (j + 1) * t ^ (j + 1)

/-- Exact all-`m` algebraic raising identity `2 * oddHermiteIBPPairing I m t = evenHermiteMomentPairing I (m + 1) t`
mirroring `2 y H_{2m+1}(y) - H'_{2m+1}(y) = H_{2m+2}(y)` (`Run 28 A2 L147`). -/
theorem oddHermiteIBPPairing_two_mul_eq_even (I : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    2 * oddHermiteIBPPairing I m t = evenHermiteMomentPairing I (m + 1) t := by
  have hsplit : 2 * oddHermiteIBPPairing I m t =
      (∑ j ∈ Finset.range (m + 1), oTerm1 I m j t) +
        (∑ j ∈ Finset.range (m + 1), oTerm2 I m j t) := by
    unfold oddHermiteIBPPairing; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [oTerm1, oTerm2]; rw [pow_succ]; ring
  have hmid : (∑ j ∈ Finset.range m, oTerm1 I m (j + 1) t) +
      (∑ j ∈ Finset.range m, oTerm2 I m j t) =
      ∑ j ∈ Finset.range m, eTerm I (m + 1) (j + 1) t := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < m := Finset.mem_range.mp hj
    have hmj : m - (j + 1) + 1 = m - j := by rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
    have hfmj : (Nat.factorial (m - j) : ℝ) = ((m : ℝ) - (j : ℝ)) * (Nat.factorial (m - (j + 1)) : ℝ) := by
      rw [← hmj, Nat.factorial_succ, Nat.cast_mul, hmj, Nat.cast_sub (le_of_lt hlt)]
    have hne3 : (m : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hlt))
    dsimp only [oTerm1, oTerm2, eTerm]
    rw [Nat.succ_sub_succ_eq_sub,
      show (-1 : ℝ) ^ (m - j) = -((-1 : ℝ) ^ (m - (j + 1))) by rw [← hmj, pow_succ]; ring,
      hfmj, show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by ring, fac_succ (2 * j + 2),
      show 2 * (j + 1) = (2 * j + 1) + 1 by ring, fac_succ (2 * j + 1),
      show 2 * (m + 1) = (2 * m + 1) + 1 by ring, fac_succ (2 * m + 1)]
    push_cast
    rw [show (2 * (j : ℝ) + 1) + 1 = 2 * (j : ℝ) + 2 by ring,
      show (2 * (j : ℝ) + 2) + 1 = 2 * (j : ℝ) + 3 by ring]
    field_simp [fac_ne (2 * j + 1), fac_ne (m - (j + 1)), hne3,
      (by positivity : (2 * (j : ℝ) + 2) ≠ 0), (by positivity : (2 * (j : ℝ) + 3) ≠ 0)]; ring
  have hbot : oTerm1 I m 0 t = eTerm I (m + 1) 0 t := by
    dsimp only [oTerm1, eTerm]
    simp only [Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, Nat.cast_zero, mul_zero, zero_add, one_mul, pow_zero, mul_one]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, fac_succ (2 * m + 1), fac_succ m, pow_succ]
    push_cast; field_simp [fac_ne m, (by positivity : ((m : ℝ) + 1) ≠ 0)]; ring
  have htop : oTerm2 I m m t = eTerm I (m + 1) (m + 1) t := by
    dsimp only [oTerm2, eTerm]; rw [Nat.sub_self, Nat.sub_self]
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_self (fac_ne (2 * m + 1)), div_self (fac_ne (2 * (m + 1)))]
  have hT : evenHermiteMomentPairing I (m + 1) t =
      (∑ j ∈ Finset.range m, eTerm I (m + 1) (j + 1) t) + eTerm I (m + 1) (m + 1) t + eTerm I (m + 1) 0 t := by
    change ∑ k ∈ Finset.range (m + 2), eTerm I (m + 1) k t = _
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
  rw [hsplit, Finset.sum_range_succ' (fun j => oTerm1 I m j t) m,
    Finset.sum_range_succ (fun j => oTerm2 I m j t) m, hT]; linarith

/-- Half-line normalization bridge connecting `evenHermiteMomentPairing` directly to `jensenPoly`
under `γ_k = 2 * (k! / (2k)!) * I_k` (`Run 25/28` half-line moment convention). -/
theorem evenHermiteMomentPairing_eq_jensenPoly (I γ : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (hγ : ∀ k, γ k = 2 * ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * I k) :
    evenHermiteMomentPairing I n t =
      (-1 : ℝ) ^ n * ((Nat.factorial (2 * n) : ℝ) / (2 * (Nat.factorial n : ℝ))) *
        jensenPoly γ n 0 (-t) := by
  unfold evenHermiteMomentPairing jensenPoly; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
      (Nat.factorial n : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hch_ne : (Nat.choose n k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hle)
  rw [Nat.zero_add, hγ k, neg_eq_neg_one_mul t, mul_pow, ← neg_one_pow_mul_eq_sub hle, ← hch]
  field_simp [fac_ne k, fac_ne (2 * k), fac_ne (n - k), hch_ne]

/-- Exact algebraic odd-Hermite IBP upper- and lower-ladder identities (`Run 28 A2 L147-L149`):
`A = -2 * oddHermiteIBPPairing I d t` equals the signed `(d + 1)`-th Jensen polynomial, and
`B = -16 d * oddHermiteIBPPairing I (d - 1) t` equals `-4 d (-1)^d ((2d)! / d!) J^{d, 0}(-t)`. -/
theorem hermite_odd_ibp_moment_pairing (I γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (t : ℝ)
    (hγ : ∀ k, γ k = 2 * ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * I k) :
    -2 * oddHermiteIBPPairing I d t =
        (-1 : ℝ) ^ d * ((2 * (d : ℝ) + 1) * (Nat.factorial (2 * d) : ℝ) / (Nat.factorial d : ℝ)) *
          jensenPoly γ (d + 1) 0 (-t) ∧
    -16 * (d : ℝ) * oddHermiteIBPPairing I (d - 1) t =
        -4 * (d : ℝ) * (-1 : ℝ) ^ d * ((Nat.factorial (2 * d) : ℝ) / (Nat.factorial d : ℝ)) *
          jensenPoly γ d 0 (-t) := by
  constructor
  · have h1 := oddHermiteIBPPairing_two_mul_eq_even I d t
    have h2 := evenHermiteMomentPairing_eq_jensenPoly I γ (d + 1) t hγ
    have hne : ((d : ℝ) + 1) ≠ 0 := by positivity
    have hstep : -2 * oddHermiteIBPPairing I d t = -evenHermiteMomentPairing I (d + 1) t := by linarith
    rw [hstep, h2, pow_succ, show 2 * (d + 1) = (2 * d + 1) + 1 by ring,
      fac_succ (2 * d + 1), fac_succ (2 * d), fac_succ d]
    push_cast; field_simp [fac_ne d, hne]; ring
  · have h1 := oddHermiteIBPPairing_two_mul_eq_even I (d - 1) t
    rw [Nat.sub_add_cancel hd] at h1
    have h2 := evenHermiteMomentPairing_eq_jensenPoly I γ d t hγ
    have hstep : -16 * (d : ℝ) * oddHermiteIBPPairing I (d - 1) t =
        -8 * (d : ℝ) * evenHermiteMomentPairing I d t := by linear_combination -8 * (d : ℝ) * h1
    rw [hstep, h2]; field_simp [fac_ne d]; ring

/-- Exact lower-ladder vanishing `B_{d,k} ≡ 0` at every root `-t` of `J^{d, 0}` (`Run 28 A2`,
`#300 R28-GUARD-HERMITE-LOWER-TERM-NONZERO-AT-ROOT`): the factored integral collapses
identically onto the pure upper-ladder `(d + 1)`-th Jensen polynomial `A_{d,k}`. -/
theorem hermite_lower_ladder_eq_zero_at_jensen_root (I γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (t : ℝ)
    (hγ : ∀ k, γ k = 2 * ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * I k)
    (hroot : jensenPoly γ d 0 (-t) = 0) :
    -16 * (d : ℝ) * oddHermiteIBPPairing I (d - 1) t = 0 ∧
    -2 * oddHermiteIBPPairing I d t + (-16 * (d : ℝ) * oddHermiteIBPPairing I (d - 1) t) =
      (-1 : ℝ) ^ d * ((2 * (d : ℝ) + 1) * (Nat.factorial (2 * d) : ℝ) / (Nat.factorial d : ℝ)) *
        jensenPoly γ (d + 1) 0 (-t) := by
  obtain ⟨hA, hB⟩ := hermite_odd_ibp_moment_pairing I γ d hd t hγ
  rw [hroot, mul_zero] at hB
  exact ⟨hB, by rw [hA, hB, add_zero]⟩

/-! ## Section 2: Exact `v ≥ 9` Theta Tail Positivity (`Run 27 A2 L154`) -/

/-- For every `v ≥ 9`, the theta second-derivative polynomial strictly dominates `v^2 (4 v^2 - 6 v)`. -/
theorem theta_second_deriv_poly_gt_vsq_lead {v : ℝ} (hv : 9 ≤ v) :
    v ^ 2 * (4 * v ^ 2 - 6 * v) < 16 * v ^ 4 - 112 * v ^ 3 + 165 * v ^ 2 - (75 / 2) * v := by
  have hvpos : 0 < v := by linarith
  have h1 : 0 < v ^ 3 * (12 * v - 106) := mul_pos (pow_pos hvpos 3) (by linarith)
  have h2 : 0 < v * (165 * v - 75 / 2) := mul_pos hvpos (by linarith)
  linarith

/-- Eventual positivity of the quadratic operator tail `4 a^2 / t - t u^2` whenever `t u < 2 a`. -/
theorem operator_eventual_pos_of_sq_lower {t u a : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (h : t * u < 2 * a) :
    0 < 4 * a ^ 2 / t - t * u ^ 2 := by
  have htu : 0 ≤ t * u := mul_nonneg (le_of_lt ht) hu
  have hdiv : 0 < (4 * a ^ 2 - t ^ 2 * u ^ 2) / t := div_pos (by nlinarith) ht
  rwa [show (4 * a ^ 2 - t ^ 2 * u ^ 2) / t = 4 * a ^ 2 / t - t * u ^ 2 by field_simp [ne_of_gt ht]] at hdiv

/-- Pointwise operator positivity `(4 / t) Φ''(u) - t u^2 Φ(u) > 0` once `Φ'' / Φ ≥ a^2` and `t u < 2 a`. -/
theorem operator_pos_of_second_deriv_ratio_lower {t u a Φu Φ''u : ℝ}
    (ht : 0 < t) (hu : 0 ≤ u) (hΦ : 0 < Φu) (hratio : a ^ 2 * Φu ≤ Φ''u) (h : t * u < 2 * a) :
    0 < (4 / t) * Φ''u - t * u ^ 2 * Φu := by
  have hmul : 0 < (4 * a ^ 2 / t - t * u ^ 2) * Φu := mul_pos (operator_eventual_pos_of_sq_lower ht hu h) hΦ
  have h1 := mul_le_mul_of_nonneg_left hratio (show (0 : ℝ) ≤ 4 / t by positivity)
  linarith [show (4 * a ^ 2 / t - t * u ^ 2) * Φu = (4 / t) * (a ^ 2 * Φu) - t * u ^ 2 * Φu by ring]

/-! ## Section 3: Matched-Gaussian Rescaling, Turán-Variance Law & `#085` Crescent Transform -/

/-- Matched-Gaussian multiplier rescaling law for all-`(d, n)` Jensen polynomials (`Run 27 A3`). -/
theorem jensenPoly_gaussian_multiplier_rescale (γ : ℕ → ℝ) (c0 r : ℝ) (hc0 : c0 ≠ 0) (hr : r ≠ 0)
    (d n : ℕ) (x : ℝ) :
    jensenPoly (fun k => γ k / (c0 * r ^ k)) d n x =
      (1 / (c0 * r ^ n)) * jensenPoly γ d n (x / r) := by
  unfold jensenPoly; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only; rw [pow_add, div_pow]
  field_simp [hc0, pow_ne_zero n hr, pow_ne_zero j hr]

/-- Positive-dilation form `m_k = a^k γ_k / γ_0` (`Run 27 A3 L377`). -/
theorem jensenPoly_matched_gaussian_dilation (γ : ℕ → ℝ) (c0 a : ℝ) (hc0 : c0 ≠ 0) (ha : a ≠ 0)
    (d n : ℕ) (x : ℝ) :
    jensenPoly (fun k => a ^ k * γ k / c0) d n x =
      (a ^ n / c0) * jensenPoly γ d n (a * x) := by
  have h := jensenPoly_gaussian_multiplier_rescale γ c0 a⁻¹ hc0 (inv_ne_zero ha) d n x
  have hfun : (fun k => γ k / (c0 * (a⁻¹) ^ k)) = (fun k => a ^ k * γ k / c0) := by
    funext k; rw [inv_pow]; field_simp [hc0, pow_ne_zero k ha]
  rw [hfun] at h; rw [h, inv_pow, div_inv_eq_mul]; field_simp [hc0, pow_ne_zero n ha]

/-- Exact Turán-defect vs. relative-variance identity (`1 ≤ j`, `Run 27 A3`):
`1 - γ_{j-1} γ_{j+1} / γ_j^2 = 2 / (2j + 1) - ((2j - 1) / (2j + 1)) * (M_{j-1} M_{j+1} / M_j^2 - 1)`. -/
theorem turan_defect_eq_two_div_sub_relVar (γ M : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hγ : ∀ k, γ k = ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * M k)
    (hMj : M j ≠ 0) :
    1 - γ (j - 1) * γ (j + 1) / (γ j) ^ 2 =
      2 / (2 * (j : ℝ) + 1) -
        ((2 * (j : ℝ) - 1) / (2 * (j : ℝ) + 1)) *
          (M (j - 1) * M (j + 1) / (M j) ^ 2 - 1) := by
  cases j with
  | zero => exact absurd hj (Nat.not_succ_le_zero 0)
  | succ k =>
    simp only [Nat.add_sub_cancel]; rw [hγ k, hγ (k + 1), hγ (k + 2)]
    rw [show 2 * (k + 2) = (2 * k + 3) + 1 by ring, fac_succ (2 * k + 3), fac_succ (2 * k + 2),
      show 2 * (k + 1) = (2 * k + 1) + 1 by ring, fac_succ (2 * k + 1), fac_succ (2 * k),
      fac_succ (k + 1), fac_succ k]
    push_cast
    rw [show (2 * (k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 2 by ring,
      show (2 * (k : ℝ) + 2) + 1 = 2 * (k : ℝ) + 3 by ring,
      show (2 * (k : ℝ) + 3) + 1 = 2 * (k : ℝ) + 4 by ring,
      show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring]
    field_simp [fac_ne k, fac_ne (2 * k), hMj,
      (by positivity : ((k : ℝ) + 1) ≠ 0), (by positivity : ((k : ℝ) + 2) ≠ 0),
      (by positivity : (2 * (k : ℝ) + 1) ≠ 0), (by positivity : (2 * (k : ℝ) + 2) ≠ 0),
      (by positivity : (2 * (k : ℝ) + 3) ≠ 0), (by positivity : (2 * (k : ℝ) + 4) ≠ 0)]
    ring

/-- Pure-real `#085` crescent moment transform multiplying `∑ γ_k x^k / k!` by `1 + α x + β x^2` (`Run 29 A3`). -/
def crescentMomentTransform (γ : ℕ → ℝ) (α β : ℝ) : ℕ → ℝ
  | 0 => γ 0
  | 1 => γ 1 + α * γ 0
  | k + 2 => γ (k + 2) + α * ((k : ℝ) + 2) * γ (k + 1) + β * ((k : ℝ) + 2) * ((k : ℝ) + 1) * γ k

@[simp] theorem crescentMomentTransform_zero (γ : ℕ → ℝ) (α β : ℝ) : crescentMomentTransform γ α β 0 = γ 0 := rfl
@[simp] theorem crescentMomentTransform_one (γ : ℕ → ℝ) (α β : ℝ) : crescentMomentTransform γ α β 1 = γ 1 + α * γ 0 := rfl
@[simp] theorem crescentMomentTransform_succ_succ (γ : ℕ → ℝ) (α β : ℝ) (k : ℕ) :
    crescentMomentTransform γ α β (k + 2) =
      γ (k + 2) + α * ((k : ℝ) + 2) * γ (k + 1) + β * ((k : ℝ) + 2) * ((k : ℝ) + 1) * γ k := rfl

private theorem hasDerivAt_jensenPoly_at_zero (γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) :
    HasDerivAt (fun x => jensenPoly γ d 0 x) ((d : ℝ) * γ 1) 0 := by
  cases d with
  | zero => exact absurd hd (Nat.not_succ_le_zero 0)
  | succ m =>
    have hfun : (fun x => jensenPoly γ (m + 1) 0 x) =
        fun x => ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) * γ j * x ^ j := by
      funext x; unfold jensenPoly; simp only [Nat.zero_add]
    rw [hfun]
    have hsum : HasDerivAt
        (fun x => ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) * γ j * x ^ j)
        (∑ j ∈ Finset.range (m + 2),
          (Nat.choose (m + 1) j : ℝ) * γ j * ((j : ℝ) * (0 : ℝ) ^ (j - 1))) 0 :=
      HasDerivAt.fun_sum (u := Finset.range (m + 2))
        (A := fun j x => (Nat.choose (m + 1) j : ℝ) * γ j * x ^ j)
        (A' := fun j => (Nat.choose (m + 1) j : ℝ) * γ j * ((j : ℝ) * (0 : ℝ) ^ (j - 1)))
        fun j _ => (hasDerivAt_pow_real j (0 : ℝ)).const_mul _
    convert hsum using 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range m,
        (Nat.choose (m + 1) (j + 2) : ℝ) * γ (j + 2) *
          (((j + 2 : ℕ) : ℝ) * (0 : ℝ) ^ ((j + 2) - 1)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [show (j + 2) - 1 = j + 1 by exact Nat.add_sub_cancel (j + 1) 1,
          zero_pow (Nat.succ_ne_zero j)]; ring
    rw [htail, Nat.choose_one_right]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_self, pow_zero, zero_mul, mul_zero,
      mul_one, add_zero, zero_add]

private theorem hasDerivAt_prod_one_add_mul_at_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → ℝ) :
    HasDerivAt (fun x => ∏ i ∈ s, (1 + r i * x)) (∑ i ∈ s, r i) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, (1 + r i * x)) =
        fun x => (1 + r a * x) * ∏ i ∈ s, (1 + r i * x) := funext fun x => Finset.prod_insert ha
    rw [hfun, Finset.sum_insert ha]
    have hfa : HasDerivAt (fun x : ℝ => 1 + r a * x) (0 + r a * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul (r a))
    have hprod0 : (∏ i ∈ s, (1 + r i * (0 : ℝ))) = 1 := by simp
    convert hfa.mul ih using 1; rw [hprod0]; ring

/-- All-degree real-axis obstruction (`Run 29 A3 L214`): whenever `0 < γ 0` and `γ 1 < 0`,
`J^{d, 0}` (`d ≥ 1`) cannot factor as `γ 0 * ∏ (1 + r_i x)` with all `r_i > 0` (all roots negative). -/
theorem crescent_realAxis_no_allNeg_roots (γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (h0 : 0 < γ 0) (h1 : γ 1 < 0) :
    ¬ ∃ r : Fin d → ℝ, (∀ i, 0 < r i) ∧
      (∀ x, jensenPoly γ d 0 x = γ 0 * ∏ i : Fin d, (1 + r i * x)) := by
  rintro ⟨r, hr, hfac⟩
  have hL := hasDerivAt_jensenPoly_at_zero γ d hd
  have hR := (hasDerivAt_prod_one_add_mul_at_zero (Finset.univ : Finset (Fin d)) r).const_mul (γ 0)
  rw [show (fun x => jensenPoly γ d 0 x) = fun x => γ 0 * ∏ i : Fin d, (1 + r i * x) from funext hfac] at hL
  have heq : (d : ℝ) * γ 1 = γ 0 * ∑ i : Fin d, r i := hL.unique hR
  have hsum_pos : 0 < ∑ i : Fin d, r i := Finset.sum_pos (fun i _ => hr i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hL_neg : (d : ℝ) * γ 1 < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hd) h1
  have hR_pos : 0 < γ 0 * ∑ i : Fin d, r i := mul_pos h0 hsum_pos
  linarith

/-- Specialization of `crescent_realAxis_no_allNeg_roots` to the `#085` crescent moment transform
when `0 < γ 0` and `γ 1 + α * γ 0 < 0`. -/
theorem crescentMomentTransform_realAxis_no_allNeg_roots (γ : ℕ → ℝ) (α β : ℝ)
    (d : ℕ) (hd : 1 ≤ d) (h0 : 0 < γ 0) (h1 : γ 1 + α * γ 0 < 0) :
    ¬ ∃ r : Fin d → ℝ, (∀ i, 0 < r i) ∧
      (∀ x, jensenPoly (crescentMomentTransform γ α β) d 0 x =
        crescentMomentTransform γ α β 0 * ∏ i : Fin d, (1 + r i * x)) :=
  crescent_realAxis_no_allNeg_roots (crescentMomentTransform γ α β) d hd h0 h1

end

end ExactFlickerTheorem.RiemannHypothesis.Research.HermiteLadderOperatorAndGaussianMultiplierBridge
