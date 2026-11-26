import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
import LegendreClosure.LegendreSingleSquareShellCapstone

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PythagoreanPentagonalAndCubicSpawningBridge

open scoped BigOperators

/-!
# Pythagorean Pentagonal 0-Carry Spawning, Exact-Depth `U(W_p)` Wavelet Lift,
  5 Euclidean Solids `Δ³`, Cubic `C-A` Centered-Hexagonal Law, Ptolemy's *Harmonics*
  & Centered-Block `B_i` Return Clocks

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`/`ℚ`, zero forbidden tokens or overrides)
formalization of the unconditional `NSC-3`, `NSC-4`, `NSC-9`, `NSC-10`, `NSC-11`, & `NSC-12`
algebraic discoveries:

1. **Generalized Pentagonal Square-Onset Lattice & Euler–`χ_{+12}` Sign Law (`NSC-3`):**
   `(6k - 1)^2 = 24 P_5(k) + 1`, `(6k + 1)^2 = 24 P_5(-k) + 1`, alternating gnomons `(k, 2k+1)`,
   polygonal `Δ² P_s(n) = s - 2`, and `(-1)^k = χ_{+12}(6k ± 1) = χ_4(6k + 1) = -χ_4(6k - 1)`.
2. **Zero-Carry Base-`p^{2e}` Pentagonal Spawning, Unique-Residue `IFF` & Exact-Depth `U(W_p)` Wavelet Lift (`NSC-4`, `NSC-11`):**
   `P(p^e m) = p^{2e} P(m) + P(p^e)` with `P(p^e) < p^{2e}` (exact mod/div zero-carry law),
   `p^e ∣ x ↔ P(x) % p^{2e} = P(p^e)`, repeated squaring `P(x^2) = 24 P(x)^2 + 2 P(x)`,
   exact-depth `V_{p,=e}` extended zero-dropout lock across `[p^e p_next, p^e p_next^2)`,
   generalized Ptolemaic homophony `(p^e m_2)/(p^e m_1) = m_2/m_1`, and `p^{2e}` Pentagonal gap dilation.
3. **5 Euclidean Solids `Δ³` Ladder, Exact `6k ± 1` Cubic-Onset (`C-A`) Centered-Hexagonal Law & 3D Cubic Spawning (`NSC-12`):**
   Exact `Δ³ = (1, 6, 4, 27, 15)` for Tetrahedron, Cube, Octahedron, Dodecahedron, Icosahedron;
   `∑_{j=1}^n H_j = n^3`; `(6k - 1)^3 + 1 = 18 k H_{2k}` and `(6k + 1)^3 - 1 = 18 k H_{2k+1}`;
   `Dod_k = P_5(k) * (3k - 2)`; and 3D Cubic Spawning `C(p^e m) = p^{3e} C(m) + p^e m P(p^e)`.
4. **Pythagorean `(A, G, H, C)` Musical-Proportion Triangle, Ptolemy *Almagest*–*Harmonics* Algebraic Bridge & Prime-Gap Epimoric Telescope (`NSC-9`, `NSC-10`, `NSC-11`):**
   `(ab)^2 + (12 ΔP)^2 = (12 ΣP + 1)^2`, pure-`ℚ` `(A, G, H, C)` & Cayley–Ptolemy unit-circle
   identities `z_M(r) = (H/C, g/C)`, `r/M = (b/a - 1)/(b/a + 1)`, and `∏_{m=a}^{b-1} (m+1)/m = b/a`.
5. **Centered Block `B_i = (6i - 1, 6i + 1)` 4-Slot Pairwise Coprimality & Directional `(2u, m - 2u)` Return Clocks.**
-/

-- ============================================================================
-- Section 1: Polygonal `Δ²`, Generalized Pentagonal Lattice & Euler–`χ_{+12}` Sign
-- ============================================================================

/-- `s`-gonal polygonal number `P_s(n) = n * ((s - 2) * n - (s - 4)) / 2` in `ℤ` (valid for `s ≥ 3`). -/
def polygonalInt (s n : ℤ) : ℤ :=
  (n * ((s - 2) * n - (s - 4))) / 2

/-- Normalized pentagonal coordinate `P(x) = (x^2 - 1) / 24` for 6-rough `x`. -/
def pentCoord (x : ℕ) : ℕ :=
  (x ^ 2 - 1) / 24

/-- Positive branch generalized pentagonal number `P_5(k) = k * (3k - 1) / 2`. -/
def genPentPos (k : ℕ) : ℕ :=
  k * (3 * k - 1) / 2

/-- Negative branch generalized pentagonal number `P_5(-k) = k * (3k + 1) / 2`. -/
def genPentNeg (k : ℕ) : ℕ :=
  k * (3 * k + 1) / 2

/-- Mod-4 Dirichlet character sign `χ_4(n) ∈ {1, -1, 0}` on `ℕ`. -/
def chi4Sign (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Mod-12 quadratic character sign `χ_{+12}(n) ∈ {1, -1, 0}` on `ℕ` (`1, 11 ↦ +1`; `5, 7 ↦ -1`). -/
def chi12Sign (n : ℕ) : ℤ :=
  if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0

/-- **Polygonal Constant Second-Difference Law (`Δ² P_s(n) = s - 2`):**
    Doubled form avoiding integer division rounding; immediately yields exact `Δ² = s - 2`. -/
theorem polygonal_two_mul_second_diff (s n : ℤ) :
    let f : ℤ → ℤ := fun m => m * ((s - 2) * m - (s - 4))
    (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) = 2 * (s - 2) := by
  dsimp only
  ring

private theorem two_dvd_mul_three_sub_one (k : ℕ) : 2 ∣ k * (3 * k - 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (3 * (m + m) - 1), by ring⟩
  · refine ⟨(2 * m + 1) * (3 * m + 1), ?_⟩
    have h : 3 * (2 * m + 1) - 1 = 2 * (3 * m + 1) := by lia
    rw [h]; ring

private theorem two_dvd_mul_three_add_one (k : ℕ) : 2 ∣ k * (3 * k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (3 * (m + m) + 1), by ring⟩
  · refine ⟨(2 * m + 1) * (3 * m + 2), ?_⟩
    have h : 3 * (2 * m + 1) + 1 = 2 * (3 * m + 2) := by lia
    rw [h]; ring

/-- **Generalized Pentagonal Square-Onset Lattice & Alternating Gnomon Laws (`NSC-3`):**
    `(6k - 1)^2 = 24 P_5(k) + 1`, `(6k + 1)^2 = 24 P_5(-k) + 1`,
    with inner gnomon `P_5(-k) - P_5(k) = k` and outer gnomon `P_5(k+1) - P_5(-k) = 2k + 1`. -/
theorem generalized_pentagonal_square_onset_and_gnomons {k : ℕ} (hk : 1 ≤ k) :
    (6 * k - 1) ^ 2 = 24 * genPentPos k + 1 ∧
    (6 * k + 1) ^ 2 = 24 * genPentNeg k + 1 ∧
    genPentNeg k - genPentPos k = k ∧
    genPentPos (k + 1) - genPentNeg k = 2 * k + 1 := by
  have h2m : 2 * genPentPos k = k * (3 * k - 1) := Nat.mul_div_cancel' (two_dvd_mul_three_sub_one k)
  have h2p : 2 * genPentNeg k = k * (3 * k + 1) := Nat.mul_div_cancel' (two_dvd_mul_three_add_one k)
  have h2n : 2 * genPentPos (k + 1) = (k + 1) * (3 * (k + 1) - 1) :=
    Nat.mul_div_cancel' (two_dvd_mul_three_sub_one (k + 1))
  have h3k : 3 * k = (3 * k - 1) + 1 := (Nat.sub_add_cancel (by lia)).symm
  have h6k : 6 * k = (6 * k - 1) + 1 := (Nat.sub_add_cancel (by lia)).symm
  have h3k1 : 3 * (k + 1) - 1 = 3 * k + 2 := by lia
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have : 2 * genPentNeg k = 2 * genPentPos k + 2 * k := by nlinarith
    lia
  · rw [h3k1] at h2n
    have : 2 * genPentPos (k + 1) = 2 * genPentNeg k + 2 * (2 * k + 1) := by nlinarith
    lia

/-- **Exact Euler Pentagonal Sign = Mod-12 Quadratic Character Law (`NSC-3`):**
    `(-1)^k = χ_{+12}(6k + 1) = χ_{+12}(6k - 1) = χ_4(6k + 1) = -χ_4(6k - 1)` for every `k ≥ 1`. -/
theorem euler_pentagonal_sign_eq_chi12_and_chi4 {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ) ^ k = chi12Sign (6 * k + 1) ∧
    (-1 : ℤ) ^ k = chi12Sign (6 * k - 1) ∧
    (-1 : ℤ) ^ k = chi4Sign (6 * k + 1) ∧
    (-1 : ℤ) ^ k = -chi4Sign (6 * k - 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by lia
    have hpow : (-1 : ℤ) ^ (m + m) = 1 := by
      have : m + m = 2 * m := by ring
      rw [this, pow_mul]; norm_num
    have h1 : (6 * (m + m) + 1) % 12 = 1 := by
      have : 6 * (m + m) + 1 = 12 * m + 1 := by ring
      rw [this, Nat.mul_add_mod]
    have h2 : (6 * (m + m) - 1) % 12 = 11 := by
      have : 6 * (m + m) - 1 = 12 * (m - 1) + 11 := by lia
      rw [this, Nat.mul_add_mod]
    have h3 : (6 * (m + m) + 1) % 4 = 1 := by
      have : 6 * (m + m) + 1 = 4 * (3 * m) + 1 := by ring
      rw [this, Nat.mul_add_mod]
    have h4 : (6 * (m + m) - 1) % 4 = 3 := by
      have : 6 * (m + m) - 1 = 4 * (3 * m - 1) + 3 := by lia
      rw [this, Nat.mul_add_mod]
    simp [chi12Sign, chi4Sign, hpow, h1, h2, h3, h4]
  · have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have h1 : (6 * (2 * m + 1) + 1) % 12 = 7 := by
      have : 6 * (2 * m + 1) + 1 = 12 * m + 7 := by ring
      rw [this, Nat.mul_add_mod]
    have h2 : (6 * (2 * m + 1) - 1) % 12 = 5 := by
      have : 6 * (2 * m + 1) - 1 = 12 * m + 5 := by lia
      rw [this, Nat.mul_add_mod]
    have h3 : (6 * (2 * m + 1) + 1) % 4 = 3 := by
      have : 6 * (2 * m + 1) + 1 = 4 * (3 * m + 1) + 3 := by ring
      rw [this, Nat.mul_add_mod]
    have h4 : (6 * (2 * m + 1) - 1) % 4 = 1 := by
      have : 6 * (2 * m + 1) - 1 = 4 * (3 * m + 1) + 1 := by lia
      rw [this, Nat.mul_add_mod]
    simp [chi12Sign, chi4Sign, hpow, h1, h2, h3, h4]

-- ============================================================================
-- Section 2: Zero-Carry Base-`p^{2e}` Pentagonal Spawning & `U(W_p)` Wavelet Lift
-- ============================================================================

/-- Every integer coprime to `6` satisfies `24 ∣ (x^2 - 1)` and `x^2 = 24 * pentCoord x + 1`. -/
theorem coprime_six_sq_eq_twentyfour_mul_pentCoord {x : ℕ} (hx : Nat.Coprime x 6) :
    24 ∣ (x ^ 2 - 1) ∧ x ^ 2 = 24 * pentCoord x + 1 := by
  have hx1 : 1 ≤ x := by
    by_contra h0
    have : x = 0 := by lia
    rw [this] at hx
    norm_num at hx
  have hmod6 : x % 6 = 1 ∨ x % 6 = 5 := by
    have hlt : x % 6 < 6 := Nat.mod_lt x (by norm_num)
    have hcop_mod : Nat.Coprime (x % 6) 6 := by
      rw [Nat.Coprime, ← Nat.gcd_rec 6 x]; exact hx.symm
    generalize hr : x % 6 = r at hlt hcop_mod
    interval_cases r
    · norm_num at hcop_mod
    · exact Or.inl rfl
    · norm_num at hcop_mod
    · norm_num at hcop_mod
    · norm_num at hcop_mod
    · exact Or.inr rfl
  have hdvd : 24 ∣ (x ^ 2 - 1) := by
    rcases hmod6 with h1 | h5
    · set k := x / 6
      have hxk : x = 6 * k + 1 := by have := Nat.div_add_mod x 6; lia
      rcases k with _ | j
      · rw [hxk]; norm_num
      · have hsq := (generalized_pentagonal_square_onset_and_gnomons (Nat.succ_pos j)).2.1
        rw [hxk]
        refine ⟨genPentNeg (j + 1), ?_⟩
        lia
    · set k := x / 6
      have hxk : x = 6 * (k + 1) - 1 := by have := Nat.div_add_mod x 6; lia
      have hsq := (generalized_pentagonal_square_onset_and_gnomons (Nat.succ_pos k)).1
      rw [hxk]
      refine ⟨genPentPos (k + 1), ?_⟩
      lia
  refine ⟨hdvd, ?_⟩
  have hmul : 24 * pentCoord x = x ^ 2 - 1 := Nat.mul_div_cancel' hdvd
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  lia

/-- **Multiplicative Affine Pentagonal Spawning Law (`NSC-4`):**
    For all `x, y` coprime to `6`, `P(x * y) = x^2 * P(y) + P(x) = P(x) + P(y) + 24 P(x) P(y)`. -/
theorem pentCoord_mul_affine {x y : ℕ} (hx : Nat.Coprime x 6) (hy : Nat.Coprime y 6) :
    pentCoord (x * y) = x ^ 2 * pentCoord y + pentCoord x ∧
    pentCoord (x * y) = pentCoord x + pentCoord y + 24 * pentCoord x * pentCoord y := by
  have hxy : Nat.Coprime (x * y) 6 := hx.mul_left hy
  have h1 := (coprime_six_sq_eq_twentyfour_mul_pentCoord hx).2
  have h2 := (coprime_six_sq_eq_twentyfour_mul_pentCoord hy).2
  have h3 := (coprime_six_sq_eq_twentyfour_mul_pentCoord hxy).2
  have hmul : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- **Zero-Carry Base-`p^{2e}` Pentagonal Spawning & Unique-Residue `IFF` Depth Detector (`NSC-4`):**
    For any prime `p ≥ 5`, `e ≥ 1`, and 6-rough `m`:
    1. `pentCoord (p^e) < p^{2e}` (strictly `< 1/24` of the base!), so base-`p^{2e}` has ZERO carry:
       `pentCoord (p^e * m) % p^{2e} = pentCoord (p^e)` and `pentCoord (p^e * m) / p^{2e} = pentCoord m`.
    2. For ANY 6-rough `x`, `p^e ∣ x ↔ pentCoord x % p^{2e} = pentCoord (p^e)`. -/
theorem pentCoord_zero_carry_and_unique_residue_iff {p e : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (_he : 1 ≤ e) :
    let B := p ^ (2 * e)
    pentCoord (p ^ e) < B ∧
    (∀ m : ℕ, Nat.Coprime m 6 →
      pentCoord (p ^ e * m) = B * pentCoord m + pentCoord (p ^ e) ∧
      pentCoord (p ^ e * m) % B = pentCoord (p ^ e) ∧
      pentCoord (p ^ e * m) / B = pentCoord m) ∧
    (∀ x : ℕ, Nat.Coprime x 6 →
      (p ^ e ∣ x ↔ pentCoord x % B = pentCoord (p ^ e))) := by
  intro B
  have hcop_p6 : Nat.Coprime p 6 := by
    have h2 : ¬ 2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; lia
    have h3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; lia
    have hc2 : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; lia)
    have hc3 : Nat.Coprime p 3 := (hp.coprime_iff_not_dvd).mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; lia)
    simpa [show (6 : ℕ) = 2 * 3 by norm_num] using hc2.mul_right hc3
  have hcop_pe6 : Nat.Coprime (p ^ e) 6 := hcop_p6.pow_left e
  have hsq_pe := (coprime_six_sq_eq_twentyfour_mul_pentCoord hcop_pe6).2
  have hB_eq : (p ^ e) ^ 2 = B := by dsimp [B]; rw [← pow_mul, mul_comm]
  have hB_pos : 0 < B := pow_pos hp.pos _
  have hlt : pentCoord (p ^ e) < B := by lia
  refine ⟨hlt, ?_, ?_⟩
  · intro m hm
    have haff := (pentCoord_mul_affine hcop_pe6 hm).1
    rw [hB_eq] at haff
    refine ⟨haff, ?_, ?_⟩
    · rw [haff, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    · rw [haff, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  · intro x hx
    constructor
    · rintro ⟨m, rfl⟩
      have hm6 : Nat.Coprime m 6 := (Nat.coprime_mul_iff_left.mp hx).2
      have haff := (pentCoord_mul_affine hcop_pe6 hm6).1
      rw [hB_eq] at haff
      rw [haff, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    · intro hmod
      have hsq_x := (coprime_six_sq_eq_twentyfour_mul_pentCoord hx).2
      -- 24 * P(x) ≡ 24 * P(p^e) = B - 1 (mod B) ⇒ B ∣ x^2 = (24 * P(x) + 1)
      have hcop24 : Nat.Coprime 24 B := by
        have hcop_p23 : Nat.Coprime p (2 * 3) := hcop_p6
        have hcop_p24 : Nat.Coprime p 24 := by
          have hc2 : Nat.Coprime p 2 := (Nat.coprime_mul_iff_right.mp hcop_p23).1
          have hc3 : Nat.Coprime p 3 := (Nat.coprime_mul_iff_right.mp hcop_p23).2
          have hc8 : Nat.Coprime p 8 := by
            simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using hc2.pow_right 3
          simpa [show (24 : ℕ) = 8 * 3 by norm_num] using hc8.mul_right hc3
        exact (hcop_p24.pow_left (2 * e)).symm
      have hx2_mod : x ^ 2 % B = 0 := by
        have h1 : (24 * pentCoord x + 1) % B = (24 * (pentCoord x % B) + 1) % B := by
          conv_lhs => rw [Nat.add_mod, Nat.mul_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [hsq_x, h1, hmod, ← hsq_pe, hB_eq, Nat.mod_self]
      have hB_dvd_x2 : B ∣ x ^ 2 := Nat.dvd_of_mod_eq_zero hx2_mod
      rw [← hB_eq] at hB_dvd_x2
      exact (Nat.pow_dvd_pow_iff (show 2 ≠ 0 by norm_num)).mp hB_dvd_x2

/-- **Repeated-Squaring Pentagonal Recurrence (`NSC-4`):**
    `P(x^2) = 24 * P(x)^2 + 2 * P(x)` for every 6-rough `x`. -/
theorem pentCoord_sq_recurrence {x : ℕ} (hx : Nat.Coprime x 6) :
    pentCoord (x ^ 2) = 24 * (pentCoord x) ^ 2 + 2 * pentCoord x := by
  have h := (pentCoord_mul_affine hx hx).2
  rw [← sq] at h
  linarith

/-- **Exact-Depth `U(W_p)` Wavelet Lift, Extended Zero-Dropout Lock & Ptolemaic Homophony (`NSC-11`):**
    Inside `V_{p,=e} = {p^e * m : Coprime m W_p}` where `W_p = p * B_p` is divisible by every prime `≤ p`
    and `p_next` is the smallest prime `> p`:
    1. Every cofactor `m ∈ [p_next, p_next^2)` with `Coprime m W_p` is **unconditionally prime**
       (zero wheel dropouts across the entire extended shell `[p^e * p_next, p^e * p_next^2)`!).
    2. Generalized Ptolemaic Homophony: `((p^e * m₂ : ℚ) / (p^e * m₁ : ℚ)) = (m₂ : ℚ) / (m₁ : ℚ)`.
    3. Exact `p^{2e}` Pentagonal Wavelet Gap Scaling for `p ≥ 5` and 6-rough `m₁ ≤ m₂`. -/
theorem exactDepth_wavelet_extended_lock_and_homophony {p e W_p p_next : ℕ}
    (hp : p.Prime)
    (hWp : ∀ q : ℕ, q.Prime → q ≤ p → q ∣ W_p)
    (hnext : ∀ q : ℕ, q.Prime → p < q → p_next ≤ q) :
    (∀ m : ℕ, Nat.Coprime m W_p → 2 ≤ m → m < p_next ^ 2 → Nat.Prime m) ∧
    (∀ m₁ m₂ : ℕ, 0 < m₁ →
      ((p ^ e * m₂ : ℕ) : ℚ) / ((p ^ e * m₁ : ℕ) : ℚ) = (m₂ : ℚ) / (m₁ : ℚ)) ∧
    (5 ≤ p → ∀ m₁ m₂ : ℕ, Nat.Coprime m₁ 6 → Nat.Coprime m₂ 6 → m₁ ≤ m₂ →
      pentCoord (p ^ e * m₂) - pentCoord (p ^ e * m₁) =
        p ^ (2 * e) * (pentCoord m₂ - pentCoord m₁)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm hm2 hlt
    by_contra hnp
    set q := m.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by lia)
    have hq_dvd : q ∣ m := Nat.minFac_dvd m
    have hq_sq : q ^ 2 ≤ m := by simpa [sq] using Nat.minFac_sq_le_self (by lia) hnp
    have hq_gt_p : p < q := by
      by_contra hle
      have hdW : q ∣ W_p := hWp q hq_pr (Nat.le_of_not_gt hle)
      have hd1 : q ∣ Nat.gcd m W_p := Nat.dvd_gcd hq_dvd hdW
      rw [hm.gcd_eq_one] at hd1
      exact absurd (Nat.le_of_dvd Nat.zero_lt_one hd1) (by have := hq_pr.two_le; lia)
    have hge : p_next ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (hnext q hq_pr hq_gt_p) 2
    lia
  · intro m₁ m₂ _hm₁
    have hpe_ne : (p : ℚ) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
    push_cast
    exact mul_div_mul_left (m₂ : ℚ) (m₁ : ℚ) hpe_ne
  · intro hp5 m₁ m₂ hm₁ hm₂ hle
    have hcop_p6 : Nat.Coprime p 6 := by
      have hc2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; lia)
      have hc3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; lia)
      simpa [show (6 : ℕ) = 2 * 3 by norm_num] using hc2.mul_right hc3
    have hpe6 : Nat.Coprime (p ^ e) 6 := hcop_p6.pow_left e
    have h1 := (pentCoord_mul_affine hpe6 hm₁).1
    have h2 := (pentCoord_mul_affine hpe6 hm₂).1
    have hpow : (p ^ e) ^ 2 = p ^ (2 * e) := by rw [← pow_mul, mul_comm]
    rw [hpow] at h1 h2
    have hP_le : pentCoord m₁ ≤ pentCoord m₂ := by
      have s1 := (coprime_six_sq_eq_twentyfour_mul_pentCoord hm₁).2
      have s2 := (coprime_six_sq_eq_twentyfour_mul_pentCoord hm₂).2
      have : m₁ ^ 2 ≤ m₂ ^ 2 := Nat.pow_le_pow_left hle 2
      lia
    rw [h1, h2, Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]

-- ============================================================================
-- Section 3: 5 Euclidean Solids `Δ³`, Cubic `C-A` Centered-Hexagonal & 3D Spawning
-- ============================================================================

/-- Centered hexagonal (`{6, 3}`) figurate number `H_n = 3n(n - 1) + 1`. -/
def centeredHex (n : ℕ) : ℕ :=
  3 * n * (n - 1) + 1

/-- Normalized 3D cubic spawning coordinate `C(x) = (x^3 - x) / 24 = x * P(x)`. -/
def cubicCoord (x : ℕ) : ℕ :=
  (x ^ 3 - x) / 24

/-- Dodecahedral (`{5, 3}`) figurate number `Dod_n = n(3n - 1)(3n - 2) / 2`. -/
def dodNum (n : ℕ) : ℕ :=
  n * (3 * n - 1) * (3 * n - 2) / 2

/-- Tetrahedral (`{3, 3}`) figurate number `Tet_n = n(n + 1)(n + 2) / 6`. -/
def tetNum (n : ℕ) : ℕ :=
  n * (n + 1) * (n + 2) / 6

/-- **5 Euclidean (Platonic) Solids Constant Third-Difference Law (`Δ³ = (1, 6, 4, 27, 15)`):**
    Denominator-cleared `ℤ` polynomials (`6*Tet`, `Cube`, `3*Oct`, `2*Dod`, `2*Ico`). -/
theorem five_euclidean_solids_third_diff (n : ℤ) :
    let d3 : (ℤ → ℤ) → ℤ := fun f => f (n + 3) - 3 * f (n + 2) + 3 * f (n + 1) - f n
    d3 (fun m => m * (m + 1) * (m + 2)) = 6 * 1 ∧
    d3 (fun m => m ^ 3) = 6 ∧
    d3 (fun m => m * (2 * m ^ 2 + 1)) = 3 * 4 ∧
    d3 (fun m => m * (3 * m - 1) * (3 * m - 2)) = 2 * 27 ∧
    d3 (fun m => m * (5 * m ^ 2 - 5 * m + 2)) = 2 * 15 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Stacking centered hexagons `{6, 3}` builds exact cubes: `∑_{j=1}^n H_j = n^3`. -/
theorem centeredHex_sum_eq_cube (n : ℕ) :
    ∑ j ∈ Finset.range n, centeredHex (j + 1) = n ^ 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold centeredHex
    have : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [this]
    ring

/-- **Exact `6k ± 1` Cubic-Onset (`C-A`) Centered-Hexagonal & Dodecahedral Laws (`NSC-12`):**
    1. `(6k - 1)^3 + 1 = 18 * k * H_{2k}` and `(6k + 1)^3 - 1 = 18 * k * H_{2k+1}`;
    2. `Dod_k = P_5(k) * (3k - 2)` for every `k ≥ 1`. -/
theorem six_k_pm_one_cube_centeredHex_and_dod {k : ℕ} (hk : 1 ≤ k) :
    (6 * k - 1) ^ 3 + 1 = 18 * k * centeredHex (2 * k) ∧
    (6 * k + 1) ^ 3 - 1 = 18 * k * centeredHex (2 * k + 1) ∧
    dodNum k = genPentPos k * (3 * k - 2) := by
  have h6k : 6 * k = (6 * k - 1) + 1 := (Nat.sub_add_cancel (by lia)).symm
  have h2k : 2 * k = (2 * k - 1) + 1 := (Nat.sub_add_cancel (by lia)).symm
  have h2m : 2 * genPentPos k = k * (3 * k - 1) := Nat.mul_div_cancel' (two_dvd_mul_three_sub_one k)
  refine ⟨?_, ?_, ?_⟩
  · unfold centeredHex
    have hz : (((6 * k - 1) ^ 3 + 1 : ℕ) : ℤ) = ((18 * k * (3 * (2 * k) * (2 * k - 1) + 1) : ℕ) : ℤ) := by
      have h6 : 1 ≤ 6 * k := by lia
      have h2 : 1 ≤ 2 * k := by lia
      push_cast [Nat.cast_sub h6, Nat.cast_sub h2]
      ring
    exact_mod_cast hz
  · unfold centeredHex
    have hsub : 2 * k + 1 - 1 = 2 * k := Nat.add_sub_cancel _ 1
    rw [hsub]
    have hcube : (6 * k + 1) ^ 3 = 18 * k * (3 * (2 * k + 1) * (2 * k) + 1) + 1 := by ring
    lia
  · unfold dodNum
    have hdiv : 2 ∣ k * (3 * k - 1) * (3 * k - 2) :=
      dvd_mul_of_dvd_left (two_dvd_mul_three_sub_one k) (3 * k - 2)
    have hd : 2 * (k * (3 * k - 1) * (3 * k - 2) / 2) = k * (3 * k - 1) * (3 * k - 2) :=
      Nat.mul_div_cancel' hdiv
    nlinarith

/-- **3D Cubic Spawning Law (`NSC-12`):**
    For every 6-rough `x`, `cubicCoord x = x * pentCoord x`, `4 * cubicCoord x = tetNum (x - 1)`,
    and for any 6-rough `a, b`, `cubicCoord (a * b) = a^3 * cubicCoord b + a * b * pentCoord a`. -/
theorem cubicCoord_tet_and_spawning {a b : ℕ} (ha : Nat.Coprime a 6) (hb : Nat.Coprime b 6) :
    cubicCoord a = a * pentCoord a ∧
    4 * cubicCoord a = tetNum (a - 1) ∧
    cubicCoord (a * b) = a ^ 3 * cubicCoord b + a * b * pentCoord a := by
  have hC : ∀ x : ℕ, Nat.Coprime x 6 → cubicCoord x = x * pentCoord x ∧ 24 * cubicCoord x = x ^ 3 - x := by
    intro x hx
    have hsq := (coprime_six_sq_eq_twentyfour_mul_pentCoord hx).2
    have hcube : x ^ 3 - x = 24 * (x * pentCoord x) := by
      have hx3 : x ^ 3 = x * x ^ 2 := by ring
      rw [hx3, hsq]
      have : x * (24 * pentCoord x + 1) = 24 * (x * pentCoord x) + x := by ring
      lia
    have hval : cubicCoord x = x * pentCoord x := by
      unfold cubicCoord
      rw [hcube, Nat.mul_div_right _ (by norm_num)]
    exact ⟨hval, by lia⟩
  have haC := hC a ha
  have hbC := hC b hb
  have habC := hC (a * b) (ha.mul_left hb)
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ha; norm_num at ha
  refine ⟨haC.1, ?_, ?_⟩
  · unfold tetNum
    have hsub1 : a - 1 + 1 = a := Nat.sub_add_cancel ha1
    have hsub2 : a - 1 + 2 = a + 1 := by lia
    rw [hsub1, hsub2]
    have hprod : (a - 1) * a * (a + 1) = a ^ 3 - a := by
      have hz : (((a - 1) * a * (a + 1) : ℕ) : ℤ) = ((a ^ 3 - a : ℕ) : ℤ) := by
        have ha3 : a ≤ a ^ 3 := by
          calc a = a * 1 := (mul_one a).symm
          _ ≤ a * a ^ 2 := Nat.mul_le_mul_left a (by nlinarith)
          _ = a ^ 3 := by ring
        push_cast [Nat.cast_sub ha1, Nat.cast_sub ha3]
        ring
      exact_mod_cast hz
    rw [hprod, ← haC.2]
    have : 24 * cubicCoord a = 6 * (4 * cubicCoord a) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  · have haff := (pentCoord_mul_affine ha hb).1
    rw [habC.1, hbC.1, haff]
    ring

-- ============================================================================
-- Section 4: Pythagorean `(A, G, H, C)`, Ptolemy *Almagest*–*Harmonics* & Epimoric Telescope
-- ============================================================================

/-- **Pythagorean–Pentagonal Right Triangle in Pure `ℕ` (`NSC-4`, `NSC-9`):**
    For all 6-rough `a ≤ b`:
    `24 * (P(b) - P(a)) = (b - a) * (a + b)` and
    `(a * b)^2 + (12 * (P(b) - P(a)))^2 = (12 * (P(a) + P(b)) + 1)^2`. -/
theorem pythagorean_pentagonal_right_triangle_nat {a b : ℕ}
    (ha : Nat.Coprime a 6) (hb : Nat.Coprime b 6) (hle : a ≤ b) :
    24 * (pentCoord b - pentCoord a) = (b - a) * (a + b) ∧
    (a * b) ^ 2 + (12 * (pentCoord b - pentCoord a)) ^ 2 =
      (12 * (pentCoord a + pentCoord b) + 1) ^ 2 := by
  have sa := (coprime_six_sq_eq_twentyfour_mul_pentCoord ha).2
  have sb := (coprime_six_sq_eq_twentyfour_mul_pentCoord hb).2
  have hP_le : pentCoord a ≤ pentCoord b := by
    have : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hle 2
    lia
  have hdiff : 24 * (pentCoord b - pentCoord a) = (b - a) * (a + b) := by
    have hba : b = (b - a) + a := (Nat.sub_add_cancel hle).symm
    have : 24 * (pentCoord b - pentCoord a) + 24 * pentCoord a = 24 * pentCoord b := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hP_le]
    nlinarith
  refine ⟨hdiff, ?_⟩
  have h1 : 2 * (12 * (pentCoord b - pentCoord a)) = (b - a) * (a + b) := by lia
  have h2 : 2 * (12 * (pentCoord a + pentCoord b) + 1) = a ^ 2 + b ^ 2 := by lia
  have h4 : 4 * ((a * b) ^ 2 + (12 * (pentCoord b - pentCoord a)) ^ 2) =
      4 * (12 * (pentCoord a + pentCoord b) + 1) ^ 2 := by
    have hsq1 : (2 * (12 * (pentCoord b - pentCoord a))) ^ 2 = ((b - a) * (a + b)) ^ 2 :=
      congrArg (· ^ 2) h1
    have hsq2 : (2 * (12 * (pentCoord a + pentCoord b) + 1)) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 :=
      congrArg (· ^ 2) h2
    have hz : ((4 * (a * b) ^ 2 + ((b - a) * (a + b)) ^ 2 : ℕ) : ℤ) = (((a ^ 2 + b ^ 2) ^ 2 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hle]
      ring
    have hnat : 4 * (a * b) ^ 2 + ((b - a) * (a + b)) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by exact_mod_cast hz
    linarith [show (2 * (12 * (pentCoord b - pentCoord a))) ^ 2 =
                4 * (12 * (pentCoord b - pentCoord a)) ^ 2 by ring,
              show (2 * (12 * (pentCoord a + pentCoord b) + 1)) ^ 2 =
                4 * (12 * (pentCoord a + pentCoord b) + 1) ^ 2 by ring]
  lia

/-- **Pythagorean `(A, G, H, C)` Musical-Proportion & Ptolemy *Almagest*–*Harmonics* Rational Bridge (`NSC-9`, `NSC-10`):**
    For `0 < a, 0 < b` in `ℚ`, let `M = (a+b)/2`, `r = (b-a)/2`, `H = 2ab/(a+b)`, `C = (a^2+b^2)/(a+b)`:
    1. `M * H = a * b` (`A * H = G^2`) and `H^2 + (b - a)^2 = C^2`;
    2. Ptolemaic unit circle `z_M(r)` equals `(H/C, (b-a)/C)` identically;
    3. Cayley–Harmonics log-pitch ratio `r / M = (b/a - 1) / (b/a + 1)`. -/
theorem pythagorean_AGHC_ptolemy_almagest_harmonics_rat {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    let M : ℚ := (a + b) / 2
    let r : ℚ := (b - a) / 2
    let H : ℚ := 2 * a * b / (a + b)
    let C : ℚ := (a ^ 2 + b ^ 2) / (a + b)
    M * H = a * b ∧
    H ^ 2 + (b - a) ^ 2 = C ^ 2 ∧
    (M ^ 2 - r ^ 2) / (M ^ 2 + r ^ 2) = H / C ∧
    (2 * M * r) / (M ^ 2 + r ^ 2) = (b - a) / C ∧
    r / M = (b / a - 1) / (b / a + 1) := by
  intro M r H C
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hsq : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hM2r2 : M ^ 2 + r ^ 2 ≠ 0 := by
    have : M ^ 2 + r ^ 2 = (a ^ 2 + b ^ 2) / 2 := by dsimp [M, r]; ring
    rw [this]; exact div_ne_zero hsq (by norm_num)
  have hC0 : C ≠ 0 := div_ne_zero hsq hab
  have hba1 : b / a + 1 ≠ 0 := ne_of_gt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [M, H]; field_simp
  · dsimp [H, C]; field_simp; ring
  · dsimp [M, r, H, C]; field_simp; ring
  · dsimp [M, r, C]; field_simp; ring
  · dsimp [M, r]; field_simp; ring

/-- **Ptolemy's Multiplicative Prime-Gap Epimoric Telescope (`NSC-11`):**
    `∏_{m=a}^{b-1} ((m + 1) / m) = b / a` in `ℚ` for all `1 ≤ a ≤ b`. -/
theorem ptolemy_prime_gap_epimoric_telescope {a b : ℕ} (ha : 1 ≤ a) (hle : a ≤ b) :
    ∏ m ∈ Finset.Ico a b, ((m + 1 : ℚ) / (m : ℚ)) = (b : ℚ) / (a : ℚ) := by
  induction b with
  | zero =>
    have : a = 0 := by lia
    lia
  | succ k ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp only [Finset.Ico_self, Finset.prod_empty]
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      exact (div_self hk1).symm
    · have hak : a ≤ k := by lia
      rw [Finset.prod_Ico_succ_top hak, ih hak]
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      push_cast
      field_simp

-- ============================================================================
-- Section 5: Centered Block `B_i = (6i - 1, 6i + 1)` 4-Slot Coprimality & Return Clocks
-- ============================================================================

private theorem coprime_of_sub_eq_small {x y d : ℕ} (hxy : y = x + d)
    (hd : ∀ p : ℕ, p.Prime → p ∣ d → ¬ p ∣ x) :
    Nat.Coprime x y := by
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  by_contra hne
  set g := Nat.gcd x y
  have hg1 : g ≠ 1 := hne
  have hgp : g.minFac.Prime := Nat.minFac_prime hg1
  have hgx : g.minFac ∣ x := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left x y)
  have hgy : g.minFac ∣ y := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right x y)
  have hgd : g.minFac ∣ d := by
    have : d = y - x := by lia
    rw [this]; exact Nat.dvd_sub hgy hgx
  exact hd g.minFac hgp hgd hgx

/-- **Centered-Block `B_i = (6i - 1, 6i + 1)` 4-Slot Pairwise Coprimality:**
    All four adjacent positions `(6i - 1, 6i + 1, 6i + 5, 6i + 7)` are mutually pairwise coprime
    (6 pairs, eliminating the prime-5 rail hop across distance 10!). -/
theorem centered_block_four_slot_pairwise_coprime {i : ℕ} (hi : 1 ≤ i) :
    let a := 6 * i - 1
    let b := 6 * i + 1
    let c := 6 * i + 5
    let d := 6 * i + 7
    Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime a d ∧
    Nat.Coprime b c ∧ Nat.Coprime b d ∧ Nat.Coprime c d := by
  intro a b c d
  have hnd23 : ∀ x : ℕ, (x % 6 = 1 ∨ x % 6 = 5) → ∀ p : ℕ, p.Prime → p ∣ 2 ∨ p ∣ 3 → ¬ p ∣ x := by
    intro x hmod p hp h23 hpx
    rcases h23 with h2 | h3
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      rw [hp2] at hpx
      have : x % 2 = 0 := Nat.mod_eq_zero_of_dvd hpx
      have : (x % 6) % 2 = 0 := by rwa [Nat.mod_mod_of_dvd x (by norm_num)]
      rcases hmod with h | h <;> rw [h] at this <;> norm_num at this
    · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      rw [hp3] at hpx
      have : x % 3 = 0 := Nat.mod_eq_zero_of_dvd hpx
      have : (x % 6) % 3 = 0 := by rwa [Nat.mod_mod_of_dvd x (by norm_num)]
      rcases hmod with h | h <;> rw [h] at this <;> norm_num at this
  have hma : a % 6 = 5 := by
    have : a = 6 * (i - 1) + 5 := by dsimp [a]; lia
    rw [this, Nat.mul_add_mod]
  have hmb : b % 6 = 1 := by dsimp [b]; rw [Nat.mul_add_mod]
  have hmc : c % 6 = 5 := by dsimp [c]; rw [Nat.mul_add_mod]
  have h23_6 : ∀ p : ℕ, p.Prime → p ∣ 6 → p ∣ 2 ∨ p ∣ 3 := fun p hp h6 =>
    hp.dvd_mul.mp (by simpa [show (6 : ℕ) = 2 * 3 by norm_num] using h6)
  have h23_4 : ∀ p : ℕ, p.Prime → p ∣ 4 → p ∣ 2 ∨ p ∣ 3 := fun p hp h4 =>
    Or.inl (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4))
  have h23_8 : ∀ p : ℕ, p.Prime → p ∣ 8 → p ∣ 2 ∨ p ∣ 3 := fun p hp h8 =>
    Or.inl (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using h8))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact coprime_of_sub_eq_small (d := 2) (by dsimp [a, b]; lia) (fun p hp h => hnd23 a (Or.inr hma) p hp (Or.inl h))
  · exact coprime_of_sub_eq_small (d := 6) (by dsimp [a, c]; lia) (fun p hp h => hnd23 a (Or.inr hma) p hp (h23_6 p hp h))
  · exact coprime_of_sub_eq_small (d := 8) (by dsimp [a, d]; lia) (fun p hp h => hnd23 a (Or.inr hma) p hp (h23_8 p hp h))
  · exact coprime_of_sub_eq_small (d := 4) rfl (fun p hp h => hnd23 b (Or.inl hmb) p hp (h23_4 p hp h))
  · exact coprime_of_sub_eq_small (d := 6) rfl (fun p hp h => hnd23 b (Or.inl hmb) p hp (h23_6 p hp h))
  · exact coprime_of_sub_eq_small (d := 2) rfl (fun p hp h => hnd23 c (Or.inr hmc) p hp (Or.inl h))

/-- **Centered-Block Directional `(2u, m - 2u)` Opposite-Channel Return Clocks:**
    For `m = 6u + 1`, jumping from `6i - 1 ≡ 0 (mod m)` forward by `2u` lands on `6(i + 2u) + 1 ≡ 0 (mod m)`,
    and jumping from `6i + 1 ≡ 0 (mod m)` forward by `m - 2u` lands on `6(i + m - 2u) - 1 ≡ 0 (mod m)`
    (and symmetrically for `m = 6u - 1`)! -/
theorem centered_block_directional_return_clock {i u : ℕ} (hi : 1 ≤ i) (hu : 1 ≤ u) :
    let mp := 6 * u + 1
    let mm := 6 * u - 1
    ((mp ∣ 6 * i - 1 → mp ∣ 6 * (i + 2 * u) + 1) ∧
     (mp ∣ 6 * i + 1 → mp ∣ 6 * (i + (mp - 2 * u)) - 1)) ∧
    ((mm ∣ 6 * i + 1 → mm ∣ 6 * (i + 2 * u) - 1) ∧
     (mm ∣ 6 * i - 1 → mm ∣ 6 * (i + (mm - 2 * u)) + 1)) := by
  intro mp mm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk⟩
    refine ⟨k + 2, ?_⟩
    have : 6 * (i + 2 * u) + 1 = (6 * i - 1) + 2 * mp := by dsimp [mp]; lia
    rw [this, hk]; ring
  · rintro ⟨k, hk⟩
    refine ⟨k + 4, ?_⟩
    have : 6 * (i + (mp - 2 * u)) - 1 = (6 * i + 1) + 4 * mp := by dsimp [mp]; lia
    rw [this, hk]; ring
  · rintro ⟨k, hk⟩
    refine ⟨k + 2, ?_⟩
    have : 6 * (i + 2 * u) - 1 = (6 * i + 1) + 2 * mm := by dsimp [mm]; lia
    rw [this, hk]; ring
  · rintro ⟨k, hk⟩
    refine ⟨k + 4, ?_⟩
    have : 6 * (i + (mm - 2 * u)) + 1 = (6 * i - 1) + 4 * mm := by dsimp [mm]; lia
    rw [this, hk]; ring

#print axioms polygonal_two_mul_second_diff
#print axioms generalized_pentagonal_square_onset_and_gnomons
#print axioms euler_pentagonal_sign_eq_chi12_and_chi4
#print axioms coprime_six_sq_eq_twentyfour_mul_pentCoord
#print axioms pentCoord_mul_affine
#print axioms pentCoord_zero_carry_and_unique_residue_iff
#print axioms pentCoord_sq_recurrence
#print axioms exactDepth_wavelet_extended_lock_and_homophony
#print axioms five_euclidean_solids_third_diff
#print axioms centeredHex_sum_eq_cube
#print axioms six_k_pm_one_cube_centeredHex_and_dod
#print axioms cubicCoord_tet_and_spawning
#print axioms pythagorean_pentagonal_right_triangle_nat
#print axioms pythagorean_AGHC_ptolemy_almagest_harmonics_rat
#print axioms ptolemy_prime_gap_epimoric_telescope
#print axioms centered_block_four_slot_pairwise_coprime
#print axioms centered_block_directional_return_clock

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PythagoreanPentagonalAndCubicSpawningBridge
