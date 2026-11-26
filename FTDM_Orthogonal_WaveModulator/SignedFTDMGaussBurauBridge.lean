module

public import Topologies.Domains.SignedIntegerDomains
public import Topologies.SignedModularSignatures
public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge

@[expose] public section

open Topologies.Domains.SignedIntegerDomains
open Topologies.SignedModularSignatures
open OrthogonalFrequencyTDMmultiplexor

-- ============================================================================
-- SECTION 1: SIGNED ORTHOGONAL COMB WEIGHT & REFLECTION INVARIANCE (`Step141`/`#053`)
-- ============================================================================

/-- Bilateral signed orthogonal comb weight `w_orth(m, r, r₀) = m * 1_{r ≡ r₀ (mod m)} - 1` on `ℤ`. -/
def orthCombWeightInt (m : ℕ) (r r0 : ℤ) : ℤ :=
  if (m : ℤ) ∣ (r - r0) then (m : ℤ) - 1 else -1

/-- Exact agreement with `#053`'s `wOrth` on non-negative `ℕ` arguments. -/
theorem orthCombWeightInt_nat_compat (m r r0 : ℕ) :
    orthCombWeightInt m (r : ℤ) (r0 : ℤ) = wOrth m r r0 := by
  unfold orthCombWeightInt wOrth
  have hiff : ((m : ℤ) ∣ ((r : ℤ) - (r0 : ℤ))) ↔ (r % m = r0 % m) := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact_mod_cast Iff.rfl
  by_cases h : r % m = r0 % m
  · have h' := hiff.mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ ((m : ℤ) ∣ ((r : ℤ) - (r0 : ℤ))) := fun hd => h (hiff.mp hd)
    simp only [h, h', ↓reduceIte]

/-- Exact reflection invariance `w_orth(m, -r, -r₀) = w_orth(m, r, r₀)` across all of `ℤ`. -/
theorem orthCombWeightInt_neg_refl (m : ℕ) (r r0 : ℤ) :
    orthCombWeightInt m (-r) (-r0) = orthCombWeightInt m r r0 := by
  unfold orthCombWeightInt
  have hiff : ((m : ℤ) ∣ (-r - -r0)) ↔ ((m : ℤ) ∣ (r - r0)) := by
    rw [show (-r - -r0 : ℤ) = -(r - r0) by ring, Int.dvd_neg]
  by_cases h : (m : ℤ) ∣ (r - r0)
  · have h' := hiff.mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ ((m : ℤ) ∣ (-r - -r0)) := fun hd => h (hiff.mp hd)
    simp only [h, h', ↓reduceIte]

-- ============================================================================
-- SECTION 2: UNIVERSAL COMMUTATIVE-RING 4-STEP BURAU & YANG-BAXTER THEOREMS
-- ============================================================================

/-- Local 3-strand reduced Burau operator `B_t(d₁, d₂, d₃) = (d₁ + d₂, -t * d₂, t * d₂ + d₃)`
    over any commutative ring `R`. -/
def burauStep {R : Type*} [CommRing R] (t : R) (d : R × R × R) : R × R × R :=
  (d.1 + d.2.1, -t * d.2.1, t * d.2.1 + d.2.2)

/-- 4-strand left and right adjacent Burau generators `B₁, B₂` for the Yang–Baxter braid law. -/
def burau4Left {R : Type*} [CommRing R] (t : R) (d : R × R × R × R) : R × R × R × R :=
  (d.1 + d.2.1, -t * d.2.1, t * d.2.1 + d.2.2.1, d.2.2.2)

def burau4Right {R : Type*} [CommRing R] (t : R) (d : R × R × R × R) : R × R × R × R :=
  (d.1, d.2.1 + d.2.2.1, -t * d.2.2.1, t * d.2.2.1 + d.2.2.2)

/-- Exact 2-step reduced Burau state `B_t^2(d₁, d₂, d₃) = (d₁ + (1 - t) d₂, t^2 d₂, t(1 - t) d₂ + d₃)`. -/
theorem burauStep_iter_two {R : Type*} [CommRing R] (t : R) (d : R × R × R) :
    burauStep t (burauStep t d) =
      (d.1 + (1 - t) * d.2.1, t ^ 2 * d.2.1, t * (1 - t) * d.2.1 + d.2.2) := by
  unfold burauStep
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- **Universal Commutative-Ring 4-Step Burau Theorem:**
    Whenever `(1 - t) * (1 + t^2) = 0` and `t^4 = 1` in any commutative ring `R`,
    `B_t^[4] d = d` for every `d : R × R × R`! -/
theorem burauStep_iter_four_eq_id_of_absorber_poly {R : Type*} [CommRing R] {t : R}
    (hpoly : (1 - t) * (1 + t * t) = 0) (ht4 : t ^ 4 = 1) (d : R × R × R) :
    (burauStep t)^[4] d = d := by
  have hstep : (burauStep t)^[4] d =
      (d.1 + ((1 - t) * (1 + t * t)) * d.2.1,
       t ^ 4 * d.2.1,
       t * ((1 - t) * (1 + t * t)) * d.2.1 + d.2.2) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, burauStep]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  rw [hstep, hpoly, ht4]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Universal Yang–Baxter braid identity `B₁ B₂ B₁ = B₂ B₁ B₂` over any commutative ring `R`. -/
theorem burau4_yang_baxter {R : Type*} [CommRing R] (t : R) (d : R × R × R × R) :
    burau4Left t (burau4Right t (burau4Left t d)) =
      burau4Right t (burau4Left t (burau4Right t d)) := by
  unfold burau4Left burau4Right
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

-- ============================================================================
-- SECTION 3: `GaussInt` `χ_4` NEGATIVE-SQUARE ABSORBER SPECIALIZATION (`0` `ℝ`/`ℂ`)
-- ============================================================================

/-- `χ_4`-driven `GaussInt` Burau crossing parameter:
    `p ≡ 1 (mod 4) ↦ 1`, `p ≡ 3 (mod 4) ↦ i`, even `↦ 0`. -/
def chi4BurauParam (p : ℕ) : GaussInt :=
  if p % 4 = 1 then ⟨1, 0⟩
  else if p % 4 = 3 then ⟨0, 1⟩
  else ⟨0, 0⟩

private theorem odd_mod_four {p : ℕ} (hodd : p % 2 = 1) : p % 4 = 1 ∨ p % 4 = 3 := by
  have hdm := Nat.div_add_mod p 4
  have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
  set r := p % 4
  rcases r with _ | _ | _ | _ | r'
  · exfalso
    have h2 : p % 2 = 0 := by rw [show p = 2 * (2 * (p / 4)) by linarith, Nat.mul_mod_right]
    linarith
  · exact Or.inl rfl
  · exfalso
    have h2 : p % 2 = 0 := by rw [show p = 2 * (2 * (p / 4) + 1) by linarith, Nat.mul_mod_right]
    linarith
  · exact Or.inr rfl
  · linarith

/-- **Exact Negative-Square Absorber Law (`t_p^2 = χ_4(p)`):**
    For every odd `p`, `(chi4BurauParam p)^2 = ⟨chi4Int p, 0⟩` inside pure `GaussInt`. -/
theorem chi4BurauParam_sq_eq_chi4 {p : ℕ} (hodd : p % 2 = 1) :
    chi4BurauParam p ^ 2 = ⟨chi4Int (p : ℤ), 0⟩ := by
  rw [chi4Int_natCast]
  unfold chi4BurauParam
  rcases odd_mod_four hodd with h1 | h3
  · rw [h1, hodd]; simp only [one_ne_zero, ↓reduceIte, sq]; ext <;> simp
  · rw [h3, hodd]; simp only [one_ne_zero, ↓reduceIte, sq]
    norm_num; ext <;> simp

/-- Universal 4-beat supercycle `B_{t_p}^[4] = I` for every odd `p` in pure `GaussInt`. -/
theorem chi4BurauParam_iter_four_eq_id {p : ℕ} (hodd : p % 2 = 1)
    (d : GaussInt × GaussInt × GaussInt) :
    (burauStep (chi4BurauParam p))^[4] d = d := by
  have hmod4 := odd_mod_four hodd
  refine burauStep_iter_four_eq_id_of_absorber_poly ?_ ?_ d
  · unfold chi4BurauParam
    rcases hmod4 with h1 | h3
    · rw [h1]; simp only [↓reduceIte]; ext <;> simp
    · rw [h3]; simp only [↓reduceIte]; norm_num; ext <;> simp
  · unfold chi4BurauParam
    rcases hmod4 with h1 | h3
    · rw [h1]; simp only [↓reduceIte]
      rw [show ({ re := 1, im := 0 } : GaussInt) = 1 from rfl, one_pow]
    · rw [h3]; simp only [↓reduceIte]; norm_num; exact gaussI_pow_four

/-- Exact conjugation equivariance `gaussConj (B_t(d)) = B_{gaussConj t}(gaussConj d)` (hence `conj(B_i d) = B_{-i}(conj d)`). -/
theorem burauStep_gaussConj_comm (t : GaussInt) (d : GaussInt × GaussInt × GaussInt) :
    let res := burauStep t d
    let conjD := (gaussConj d.1, gaussConj d.2.1, gaussConj d.2.2)
    (gaussConj res.1, gaussConj res.2.1, gaussConj res.2.2) =
      burauStep (gaussConj t) conjD := by
  unfold burauStep
  refine Prod.ext (gaussConj_add d.1 d.2.1)
    (Prod.ext
      (by ext <;> (simp only [gaussConj, gauss_mul_re, gauss_mul_im,
        gauss_neg_re, gauss_neg_im]; ring))
      (by ext <;> (simp only [gaussConj, gauss_add_re, gauss_add_im,
        gauss_mul_re, gauss_mul_im]; ring)))

/-- **Inert Prime Step-2 Hidden Negative-Square Signature:**
    For inert primes `p ≡ 3 (mod 4)`, `B_{t_p}^2` carries middle strand `-d₂` even though `χ_4(p^2) = +1`. -/
theorem inert_prime_step_two_middle_neg {p : ℕ} (hp3 : p % 4 = 3)
    (d : GaussInt × GaussInt × GaussInt) :
    (burauStep (chi4BurauParam p) (burauStep (chi4BurauParam p) d)).2.1 = -d.2.1 := by
  rw [burauStep_iter_two]
  dsimp only
  have ht : chi4BurauParam p = gaussI := by
    unfold chi4BurauParam gaussI; rw [hp3]; simp
  rw [ht, sq, gaussI_sq]
  ring

-- ============================================================================
-- SECTION 4: `i`-COMPLEXITY-AWARE GAUSSIAN FTDM & BURAU NEGATIVE-SQUARE ENERGY
-- ============================================================================

/-- **Quadrature-Aware Gaussian FTDM Channel (`i`-respecting FTDM):**
    Modulates the real/integer comb `orthCombWeightInt p r r0` by `chi4BurauParam p ∈ {1, i}`:
    split primes (`p ≡ 1 mod 4`) live on the real axis (`1`), while inert primes (`p ≡ 3 mod 4`)
    live on the imaginary `i`-axis so squaring produces negative-square absorption. -/
def gaussFTDMWeight (p : ℕ) (r r0 : ℤ) : GaussInt :=
  chi4BurauParam p * ⟨orthCombWeightInt p r r0, 0⟩

/-- Holomorphic (negative-square-sensitive) triple energy `d₁^2 + d₂^2 + d₃^2` in `GaussInt`. -/
def gaussTripleHolomorphicEnergy (d : GaussInt × GaussInt × GaussInt) : GaussInt :=
  d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2

/-- Hermitian (positive-definite) triple energy `|d₁|^2 + |d₂|^2 + |d₃|^2` in `ℤ` (`≥ 0`). -/
def gaussTripleHermitianEnergy (d : GaussInt × GaussInt × GaussInt) : ℤ :=
  gaussNormSq d.1 + gaussNormSq d.2.1 + gaussNormSq d.2.2

/-- **Negative-Square Signed Energy Split for Gaussian FTDM:**
    - Holomorphic square `(gaussFTDMWeight p r r0)^2` carries exact sign `χ_4(p)`:
      `+(w_orth)^2` on split primes (`p ≡ 1 mod 4`) vs. `-(w_orth)^2` on inert primes (`p ≡ 3 mod 4`)!
    - Hermitian norm-square `gaussNormSq (gaussFTDMWeight p r r0)` is non-negative `+(w_orth)^2` on all odd `p`. -/
theorem gaussFTDMWeight_holomorphic_vs_hermitian_energy {p : ℕ} (hodd : p % 2 = 1) (r r0 : ℤ) :
    (gaussFTDMWeight p r r0) ^ 2 =
      ⟨chi4Int (p : ℤ) * (orthCombWeightInt p r r0) ^ 2, 0⟩ ∧
    gaussNormSq (gaussFTDMWeight p r r0) = (orthCombWeightInt p r r0) ^ 2 := by
  have hsq_p : chi4BurauParam p ^ 2 = ⟨chi4Int (p : ℤ), 0⟩ := chi4BurauParam_sq_eq_chi4 hodd
  have hnorm_p : gaussNormSq (chi4BurauParam p) = 1 := by
    unfold chi4BurauParam gaussNormSq
    rcases odd_mod_four hodd with h1 | h3
    · rw [h1]; simp
    · rw [h3]; simp
  constructor
  · unfold gaussFTDMWeight
    rw [mul_pow, hsq_p, sq]
    ext <;> (simp only [gauss_mul_re, gauss_mul_im]; ring)
  · unfold gaussFTDMWeight
    rw [gaussNormSq_mul, hnorm_p, one_mul]
    unfold gaussNormSq; simp [sq]

/-- Exact reflection invariance of Gaussian FTDM weights under `r ↦ -r, r₀ ↦ -r₀`. -/
theorem gaussFTDMWeight_neg_refl (p : ℕ) (r r0 : ℤ) :
    gaussFTDMWeight p (-r) (-r0) = gaussFTDMWeight p r r0 := by
  unfold gaussFTDMWeight
  rw [orthCombWeightInt_neg_refl]

/-- **Gaussian Burau `i`-Complexity Energy Absorption Law (`t = i` vs `t = 1`):**
    1. On split primes (`t = 1`), holomorphic energy jumps by real `2 * d₂ * (d₁ + d₂ + d₃)`.
    2. On inert primes (`t = i`), the middle-strand `(-i * d₂)^2 = -d₂^2` absorbs `-2 * d₂^2`
       and rotates the right-strand coupling into quadrature `+ 2 * i * d₂ * d₃`!
    3. On EVERY odd prime (`t ∈ {1, i}`), the 4-beat supercycle restores BOTH holomorphic AND
       Hermitian energy identically. -/
theorem gaussBurau_i_energy_absorption (d : GaussInt × GaussInt × GaussInt) :
    (gaussTripleHolomorphicEnergy (burauStep gaussOne d) - gaussTripleHolomorphicEnergy d =
      ⟨2, 0⟩ * d.2.1 * (d.1 + d.2.1 + d.2.2)) ∧
    (gaussTripleHolomorphicEnergy (burauStep gaussI d) - gaussTripleHolomorphicEnergy d =
      ⟨2, 0⟩ * d.2.1 * (d.1 - d.2.1 + gaussI * d.2.2)) ∧
    (∀ p : ℕ, p % 2 = 1 →
      gaussTripleHolomorphicEnergy ((burauStep (chi4BurauParam p))^[4] d) =
        gaussTripleHolomorphicEnergy d ∧
      gaussTripleHermitianEnergy ((burauStep (chi4BurauParam p))^[4] d) =
        gaussTripleHermitianEnergy d) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold gaussTripleHolomorphicEnergy burauStep gaussOne
    rw [sq, sq, sq, sq, sq, sq]
    ext <;> simp <;> ring
  · unfold gaussTripleHolomorphicEnergy burauStep gaussI
    rw [sq, sq, sq, sq, sq, sq]
    ext <;> simp <;> ring
  · intro p hodd
    rw [chi4BurauParam_iter_four_eq_id hodd d]
    exact ⟨rfl, rfl⟩

/-- **Gaussian Conjugate Mirror Channel Split (Even Real vs. Odd Imaginary Negative Square):**
    For any `z : GaussInt`, the symmetric sum `z + conj(z)` lies on the real axis with non-negative
    square `4 * z.re^2`, while the antisymmetric difference `z - conj(z) = 2 * z.im * i` lies on
    the imaginary `i`-axis with exact **negative square** `-4 * z.im^2 ≤ 0`! -/
theorem gaussMirror_even_real_and_odd_imag_neg_sq (z : GaussInt) :
    z + gaussConj z = ⟨2 * z.re, 0⟩ ∧
    z - gaussConj z = ⟨0, 2 * z.im⟩ ∧
    (z + gaussConj z) ^ 2 = ⟨4 * z.re ^ 2, 0⟩ ∧
    (z - gaussConj z) ^ 2 = ⟨-(4 * z.im ^ 2), 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> (simp only [gaussConj, gauss_add_re, gauss_add_im]; ring)
  · ext <;> (simp only [gaussConj, gauss_sub_re, gauss_sub_im]; ring)
  · rw [sq]; ext <;> (simp only [gaussConj, gauss_add_re, gauss_add_im,
      gauss_mul_re, gauss_mul_im]; ring)
  · rw [sq]; ext <;> (simp only [gaussConj, gauss_sub_re, gauss_sub_im,
      gauss_mul_re, gauss_mul_im]; ring)

end

#print axioms orthCombWeightInt_nat_compat
#print axioms orthCombWeightInt_neg_refl
#print axioms burauStep_iter_two
#print axioms burauStep_iter_four_eq_id_of_absorber_poly
#print axioms burau4_yang_baxter
#print axioms chi4BurauParam_sq_eq_chi4
#print axioms chi4BurauParam_iter_four_eq_id
#print axioms burauStep_gaussConj_comm
#print axioms inert_prime_step_two_middle_neg
#print axioms gaussFTDMWeight_holomorphic_vs_hermitian_energy
#print axioms gaussFTDMWeight_neg_refl
#print axioms gaussBurau_i_energy_absorption
#print axioms gaussMirror_even_real_and_odd_imag_neg_sq

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
